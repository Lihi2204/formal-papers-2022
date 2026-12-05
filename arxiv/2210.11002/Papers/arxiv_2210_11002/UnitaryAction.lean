module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Cant, "Contactomorphisms of the
   sphere without translated points", arXiv:2210.11002, https://arxiv.org/abs/2210.11002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11002.StandardSphere
public import Papers.arxiv_2210_11002.TranslatedPoints

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# The `U(n, 1)` Action on `S^{2n-1}` by Contactomorphisms and 2-Transitivity

This module formalizes the indefinite unitary group `U(n, 1)` acting projectively on the unit
sphere `S^{2n-1} ⊂ ℂ^n` by coorientation-preserving contactomorphisms, together with its
2-transitive action on pairs of distinct points of `S^{2n-1}` (Section 4 of Dylan Cant,
*Contactomorphisms of the sphere without translated points*, `arXiv:2210.11002`).

## Main declarations

* `Papers.arxiv_2210_11002.indefHermitian`: the indefinite Hermitian form
  `H(u, w) = -conj(u₀) w₀ + ⟪u', w'⟫_ℂ` on `ℂ × EuclideanSpace ℂ (Fin n)`.
* `Papers.arxiv_2210_11002.UnitaryIndef`: elements of `U(n, 1)`, i.e., `ℂ`-linear
  automorphisms of `ℂ × EuclideanSpace ℂ (Fin n)` preserving `indefHermitian`.
* `Papers.arxiv_2210_11002.UnitaryIndef.toSphereDiffeomorph`,
  `Papers.arxiv_2210_11002.UnitaryIndef.preservesCoorientation`,
  `Papers.arxiv_2210_11002.UnitaryIndef.scalingFactor_eq`: the projective action
  `ψ_A(z) = (A(1, z))₀⁻¹ • (A(1, z))'` on `S^{2n-1}`, proved to be a smooth
  coorientation-preserving contactomorphism with explicit scaling factor
  `g_A(z) = -2 log ‖(A(1, z))₀‖`.
* `Papers.arxiv_2210_11002.UnitaryIndef.ofLinearIsometryEquiv`,
  `Papers.arxiv_2210_11002.UnitaryIndef.heisenberg`,
  `Papers.arxiv_2210_11002.UnitaryIndef.exists_unitaryIndef_map_poles`: the standard embedding
  `U(n) ↪ U(n, 1)`, unipotent Heisenberg translations `H_{c, s} ∈ U(n, 1)`, and explicit
  2-transitivity sending `P = (-1, 0, …, 0)` and `Q = (1, 0, …, 0)` to any distinct pair
  `(p, q)` on `S^{2n-1}`.

## Source correspondence

* Section 4, proof of Proposition 5: `indefHermitian`, `UnitaryIndef`,
  `UnitaryIndef.toSphereDiffeomorph`, `UnitaryIndef.preservesCoorientation`,
  `UnitaryIndef.scalingFactor_eq`.
* Section 4, 2-transitivity of `PU(n, 1)` on `S^{2n-1}`:
  `UnitaryIndef.ofLinearIsometryEquiv`, `UnitaryIndef.heisenberg`,
  `UnitaryIndef.exists_unitaryIndef_map_poles`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Papers.arxiv_2210_11002

namespace Papers.arxiv_2210_11002

section IndefiniteHermitian

/-- Ambient vector space `ℂ^{n+1} ≅ ℂ × ℂ^n` carrying the indefinite Hermitian form of signature
`(n, 1)`. -/
abbrev IndefSpace (n : ℕ) : Type :=
  ℂ × EuclideanSpace ℂ (Fin n)

/-- The indefinite Hermitian form `H(u, w) = -conj(u₀) w₀ + ⟪u', w'⟫_ℂ` on `ℂ × ℂ^n`. -/
def indefHermitian (n : ℕ) (u w : IndefSpace n) : ℂ :=
  -(starRingEnd ℂ u.1 * w.1) + inner ℂ u.2 w.2

/-- The indefinite Hermitian quadratic form `q(u) = H(u, u) = -‖u₀‖² + ‖u'‖²`. -/
def indefQuad (n : ℕ) (u : IndefSpace n) : ℝ :=
  -(‖u.1‖ ^ 2) + ‖u.2‖ ^ 2

theorem indefQuad_def (n : ℕ) (u : IndefSpace n) :
    indefQuad n u = -(‖u.1‖ ^ 2) + ‖u.2‖ ^ 2 := rfl

theorem indefHermitian_self_eq_ofReal_indefQuad (n : ℕ) (u : IndefSpace n) :
    indefHermitian n u u = (indefQuad n u : ℂ) := by
  simp only [indefHermitian, indefQuad, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_pow, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]

@[simp]
theorem indefHermitian_add_left (n : ℕ) (u₁ u₂ w : IndefSpace n) :
    indefHermitian n (u₁ + u₂) w = indefHermitian n u₁ w + indefHermitian n u₂ w := by
  simp only [indefHermitian, Prod.fst_add, Prod.snd_add, map_add, add_mul, inner_add_left]
  ring

@[simp]
theorem indefHermitian_add_right (n : ℕ) (u w₁ w₂ : IndefSpace n) :
    indefHermitian n u (w₁ + w₂) = indefHermitian n u w₁ + indefHermitian n u w₂ := by
  simp only [indefHermitian, Prod.fst_add, Prod.snd_add, mul_add, inner_add_right]
  ring

@[simp]
theorem indefHermitian_smul_left (n : ℕ) (c : ℂ) (u w : IndefSpace n) :
    indefHermitian n (c • u) w = starRingEnd ℂ c * indefHermitian n u w := by
  simp only [indefHermitian, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul,
    inner_smul_left]
  ring

@[simp]
theorem indefHermitian_smul_right (n : ℕ) (c : ℂ) (u w : IndefSpace n) :
    indefHermitian n u (c • w) = c * indefHermitian n u w := by
  simp only [indefHermitian, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    inner_smul_right]
  ring

theorem indefHermitian_conj_symm (n : ℕ) (u w : IndefSpace n) :
    starRingEnd ℂ (indefHermitian n u w) = indefHermitian n w u := by
  simp only [indefHermitian, map_add, map_neg, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, inner_conj_symm]
  ring

/-- Polarization identity expressing `indefHermitian` in terms of `indefQuad`. -/
theorem indefHermitian_eq_polarization (n : ℕ) (u w : IndefSpace n) :
    4 * indefHermitian n u w =
      ((indefQuad n (u + w) : ℂ) - (indefQuad n (u - w) : ℂ)) -
        Complex.I * ((indefQuad n (u + Complex.I • w) : ℂ) -
          (indefQuad n (u - Complex.I • w) : ℂ)) := by
  have h1 := indefHermitian_self_eq_ofReal_indefQuad n (u + w)
  have h2 := indefHermitian_self_eq_ofReal_indefQuad n (u - w)
  have h3 := indefHermitian_self_eq_ofReal_indefQuad n (u + Complex.I • w)
  have h4 := indefHermitian_self_eq_ofReal_indefQuad n (u - Complex.I • w)
  have hneg1 : (-1 : ℂ) • w = -w := neg_one_smul ℂ w
  have hneg2 : (-1 : ℂ) • (Complex.I • w) = -(Complex.I • w) := neg_one_smul ℂ (Complex.I • w)
  have hsub1 : indefHermitian n (u - w) (u - w) =
      indefHermitian n u u - indefHermitian n u w - indefHermitian n w u +
        indefHermitian n w w := by
    rw [sub_eq_add_neg, ← hneg1, indefHermitian_add_left, indefHermitian_add_right,
      indefHermitian_add_right]
    simp only [indefHermitian_smul_left, indefHermitian_smul_right, map_neg, map_one]
    ring
  have hsub2 : indefHermitian n (u - Complex.I • w) (u - Complex.I • w) =
      indefHermitian n u u - indefHermitian n u (Complex.I • w) -
        indefHermitian n (Complex.I • w) u +
        indefHermitian n (Complex.I • w) (Complex.I • w) := by
    rw [sub_eq_add_neg, ← hneg2, indefHermitian_add_left, indefHermitian_add_right,
      indefHermitian_add_right]
    simp only [indefHermitian_smul_left, indefHermitian_smul_right, map_neg, map_one]
    ring
  rw [← h1, ← h2, ← h3, ← h4, indefHermitian_add_left, indefHermitian_add_right,
    indefHermitian_add_right, hsub1, indefHermitian_add_left, indefHermitian_add_right,
    indefHermitian_add_right, hsub2, indefHermitian_smul_left, indefHermitian_smul_right,
    indefHermitian_smul_left, indefHermitian_smul_right]
  simp only [Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- A `ℂ`-linear automorphism `A` of `ℂ × ℂ^n` preserves `indefHermitian` if and only if it
preserves the quadratic form `indefQuad`. -/
theorem preserves_indefHermitian_iff_indefQuad (n : ℕ) (A : IndefSpace n ≃ₗ[ℂ] IndefSpace n) :
    (∀ u w, indefHermitian n (A u) (A w) = indefHermitian n u w) ↔
      (∀ u, indefQuad n (A u) = indefQuad n u) := by
  constructor
  · intro h u
    have h1 := h u u
    rw [indefHermitian_self_eq_ofReal_indefQuad, indefHermitian_self_eq_ofReal_indefQuad] at h1
    exact Complex.ofReal_injective h1
  · intro hq u w
    have hp := indefHermitian_eq_polarization n (A u) (A w)
    rw [← map_add, ← map_sub, ← map_smul, ← map_add, ← map_sub,
      hq (u + w), hq (u - w), hq (u + Complex.I • w), hq (u - Complex.I • w),
      ← indefHermitian_eq_polarization] at hp
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hp

/-- An element of the indefinite unitary group `U(n, 1)`: a `ℂ`-linear automorphism of
`ℂ × EuclideanSpace ℂ (Fin n)` preserving the indefinite Hermitian form `indefHermitian n`. -/
structure UnitaryIndef (n : ℕ) where
  /-- Underlying `ℂ`-linear equivalence of `ℂ × ℂ^n`. -/
  toLinearEquiv : IndefSpace n ≃ₗ[ℂ] IndefSpace n
  /-- Preservation of the indefinite Hermitian form. -/
  map_hermitian' : ∀ u w : IndefSpace n,
    indefHermitian n (toLinearEquiv u) (toLinearEquiv w) = indefHermitian n u w

namespace UnitaryIndef

@[ext]
theorem ext {n : ℕ} {A B : UnitaryIndef n} (h : A.toLinearEquiv = B.toLinearEquiv) : A = B := by
  cases A; cases B; congr

/-- Construct an element of `U(n, 1)` from preservation of the quadratic form `indefQuad`. -/
def ofQuad {n : ℕ} (A : IndefSpace n ≃ₗ[ℂ] IndefSpace n)
    (hq : ∀ u, indefQuad n (A u) = indefQuad n u) : UnitaryIndef n where
  toLinearEquiv := A
  map_hermitian' := (preserves_indefHermitian_iff_indefQuad n A).mpr hq

@[simp]
theorem toLinearEquiv_ofQuad {n : ℕ} (A : IndefSpace n ≃ₗ[ℂ] IndefSpace n)
    (hq : ∀ u, indefQuad n (A u) = indefQuad n u) :
    (ofQuad A hq).toLinearEquiv = A :=
  rfl

@[simp]
theorem map_hermitian {n : ℕ} (A : UnitaryIndef n) (u w : IndefSpace n) :
    indefHermitian n (A.toLinearEquiv u) (A.toLinearEquiv w) = indefHermitian n u w :=
  A.map_hermitian' u w

@[simp]
theorem map_quad {n : ℕ} (A : UnitaryIndef n) (u : IndefSpace n) :
    indefQuad n (A.toLinearEquiv u) = indefQuad n u :=
  (preserves_indefHermitian_iff_indefQuad n A.toLinearEquiv).mp A.map_hermitian' u

/-- Identity element of `U(n, 1)`. -/
def refl (n : ℕ) : UnitaryIndef n where
  toLinearEquiv := LinearEquiv.refl ℂ (IndefSpace n)
  map_hermitian' _ _ := rfl

/-- Composition in `U(n, 1)` (written `A.comp B` for `A ∘ B`). -/
def comp {n : ℕ} (A B : UnitaryIndef n) : UnitaryIndef n where
  toLinearEquiv := B.toLinearEquiv.trans A.toLinearEquiv
  map_hermitian' u w := by
    simp only [LinearEquiv.trans_apply, A.map_hermitian, B.map_hermitian]

/-- Inverse in `U(n, 1)`. -/
def symm {n : ℕ} (A : UnitaryIndef n) : UnitaryIndef n where
  toLinearEquiv := A.toLinearEquiv.symm
  map_hermitian' u w := by
    have h := A.map_hermitian (A.toLinearEquiv.symm u) (A.toLinearEquiv.symm w)
    simp only [LinearEquiv.apply_symm_apply] at h
    exact h.symm

@[simp]
theorem refl_apply {n : ℕ} (u : IndefSpace n) : (refl n).toLinearEquiv u = u := rfl

@[simp]
theorem comp_apply {n : ℕ} (A B : UnitaryIndef n) (u : IndefSpace n) :
    (A.comp B).toLinearEquiv u = A.toLinearEquiv (B.toLinearEquiv u) := rfl

@[simp]
theorem symm_apply_apply {n : ℕ} (A : UnitaryIndef n) (u : IndefSpace n) :
    A.toLinearEquiv (A.symm.toLinearEquiv u) = u :=
  A.toLinearEquiv.apply_symm_apply u

@[simp]
theorem apply_symm_apply {n : ℕ} (A : UnitaryIndef n) (u : IndefSpace n) :
    A.symm.toLinearEquiv (A.toLinearEquiv u) = u :=
  A.toLinearEquiv.symm_apply_apply u

/-- Embed a point `z ∈ ℂ^n` into the lightcone of `ℂ × ℂ^n` as `(1, z)`. -/
def liftVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : IndefSpace n :=
  (1, z)

theorem liftVec_def {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    liftVec z = (1, z) := rfl

theorem indefQuad_liftVec_eq_zero {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ = 1) :
    indefQuad n (liftVec z) = 0 := by
  simp [indefQuad, liftVec, hz]

/-- On the null cone `indefQuad u = 0`, vanishing of `u.1` forces `u = 0`. -/
theorem eq_zero_of_indefQuad_eq_zero_of_fst_eq_zero {n : ℕ} {u : IndefSpace n}
    (hq : indefQuad n u = 0) (hu1 : u.1 = 0) : u = 0 := by
  have hnorm : ‖u.2‖ ^ 2 = 0 := by
    simp only [indefQuad, hu1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, zero_add] at hq
    exact hq
  have hu2 : u.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  exact Prod.ext hu1 hu2

/-- For every `A ∈ U(n, 1)` and every unit vector `z ∈ S^{2n-1}`, the first coordinate
`(A(1, z))₀` is nonzero. -/
theorem apply_liftVec_fst_ne_zero {n : ℕ} (A : UnitaryIndef n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ = 1) :
    (A.toLinearEquiv (liftVec z)).1 ≠ 0 := by
  intro h0
  have hq : indefQuad n (A.toLinearEquiv (liftVec z)) = 0 := by
    rw [A.map_quad, indefQuad_liftVec_eq_zero hz]
  have hzero := eq_zero_of_indefQuad_eq_zero_of_fst_eq_zero hq h0
  have hinj := A.toLinearEquiv.injective (hzero.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst hinj)

/-- Projective action of `A ∈ U(n, 1)` on `ℂ^n` (well-defined whenever `(A(1, z))₀ ≠ 0`). -/
def projAct {n : ℕ} (A : UnitaryIndef n) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  (A.toLinearEquiv (liftVec z)).1⁻¹ • (A.toLinearEquiv (liftVec z)).2

/-- For `z ∈ S^{2n-1}`, `projAct A z` lies on `S^{2n-1}`. -/
theorem norm_projAct_eq_one {n : ℕ} (A : UnitaryIndef n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ = 1) :
    ‖projAct A z‖ = 1 := by
  set u := A.toLinearEquiv (liftVec z)
  have hu1 : u.1 ≠ 0 := A.apply_liftVec_fst_ne_zero hz
  have hq : -(‖u.1‖ ^ 2) + ‖u.2‖ ^ 2 = 0 := by
    simpa [indefQuad, u] using (A.map_quad (liftVec z)).trans (indefQuad_liftVec_eq_zero hz)
  have hnorm_eq : ‖u.2‖ = ‖u.1‖ := by
    nlinarith [norm_nonneg u.1, norm_nonneg u.2]
  rw [projAct, norm_smul, norm_inv, hnorm_eq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu1)]

/-- Homomorphism property `projAct (A.comp B) z = projAct A (projAct B z)` on `S^{2n-1}`. -/
theorem projAct_comp {n : ℕ} (A B : UnitaryIndef n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ = 1) :
    projAct (A.comp B) z = projAct A (projAct B z) := by
  set u := B.toLinearEquiv (liftVec z)
  have hu1 : u.1 ≠ 0 := B.apply_liftVec_fst_ne_zero hz
  have hu_eq : u = u.1 • liftVec (projAct B z) := by
    apply Prod.ext
    · change u.1 = u.1 * 1
      ring
    · change u.2 = u.1 • (u.1⁻¹ • u.2)
      rw [smul_smul, mul_inv_cancel₀ hu1, one_smul]
  have hAB : (A.comp B).toLinearEquiv (liftVec z) =
      u.1 • A.toLinearEquiv (liftVec (projAct B z)) := by
    dsimp only [comp, LinearEquiv.trans_apply]
    change A.toLinearEquiv u = u.1 • A.toLinearEquiv (liftVec (projAct B z))
    rw [hu_eq, map_smul, Prod.smul_fst, liftVec, smul_eq_mul, mul_one]
  set w := A.toLinearEquiv (liftVec (projAct B z))
  have hw1 : w.1 ≠ 0 := A.apply_liftVec_fst_ne_zero (B.norm_projAct_eq_one hz)
  simp only [projAct, hAB, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [mul_inv, smul_smul]
  congr 1
  change u.1⁻¹ * w.1⁻¹ * u.1 = w.1⁻¹
  field_simp [hu1, hw1]

@[simp]
theorem projAct_refl {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    projAct (refl n) z = z := by
  simp [projAct, liftVec]

private def spatialEmbedLinear (n : ℕ) : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] IndefSpace n where
  toFun w := (0, w)
  map_add' w₁ w₂ := by ext <;> simp
  map_smul' c w := by ext <;> simp

/-- Smoothness of `projAct A` on a neighborhood of `S^{2n-1}` in `ℂ^n`. -/
theorem contDiffAt_projAct {n : ℕ} (A : UnitaryIndef n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ = 1) :
    ContDiffAt ℝ ∞ (projAct A) z := by
  let Lc : EuclideanSpace ℂ (Fin n) →L[ℝ] IndefSpace n :=
    ((spatialEmbedLinear n).restrictScalars ℝ).toContinuousLinearMap
  let Ac : IndefSpace n →L[ℝ] IndefSpace n :=
    (A.toLinearEquiv.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hlift : ContDiff ℝ ∞ (fun w : EuclideanSpace ℂ (Fin n) ↦ A.toLinearEquiv (liftVec w)) := by
    have heq : (fun w : EuclideanSpace ℂ (Fin n) ↦ A.toLinearEquiv (liftVec w)) =
        fun w ↦ Ac ((1, 0) + Lc w) := by
      funext w
      have h1 : liftVec w = (1, 0) + spatialEmbedLinear n w := by
        ext <;> simp [liftVec, spatialEmbedLinear]
      change A.toLinearEquiv (liftVec w) = A.toLinearEquiv ((1, 0) + spatialEmbedLinear n w)
      rw [h1]
    rw [heq]
    exact Ac.contDiff.comp (contDiff_const.add Lc.contDiff)
  have hfst : ContDiff ℝ ∞ (fun w : EuclideanSpace ℂ (Fin n) ↦
      (A.toLinearEquiv (liftVec w)).1) :=
    ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℂ (Fin n)) |>.contDiff.comp hlift
  have hsnd : ContDiff ℝ ∞ (fun w : EuclideanSpace ℂ (Fin n) ↦
      (A.toLinearEquiv (liftVec w)).2) :=
    ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℂ (Fin n)) |>.contDiff.comp hlift
  exact ((hfst.contDiffAt (x := z)).inv (A.apply_liftVec_fst_ne_zero hz)).smul hsnd.contDiffAt

/-- **Hermitian pullback identity**: for any `A ∈ U(n, 1)`, `z ∈ S^{2n-1}`, and `v ∈ ℂ^n`,
`⟪ψ_A(z), d(ψ_A)_z(v)⟫_ℂ = ‖(A(1, z))₀‖⁻² * ⟪z, v⟫_ℂ`. -/
theorem inner_projAct_fderiv {n : ℕ} (A : UnitaryIndef n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ = 1)
    (v : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (projAct A z) (fderiv ℝ (projAct A) z v) =
      ((‖(A.toLinearEquiv (liftVec z)).1‖ ^ 2)⁻¹ : ℝ) * inner ℂ z v := by
  let Lc : EuclideanSpace ℂ (Fin n) →L[ℝ] IndefSpace n :=
    ((spatialEmbedLinear n).restrictScalars ℝ).toContinuousLinearMap
  let Ac : IndefSpace n →L[ℝ] IndefSpace n :=
    (A.toLinearEquiv.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  let u : IndefSpace n := A.toLinearEquiv (liftVec z)
  let w : IndefSpace n := A.toLinearEquiv (0, v)
  have hu1 : u.1 ≠ 0 := A.apply_liftVec_fst_ne_zero hz
  have hlift_hd : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin n) ↦ A.toLinearEquiv (liftVec x))
      (Ac.comp Lc) z := by
    have heq : (fun x : EuclideanSpace ℂ (Fin n) ↦ A.toLinearEquiv (liftVec x)) =
        Ac ∘ fun x ↦ (1, 0) + Lc x := by
      funext x
      have h1 : liftVec x = (1, 0) + spatialEmbedLinear n x := by
        ext <;> simp [liftVec, spatialEmbedLinear]
      change A.toLinearEquiv (liftVec x) = A.toLinearEquiv ((1, 0) + spatialEmbedLinear n x)
      rw [h1]
    rw [heq]
    exact Ac.hasFDerivAt.comp z (Lc.hasFDerivAt.const_add (1, 0))
  have hfst_hd : HasFDerivAt (fun x ↦ (A.toLinearEquiv (liftVec x)).1)
      ((ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℂ (Fin n))).comp (Ac.comp Lc)) z :=
    (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℂ (Fin n))).hasFDerivAt.comp z hlift_hd
  have hsnd_hd : HasFDerivAt (fun x ↦ (A.toLinearEquiv (liftVec x)).2)
      ((ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℂ (Fin n))).comp (Ac.comp Lc)) z :=
    (ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℂ (Fin n))).hasFDerivAt.comp z hlift_hd
  have hinv_hd : HasFDerivAt (fun x ↦ (A.toLinearEquiv (liftVec x)).1⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℂ u.1⁻¹ u.1⁻¹).comp
        ((ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℂ (Fin n))).comp (Ac.comp Lc))) z :=
    (hasFDerivAt_inv' (𝕜 := ℝ) hu1).comp z hfst_hd
  have hproj_hd := hinv_hd.smul hsnd_hd
  have hfderiv_v : fderiv ℝ (projAct A) z v =
      (-(u.1 ^ 2)⁻¹ * w.1) • u.2 + u.1⁻¹ • w.2 := by
    have hd := DFunLike.congr_fun hproj_hd.fderiv v
    change fderiv ℝ (projAct A) z v =
      u.1⁻¹ • w.2 + (-(u.1⁻¹ * w.1 * u.1⁻¹)) • u.2 at hd
    rw [hd, add_comm]
    congr 2
    field_simp [hu1]
  have hu_quad : -(starRingEnd ℂ u.1 * u.1) + inner ℂ u.2 u.2 = 0 := by
    have hq := (A.map_hermitian (liftVec z) (liftVec z)).trans
      ((indefHermitian_self_eq_ofReal_indefQuad n (liftVec z)).trans
        (by rw [indefQuad_liftVec_eq_zero hz, Complex.ofReal_zero]))
    simpa [indefHermitian, u] using hq
  have huw_herm : -(starRingEnd ℂ u.1 * w.1) + inner ℂ u.2 w.2 = inner ℂ z v := by
    have h := A.map_hermitian (liftVec z) (0, v)
    simpa [indefHermitian, liftVec, u, w] using h
  rw [hfderiv_v, projAct, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right]
  have hu2_inner : inner ℂ u.2 u.2 = starRingEnd ℂ u.1 * u.1 := by
    linear_combination hu_quad
  have huw_inner : inner ℂ u.2 w.2 = inner ℂ z v + starRingEnd ℂ u.1 * w.1 := by
    linear_combination huw_herm
  rw [hu2_inner, huw_inner]
  have hnorm_sq : ((‖u.1‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ u.1 * u.1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_inv]
  change starRingEnd ℂ u.1⁻¹ * (-(u.1 ^ 2)⁻¹ * w.1 * (starRingEnd ℂ u.1 * u.1)) +
      starRingEnd ℂ u.1⁻¹ * (u.1⁻¹ * (inner ℂ z v + starRingEnd ℂ u.1 * w.1)) =
    ((‖u.1‖ ^ 2 : ℝ) : ℂ)⁻¹ * inner ℂ z v
  rw [hnorm_sq]
  have hconj_ne : starRingEnd ℂ u.1 ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hu1
  field_simp [hu1, hconj_ne]
  rw [← map_mul, one_div_mul_cancel hu1, map_one, one_mul]
  ring

/-- The induced smooth self-diffeomorphism `ψ_A : S^{2n-1} ≃ₘ S^{2n-1}` for `A ∈ U(n, 1)`. -/
def toSphereDiffeomorph (n : ℕ) [Fact (1 ≤ n)] (A : UnitaryIndef n) :
    StdSphere n ≃ₘ⟮𝓡 (2 * n - 1), 𝓡 (2 * n - 1)⟯ StdSphere n where
  toEquiv :=
    { toFun := fun z ↦ ⟨projAct A z, mem_sphere_zero_iff_norm.mpr
        (A.norm_projAct_eq_one (norm_eq_of_mem_sphere z))⟩
      invFun := fun z ↦ ⟨projAct A.symm z, mem_sphere_zero_iff_norm.mpr
        (A.symm.norm_projAct_eq_one (norm_eq_of_mem_sphere z))⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        change projAct A.symm (projAct A z) = (z : EuclideanSpace ℂ (Fin n))
        rw [← projAct_comp A.symm A (norm_eq_of_mem_sphere z)]
        have hcomp : A.symm.comp A = refl n := by
          apply UnitaryIndef.ext
          exact LinearEquiv.ext fun u ↦ A.apply_symm_apply u
        rw [hcomp, projAct_refl]
      right_inv := fun z ↦ by
        apply Subtype.ext
        change projAct A (projAct A.symm z) = (z : EuclideanSpace ℂ (Fin n))
        rw [← projAct_comp A A.symm (norm_eq_of_mem_sphere z)]
        have hcomp : A.comp A.symm = refl n := by
          apply UnitaryIndef.ext
          exact LinearEquiv.ext fun u ↦ A.symm_apply_apply u
        rw [hcomp, projAct_refl] }
  contMDiff_toFun := by
    refine ContMDiff.codRestrict_sphere ?_ _
    intro z
    exact (A.contDiffAt_projAct (norm_eq_of_mem_sphere z)).contMDiffAt.comp z
      ((contMDiff_coe_sphere (n := 2 * n - 1) (m := ∞) z))
  contMDiff_invFun := by
    refine ContMDiff.codRestrict_sphere ?_ _
    intro z
    exact (A.symm.contDiffAt_projAct (norm_eq_of_mem_sphere z)).contMDiffAt.comp z
      ((contMDiff_coe_sphere (n := 2 * n - 1) (m := ∞) z))

@[simp]
theorem coe_toSphereDiffeomorph_apply (n : ℕ) [Fact (1 ≤ n)] (A : UnitaryIndef n)
    (z : StdSphere n) :
    (A.toSphereDiffeomorph n z : EuclideanSpace ℂ (Fin n)) = projAct A z :=
  rfl

@[simp]
theorem toSphereDiffeomorph_refl (n : ℕ) [Fact (1 ≤ n)] :
    (refl n).toSphereDiffeomorph n = Diffeomorph.refl (𝓡 (2 * n - 1)) (StdSphere n) ∞ := by
  ext z : 1
  apply Subtype.ext
  exact projAct_refl (z : EuclideanSpace ℂ (Fin n))

@[simp]
theorem toSphereDiffeomorph_comp (n : ℕ) [Fact (1 ≤ n)] (A B : UnitaryIndef n) :
    (A.comp B).toSphereDiffeomorph n =
      (B.toSphereDiffeomorph n).trans (A.toSphereDiffeomorph n) := by
  ext z : 1
  apply Subtype.ext
  exact projAct_comp A B (norm_eq_of_mem_sphere z)

@[simp]
theorem toSphereDiffeomorph_symm (n : ℕ) [Fact (1 ≤ n)] (A : UnitaryIndef n) :
    (A.toSphereDiffeomorph n).symm = A.symm.toSphereDiffeomorph n := by
  ext z : 1
  rfl

/-- Pullback of the standard contact form `α_{\mathrm{std}}` under `ψ_A`:
`(ψ_A^* α_{\mathrm{std}})_z = ‖(A(1, z))₀‖⁻² • (α_{\mathrm{std}})_z`. -/
theorem mpullback_stdSphereContactForm (n : ℕ) [Fact (1 ≤ n)] (A : UnitaryIndef n)
    (z : StdSphere n) :
    (TauCeti.SmoothForm.mpullback (A.toSphereDiffeomorph n)
        (A.toSphereDiffeomorph n).contMDiff (stdSphereContactForm n)).1 z =
      ((‖(A.toLinearEquiv (liftVec z)).1‖ ^ 2)⁻¹ : ℝ) • (stdSphereContactForm n).1 z := by
  ext v
  obtain ⟨v₀, rfl⟩ : ∃ v₀, v = ![v₀] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  rw [TauCeti.SmoothForm.mpullback_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hv_comp : (fun i : Fin 1 ↦
      mfderiv (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) (A.toSphereDiffeomorph n) z (![v₀] i)) =
      ![mfderiv (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) (A.toSphereDiffeomorph n) z v₀] := by
    ext i; fin_cases i; rfl
  rw [hv_comp, stdSphereContactForm_apply, stdSphereContactForm_apply]
  have hcoe_eq : (((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) ∘ A.toSphereDiffeomorph n) =
      projAct A ∘ ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) :=
    funext fun w ↦ coe_toSphereDiffeomorph_apply n A w
  have hmd_coe : MDifferentiableAt (𝓡 (2 * n - 1)) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
      ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) z :=
    (contMDiff_coe_sphere (n := 2 * n - 1) (m := ∞) z).mdifferentiableAt (by simp)
  have hmd_coe_img : MDifferentiableAt (𝓡 (2 * n - 1)) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
      ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) (A.toSphereDiffeomorph n z) :=
    (contMDiff_coe_sphere (n := 2 * n - 1) (m := ∞)
      (A.toSphereDiffeomorph n z)).mdifferentiableAt (by simp)
  have hdiff_proj : DifferentiableAt ℝ (projAct A) (z : EuclideanSpace ℂ (Fin n)) :=
    (A.contDiffAt_projAct (norm_eq_of_mem_sphere z)).differentiableAt (by simp)
  have hchain := congrArg (fun f : StdSphere n → EuclideanSpace ℂ (Fin n) ↦
    mvfderiv (𝓡 (2 * n - 1)) f z v₀) hcoe_eq
  rw [mvfderiv_comp_apply z hmd_coe_img
      ((A.toSphereDiffeomorph n).contMDiff.mdifferentiableAt (by simp)),
    mvfderiv_comp_apply z hdiff_proj.mdifferentiableAt hmd_coe,
    mvfderiv_eq_fderiv] at hchain
  rw [hchain, coe_toSphereDiffeomorph_apply]
  change (inner ℂ (projAct A ↑z)
      (fderiv ℝ (projAct A) ↑z
        (mvfderiv (𝓡 (2 * n - 1)) ((↑) : StdSphere n → EuclideanSpace ℂ (Fin n)) z v₀))).im = _
  rw [A.inner_projAct_fderiv (norm_eq_of_mem_sphere z), Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sq]

/-- Every `A ∈ U(n, 1)` induces a coorientation-preserving contactomorphism of
`(S^{2n-1}, α_{\mathrm{std}})`. -/
theorem preservesCoorientation (n : ℕ) [Fact (1 ≤ n)] (A : UnitaryIndef n) :
    (A.toSphereDiffeomorph n).PreservesCoorientation
      (stdSphereContactForm n) (stdSphereContactForm n) := by
  refine (Diffeomorph.preservesCoorientation_iff_exists_fun_smul
    (isContactForm_stdSphereContactForm n).apply_ne_zero).mpr ?_
  let Lc : EuclideanSpace ℂ (Fin n) →L[ℝ] IndefSpace n :=
    ((spatialEmbedLinear n).restrictScalars ℝ).toContinuousLinearMap
  let Ac : IndefSpace n →L[ℝ] IndefSpace n :=
    (A.toLinearEquiv.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  let fstC : IndefSpace n →L[ℝ] ℂ :=
    ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℂ (Fin n))
  have hfst_smooth : ContMDiff (𝓡 (2 * n - 1)) 𝓘(ℝ, ℂ) ∞
      (fun z : StdSphere n ↦ (A.toLinearEquiv (liftVec z)).1) := by
    have heq : (fun z : StdSphere n ↦ (A.toLinearEquiv (liftVec z)).1) =
        fun z : StdSphere n ↦ fstC (Ac ((1, 0) + Lc (z : EuclideanSpace ℂ (Fin n)))) := by
      funext z
      have h1 : liftVec (z : EuclideanSpace ℂ (Fin n)) = (1, 0) + spatialEmbedLinear n z := by
        ext <;> simp [liftVec, spatialEmbedLinear]
      change (A.toLinearEquiv (liftVec (z : EuclideanSpace ℂ (Fin n)))).1 =
        (A.toLinearEquiv ((1, 0) + spatialEmbedLinear n z)).1
      rw [h1]
    rw [heq]
    exact fstC.contDiff.contMDiff.comp
      (Ac.contDiff.contMDiff.comp
        (contMDiff_const.add
          (Lc.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2 * n - 1) (m := ∞)))))
  refine ⟨fun z : StdSphere n ↦ (‖(A.toLinearEquiv (liftVec z)).1‖ ^ 2)⁻¹, ?_, ?_,
    A.mpullback_stdSphereContactForm n⟩
  · intro z
    have hu1 : (A.toLinearEquiv (liftVec z)).1 ≠ 0 :=
      A.apply_liftVec_fst_ne_zero (norm_eq_of_mem_sphere z)
    have hnorm_sq_eq : (fun w : StdSphere n ↦ (‖(A.toLinearEquiv (liftVec w)).1‖ ^ 2)⁻¹) =
        fun w : StdSphere n ↦
          ((Complex.reCLM (A.toLinearEquiv (liftVec w)).1) *
              (Complex.reCLM (A.toLinearEquiv (liftVec w)).1) +
            (Complex.imCLM (A.toLinearEquiv (liftVec w)).1) *
              (Complex.imCLM (A.toLinearEquiv (liftVec w)).1))⁻¹ := by
      funext w
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rfl
    rw [hnorm_sq_eq]
    have hsq_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ ↦ x * x) :=
      (contDiff_id.mul contDiff_id).contMDiff
    have hre_smooth : ContMDiff (𝓡 (2 * n - 1)) 𝓘(ℝ, ℝ) ∞
        (fun w : StdSphere n ↦
          (Complex.reCLM (A.toLinearEquiv (liftVec w)).1) *
            (Complex.reCLM (A.toLinearEquiv (liftVec w)).1)) :=
      hsq_smooth.comp (Complex.reCLM.contDiff.contMDiff.comp hfst_smooth)
    have him_smooth : ContMDiff (𝓡 (2 * n - 1)) 𝓘(ℝ, ℝ) ∞
        (fun w : StdSphere n ↦
          (Complex.imCLM (A.toLinearEquiv (liftVec w)).1) *
            (Complex.imCLM (A.toLinearEquiv (liftVec w)).1)) :=
      hsq_smooth.comp (Complex.imCLM.contDiff.contMDiff.comp hfst_smooth)
    have hnsq_smooth : ContMDiffAt (𝓡 (2 * n - 1)) 𝓘(ℝ, ℝ) ∞
        (fun w : StdSphere n ↦
          (Complex.reCLM (A.toLinearEquiv (liftVec w)).1) *
              (Complex.reCLM (A.toLinearEquiv (liftVec w)).1) +
            (Complex.imCLM (A.toLinearEquiv (liftVec w)).1) *
              (Complex.imCLM (A.toLinearEquiv (liftVec w)).1)) z :=
      (hre_smooth.add him_smooth) z
    have hnsq_ne :
        (Complex.reCLM (A.toLinearEquiv (liftVec z)).1) *
            (Complex.reCLM (A.toLinearEquiv (liftVec z)).1) +
          (Complex.imCLM (A.toLinearEquiv (liftVec z)).1) *
            (Complex.imCLM (A.toLinearEquiv (liftVec z)).1) ≠ 0 := by
      have hpos : 0 < Complex.normSq (A.toLinearEquiv (liftVec z)).1 :=
        Complex.normSq_pos.mpr hu1
      rw [Complex.normSq_apply] at hpos
      exact hpos.ne'
    exact ((contDiffAt_inv ℝ hnsq_ne).contMDiffAt).comp z hnsq_smooth
  · intro z
    exact inv_pos.mpr
      (sq_pos_of_pos (norm_pos_iff.mpr
        (A.apply_liftVec_fst_ne_zero (norm_eq_of_mem_sphere z))))

/-- Explicit formula for the logarithmic scaling factor of `ψ_A`:
`g_A(z) = -2 log ‖(A(1, z))₀‖`. -/
theorem scalingFactor_eq (n : ℕ) [Fact (1 ≤ n)] (A : UnitaryIndef n) (z : StdSphere n) :
    scalingFactor (isContactForm_stdSphereContactForm n) (A.preservesCoorientation n) z =
      -2 * Real.log ‖(A.toLinearEquiv (liftVec z)).1‖ := by
  symm
  refine scalingFactor_eq_of_mpullback_eq (isContactForm_stdSphereContactForm n)
    (A.preservesCoorientation n) ?_
  rw [A.mpullback_stdSphereContactForm n]
  congr 1
  have hpos : 0 < ‖(A.toLinearEquiv (liftVec z)).1‖ :=
    norm_pos_iff.mpr (A.apply_liftVec_fst_ne_zero (norm_eq_of_mem_sphere z))
  rw [show (-2 : ℝ) * Real.log ‖(A.toLinearEquiv (liftVec z)).1‖ =
      Real.log ((‖(A.toLinearEquiv (liftVec z)).1‖ ^ 2)⁻¹) by
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring]
  exact (Real.exp_log (inv_pos.mpr (sq_pos_of_pos hpos))).symm

/-! ### Standard `U(n)` embedding, Heisenberg translations, and 2-transitivity on `S^{2n-1}` -/

/-- The south reference pole `P = (-1, 0, …, 0)` on `S^{2n-1}` (`1 ≤ n`). -/
def poleP (n : ℕ) [Fact (1 ≤ n)] : StdSphere n :=
  ⟨EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ (-1), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_neg, norm_one]⟩

/-- The north reference pole `Q = (1, 0, …, 0)` on `S^{2n-1}` (`1 ≤ n`). -/
def poleQ (n : ℕ) [Fact (1 ≤ n)] : StdSphere n :=
  ⟨EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩

@[simp]
theorem coe_poleP (n : ℕ) [Fact (1 ≤ n)] :
    (poleP n : EuclideanSpace ℂ (Fin n)) =
      EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ (-1) := rfl

@[simp]
theorem coe_poleQ (n : ℕ) [Fact (1 ≤ n)] :
    (poleQ n : EuclideanSpace ℂ (Fin n)) =
      EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ 1 := rfl

theorem poleP_ne_poleQ (n : ℕ) [Fact (1 ≤ n)] : poleP n ≠ poleQ n := by
  intro h
  have h0 := congrArg (fun z : StdSphere n ↦
    (z : EuclideanSpace ℂ (Fin n)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩) h
  simp at h0
  norm_num at h0

/-- Embedding `U(n) ↪ U(n, 1)` acting trivially on the first coordinate `u₀` and by a linear
isometry equivalence `U : ℂ^n ≃ₗᵢ[ℂ] ℂ^n` on `u'`. -/
def ofLinearIsometryEquiv {n : ℕ} (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    UnitaryIndef n :=
  ofQuad
    { toFun := fun u ↦ (u.1, U u.2)
      invFun := fun u ↦ (u.1, U.symm u.2)
      left_inv := fun u ↦ by ext <;> simp
      right_inv := fun u ↦ by ext <;> simp
      map_add' := fun u w ↦ by ext <;> simp
      map_smul' := fun c u ↦ by ext <;> simp }
    (fun u ↦ by simp [indefQuad, U.norm_map])

@[simp]
theorem projAct_ofLinearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    projAct (ofLinearIsometryEquiv U) z = U z := by
  simp [projAct, ofLinearIsometryEquiv, ofQuad, liftVec]

/-- Any unit vector `x ∈ ℂ^n` can be mapped to any unit vector `y ∈ ℂ^n` by a complex unitary
equivalence `U : ℂ^n ≃ₗᵢ[ℂ] ℂ^n`. -/
theorem exists_unitary_map_unit_vec {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n), U x = y := by
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    have : x = 0 := Subsingleton.elim x 0
    simp [this] at hx
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by
    simp
  have hx_s : Orthonormal ℂ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ x)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = i₀ := Set.mem_singleton_iff.mp i.2
    have hj : j.1 = i₀ := Set.mem_singleton_iff.mp j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [hx]
  have hy_s : Orthonormal ℂ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ y)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = i₀ := Set.mem_singleton_iff.mp i.2
    have hj : j.1 = i₀ := Set.mem_singleton_iff.mp j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [hy]
  obtain ⟨bx, hbx⟩ := hx_s.exists_orthonormalBasis_extension_of_card_eq hfin
  obtain ⟨by_, hby⟩ := hy_s.exists_orthonormalBasis_extension_of_card_eq hfin
  refine ⟨bx.repr.trans by_.repr.symm, ?_⟩
  have hbx0 : bx i₀ = x := hbx i₀ (mem_singleton i₀)
  have hby0 : by_ i₀ = y := hby i₀ (mem_singleton i₀)
  rw [← hbx0, LinearIsometryEquiv.trans_apply, bx.repr_self, by_.repr_symm_single, hby0]

/-- Underlying `ℂ`-linear map of the Heisenberg translation `H_{c, s}` on `ℂ × ℂ^n`. -/
def heisenbergFwd (n : ℕ) [Fact (1 ≤ n)] (c : EuclideanSpace ℂ (Fin n)) (s : ℝ) :
    IndefSpace n →ₗ[ℂ] IndefSpace n :=
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ 1
  let c₀ : EuclideanSpace ℂ (Fin n) := c - (c i₀) • e₀
  let α : ℂ := ((‖c₀‖ ^ 2 : ℝ) : ℂ) + Complex.I * (s : ℂ)
  { toFun := fun u ↦
      let up := u.1 + u.2 i₀
      let corr := inner ℂ c₀ u.2 + (2⁻¹ : ℂ) * α * up
      (u.1 + corr, (u.2 - corr • e₀) + up • c₀)
    map_add' := fun u w ↦ Prod.ext
      (by
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, inner_add_right]
        ring)
      (by
        ext i
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, inner_add_right]
        ring)
    map_smul' := fun r u ↦ Prod.ext
      (by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
          inner_smul_right, RingHom.id_apply]
        ring)
      (by
        ext i
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.add_apply, smul_eq_mul, inner_smul_right, RingHom.id_apply]
        ring) }

theorem heisenbergFwd_apply (n : ℕ) [Fact (1 ≤ n)]
    (c : EuclideanSpace ℂ (Fin n)) (s : ℝ) (u : IndefSpace n) :
    heisenbergFwd n c s u =
      let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
      let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ 1
      let c₀ : EuclideanSpace ℂ (Fin n) := c - (c i₀) • e₀
      let α : ℂ := ((‖c₀‖ ^ 2 : ℝ) : ℂ) + Complex.I * (s : ℂ)
      let up := u.1 + u.2 i₀
      let corr := inner ℂ c₀ u.2 + (2⁻¹ : ℂ) * α * up
      (u.1 + corr, (u.2 - corr • e₀) + up • c₀) :=
  rfl

theorem heisenbergFwd_comp_neg (n : ℕ) [Fact (1 ≤ n)]
    (c : EuclideanSpace ℂ (Fin n)) (s : ℝ) (u : IndefSpace n) :
    heisenbergFwd n (-c) (-s) (heisenbergFwd n c s u) = u := by
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ 1
  let c₀ : EuclideanSpace ℂ (Fin n) := c - (c i₀) • e₀
  let α : ℂ := ((‖c₀‖ ^ 2 : ℝ) : ℂ) + Complex.I * (s : ℂ)
  have he₀_at : e₀ i₀ = 1 := by simp [e₀]
  have hc₀_zero : c₀ i₀ = 0 := by simp [c₀, he₀_at]
  have hneg_c₀ : (-c) - ((-c) i₀) • e₀ = -c₀ := by
    ext i
    simp only [c₀, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hneg_norm : ‖-c₀‖ ^ 2 = ‖c₀‖ ^ 2 := by rw [norm_neg]
  have hneg_α : ((‖-c₀‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((-s : ℝ) : ℂ) = starRingEnd ℂ α := by
    rw [hneg_norm]
    apply Complex.ext
    · simp [α]
    · simp [α, Complex.ofReal_im]
  have hc₀_inner : inner ℂ c₀ e₀ = 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
    · simp [hc₀_zero]
    · intro j _ hj
      simp [e₀, hj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hα_conj : α + starRingEnd ℂ α = 2 * ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [α]
      ring
    · rw [Complex.add_im, Complex.conj_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_im]
      ring
  set up := u.1 + u.2 i₀
  set corr := inner ℂ c₀ u.2 + (2⁻¹ : ℂ) * α * up
  have hfst : (heisenbergFwd n c s u).1 = u.1 + corr := rfl
  have hsnd : (heisenbergFwd n c s u).2 = (u.2 - corr • e₀) + up • c₀ := rfl
  have hup1 : (heisenbergFwd n c s u).1 + (heisenbergFwd n c s u).2 i₀ = up := by
    rw [hfst, hsnd]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      he₀_at, hc₀_zero]
    dsimp only [up]
    ring
  have hinner : inner ℂ (-c₀) ((u.2 - corr • e₀) + up • c₀) =
      -inner ℂ c₀ u.2 - up * ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_neg_left, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
      hc₀_inner, mul_zero, sub_zero, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal]
    simp only [Complex.ofReal_pow]
    ring
  have hcorr_sum : corr + (inner ℂ (-c₀) ((u.2 - corr • e₀) + up • c₀) +
      (2⁻¹ : ℂ) * starRingEnd ℂ α * up) = 0 := by
    rw [hinner]
    calc inner ℂ c₀ u.2 + (2⁻¹ : ℂ) * α * up +
          (-inner ℂ c₀ u.2 - up * ((‖c₀‖ ^ 2 : ℝ) : ℂ) + (2⁻¹ : ℂ) * starRingEnd ℂ α * up)
        = (2⁻¹ : ℂ) * (α + starRingEnd ℂ α) * up - up * ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by ring
      _ = (2⁻¹ : ℂ) * (2 * ((‖c₀‖ ^ 2 : ℝ) : ℂ)) * up - up * ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
          rw [hα_conj]
      _ = 0 := by ring
  rw [heisenbergFwd_apply]
  dsimp only []
  rw [hup1, hneg_c₀, hneg_α, hfst, hsnd]
  apply Prod.ext
  · change u.1 + corr + (inner ℂ (-c₀) ((u.2 - corr • e₀) + up • c₀) +
      (2⁻¹ : ℂ) * starRingEnd ℂ α * up) = u.1
    linear_combination hcorr_sum
  · change (((u.2 - corr • e₀) + up • c₀) - (inner ℂ (-c₀) ((u.2 - corr • e₀) + up • c₀) +
      (2⁻¹ : ℂ) * starRingEnd ℂ α * up) • e₀) + up • (-c₀) = u.2
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    have hcoeff : corr + (inner ℂ (-c₀) ((u.2 - corr • e₀) + up • c₀) +
        (2⁻¹ : ℂ) * starRingEnd ℂ α * up) = 0 := hcorr_sum
    linear_combination -e₀ i * hcoeff

/-- Unipotent Heisenberg translation `H_{c, s} ∈ U(n, 1)` parameterized by `c ∈ ℂ^n` (projected
onto `{e₀}ᗮ`) and `s : ℝ`. In lightcone coordinates `u₊ = u₀ + u₁`, `u₋ = u₀ - u₁`, `H_{c, s}`
fixes `u₊`, translates `u'` by `u₊ c₀`, and shifts `u₋` by `2 ⟪c₀, u'⟫_ℂ + (‖c₀‖² + i s) u₊`. -/
def heisenberg (n : ℕ) [Fact (1 ≤ n)] (c : EuclideanSpace ℂ (Fin n)) (s : ℝ) :
    UnitaryIndef n :=
  ofQuad
    { toFun := heisenbergFwd n c s
      invFun := heisenbergFwd n (-c) (-s)
      left_inv := heisenbergFwd_comp_neg n c s
      right_inv := fun u ↦ by
        simpa only [neg_neg] using heisenbergFwd_comp_neg n (-c) (-s) u
      map_add' := (heisenbergFwd n c s).map_add'
      map_smul' := (heisenbergFwd n c s).map_smul' }
    (fun u ↦ by
      apply Complex.ofReal_injective
      change (indefQuad n (heisenbergFwd n c s u) : ℂ) = (indefQuad n u : ℂ)
      rw [← indefHermitian_self_eq_ofReal_indefQuad, ← indefHermitian_self_eq_ofReal_indefQuad,
        heisenbergFwd_apply]
      let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
      let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ 1
      let c₀ : EuclideanSpace ℂ (Fin n) := c - (c i₀) • e₀
      let α : ℂ := ((‖c₀‖ ^ 2 : ℝ) : ℂ) + Complex.I * (s : ℂ)
      have he₀_at : e₀ i₀ = 1 := by simp [e₀]
      have hc₀_zero : c₀ i₀ = 0 := by simp [c₀, he₀_at]
      have hc₀_inner : inner ℂ c₀ e₀ = 0 := by
        rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
        · simp [hc₀_zero]
        · intro j _ hj
          simp [e₀, hj]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have he₀_inner : inner ℂ e₀ c₀ = 0 := by
        rw [← inner_conj_symm, hc₀_inner, map_zero]
      have hα_conj : α + starRingEnd ℂ α = 2 * ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [α]
          ring
        · rw [Complex.add_im, Complex.conj_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
            Complex.ofReal_im]
          ring
      set up := u.1 + u.2 i₀
      set corr := inner ℂ c₀ u.2 + (2⁻¹ : ℂ) * α * up
      have he₀_norm : inner ℂ e₀ e₀ = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
        have hnorm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
        rw [hnorm]
        norm_num
      have he₀_u : inner ℂ e₀ u.2 = u.2 i₀ := by
        rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
        · simp [he₀_at]
        · intro j _ hj
          simp [e₀, hj]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hu_e₀ : inner ℂ u.2 e₀ = starRingEnd ℂ (u.2 i₀) := by
        rw [← inner_conj_symm, he₀_u]
      have hinner_u2 : inner ℂ ((u.2 - corr • e₀) + up • c₀) ((u.2 - corr • e₀) + up • c₀) =
          inner ℂ u.2 u.2 - starRingEnd ℂ corr * u.2 i₀ -
            corr * starRingEnd ℂ (u.2 i₀) +
            starRingEnd ℂ corr * corr +
            starRingEnd ℂ up * inner ℂ c₀ u.2 +
            up * starRingEnd ℂ (inner ℂ c₀ u.2) +
            starRingEnd ℂ up * up * ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
        have h4 : inner ℂ (up • c₀) (u.2 - corr • e₀) =
            starRingEnd ℂ up * inner ℂ c₀ u.2 - starRingEnd ℂ up * corr * inner ℂ c₀ e₀ := by
          rw [inner_smul_left, inner_sub_right, inner_smul_right]
          ring
        rw [inner_add_left, inner_add_right, inner_add_right, inner_sub_left, inner_sub_left,
          h4, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          hc₀_inner, he₀_inner, he₀_norm, he₀_u, hu_e₀,
          inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, inner_conj_symm]
        push_cast
        ring
      have hfst_sq : -(starRingEnd ℂ (u.1 + corr) * (u.1 + corr)) =
          -(starRingEnd ℂ u.1 * u.1) - starRingEnd ℂ u.1 * corr -
            starRingEnd ℂ corr * u.1 - starRingEnd ℂ corr * corr := by
        simp only [map_add]
        ring
      change -(starRingEnd ℂ (u.1 + corr) * (u.1 + corr)) +
          inner ℂ ((u.2 - corr • e₀) + up • c₀) ((u.2 - corr • e₀) + up • c₀) =
          -(starRingEnd ℂ u.1 * u.1) + inner ℂ u.2 u.2
      rw [hfst_sq, hinner_u2]
      have hcross : starRingEnd ℂ corr * up + corr * starRingEnd ℂ up =
          starRingEnd ℂ up * inner ℂ c₀ u.2 + up * starRingEnd ℂ (inner ℂ c₀ u.2) +
            starRingEnd ℂ up * up * ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
        simp only [corr, map_add, map_mul, map_inv₀, map_ofNat]
        calc (starRingEnd ℂ (inner ℂ c₀ u.2) + 2⁻¹ * starRingEnd ℂ α * starRingEnd ℂ up) * up +
              (inner ℂ c₀ u.2 + 2⁻¹ * α * up) * starRingEnd ℂ up
            = starRingEnd ℂ up * inner ℂ c₀ u.2 + up * starRingEnd ℂ (inner ℂ c₀ u.2) +
                starRingEnd ℂ up * up * (2⁻¹ * (α + starRingEnd ℂ α)) := by ring
          _ = starRingEnd ℂ up * inner ℂ c₀ u.2 + up * starRingEnd ℂ (inner ℂ c₀ u.2) +
                starRingEnd ℂ up * up * ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
              rw [hα_conj]
              ring
      have hup_star : starRingEnd ℂ up = starRingEnd ℂ u.1 + starRingEnd ℂ (u.2 i₀) := by
        simp [up]
      have hlin : -(starRingEnd ℂ u.1 * corr) - starRingEnd ℂ corr * u.1 -
          starRingEnd ℂ corr * u.2 i₀ - corr * starRingEnd ℂ (u.2 i₀) +
          (starRingEnd ℂ corr * up + corr * starRingEnd ℂ up) = 0 := by
        rw [hup_star]
        dsimp only [up]
        ring
      linear_combination hlin - hcross)

/-- Every Heisenberg translation `heisenberg n c s` fixes the south pole `P = (-1, 0, …, 0)`. -/
theorem projAct_heisenberg_poleP (n : ℕ) [Fact (1 ≤ n)]
    (c : EuclideanSpace ℂ (Fin n)) (s : ℝ) :
    projAct (heisenberg n c s) (poleP n) = (poleP n : EuclideanSpace ℂ (Fin n)) := by
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  have hup : (liftVec (poleP n : EuclideanSpace ℂ (Fin n))).1 +
      (liftVec (poleP n : EuclideanSpace ℂ (Fin n))).2 i₀ = 0 := by
    simp [liftVec, poleP, i₀]
  have hinner : inner ℂ
      (c - (c i₀) • EuclideanSpace.single i₀ 1)
      (poleP n : EuclideanSpace ℂ (Fin n)) = 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
    · simp [poleP, i₀]
    · intro j _ hj
      simp [poleP, i₀, hj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have happly : (heisenberg n c s).toLinearEquiv (liftVec (poleP n : EuclideanSpace ℂ (Fin n))) =
      liftVec (poleP n : EuclideanSpace ℂ (Fin n)) := by
    change heisenbergFwd n c s (liftVec (poleP n : EuclideanSpace ℂ (Fin n))) =
      liftVec (poleP n : EuclideanSpace ℂ (Fin n))
    rw [heisenbergFwd_apply]
    dsimp only []
    have hlift_snd : (liftVec (poleP n : EuclideanSpace ℂ (Fin n))).2 =
        (poleP n : EuclideanSpace ℂ (Fin n)) := rfl
    rw [hup, hlift_snd, hinner]
    apply Prod.ext
    · change (1 : ℂ) + (0 + 2⁻¹ * _ * 0) = 1
      ring
    · change ((poleP n : EuclideanSpace ℂ (Fin n)) - (0 + 2⁻¹ * _ * 0) • _) + (0 : ℂ) • _ =
        (poleP n : EuclideanSpace ℂ (Fin n))
      simp
  rw [projAct, happly]
  simp [liftVec]

/-- For any point `q' ∈ S^{2n-1}` with `q' ≠ P` (so `1 + q'₀ ≠ 0`), there exist `c ∈ ℂ^n` and
`s : ℝ` such that `heisenberg n c s` maps `Q = (1, 0, …, 0)` to `q'`. -/
theorem exists_heisenberg_map_poleQ (n : ℕ) [Fact (1 ≤ n)] {q' : StdSphere n}
    (hq' : q' ≠ poleP n) :
    ∃ (c : EuclideanSpace ℂ (Fin n)) (s : ℝ),
      projAct (heisenberg n c s) (poleQ n) = (q' : EuclideanSpace ℂ (Fin n)) := by
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  set z : EuclideanSpace ℂ (Fin n) := (q' : EuclideanSpace ℂ (Fin n))
  have hz_norm : ‖z‖ = 1 := norm_eq_of_mem_sphere q'
  have hz0_ne : 1 + z i₀ ≠ 0 := by
    intro h0
    apply hq'
    ext j
    have hz0 : z i₀ = -1 := by linear_combination h0
    by_cases hj : j = i₀
    · subst hj
      simp [z, poleP, i₀, hz0]
    · have hsum : ∑ i : Fin n, ‖z i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hz_norm, one_pow]
      have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ ‖z i‖ ^ 2)
        (Finset.mem_univ i₀)
      rw [hz0, norm_neg, norm_one, one_pow] at hsplit
      have hrest_zero : ∑ i ∈ Finset.univ.erase i₀, ‖z i‖ ^ 2 = 0 := by linarith
      have hj_zero : ‖z j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _) |>.mp hrest_zero j
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      have hzj : z j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hj_zero)
      simp [z, poleP, i₀, hj, hzj]
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ 1
  let z_tail : EuclideanSpace ℂ (Fin n) := z - (z i₀) • e₀
  let c : EuclideanSpace ℂ (Fin n) := (1 + z i₀)⁻¹ • z_tail
  let s : ℝ := ((1 - z i₀) / (1 + z i₀)).im
  refine ⟨c, s, ?_⟩
  have he₀_at : e₀ i₀ = 1 := by simp [e₀]
  have hc0 : c i₀ = 0 := by simp [c, z_tail, he₀_at]
  have hc_sub : c - (c i₀) • e₀ = c := by rw [hc0, zero_smul, sub_zero]
  have hztail_norm_sq : ‖z_tail‖ ^ 2 = 1 - ‖z i₀‖ ^ 2 := by
    have hsum : ∑ i : Fin n, ‖z i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hz_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0_term : ‖z_tail i₀‖ ^ 2 = 0 := by simp [z_tail, he₀_at]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, ‖z_tail i‖ ^ 2 =
        ∑ i ∈ Finset.univ.erase i₀, ‖z i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne := (Finset.mem_erase.mp hi).1
      simp [z_tail, e₀, hne]
    rw [h0_term, zero_add, hrest]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ ‖z i‖ ^ 2)
      (Finset.mem_univ i₀)
    linarith
  have hc_norm_sq : ‖c‖ ^ 2 = (1 - ‖z i₀‖ ^ 2) / ‖1 + z i₀‖ ^ 2 := by
    rw [norm_smul, norm_inv, mul_pow, inv_pow, hztail_norm_sq, div_eq_inv_mul]
  have hup_Q : (liftVec (poleQ n : EuclideanSpace ℂ (Fin n))).1 +
      (liftVec (poleQ n : EuclideanSpace ℂ (Fin n))).2 i₀ = 2 := by
    simp only [liftVec, poleQ, i₀, PiLp.single_apply, ↓reduceIte]
    norm_num
  have hinner_Q : inner ℂ c (poleQ n : EuclideanSpace ℂ (Fin n)) = 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
    · simp [hc0]
    · intro j _ hj
      simp [poleQ, i₀, hj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hratio_re : ((1 - z i₀) / (1 + z i₀)).re =
      (1 - ‖z i₀‖ ^ 2) / ‖1 + z i₀‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.add_re, Complex.add_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hratio : ((‖c‖ ^ 2 : ℝ) : ℂ) + Complex.I * (s : ℂ) = (1 - z i₀) / (1 + z i₀) := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, hc_norm_sq, hratio_re]
    · rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_add]
  have happly_Q : (heisenberg n c s).toLinearEquiv (liftVec (poleQ n : EuclideanSpace ℂ (Fin n))) =
      heisenbergFwd n c s (liftVec (poleQ n : EuclideanSpace ℂ (Fin n))) := rfl
  rw [projAct, happly_Q, heisenbergFwd_apply]
  dsimp only []
  have hlift_fstQ : (liftVec (poleQ n : EuclideanSpace ℂ (Fin n))).1 = 1 := rfl
  have hlift_sndQ : (liftVec (poleQ n : EuclideanSpace ℂ (Fin n))).2 =
      (poleQ n : EuclideanSpace ℂ (Fin n)) := rfl
  rw [hc_sub, hup_Q, hlift_fstQ, hlift_sndQ, hinner_Q, hratio]
  have hfst_Q : (1 : ℂ) + (0 + (2⁻¹ : ℂ) * ((1 - z i₀) / (1 + z i₀)) * 2) =
      2 / (1 + z i₀) := by
    field_simp [hz0_ne]
    ring
  have hsnd_Q : (((poleQ n : EuclideanSpace ℂ (Fin n)) -
      (0 + (2⁻¹ : ℂ) * ((1 - z i₀) / (1 + z i₀)) * 2) • e₀) + (2 : ℂ) • c) =
      (2 / (1 + z i₀)) • z := by
    have hcoeff : (2⁻¹ : ℂ) * ((1 - z i₀) / (1 + z i₀)) * 2 =
        1 - (2 / (1 + z i₀)) * z i₀ := by
      field_simp [hz0_ne]
      ring
    rw [zero_add, hcoeff]
    have hpoleQ_eq : (poleQ n : EuclideanSpace ℂ (Fin n)) = e₀ := rfl
    rw [hpoleQ_eq]
    ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c, z_tail]
    field_simp [hz0_ne]
    ring
  rw [hfst_Q, hsnd_Q, smul_smul, inv_mul_cancel₀ (div_ne_zero two_ne_zero hz0_ne), one_smul]

/-- **2-transitivity of `U(n, 1)` on `S^{2n-1}`**: for any two distinct points
`p, q ∈ S^{2n-1}` (`1 ≤ n`), there exists `A ∈ U(n, 1)` whose induced contactomorphism `ψ_A`
sends `P = (-1, 0, …, 0)` to `p` and `Q = (1, 0, …, 0)` to `q`. -/
theorem exists_unitaryIndef_map_poles (n : ℕ) [Fact (1 ≤ n)] {p q : StdSphere n} (hpq : p ≠ q) :
    ∃ A : UnitaryIndef n,
      A.toSphereDiffeomorph n (poleP n) = p ∧ A.toSphereDiffeomorph n (poleQ n) = q := by
  obtain ⟨U, hU⟩ := exists_unitary_map_unit_vec
    (norm_eq_of_mem_sphere (poleP n)) (norm_eq_of_mem_sphere p)
  let A₁ : UnitaryIndef n := ofLinearIsometryEquiv U
  have hA₁_P : A₁.toSphereDiffeomorph n (poleP n) = p := by
    apply Subtype.ext
    change projAct A₁ (poleP n) = (p : EuclideanSpace ℂ (Fin n))
    rw [projAct_ofLinearIsometryEquiv, hU]
  let q' : StdSphere n := (A₁.toSphereDiffeomorph n).symm q
  have hq'_ne : q' ≠ poleP n := by
    intro h
    apply hpq
    have h1 := congrArg (A₁.toSphereDiffeomorph n) h
    rw [Diffeomorph.apply_symm_apply, hA₁_P] at h1
    exact h1.symm
  obtain ⟨c, s, hcs⟩ := exists_heisenberg_map_poleQ n hq'_ne
  let A₂ : UnitaryIndef n := heisenberg n c s
  refine ⟨A₁.comp A₂, ?_, ?_⟩
  · apply Subtype.ext
    change projAct (A₁.comp A₂) (poleP n) = (p : EuclideanSpace ℂ (Fin n))
    rw [projAct_comp A₁ A₂ (norm_eq_of_mem_sphere (poleP n))]
    change projAct A₁ (projAct (heisenberg n c s) (poleP n)) = _
    rw [projAct_heisenberg_poleP, ← coe_toSphereDiffeomorph_apply n A₁ (poleP n), hA₁_P]
  · apply Subtype.ext
    change projAct (A₁.comp A₂) (poleQ n) = (q : EuclideanSpace ℂ (Fin n))
    rw [projAct_comp A₁ A₂ (norm_eq_of_mem_sphere (poleQ n))]
    change projAct A₁ (projAct (heisenberg n c s) (poleQ n)) = _
    rw [hcs, ← coe_toSphereDiffeomorph_apply n A₁ q', Diffeomorph.apply_symm_apply]

end UnitaryIndef

end IndefiniteHermitian

end Papers.arxiv_2210_11002
