module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11141.SurfaceImmersion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# 2D Tensor-Product Fourier Surface Basis and Exact Jacobian Norms

This module formalizes the two-dimensional tensor-product Fourier vector-field basis on the unit
square `[0, 1]²`, its boundary-tangency properties, its truncated finite-dimensional indexing of
cardinality `2 * (2 * N ^ 2 + N)`, the rank-one equality between spectral (operator) and Frobenius
Jacobian norms, and the exact Jacobian supremum norms over `[0, 1]²`.

## Main declarations

* Coordinate swap and boundary tangency:
  * `Papers.arxiv_2207_11141.coordSwapIso`, `Papers.arxiv_2207_11141.coordSwap`: isometric
    coordinate swap `(x, y) ↦ (y, x)` on `EuclideanSpace ℝ (Fin 2)` preserving `unitSquareSet`.
  * `Papers.arxiv_2207_11141.IsTangentToUnitSquareBoundary`: boundary-tangency predicate on
    `unitSquareSet`.
* Scalar Fourier families and 2D vector fields:
  * `Papers.arxiv_2207_11141.surfXi`, `Papers.arxiv_2207_11141.surfEta`,
    `Papers.arxiv_2207_11141.surfPhi`: scalar basis functions $\xi_k$, $\eta_{k, l}$,
    $\phi_{k, l}$.
  * `Papers.arxiv_2207_11141.surfXiField₁`, `Papers.arxiv_2207_11141.surfEtaField₁`,
    `Papers.arxiv_2207_11141.surfPhiField₁`, `Papers.arxiv_2207_11141.surfXiField₂`,
    `Papers.arxiv_2207_11141.surfEtaField₂`, `Papers.arxiv_2207_11141.surfPhiField₂`, and
    their bundled `CompactSmoothMap` counterparts `surfXiSmooth₁`, ..., `surfPhiSmooth₂`.
  * `Papers.arxiv_2207_11141.SurfaceBasisIndex`,
    `Papers.arxiv_2207_11141.card_surfaceBasisIndex`,
    `Papers.arxiv_2207_11141.surfaceBasisField`,
    `Papers.arxiv_2207_11141.surfaceBasisSmooth`: truncated basis of cardinality
    `2 * (2 * N ^ 2 + N)`.
* Jacobian Frobenius vs. operator norms and exact suprema on `[0, 1]²`:
  * `Papers.arxiv_2207_11141.frobeniusNorm2`,
    `Papers.arxiv_2207_11141.opNorm_le_frobeniusNorm2`,
    `Papers.arxiv_2207_11141.opNorm_eq_frobeniusNorm2_of_apply_one_eq_zero`,
    `Papers.arxiv_2207_11141.opNorm_eq_frobeniusNorm2_of_apply_zero_eq_zero`.
  * `Papers.arxiv_2207_11141.sSup_norm_fderiv_surfXiField₁`,
    `Papers.arxiv_2207_11141.sSup_norm_fderiv_surfXiField₂` (`= 1`), and
    `Papers.arxiv_2207_11141.sSup_norm_fderiv_surfEtaField₁`,
    `Papers.arxiv_2207_11141.sSup_norm_fderiv_surfPhiField₁`,
    `Papers.arxiv_2207_11141.sSup_norm_fderiv_surfEtaField₂`,
    `Papers.arxiv_2207_11141.sSup_norm_fderiv_surfPhiField₂` (`= max (1 / l) (2 / k)`), together
    with `CompactContDiffMap.derivNorm 1` equalities and separate-trigonometric Frobenius bounds
    `≤ √(k² + 4 l²) / (k l)`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`, Section 5.2,
  eqs. (5.8a)–(5.8c) and (5.9), lines 1026–1053).

## Formalization notes

* On `main.tex` line 1051 (`arXiv:2207.11141v2`, eq. (5.9)), the
  printed constants $L^\eta_{k, l} = L^\phi_{k, l} = \frac{\sqrt{k^2 + 2 l^2}}{k l}$ omit a
  factor of `2` when squaring $\partial_y \cos(2\pi l y) = -2\pi l \sin(2\pi l y)$: the separate
  trigonometric Frobenius bound is $\frac{\sqrt{k^2 + 4 l^2}}{k l}$, while the exact supremum of
  both the spectral and Frobenius Jacobian norms over $[0, 1]^2$ is $\max(1 / l, 2 / k)$. See
  `Papers/arxiv_2207_11141/README.md`.
-/

public noncomputable section

open Filter Function LocallyConvex Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2207_11141

/-! ### 1. Coordinate Swap and Unit-Square Boundary Tangency -/

/-- Isometric linear equivalence `(x, y) ↦ (y, x)` on `EuclideanSpace ℝ (Fin 2)`. -/
def coordSwapIso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p 1, p 0]
  invFun p := WithLp.toLp 2 ![p 1, p 0]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv p := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two, add_comm]

/-- Continuous linear equivalence `(x, y) ↦ (y, x)` on `EuclideanSpace ℝ (Fin 2)`. -/
def coordSwap : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  coordSwapIso.toContinuousLinearEquiv

theorem coordSwap_def : coordSwap = coordSwapIso.toContinuousLinearEquiv := by rfl

@[simp, grind =]
theorem coordSwapIso_toContinuousLinearEquiv :
    coordSwapIso.toContinuousLinearEquiv = coordSwap := by rfl

@[simp, grind =]
theorem coe_coordSwapIso (p : EuclideanSpace ℝ (Fin 2)) : coordSwapIso p = coordSwap p := by rfl

@[simp, grind =]
theorem coordSwap_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : coordSwap p 0 = p 1 := by rfl

@[simp, grind =]
theorem coordSwap_apply_one (p : EuclideanSpace ℝ (Fin 2)) : coordSwap p 1 = p 0 := by rfl

@[simp, grind =]
theorem coordSwap_symm : coordSwap.symm = coordSwap := by rfl

@[simp, grind =]
theorem coordSwap_coordSwap (p : EuclideanSpace ℝ (Fin 2)) : coordSwap (coordSwap p) = p :=
  coordSwapIso.left_inv p

@[simp, grind =]
theorem norm_coordSwap (p : EuclideanSpace ℝ (Fin 2)) : ‖coordSwap p‖ = ‖p‖ :=
  coordSwapIso.norm_map p

/-- `coordSwap` preserves membership in `unitSquareSet`. -/
@[grind =]
theorem coordSwap_mem_unitSquareSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    coordSwap p ∈ unitSquareSet ↔ p ∈ unitSquareSet := by
  simp [mem_unitSquareSet_iff, and_comm]

/-- `coordSwap` maps `unitSquareSet` bijectively onto `unitSquareSet`. -/
theorem image_coordSwap_unitSquareSet : coordSwap '' unitSquareSet = unitSquareSet := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact coordSwap_mem_unitSquareSet_iff.mpr hq
  · intro hp
    exact ⟨coordSwap p, coordSwap_mem_unitSquareSet_iff.mpr hp, coordSwap_coordSwap p⟩

/-- Boundary-tangency predicate on `unitSquareSet = [0, 1]²`: for every `x ∈ [0, 1]²`, `v(x)₀ = 0`
on the vertical edges `x₀ ∈ {0, 1}` and `v(x)₁ = 0` on the horizontal edges `x₁ ∈ {0, 1}`. -/
def IsTangentToUnitSquareBoundary
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x ∈ unitSquareSet,
    ((x 0 = 0 ∨ x 0 = 1) → v x 0 = 0) ∧ ((x 1 = 0 ∨ x 1 = 1) → v x 1 = 0)

theorem isTangentToUnitSquareBoundary_def
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsTangentToUnitSquareBoundary v =
      ∀ x ∈ unitSquareSet,
        ((x 0 = 0 ∨ x 0 = 1) → v x 0 = 0) ∧ ((x 1 = 0 ∨ x 1 = 1) → v x 1 = 0) := by
  rfl

@[simp, grind =]
theorem isTangentToUnitSquareBoundary_iff
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsTangentToUnitSquareBoundary v ↔
      ∀ x ∈ unitSquareSet,
        ((x 0 = 0 ∨ x 0 = 1) → v x 0 = 0) ∧ ((x 1 = 0 ∨ x 1 = 1) → v x 1 = 0) :=
  Iff.rfl

/-- `IsTangentToUnitSquareBoundary` depends only on values on `unitSquareSet`. -/
theorem IsTangentToUnitSquareBoundary.congr
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : IsTangentToUnitSquareBoundary u) (hEq : EqOn u v unitSquareSet) :
    IsTangentToUnitSquareBoundary v := fun x hx ↦ by
  rw [← hEq hx]
  exact hu x hx

/-- Finite linear combinations of boundary-tangent vector fields are boundary-tangent. -/
theorem isTangentToUnitSquareBoundary_sum_smul {ι : Type*} [Fintype ι]
    {F : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ i, IsTangentToUnitSquareBoundary (F i)) (w : ι → ℝ) :
    IsTangentToUnitSquareBoundary (fun x ↦ ∑ i, w i • F i x) := fun x hx ↦
  ⟨fun hx0 ↦ by
      have hproj : ∀ v : EuclideanSpace ℝ (Fin 2),
          v 0 = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) v :=
        fun v ↦ by simp [EuclideanSpace.proj, PiLp.proj_apply]
      rw [hproj, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, ← hproj, (hF i x hx).1 hx0, smul_zero],
    fun hx1 ↦ by
      have hproj : ∀ v : EuclideanSpace ℝ (Fin 2),
          v 1 = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) v :=
        fun v ↦ by simp [EuclideanSpace.proj, PiLp.proj_apply]
      rw [hproj, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, ← hproj, (hF i x hx).2 hx1, smul_zero]⟩

private lemma isTangentToUnitSquareBoundary_coordSwap_conj
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : IsTangentToUnitSquareBoundary F) :
    IsTangentToUnitSquareBoundary (fun x ↦ coordSwap (F (coordSwap x))) := fun x hx ↦ by
  have hswap : coordSwap x ∈ unitSquareSet := coordSwap_mem_unitSquareSet_iff.mpr hx
  exact ⟨fun hx0 ↦ by simpa using (hF (coordSwap x) hswap).2 hx0,
    fun hx1 ↦ by simpa using (hF (coordSwap x) hswap).1 hx1⟩

/-! ### 2. 2D Tensor-Product Scalar Basis Functions and Vector Fields -/

/-- First scalar Fourier family $\xi_k(x, y) = \frac{\sin(\pi k x)}{\pi k}$. -/
def surfXi (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (Real.pi * k * p 0) / (Real.pi * k)

theorem surfXi_def (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfXi k p = Real.sin (Real.pi * k * p 0) / (Real.pi * k) := by rfl

/-- Second scalar Fourier family $\eta_{k, l}(x, y) = \frac{\sin(\pi k x)\cos(2\pi l y)}{\pi k l}$.
-/
def surfEta (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (Real.pi * k * p 0) * Real.cos (2 * Real.pi * l * p 1) / (Real.pi * k * l)

theorem surfEta_def (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfEta k l p =
      Real.sin (Real.pi * k * p 0) * Real.cos (2 * Real.pi * l * p 1) / (Real.pi * k * l) := by
  rfl

/-- Third scalar Fourier family $\phi_{k, l}(x, y) = \frac{\sin(\pi k x)\sin(2\pi l y)}{\pi k l}$.
-/
def surfPhi (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (Real.pi * k * p 0) * Real.sin (2 * Real.pi * l * p 1) / (Real.pi * k * l)

theorem surfPhi_def (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfPhi k l p =
      Real.sin (Real.pi * k * p 0) * Real.sin (2 * Real.pi * l * p 1) / (Real.pi * k * l) := by
  rfl

/-- First-component surface basis vector field $(\xi_k(x, y), 0)$. -/
def surfXiField₁ (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  surfXi k p • EuclideanSpace.single 0 1

theorem surfXiField₁_def (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfXiField₁ k p = surfXi k p • EuclideanSpace.single 0 1 := by rfl

/-- First-component surface basis vector field $(\eta_{k, l}(x, y), 0)$. -/
def surfEtaField₁ (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  surfEta k l p • EuclideanSpace.single 0 1

theorem surfEtaField₁_def (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfEtaField₁ k l p = surfEta k l p • EuclideanSpace.single 0 1 := by rfl

/-- First-component surface basis vector field $(\phi_{k, l}(x, y), 0)$. -/
def surfPhiField₁ (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  surfPhi k l p • EuclideanSpace.single 0 1

theorem surfPhiField₁_def (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfPhiField₁ k l p = surfPhi k l p • EuclideanSpace.single 0 1 := by rfl

/-- Second-component surface basis vector field $(0, \xi_k(y, x))$. -/
def surfXiField₂ (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  coordSwap (surfXiField₁ k (coordSwap p))

theorem surfXiField₂_def (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfXiField₂ k p = coordSwap (surfXiField₁ k (coordSwap p)) := by rfl

/-- Second-component surface basis vector field $(0, \eta_{k, l}(y, x))$. -/
def surfEtaField₂ (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  coordSwap (surfEtaField₁ k l (coordSwap p))

theorem surfEtaField₂_def (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfEtaField₂ k l p = coordSwap (surfEtaField₁ k l (coordSwap p)) := by rfl

/-- Second-component surface basis vector field $(0, \phi_{k, l}(y, x))$. -/
def surfPhiField₂ (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  coordSwap (surfPhiField₁ k l (coordSwap p))

theorem surfPhiField₂_def (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfPhiField₂ k l p = coordSwap (surfPhiField₁ k l (coordSwap p)) := by rfl

@[simp, grind =]
theorem surfXiField₁_apply_zero (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfXiField₁ k p 0 = surfXi k p := by simp [surfXiField₁]

@[simp, grind =]
theorem surfXiField₁_apply_one (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfXiField₁ k p 1 = 0 := by simp [surfXiField₁]

@[simp, grind =]
theorem surfEtaField₁_apply_zero (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfEtaField₁ k l p 0 = surfEta k l p := by simp [surfEtaField₁]

@[simp, grind =]
theorem surfEtaField₁_apply_one (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfEtaField₁ k l p 1 = 0 := by simp [surfEtaField₁]

@[simp, grind =]
theorem surfPhiField₁_apply_zero (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfPhiField₁ k l p 0 = surfPhi k l p := by simp [surfPhiField₁]

@[simp, grind =]
theorem surfPhiField₁_apply_one (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfPhiField₁ k l p 1 = 0 := by simp [surfPhiField₁]

@[simp, grind =]
theorem surfXiField₂_apply_zero (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfXiField₂ k p 0 = 0 := by simp [surfXiField₂]

@[simp, grind =]
theorem surfXiField₂_apply_one (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfXiField₂ k p 1 = surfXi k (coordSwap p) := by simp [surfXiField₂]

@[simp, grind =]
theorem surfEtaField₂_apply_zero (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfEtaField₂ k l p 0 = 0 := by simp [surfEtaField₂]

@[simp, grind =]
theorem surfEtaField₂_apply_one (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfEtaField₂ k l p 1 = surfEta k l (coordSwap p) := by simp [surfEtaField₂]

@[simp, grind =]
theorem surfPhiField₂_apply_zero (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfPhiField₂ k l p 0 = 0 := by simp [surfPhiField₂]

@[simp, grind =]
theorem surfPhiField₂_apply_one (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    surfPhiField₂ k l p 1 = surfPhi k l (coordSwap p) := by simp [surfPhiField₂]

private lemma sin_pi_mul_nat_of_zero_or_one (k : ℕ) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    Real.sin (Real.pi * k * x) = 0 := by
  rcases hx with rfl | rfl
  · simp
  · rw [mul_one, mul_comm]; exact Real.sin_nat_mul_pi k

/-- `surfXiField₁ k` is tangent to the boundary of `unitSquareSet`. -/
theorem isTangentToUnitSquareBoundary_surfXiField₁ (k : ℕ) :
    IsTangentToUnitSquareBoundary (surfXiField₁ k) := fun _ _ ↦
  ⟨fun hx0 ↦ by simp [surfXi, sin_pi_mul_nat_of_zero_or_one k hx0], fun _ ↦ by simp⟩

/-- `surfEtaField₁ k l` is tangent to the boundary of `unitSquareSet`. -/
theorem isTangentToUnitSquareBoundary_surfEtaField₁ (k l : ℕ) :
    IsTangentToUnitSquareBoundary (surfEtaField₁ k l) := fun _ _ ↦
  ⟨fun hx0 ↦ by simp [surfEta, sin_pi_mul_nat_of_zero_or_one k hx0], fun _ ↦ by simp⟩

/-- `surfPhiField₁ k l` is tangent to the boundary of `unitSquareSet`. -/
theorem isTangentToUnitSquareBoundary_surfPhiField₁ (k l : ℕ) :
    IsTangentToUnitSquareBoundary (surfPhiField₁ k l) := fun _ _ ↦
  ⟨fun hx0 ↦ by simp [surfPhi, sin_pi_mul_nat_of_zero_or_one k hx0], fun _ ↦ by simp⟩

/-- `surfXiField₂ k` is tangent to the boundary of `unitSquareSet`. -/
theorem isTangentToUnitSquareBoundary_surfXiField₂ (k : ℕ) :
    IsTangentToUnitSquareBoundary (surfXiField₂ k) :=
  isTangentToUnitSquareBoundary_coordSwap_conj (isTangentToUnitSquareBoundary_surfXiField₁ k)

/-- `surfEtaField₂ k l` is tangent to the boundary of `unitSquareSet`. -/
theorem isTangentToUnitSquareBoundary_surfEtaField₂ (k l : ℕ) :
    IsTangentToUnitSquareBoundary (surfEtaField₂ k l) :=
  isTangentToUnitSquareBoundary_coordSwap_conj (isTangentToUnitSquareBoundary_surfEtaField₁ k l)

/-- `surfPhiField₂ k l` is tangent to the boundary of `unitSquareSet`. -/
theorem isTangentToUnitSquareBoundary_surfPhiField₂ (k l : ℕ) :
    IsTangentToUnitSquareBoundary (surfPhiField₂ k l) :=
  isTangentToUnitSquareBoundary_coordSwap_conj (isTangentToUnitSquareBoundary_surfPhiField₁ k l)

private lemma contDiff_coordSwap_conj
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p ↦ coordSwap (F (coordSwap p))) :=
  coordSwap.toContinuousLinearMap.contDiff.comp (hF.comp coordSwap.toContinuousLinearMap.contDiff)

/-- Smoothness (`C^∞`) of `surfXiField₁ k` on `ℝ²`. -/
theorem contDiff_surfXiField₁ (k : ℕ) : ContDiff ℝ ∞ (surfXiField₁ k) :=
  ((Real.contDiff_sin.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).div_const _).smul
    contDiff_const

/-- Smoothness (`C^∞`) of `surfEtaField₁ k l` on `ℝ²`. -/
theorem contDiff_surfEtaField₁ (k l : ℕ) : ContDiff ℝ ∞ (surfEtaField₁ k l) :=
  (((Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
    (Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))).div_const
    _).smul contDiff_const

/-- Smoothness (`C^∞`) of `surfPhiField₁ k l` on `ℝ²`. -/
theorem contDiff_surfPhiField₁ (k l : ℕ) : ContDiff ℝ ∞ (surfPhiField₁ k l) :=
  (((Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
    (Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))).div_const
    _).smul contDiff_const

/-- Smoothness (`C^∞`) of `surfXiField₂ k` on `ℝ²`. -/
theorem contDiff_surfXiField₂ (k : ℕ) : ContDiff ℝ ∞ (surfXiField₂ k) :=
  contDiff_coordSwap_conj (contDiff_surfXiField₁ k)

/-- Smoothness (`C^∞`) of `surfEtaField₂ k l` on `ℝ²`. -/
theorem contDiff_surfEtaField₂ (k l : ℕ) : ContDiff ℝ ∞ (surfEtaField₂ k l) :=
  contDiff_coordSwap_conj (contDiff_surfEtaField₁ k l)

/-- Smoothness (`C^∞`) of `surfPhiField₂ k l` on `ℝ²`. -/
theorem contDiff_surfPhiField₂ (k l : ℕ) : ContDiff ℝ ∞ (surfPhiField₂ k l) :=
  contDiff_coordSwap_conj (contDiff_surfPhiField₁ k l)

/-- Bundled `CompactSmoothMap` on `unitSquareSet` for `surfXiField₁ k`. -/
def surfXiSmooth₁ (k : ℕ) : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 2)) :=
  CompactContDiffMap.ofContDiff (surfXiField₁ k) (contDiff_surfXiField₁ k)

/-- Bundled `CompactSmoothMap` on `unitSquareSet` for `surfEtaField₁ k l`. -/
def surfEtaSmooth₁ (k l : ℕ) : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 2)) :=
  CompactContDiffMap.ofContDiff (surfEtaField₁ k l) (contDiff_surfEtaField₁ k l)

/-- Bundled `CompactSmoothMap` on `unitSquareSet` for `surfPhiField₁ k l`. -/
def surfPhiSmooth₁ (k l : ℕ) : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 2)) :=
  CompactContDiffMap.ofContDiff (surfPhiField₁ k l) (contDiff_surfPhiField₁ k l)

/-- Bundled `CompactSmoothMap` on `unitSquareSet` for `surfXiField₂ k`. -/
def surfXiSmooth₂ (k : ℕ) : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 2)) :=
  CompactContDiffMap.ofContDiff (surfXiField₂ k) (contDiff_surfXiField₂ k)

/-- Bundled `CompactSmoothMap` on `unitSquareSet` for `surfEtaField₂ k l`. -/
def surfEtaSmooth₂ (k l : ℕ) : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 2)) :=
  CompactContDiffMap.ofContDiff (surfEtaField₂ k l) (contDiff_surfEtaField₂ k l)

/-- Bundled `CompactSmoothMap` on `unitSquareSet` for `surfPhiField₂ k l`. -/
def surfPhiSmooth₂ (k l : ℕ) : CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 2)) :=
  CompactContDiffMap.ofContDiff (surfPhiField₂ k l) (contDiff_surfPhiField₂ k l)

@[simp, grind =]
theorem surfXiSmooth₁_apply (k : ℕ) (x : unitSquareSet) :
    surfXiSmooth₁ k x = surfXiField₁ k x.1 := by rfl

@[simp, grind =]
theorem surfEtaSmooth₁_apply (k l : ℕ) (x : unitSquareSet) :
    surfEtaSmooth₁ k l x = surfEtaField₁ k l x.1 := by rfl

@[simp, grind =]
theorem surfPhiSmooth₁_apply (k l : ℕ) (x : unitSquareSet) :
    surfPhiSmooth₁ k l x = surfPhiField₁ k l x.1 := by rfl

@[simp, grind =]
theorem surfXiSmooth₂_apply (k : ℕ) (x : unitSquareSet) :
    surfXiSmooth₂ k x = surfXiField₂ k x.1 := by rfl

@[simp, grind =]
theorem surfEtaSmooth₂_apply (k l : ℕ) (x : unitSquareSet) :
    surfEtaSmooth₂ k l x = surfEtaField₂ k l x.1 := by rfl

@[simp, grind =]
theorem surfPhiSmooth₂_apply (k l : ℕ) (x : unitSquareSet) :
    surfPhiSmooth₂ k l x = surfPhiField₂ k l x.1 := by rfl

/-! ### 3. Truncated 2D Surface Basis of Cardinality `2 * (2 * N ^ 2 + N)` -/

/-- Index type for the 6 truncated 2D Fourier basis families on `[0, 1]²` with frequency cutoff
`N` (`1 ≤ k, l ≤ N` encoded as `k.1 + 1`, `l.1 + 1` for `k, l : Fin N`). -/
inductive SurfaceBasisIndex (N : ℕ) : Type
  /-- First-component mode $(\xi_{k+1}, 0)$. -/
  | xi₁ (k : Fin N)
  /-- First-component mode $(\eta_{k+1, l+1}, 0)$. -/
  | eta₁ (k l : Fin N)
  /-- First-component mode $(\phi_{k+1, l+1}, 0)$. -/
  | phi₁ (k l : Fin N)
  /-- Second-component mode $(0, \tilde{\xi}_{k+1})$. -/
  | xi₂ (k : Fin N)
  /-- Second-component mode $(0, \tilde{\eta}_{k+1, l+1})$. -/
  | eta₂ (k l : Fin N)
  /-- Second-component mode $(0, \tilde{\phi}_{k+1, l+1})$. -/
  | phi₂ (k l : Fin N)
  deriving DecidableEq

/-- Canonical equivalence between `SurfaceBasisIndex N` and
`Fin 2 × (Fin N ⊕ (Fin N × Fin N) ⊕ (Fin N × Fin N))`. -/
def surfaceBasisIndexEquiv (N : ℕ) :
    SurfaceBasisIndex N ≃ Fin 2 × (Fin N ⊕ (Fin N × Fin N) ⊕ (Fin N × Fin N)) where
  toFun
    | .xi₁ k => (0, Sum.inl k)
    | .eta₁ k l => (0, Sum.inr (Sum.inl (k, l)))
    | .phi₁ k l => (0, Sum.inr (Sum.inr (k, l)))
    | .xi₂ k => (1, Sum.inl k)
    | .eta₂ k l => (1, Sum.inr (Sum.inl (k, l)))
    | .phi₂ k l => (1, Sum.inr (Sum.inr (k, l)))
  invFun
    | (⟨0, _⟩, Sum.inl k) => .xi₁ k
    | (⟨0, _⟩, Sum.inr (Sum.inl (k, l))) => .eta₁ k l
    | (⟨0, _⟩, Sum.inr (Sum.inr (k, l))) => .phi₁ k l
    | (⟨1, _⟩, Sum.inl k) => .xi₂ k
    | (⟨1, _⟩, Sum.inr (Sum.inl (k, l))) => .eta₂ k l
    | (⟨1, _⟩, Sum.inr (Sum.inr (k, l))) => .phi₂ k l
  left_inv idx := by cases idx <;> rfl
  right_inv p := by
    rcases p with ⟨⟨d, hd⟩, k | ⟨k, l⟩ | ⟨k, l⟩⟩
    all_goals interval_cases d <;> rfl

/-- `Fintype` instance on `SurfaceBasisIndex N`. -/
instance instFintypeSurfaceBasisIndex (N : ℕ) : Fintype (SurfaceBasisIndex N) :=
  Fintype.ofEquiv _ (surfaceBasisIndexEquiv N).symm

/-- Exact total count of truncated 2D surface basis vector fields:
`Fintype.card (SurfaceBasisIndex N) = 2 * (2 * N ^ 2 + N)`. -/
theorem card_surfaceBasisIndex (N : ℕ) :
    Fintype.card (SurfaceBasisIndex N) = 2 * (2 * N ^ 2 + N) := by
  rw [Fintype.card_congr (surfaceBasisIndexEquiv N)]
  simp
  ring

/-- Ambient 2D vector field on `ℝ²` associated with `idx : SurfaceBasisIndex N`. -/
def surfaceBasisField (N : ℕ) :
    SurfaceBasisIndex N → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | .xi₁ k => surfXiField₁ (k.1 + 1)
  | .eta₁ k l => surfEtaField₁ (k.1 + 1) (l.1 + 1)
  | .phi₁ k l => surfPhiField₁ (k.1 + 1) (l.1 + 1)
  | .xi₂ k => surfXiField₂ (k.1 + 1)
  | .eta₂ k l => surfEtaField₂ (k.1 + 1) (l.1 + 1)
  | .phi₂ k l => surfPhiField₂ (k.1 + 1) (l.1 + 1)

@[simp, grind =]
theorem surfaceBasisField_xi₁ {N : ℕ} (k : Fin N) :
    surfaceBasisField N (.xi₁ k) = surfXiField₁ (k.1 + 1) := by rfl

@[simp, grind =]
theorem surfaceBasisField_eta₁ {N : ℕ} (k l : Fin N) :
    surfaceBasisField N (.eta₁ k l) = surfEtaField₁ (k.1 + 1) (l.1 + 1) := by rfl

@[simp, grind =]
theorem surfaceBasisField_phi₁ {N : ℕ} (k l : Fin N) :
    surfaceBasisField N (.phi₁ k l) = surfPhiField₁ (k.1 + 1) (l.1 + 1) := by rfl

@[simp, grind =]
theorem surfaceBasisField_xi₂ {N : ℕ} (k : Fin N) :
    surfaceBasisField N (.xi₂ k) = surfXiField₂ (k.1 + 1) := by rfl

@[simp, grind =]
theorem surfaceBasisField_eta₂ {N : ℕ} (k l : Fin N) :
    surfaceBasisField N (.eta₂ k l) = surfEtaField₂ (k.1 + 1) (l.1 + 1) := by rfl

@[simp, grind =]
theorem surfaceBasisField_phi₂ {N : ℕ} (k l : Fin N) :
    surfaceBasisField N (.phi₂ k l) = surfPhiField₂ (k.1 + 1) (l.1 + 1) := by rfl

/-- Every truncated surface basis vector field is `C^∞` on `ℝ²`. -/
theorem contDiff_surfaceBasisField (N : ℕ) (idx : SurfaceBasisIndex N) :
    ContDiff ℝ ∞ (surfaceBasisField N idx) := by
  cases idx with
  | xi₁ k => exact contDiff_surfXiField₁ (k.1 + 1)
  | eta₁ k l => exact contDiff_surfEtaField₁ (k.1 + 1) (l.1 + 1)
  | phi₁ k l => exact contDiff_surfPhiField₁ (k.1 + 1) (l.1 + 1)
  | xi₂ k => exact contDiff_surfXiField₂ (k.1 + 1)
  | eta₂ k l => exact contDiff_surfEtaField₂ (k.1 + 1) (l.1 + 1)
  | phi₂ k l => exact contDiff_surfPhiField₂ (k.1 + 1) (l.1 + 1)

/-- Every truncated surface basis vector field is tangent to the boundary of `unitSquareSet`. -/
theorem isTangentToUnitSquareBoundary_surfaceBasisField (N : ℕ) (idx : SurfaceBasisIndex N) :
    IsTangentToUnitSquareBoundary (surfaceBasisField N idx) := by
  cases idx with
  | xi₁ k => exact isTangentToUnitSquareBoundary_surfXiField₁ (k.1 + 1)
  | eta₁ k l => exact isTangentToUnitSquareBoundary_surfEtaField₁ (k.1 + 1) (l.1 + 1)
  | phi₁ k l => exact isTangentToUnitSquareBoundary_surfPhiField₁ (k.1 + 1) (l.1 + 1)
  | xi₂ k => exact isTangentToUnitSquareBoundary_surfXiField₂ (k.1 + 1)
  | eta₂ k l => exact isTangentToUnitSquareBoundary_surfEtaField₂ (k.1 + 1) (l.1 + 1)
  | phi₂ k l => exact isTangentToUnitSquareBoundary_surfPhiField₂ (k.1 + 1) (l.1 + 1)

/-- Bundled `CompactSmoothMap` on `unitSquareSet` for `surfaceBasisField N idx`. -/
def surfaceBasisSmooth (N : ℕ) (idx : SurfaceBasisIndex N) :
    CompactSmoothMap unitSquareSet (EuclideanSpace ℝ (Fin 2)) :=
  CompactContDiffMap.ofContDiff (surfaceBasisField N idx) (contDiff_surfaceBasisField N idx)

@[simp, grind =]
theorem surfaceBasisSmooth_apply (N : ℕ) (idx : SurfaceBasisIndex N) (x : unitSquareSet) :
    surfaceBasisSmooth N idx x = surfaceBasisField N idx x.1 := by rfl

theorem extend_surfaceBasisSmooth_eqOn (N : ℕ) (idx : SurfaceBasisIndex N) :
    EqOn (surfaceBasisSmooth N idx).extend (surfaceBasisField N idx) unitSquareSet :=
  CompactContDiffMap.extend_ofContDiffOn_eqOn (surfaceBasisField N idx)
    (contDiff_surfaceBasisField N idx).contDiffOn

/-! ### 4. Rank-One `2 × 2` Spectral vs. Frobenius Norm Equality and Exact Jacobians -/

/-- Frobenius norm $\sqrt{\sum_{i, j} (L_{i, j})^2}$ of a continuous linear operator `L` on
`EuclideanSpace ℝ (Fin 2)` with respect to the standard orthonormal basis. -/
def frobeniusNorm2
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (L (EuclideanSpace.single j 1) i) ^ 2)

theorem frobeniusNorm2_def
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    frobeniusNorm2 L =
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (L (EuclideanSpace.single j 1) i) ^ 2) := by
  rfl

/-- `frobeniusNorm2 L` is nonnegative. -/
theorem frobeniusNorm2_nonneg
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    0 ≤ frobeniusNorm2 L :=
  Real.sqrt_nonneg _

/-- Spectral-to-Frobenius bound `‖L‖ ≤ frobeniusNorm2 L` for every `2 × 2` operator `L`. -/
theorem opNorm_le_frobeniusNorm2
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ‖L‖ ≤ frobeniusNorm2 L := by
  refine L.opNorm_le_bound (frobeniusNorm2_nonneg L) fun v ↦ ?_
  have hv_eq : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hLv : ∀ i : Fin 2, L v i =
      v 0 * L (EuclideanSpace.single 0 1) i + v 1 * L (EuclideanSpace.single 1 1) i := fun i ↦ by
    conv_lhs => rw [hv_eq]
    simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, frobeniusNorm2_def,
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hLv]
  nlinarith [sq_nonneg (v 0 * L (EuclideanSpace.single 1 1) 0 -
      v 1 * L (EuclideanSpace.single 0 1) 0),
    sq_nonneg (v 0 * L (EuclideanSpace.single 1 1) 1 -
      v 1 * L (EuclideanSpace.single 0 1) 1)]

/-- Rank-one equality `‖L‖ = frobeniusNorm2 L` when the second output coordinate vanishes. -/
theorem opNorm_eq_frobeniusNorm2_of_apply_one_eq_zero
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : ∀ v, L v 1 = 0) : ‖L‖ = frobeniusNorm2 L := by
  refine le_antisymm (opNorm_le_frobeniusNorm2 L) ?_
  set a := L (EuclideanSpace.single 0 1) 0
  set b := L (EuclideanSpace.single 1 1) 0
  have hF : frobeniusNorm2 L = Real.sqrt (a ^ 2 + b ^ 2) := by
    simp [frobeniusNorm2_def, Fin.sum_univ_two, h, a, b]
  rw [hF]
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · simp [hab, norm_nonneg]
  · have hpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hab))
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
    have hw_norm : ‖w‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [EuclideanSpace.norm_eq]; simp [w, Fin.sum_univ_two]
    have hw_eq : w = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [w, EuclideanSpace.single]
    have hLw0 : L w 0 = a ^ 2 + b ^ 2 := by
      conv_lhs => rw [hw_eq]
      simp [a, b]; ring
    have hLw_norm : ‖L w‖ = a ^ 2 + b ^ 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, hLw0, h w, Real.sqrt_sq (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
    have hle : a ^ 2 + b ^ 2 ≤ ‖L‖ * Real.sqrt (a ^ 2 + b ^ 2) := by
      simpa [hLw_norm, hw_norm] using L.le_opNorm w
    have hsq : Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    nlinarith

/-- Rank-one equality `‖L‖ = frobeniusNorm2 L` when the first output coordinate vanishes. -/
theorem opNorm_eq_frobeniusNorm2_of_apply_zero_eq_zero
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : ∀ v, L v 0 = 0) : ‖L‖ = frobeniusNorm2 L := by
  refine le_antisymm (opNorm_le_frobeniusNorm2 L) ?_
  set a := L (EuclideanSpace.single 0 1) 1
  set b := L (EuclideanSpace.single 1 1) 1
  have hF : frobeniusNorm2 L = Real.sqrt (a ^ 2 + b ^ 2) := by
    simp [frobeniusNorm2_def, Fin.sum_univ_two, h, a, b]
  rw [hF]
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · simp [hab, norm_nonneg]
  · have hpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hab))
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
    have hw_norm : ‖w‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [EuclideanSpace.norm_eq]; simp [w, Fin.sum_univ_two]
    have hw_eq : w = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [w, EuclideanSpace.single]
    have hLw1 : L w 1 = a ^ 2 + b ^ 2 := by
      conv_lhs => rw [hw_eq]
      simp [a, b]; ring
    have hLw_norm : ‖L w‖ = a ^ 2 + b ^ 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, hLw1, h w, Real.sqrt_sq (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
    have hle : a ^ 2 + b ^ 2 ≤ ‖L‖ * Real.sqrt (a ^ 2 + b ^ 2) := by
      simpa [hLw_norm, hw_norm] using L.le_opNorm w
    have hsq : Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    nlinarith

private lemma norm_fderiv_smul_single_zero {v : EuclideanSpace ℝ (Fin 2) → ℝ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hv : HasFDerivAt v
      (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p) :
    ‖fderiv ℝ (fun q ↦ v q • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) p‖ =
      Real.sqrt (a ^ 2 + b ^ 2) ∧
      frobeniusNorm2 (fderiv ℝ (fun q ↦ v q • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) p) =
        Real.sqrt (a ^ 2 + b ^ 2) := by
  have hfd := (hv.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fderiv
  have hrow1 : ∀ u, fderiv ℝ (fun q ↦ v q • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) p u 1 =
      0 := fun u ↦ by rw [hfd]; simp
  have hF : frobeniusNorm2
      (fderiv ℝ (fun q ↦ v q • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) p) =
      Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [frobeniusNorm2_def, hfd]
    simp [Fin.sum_univ_two, EuclideanSpace.proj, EuclideanSpace.single]
  exact ⟨(opNorm_eq_frobeniusNorm2_of_apply_one_eq_zero hrow1).trans hF, hF⟩

private lemma norm_fderiv_coordSwap_conj
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F (coordSwap p)) :
    ‖fderiv ℝ (fun q ↦ coordSwap (F (coordSwap q))) p‖ = ‖fderiv ℝ F (coordSwap p)‖ := by
  let S := coordSwap.toContinuousLinearMap
  have h3 : HasFDerivAt (fun q ↦ coordSwap (F (coordSwap q)))
      (S.comp ((fderiv ℝ F (coordSwap p)).comp S)) p :=
    S.hasFDerivAt.comp p (hF.hasFDerivAt.comp p S.hasFDerivAt)
  rw [h3.fderiv]
  change ‖coordSwapIso.toLinearIsometry.toContinuousLinearMap.comp
    ((fderiv ℝ F (coordSwap p)).comp coordSwapIso.toContinuousLinearEquiv.toContinuousLinearMap)‖ =
      _
  rw [LinearIsometry.norm_toContinuousLinearMap_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- Agreement of within-square and ambient Fréchet derivatives for smooth maps on `ℝ²`. -/
theorem fderivWithin_unitSquareSet_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin 2) → E} (hg : ContDiff ℝ ∞ g)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareSet) :
    fderivWithin ℝ g unitSquareSet x = fderiv ℝ g x :=
  ((hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_unitSquareSet x hx)

/-- For `g : ℝ² → ℝ²` smooth on `ℝ²`, `CompactContDiffMap.derivNorm 1 (ofContDiff g hg)` equals
the supremum of `‖fderiv ℝ g p‖` over `unitSquareSet`. -/
theorem derivNorm_one_ofContDiff_unitSquareSet
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ ∞ g) :
    CompactContDiffMap.derivNorm 1
        (CompactContDiffMap.ofContDiff (m := ⊤) (Ω := unitSquareSet) g hg) =
      sSup ((fun p ↦ ‖fderiv ℝ g p‖) '' unitSquareSet) := by
  rw [CompactContDiffMap.derivNorm_one_eq_sSup_fderivWithin uniqueDiffOn_unitSquareSet]
  refine congrArg sSup (Set.image_congr fun x hx ↦ ?_)
  rw [CompactContDiffMap.fderivWithin_extend_eq_of_eqOn _ (fun _ ↦ rfl) hx,
    fderivWithin_unitSquareSet_eq_fderiv hg hx]

private lemma hasFDerivAt_coord (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) p := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := p)

private lemma hasFDerivAt_sin_pi_mul_coord0 (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * k * q 0))
      (Real.cos (Real.pi * k * p 0) •
        ((Real.pi * k) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) p := by
  have hlin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * k * q 0)
      ((Real.pi * k) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p :=
    (hasFDerivAt_coord 0 p).const_mul (Real.pi * k)
  exact (Real.hasDerivAt_sin (Real.pi * k * p 0)).comp_hasFDerivAt p hlin

private lemma hasFDerivAt_cos_two_pi_mul_coord1 (l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * Real.pi * l * q 1))
      ((-Real.sin (2 * Real.pi * l * p 1)) •
        ((2 * Real.pi * l) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) p := by
  have hlin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * l * q 1)
      ((2 * Real.pi * l) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (hasFDerivAt_coord 1 p).const_mul (2 * Real.pi * l)
  exact (Real.hasDerivAt_cos (2 * Real.pi * l * p 1)).comp_hasFDerivAt p hlin

private lemma hasFDerivAt_sin_two_pi_mul_coord1 (l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (2 * Real.pi * l * q 1))
      (Real.cos (2 * Real.pi * l * p 1) •
        ((2 * Real.pi * l) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) p := by
  have hlin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * l * q 1)
      ((2 * Real.pi * l) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (hasFDerivAt_coord 1 p).const_mul (2 * Real.pi * l)
  exact (Real.hasDerivAt_sin (2 * Real.pi * l * p 1)).comp_hasFDerivAt p hlin

/-- Exact Fréchet derivative of `surfXi k` for `1 ≤ k`. -/
theorem hasFDerivAt_surfXi {k : ℕ} (hk : 1 ≤ k) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (surfXi k)
      (Real.cos (Real.pi * k * p 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
  have hden : Real.pi * k ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne')
  convert (hasFDerivAt_sin_pi_mul_coord0 k p).mul_const (Real.pi * k)⁻¹ using 1
  · ext q; simp [surfXi, div_eq_mul_inv]
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero,
      EuclideanSpace.proj, PiLp.proj_apply]
    field_simp [hden]

/-- Exact Fréchet derivative of `surfEta k l` for `1 ≤ k` and `1 ≤ l`. -/
theorem hasFDerivAt_surfEta {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (surfEta k l)
      ((Real.cos (Real.pi * k * p 0) * Real.cos (2 * Real.pi * l * p 1) / l) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (-(2 * Real.sin (Real.pi * k * p 0) * Real.sin (2 * Real.pi * l * p 1) / k)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  convert ((hasFDerivAt_sin_pi_mul_coord0 k p).mul
      (hasFDerivAt_cos_two_pi_mul_coord1 l p)).mul_const (Real.pi * k * l)⁻¹ using 1
  · ext q; simp [surfEta, div_eq_mul_inv]
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
    field_simp [hpi, hk0, hl0]
    ring

/-- Exact Fréchet derivative of `surfPhi k l` for `1 ≤ k` and `1 ≤ l`. -/
theorem hasFDerivAt_surfPhi {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (surfPhi k l)
      ((Real.cos (Real.pi * k * p 0) * Real.sin (2 * Real.pi * l * p 1) / l) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * Real.sin (Real.pi * k * p 0) * Real.cos (2 * Real.pi * l * p 1) / k) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  convert ((hasFDerivAt_sin_pi_mul_coord0 k p).mul
      (hasFDerivAt_sin_two_pi_mul_coord1 l p)).mul_const (Real.pi * k * l)⁻¹ using 1
  · ext q; simp [surfPhi, div_eq_mul_inv]
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
    field_simp [hpi, hk0, hl0]
    ring

/-- Every truncated surface basis vector field has equal spectral and Frobenius Jacobian norms
everywhere on `ℝ²`. -/
theorem norm_fderiv_surfaceBasisField_eq_frobeniusNorm2 (N : ℕ) (idx : SurfaceBasisIndex N)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfaceBasisField N idx) p‖ =
      frobeniusNorm2 (fderiv ℝ (surfaceBasisField N idx) p) := by
  cases idx with
  | xi₁ k =>
    refine opNorm_eq_frobeniusNorm2_of_apply_one_eq_zero fun v ↦ ?_
    have hd := ((hasFDerivAt_surfXi (Nat.succ_le_succ k.1.zero_le) p).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fderiv
    rw [surfaceBasisField_xi₁, show surfXiField₁ (k.1 + 1) =
      fun q ↦ surfXi (k.1 + 1) q • EuclideanSpace.single 0 1 from rfl, hd]
    simp
  | eta₁ k l =>
    refine opNorm_eq_frobeniusNorm2_of_apply_one_eq_zero fun v ↦ ?_
    have hd := ((hasFDerivAt_surfEta (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le) p).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fderiv
    rw [surfaceBasisField_eta₁, show surfEtaField₁ (k.1 + 1) (l.1 + 1) =
      fun q ↦ surfEta (k.1 + 1) (l.1 + 1) q • EuclideanSpace.single 0 1 from rfl, hd]
    simp
  | phi₁ k l =>
    refine opNorm_eq_frobeniusNorm2_of_apply_one_eq_zero fun v ↦ ?_
    have hd := ((hasFDerivAt_surfPhi (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le) p).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fderiv
    rw [surfaceBasisField_phi₁, show surfPhiField₁ (k.1 + 1) (l.1 + 1) =
      fun q ↦ surfPhi (k.1 + 1) (l.1 + 1) q • EuclideanSpace.single 0 1 from rfl, hd]
    simp
  | xi₂ k =>
    refine opNorm_eq_frobeniusNorm2_of_apply_zero_eq_zero fun v ↦ ?_
    have h1 := ((contDiff_surfXiField₁ (k.1 + 1)).differentiable (by simp)
      (coordSwap p)).hasFDerivAt
    have hd := (coordSwap.hasFDerivAt.comp p (h1.comp p coordSwap.hasFDerivAt)).fderiv
    rw [surfaceBasisField_xi₂, show surfXiField₂ (k.1 + 1) =
      (⇑coordSwap ∘ surfXiField₁ (k.1 + 1) ∘ ⇑coordSwap) from rfl, hd]
    have hd1 := ((hasFDerivAt_surfXi (Nat.succ_le_succ k.1.zero_le) (coordSwap p)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fderiv
    change coordSwap (fderiv ℝ (surfXiField₁ (k.1 + 1)) (coordSwap p) (coordSwap v)) 0 = 0
    rw [coordSwap_apply_zero, show surfXiField₁ (k.1 + 1) =
      fun q ↦ surfXi (k.1 + 1) q • EuclideanSpace.single 0 1 from rfl, hd1]
    simp
  | eta₂ k l =>
    refine opNorm_eq_frobeniusNorm2_of_apply_zero_eq_zero fun v ↦ ?_
    have h1 := ((contDiff_surfEtaField₁ (k.1 + 1) (l.1 + 1)).differentiable (by simp)
      (coordSwap p)).hasFDerivAt
    have hd := (coordSwap.hasFDerivAt.comp p (h1.comp p coordSwap.hasFDerivAt)).fderiv
    rw [surfaceBasisField_eta₂, show surfEtaField₂ (k.1 + 1) (l.1 + 1) =
      (⇑coordSwap ∘ surfEtaField₁ (k.1 + 1) (l.1 + 1) ∘ ⇑coordSwap) from rfl, hd]
    have hd1 := ((hasFDerivAt_surfEta (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le) (coordSwap p)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fderiv
    change coordSwap (fderiv ℝ (surfEtaField₁ (k.1 + 1) (l.1 + 1)) (coordSwap p)
      (coordSwap v)) 0 = 0
    rw [coordSwap_apply_zero, show surfEtaField₁ (k.1 + 1) (l.1 + 1) =
      fun q ↦ surfEta (k.1 + 1) (l.1 + 1) q • EuclideanSpace.single 0 1 from rfl, hd1]
    simp
  | phi₂ k l =>
    refine opNorm_eq_frobeniusNorm2_of_apply_zero_eq_zero fun v ↦ ?_
    have h1 := ((contDiff_surfPhiField₁ (k.1 + 1) (l.1 + 1)).differentiable (by simp)
      (coordSwap p)).hasFDerivAt
    have hd := (coordSwap.hasFDerivAt.comp p (h1.comp p coordSwap.hasFDerivAt)).fderiv
    rw [surfaceBasisField_phi₂, show surfPhiField₂ (k.1 + 1) (l.1 + 1) =
      (⇑coordSwap ∘ surfPhiField₁ (k.1 + 1) (l.1 + 1) ∘ ⇑coordSwap) from rfl, hd]
    have hd1 := ((hasFDerivAt_surfPhi (Nat.succ_le_succ k.1.zero_le)
      (Nat.succ_le_succ l.1.zero_le) (coordSwap p)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fderiv
    change coordSwap (fderiv ℝ (surfPhiField₁ (k.1 + 1) (l.1 + 1)) (coordSwap p)
      (coordSwap v)) 0 = 0
    rw [coordSwap_apply_zero, show surfPhiField₁ (k.1 + 1) (l.1 + 1) =
      fun q ↦ surfPhi (k.1 + 1) (l.1 + 1) q • EuclideanSpace.single 0 1 from rfl, hd1]
    simp

/-! ### 5. Pointwise Norms, Frobenius Bounds, and Exact Suprema on `[0, 1]²` -/

private lemma sqrt_trig_quad_le_max {c₁ s₁ c₂ s₂ u v : ℝ}
    (h1 : s₁ ^ 2 + c₁ ^ 2 = 1) (h2 : s₂ ^ 2 + c₂ ^ 2 = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt ((c₁ * c₂ * u) ^ 2 + (s₁ * s₂ * v) ^ 2) ≤ max u v := by
  have hm : 0 ≤ max u v := le_trans hu (le_max_left _ _)
  rw [← Real.sqrt_sq hm]
  refine Real.sqrt_le_sqrt ?_
  have hc1_le : c₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg s₁]
  have hc2_le : c₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg s₂]
  have hu2 : u ^ 2 ≤ max u v ^ 2 := sq_le_sq' (by linarith [le_max_left u v]) (le_max_left u v)
  have hv2 : v ^ 2 ≤ max u v ^ 2 := sq_le_sq' (by linarith [le_max_right u v]) (le_max_right u v)
  have hs1 : s₁ ^ 2 = 1 - c₁ ^ 2 := by linarith
  have hs2 : s₂ ^ 2 = 1 - c₂ ^ 2 := by linarith
  have hrew : (c₁ * c₂ * u) ^ 2 + (s₁ * s₂ * v) ^ 2 =
      c₁ ^ 2 * c₂ ^ 2 * u ^ 2 + (1 - c₁ ^ 2) * (1 - c₂ ^ 2) * v ^ 2 := by
    calc
      (c₁ * c₂ * u) ^ 2 + (s₁ * s₂ * v) ^ 2
          = c₁ ^ 2 * c₂ ^ 2 * u ^ 2 + s₁ ^ 2 * s₂ ^ 2 * v ^ 2 := by ring
      _ = c₁ ^ 2 * c₂ ^ 2 * u ^ 2 + (1 - c₁ ^ 2) * (1 - c₂ ^ 2) * v ^ 2 := by rw [hs1, hs2]
  rw [hrew]
  have h1' : c₁ ^ 2 * c₂ ^ 2 * u ^ 2 ≤ c₁ ^ 2 * c₂ ^ 2 * max u v ^ 2 :=
    mul_le_mul_of_nonneg_left hu2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h2' : (1 - c₁ ^ 2) * (1 - c₂ ^ 2) * v ^ 2 ≤
      (1 - c₁ ^ 2) * (1 - c₂ ^ 2) * max u v ^ 2 :=
    mul_le_mul_of_nonneg_left hv2 (mul_nonneg (sub_nonneg.mpr hc1_le) (sub_nonneg.mpr hc2_le))
  have hab : c₁ ^ 2 * c₂ ^ 2 + (1 - c₁ ^ 2) * (1 - c₂ ^ 2) ≤ 1 := by
    nlinarith [sq_nonneg c₁, sq_nonneg c₂]
  nlinarith [sq_nonneg (max u v)]

private lemma max_inv_two_div_le_frobenius {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    max (1 / (l : ℝ)) (2 / (k : ℝ)) ≤
      Real.sqrt ((k : ℝ) ^ 2 + 4 * (l : ℝ) ^ 2) / ((k : ℝ) * (l : ℝ)) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  rw [max_le_iff]
  constructor
  · rw [div_le_div_iff₀ hlpos (mul_pos hkpos hlpos)]
    have hle : (k : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2 + 4 * (l : ℝ) ^ 2) := by
      simpa [Real.sqrt_sq hkpos.le] using
        Real.sqrt_le_sqrt (by nlinarith : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 + 4 * (l : ℝ) ^ 2)
    nlinarith
  · rw [div_le_div_iff₀ hkpos (mul_pos hkpos hlpos)]
    have hle : 2 * (l : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2 + 4 * (l : ℝ) ^ 2) := by
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * l)] using
        Real.sqrt_le_sqrt (by nlinarith : (2 * (l : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 + 4 * (l : ℝ) ^ 2)
    nlinarith

private lemma sSup_image_unitSquareSet_eq_max {f : EuclideanSpace ℝ (Fin 2) → ℝ} {u v : ℝ}
    (hle : ∀ p, f p ≤ max u v)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ∈ unitSquareSet) (hp₂ : p₂ ∈ unitSquareSet)
    (hv₁ : f p₁ = u) (hv₂ : f p₂ = v) :
    sSup (f '' unitSquareSet) = max u v := by
  have hne : (f '' unitSquareSet).Nonempty := ⟨f p₁, p₁, hp₁, rfl⟩
  have hbdd : BddAbove (f '' unitSquareSet) := ⟨max u v, by rintro _ ⟨p, -, rfl⟩; exact hle p⟩
  exact le_antisymm (csSup_le hne (by rintro _ ⟨p, -, rfl⟩; exact hle p))
    (max_le (hv₁ ▸ le_csSup hbdd ⟨p₁, hp₁, rfl⟩) (hv₂ ▸ le_csSup hbdd ⟨p₂, hp₂, rfl⟩))

private lemma mem_unitSquareSet_of_bounds {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    WithLp.toLp 2 ![x, y] ∈ unitSquareSet :=
  mem_unitSquareSet_iff.mpr ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩

/-- Exact Jacobian operator norm of `surfXiField₁ k` for `1 ≤ k`. -/
theorem norm_fderiv_surfXiField₁ {k : ℕ} (hk : 1 ≤ k) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfXiField₁ k) p‖ = |Real.cos (Real.pi * k * p 0)| := by
  change ‖fderiv ℝ (fun q ↦ surfXi k q • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) p‖ = _
  rw [(norm_fderiv_smul_single_zero (hasFDerivAt_surfXi hk p)).1]
  simp [Real.sqrt_sq_eq_abs]

/-- Uniform bound `‖fderiv ℝ (surfXiField₁ k) p‖ ≤ 1` for all `k : ℕ`. -/
theorem norm_fderiv_surfXiField₁_le (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfXiField₁ k) p‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : surfXiField₁ 0 = fun _ ↦ 0 := by ext q i; simp [surfXiField₁, surfXi]
    simp [hzero]
  · rw [norm_fderiv_surfXiField₁ hk]; exact Real.abs_cos_le_one _

/-- Exact supremum `sup_{p ∈ [0, 1]²} ‖D(surfXiField₁ k)(p)‖ = 1` for `1 ≤ k`. -/
theorem sSup_norm_fderiv_surfXiField₁ {k : ℕ} (hk : 1 ≤ k) :
    sSup ((fun p ↦ ‖fderiv ℝ (surfXiField₁ k) p‖) '' unitSquareSet) = 1 := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 0]
  have hp0 : p0 ∈ unitSquareSet := mem_unitSquareSet_of_bounds le_rfl zero_le_one le_rfl zero_le_one
  have hval : ‖fderiv ℝ (surfXiField₁ k) p0‖ = 1 := by simp [norm_fderiv_surfXiField₁ hk, p0]
  simpa using sSup_image_unitSquareSet_eq_max
    (f := fun p ↦ ‖fderiv ℝ (surfXiField₁ k) p‖) (u := 1) (v := 1)
    (fun p ↦ by simpa using norm_fderiv_surfXiField₁_le k p) hp0 hp0 hval hval

/-- `CompactContDiffMap.derivNorm 1 (surfXiSmooth₁ k) = 1` for `1 ≤ k`. -/
theorem derivNorm_one_surfXiSmooth₁ {k : ℕ} (hk : 1 ≤ k) :
    CompactContDiffMap.derivNorm 1 (surfXiSmooth₁ k) = 1 :=
  (derivNorm_one_ofContDiff_unitSquareSet (contDiff_surfXiField₁ k)).trans
    (sSup_norm_fderiv_surfXiField₁ hk)

/-- Exact Jacobian operator norm of `surfEtaField₁ k l` for `1 ≤ k`, `1 ≤ l`. -/
theorem norm_fderiv_surfEtaField₁ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfEtaField₁ k l) p‖ =
      Real.sqrt
        ((Real.cos (Real.pi * k * p 0) * Real.cos (2 * Real.pi * l * p 1) / l) ^ 2 +
          (2 * Real.sin (Real.pi * k * p 0) * Real.sin (2 * Real.pi * l * p 1) / k) ^ 2) := by
  change ‖fderiv ℝ (fun q ↦ surfEta k l q • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) p‖ = _
  rw [(norm_fderiv_smul_single_zero (hasFDerivAt_surfEta hk hl p)).1]
  simp

/-- Sharp uniform Jacobian bound `‖fderiv ℝ (surfEtaField₁ k l) p‖ ≤ max (1 / l) (2 / k)`. -/
theorem norm_fderiv_surfEtaField₁_le_max {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfEtaField₁ k l) p‖ ≤ max (1 / (l : ℝ)) (2 / (k : ℝ)) := by
  rw [norm_fderiv_surfEtaField₁ hk hl]
  convert sqrt_trig_quad_le_max (Real.sin_sq_add_cos_sq (Real.pi * k * p 0))
    (Real.sin_sq_add_cos_sq (2 * Real.pi * l * p 1))
    (by positivity : (0 : ℝ) ≤ 1 / (l : ℝ)) (by positivity : (0 : ℝ) ≤ 2 / (k : ℝ)) using 2
  ring

/-- Separate-trigonometric Frobenius bound
`‖fderiv ℝ (surfEtaField₁ k l) p‖ ≤ √(k² + 4 l²) / (k l)`. -/
theorem norm_fderiv_surfEtaField₁_le_frobenius {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfEtaField₁ k l) p‖ ≤
      Real.sqrt ((k : ℝ) ^ 2 + 4 * (l : ℝ) ^ 2) / ((k : ℝ) * (l : ℝ)) :=
  (norm_fderiv_surfEtaField₁_le_max hk hl p).trans (max_inv_two_div_le_frobenius hk hl)

private lemma norm_fderiv_surfEtaField₁_at_peak {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ‖fderiv ℝ (surfEtaField₁ k l) (WithLp.toLp 2 ![1 / (2 * (k : ℝ)), 1 / (4 * (l : ℝ))])‖ =
      2 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hargx : Real.pi * k * (1 / (2 * (k : ℝ))) = Real.pi / 2 := by field_simp [hkpos.ne']
  have hargy : 2 * Real.pi * l * (1 / (4 * (l : ℝ))) = Real.pi / 2 := by
    field_simp [hlpos.ne']; ring
  rw [norm_fderiv_surfEtaField₁ hk hl]
  change Real.sqrt
      ((Real.cos (Real.pi * k * (1 / (2 * (k : ℝ)))) *
          Real.cos (2 * Real.pi * l * (1 / (4 * (l : ℝ)))) / l) ^ 2 +
        (2 * Real.sin (Real.pi * k * (1 / (2 * (k : ℝ)))) *
          Real.sin (2 * Real.pi * l * (1 / (4 * (l : ℝ)))) / k) ^ 2) = 2 / (k : ℝ)
  rw [hargx, hargy, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / k)]

/-- Exact supremum `sup_{p ∈ [0, 1]²} ‖D(surfEtaField₁ k l)(p)‖ = max (1 / l) (2 / k)`. -/
theorem sSup_norm_fderiv_surfEtaField₁ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    sSup ((fun p ↦ ‖fderiv ℝ (surfEtaField₁ k l) p‖) '' unitSquareSet) =
      max (1 / (l : ℝ)) (2 / (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  refine sSup_image_unitSquareSet_eq_max (norm_fderiv_surfEtaField₁_le_max hk hl)
    (mem_unitSquareSet_of_bounds le_rfl zero_le_one le_rfl zero_le_one)
    (mem_unitSquareSet_of_bounds (by positivity)
      (by rw [div_le_one (by positivity)]; linarith)
      (by positivity) (by rw [div_le_one (by positivity)]; linarith))
    ?_ (norm_fderiv_surfEtaField₁_at_peak hk hl)
  rw [norm_fderiv_surfEtaField₁ hk hl]; simp

/-- `CompactContDiffMap.derivNorm 1 (surfEtaSmooth₁ k l) = max (1 / l) (2 / k)` for `1 ≤ k, l`. -/
theorem derivNorm_one_surfEtaSmooth₁ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    CompactContDiffMap.derivNorm 1 (surfEtaSmooth₁ k l) = max (1 / (l : ℝ)) (2 / (k : ℝ)) :=
  (derivNorm_one_ofContDiff_unitSquareSet (contDiff_surfEtaField₁ k l)).trans
    (sSup_norm_fderiv_surfEtaField₁ hk hl)

/-- Exact Jacobian operator norm of `surfPhiField₁ k l` for `1 ≤ k`, `1 ≤ l`. -/
theorem norm_fderiv_surfPhiField₁ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfPhiField₁ k l) p‖ =
      Real.sqrt
        ((Real.cos (Real.pi * k * p 0) * Real.sin (2 * Real.pi * l * p 1) / l) ^ 2 +
          (2 * Real.sin (Real.pi * k * p 0) * Real.cos (2 * Real.pi * l * p 1) / k) ^ 2) := by
  change ‖fderiv ℝ (fun q ↦ surfPhi k l q • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) p‖ = _
  exact (norm_fderiv_smul_single_zero (hasFDerivAt_surfPhi hk hl p)).1

/-- Sharp uniform Jacobian bound `‖fderiv ℝ (surfPhiField₁ k l) p‖ ≤ max (1 / l) (2 / k)`. -/
theorem norm_fderiv_surfPhiField₁_le_max {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfPhiField₁ k l) p‖ ≤ max (1 / (l : ℝ)) (2 / (k : ℝ)) := by
  rw [norm_fderiv_surfPhiField₁ hk hl]
  have h2 : Real.cos (2 * Real.pi * l * p 1) ^ 2 + Real.sin (2 * Real.pi * l * p 1) ^ 2 = 1 := by
    rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  convert sqrt_trig_quad_le_max (Real.sin_sq_add_cos_sq (Real.pi * k * p 0)) h2
    (by positivity : (0 : ℝ) ≤ 1 / (l : ℝ)) (by positivity : (0 : ℝ) ≤ 2 / (k : ℝ)) using 2
  ring

/-- Separate-trigonometric Frobenius bound
`‖fderiv ℝ (surfPhiField₁ k l) p‖ ≤ √(k² + 4 l²) / (k l)`. -/
theorem norm_fderiv_surfPhiField₁_le_frobenius {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfPhiField₁ k l) p‖ ≤
      Real.sqrt ((k : ℝ) ^ 2 + 4 * (l : ℝ) ^ 2) / ((k : ℝ) * (l : ℝ)) :=
  (norm_fderiv_surfPhiField₁_le_max hk hl p).trans (max_inv_two_div_le_frobenius hk hl)

private lemma norm_fderiv_surfPhiField₁_at_bdry_peak {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ‖fderiv ℝ (surfPhiField₁ k l) (WithLp.toLp 2 ![1 / (2 * (k : ℝ)), 0])‖ = 2 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hargx : Real.pi * k * (1 / (2 * (k : ℝ))) = Real.pi / 2 := by field_simp [hkpos.ne']
  rw [norm_fderiv_surfPhiField₁ hk hl]
  change Real.sqrt
      ((Real.cos (Real.pi * k * (1 / (2 * (k : ℝ)))) * Real.sin (2 * Real.pi * l * 0) / l) ^ 2 +
        (2 * Real.sin (Real.pi * k * (1 / (2 * (k : ℝ)))) *
          Real.cos (2 * Real.pi * l * 0) / k) ^ 2) = 2 / (k : ℝ)
  rw [hargx, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / k)]

/-- Exact supremum `sup_{p ∈ [0, 1]²} ‖D(surfPhiField₁ k l)(p)‖ = max (1 / l) (2 / k)`. -/
theorem sSup_norm_fderiv_surfPhiField₁ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    sSup ((fun p ↦ ‖fderiv ℝ (surfPhiField₁ k l) p‖) '' unitSquareSet) =
      max (1 / (l : ℝ)) (2 / (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / (4 * (l : ℝ))]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / (2 * (k : ℝ)), (0 : ℝ)]
  refine sSup_image_unitSquareSet_eq_max (norm_fderiv_surfPhiField₁_le_max hk hl)
    (p₁ := p1) (p₂ := p2)
    (mem_unitSquareSet_of_bounds le_rfl zero_le_one (by positivity)
      (by rw [div_le_one (by positivity)]; linarith))
    (mem_unitSquareSet_of_bounds (by positivity)
      (by rw [div_le_one (by positivity)]; linarith) le_rfl zero_le_one)
    ?_ (norm_fderiv_surfPhiField₁_at_bdry_peak hk hl)
  have hargy : 2 * Real.pi * l * (1 / (4 * (l : ℝ))) = Real.pi / 2 := by
    field_simp [hlpos.ne']; ring
  rw [norm_fderiv_surfPhiField₁ hk hl]
  change Real.sqrt
      ((Real.cos (Real.pi * k * 0) * Real.sin (2 * Real.pi * l * (1 / (4 * (l : ℝ)))) / l) ^ 2 +
        (2 * Real.sin (Real.pi * k * 0) *
          Real.cos (2 * Real.pi * l * (1 / (4 * (l : ℝ)))) / k) ^ 2) = 1 / (l : ℝ)
  rw [hargy, Real.sin_pi_div_two, Real.cos_pi_div_two]; simp

/-- `CompactContDiffMap.derivNorm 1 (surfPhiSmooth₁ k l) = max (1 / l) (2 / k)` for `1 ≤ k, l`. -/
theorem derivNorm_one_surfPhiSmooth₁ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    CompactContDiffMap.derivNorm 1 (surfPhiSmooth₁ k l) = max (1 / (l : ℝ)) (2 / (k : ℝ)) :=
  (derivNorm_one_ofContDiff_unitSquareSet (contDiff_surfPhiField₁ k l)).trans
    (sSup_norm_fderiv_surfPhiField₁ hk hl)

/-- Exact Jacobian operator norm of `surfXiField₂ k` via coordinate-swap symmetry. -/
theorem norm_fderiv_surfXiField₂ {k : ℕ} (hk : 1 ≤ k) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfXiField₂ k) p‖ = |Real.cos (Real.pi * k * p 1)| := by
  change ‖fderiv ℝ (fun q ↦ coordSwap (surfXiField₁ k (coordSwap q))) p‖ = _
  rw [norm_fderiv_coordSwap_conj ((contDiff_surfXiField₁ k).differentiable (by simp) _),
    norm_fderiv_surfXiField₁ hk, coordSwap_apply_zero]

/-- Exact Jacobian operator norm of `surfEtaField₂ k l` via coordinate-swap symmetry. -/
theorem norm_fderiv_surfEtaField₂ (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfEtaField₂ k l) p‖ = ‖fderiv ℝ (surfEtaField₁ k l) (coordSwap p)‖ :=
  norm_fderiv_coordSwap_conj ((contDiff_surfEtaField₁ k l).differentiable (by simp) _)

/-- Exact Jacobian operator norm of `surfPhiField₂ k l` via coordinate-swap symmetry. -/
theorem norm_fderiv_surfPhiField₂ (k l : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfPhiField₂ k l) p‖ = ‖fderiv ℝ (surfPhiField₁ k l) (coordSwap p)‖ :=
  norm_fderiv_coordSwap_conj ((contDiff_surfPhiField₁ k l).differentiable (by simp) _)

/-- Separate-trigonometric Frobenius bound
`‖fderiv ℝ (surfEtaField₂ k l) p‖ ≤ √(k² + 4 l²) / (k l)`. -/
theorem norm_fderiv_surfEtaField₂_le_frobenius {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfEtaField₂ k l) p‖ ≤
      Real.sqrt ((k : ℝ) ^ 2 + 4 * (l : ℝ) ^ 2) / ((k : ℝ) * (l : ℝ)) := by
  rw [norm_fderiv_surfEtaField₂]
  exact norm_fderiv_surfEtaField₁_le_frobenius hk hl (coordSwap p)

/-- Separate-trigonometric Frobenius bound
`‖fderiv ℝ (surfPhiField₂ k l) p‖ ≤ √(k² + 4 l²) / (k l)`. -/
theorem norm_fderiv_surfPhiField₂_le_frobenius {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (surfPhiField₂ k l) p‖ ≤
      Real.sqrt ((k : ℝ) ^ 2 + 4 * (l : ℝ) ^ 2) / ((k : ℝ) * (l : ℝ)) := by
  rw [norm_fderiv_surfPhiField₂]
  exact norm_fderiv_surfPhiField₁_le_frobenius hk hl (coordSwap p)

private lemma sSup_norm_fderiv_coordSwap_conj
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : Differentiable ℝ F) :
    sSup ((fun p ↦ ‖fderiv ℝ (fun q ↦ coordSwap (F (coordSwap q))) p‖) '' unitSquareSet) =
      sSup ((fun p ↦ ‖fderiv ℝ F p‖) '' unitSquareSet) := by
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨coordSwap p, coordSwap_mem_unitSquareSet_iff.mpr hp,
      (norm_fderiv_coordSwap_conj (hF (coordSwap p))).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨coordSwap p, coordSwap_mem_unitSquareSet_iff.mpr hp, ?_⟩
    dsimp only
    rw [norm_fderiv_coordSwap_conj (hF _), coordSwap_coordSwap]

/-- Exact supremum `sup_{p ∈ [0, 1]²} ‖D(surfXiField₂ k)(p)‖ = 1` for `1 ≤ k`. -/
theorem sSup_norm_fderiv_surfXiField₂ {k : ℕ} (hk : 1 ≤ k) :
    sSup ((fun p ↦ ‖fderiv ℝ (surfXiField₂ k) p‖) '' unitSquareSet) = 1 := by
  change sSup ((fun p ↦ ‖fderiv ℝ (fun q ↦ coordSwap (surfXiField₁ k (coordSwap q))) p‖) ''
      unitSquareSet) = 1
  rw [sSup_norm_fderiv_coordSwap_conj ((contDiff_surfXiField₁ k).differentiable (by simp)),
    sSup_norm_fderiv_surfXiField₁ hk]

/-- `CompactContDiffMap.derivNorm 1 (surfXiSmooth₂ k) = 1` for `1 ≤ k`. -/
theorem derivNorm_one_surfXiSmooth₂ {k : ℕ} (hk : 1 ≤ k) :
    CompactContDiffMap.derivNorm 1 (surfXiSmooth₂ k) = 1 :=
  (derivNorm_one_ofContDiff_unitSquareSet (contDiff_surfXiField₂ k)).trans
    (sSup_norm_fderiv_surfXiField₂ hk)

/-- Exact supremum `sup_{p ∈ [0, 1]²} ‖D(surfEtaField₂ k l)(p)‖ = max (1 / l) (2 / k)`. -/
theorem sSup_norm_fderiv_surfEtaField₂ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    sSup ((fun p ↦ ‖fderiv ℝ (surfEtaField₂ k l) p‖) '' unitSquareSet) =
      max (1 / (l : ℝ)) (2 / (k : ℝ)) := by
  change sSup ((fun p ↦ ‖fderiv ℝ (fun q ↦ coordSwap (surfEtaField₁ k l (coordSwap q))) p‖) ''
      unitSquareSet) = _
  rw [sSup_norm_fderiv_coordSwap_conj ((contDiff_surfEtaField₁ k l).differentiable (by simp)),
    sSup_norm_fderiv_surfEtaField₁ hk hl]

/-- `CompactContDiffMap.derivNorm 1 (surfEtaSmooth₂ k l) = max (1 / l) (2 / k)` for `1 ≤ k, l`. -/
theorem derivNorm_one_surfEtaSmooth₂ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    CompactContDiffMap.derivNorm 1 (surfEtaSmooth₂ k l) = max (1 / (l : ℝ)) (2 / (k : ℝ)) :=
  (derivNorm_one_ofContDiff_unitSquareSet (contDiff_surfEtaField₂ k l)).trans
    (sSup_norm_fderiv_surfEtaField₂ hk hl)

/-- Exact supremum `sup_{p ∈ [0, 1]²} ‖D(surfPhiField₂ k l)(p)‖ = max (1 / l) (2 / k)`. -/
theorem sSup_norm_fderiv_surfPhiField₂ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    sSup ((fun p ↦ ‖fderiv ℝ (surfPhiField₂ k l) p‖) '' unitSquareSet) =
      max (1 / (l : ℝ)) (2 / (k : ℝ)) := by
  change sSup ((fun p ↦ ‖fderiv ℝ (fun q ↦ coordSwap (surfPhiField₁ k l (coordSwap q))) p‖) ''
      unitSquareSet) = _
  rw [sSup_norm_fderiv_coordSwap_conj ((contDiff_surfPhiField₁ k l).differentiable (by simp)),
    sSup_norm_fderiv_surfPhiField₁ hk hl]

/-- `CompactContDiffMap.derivNorm 1 (surfPhiSmooth₂ k l) = max (1 / l) (2 / k)` for `1 ≤ k, l`. -/
theorem derivNorm_one_surfPhiSmooth₂ {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    CompactContDiffMap.derivNorm 1 (surfPhiSmooth₂ k l) = max (1 / (l : ℝ)) (2 / (k : ℝ)) :=
  (derivNorm_one_ofContDiff_unitSquareSet (contDiff_surfPhiField₂ k l)).trans
    (sSup_norm_fderiv_surfPhiField₂ hk hl)

end Papers.arxiv_2207_11141
