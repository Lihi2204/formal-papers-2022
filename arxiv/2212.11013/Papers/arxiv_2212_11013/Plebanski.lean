module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "Deformations of
   dispersionless Lax systems", arXiv:2212.11013 (v1), https://arxiv.org/abs/2212.11013.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11013.CoordCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# First Plebański Equation, Spectral Eigenfunctions, and 4D Twistor Realization

This module formalizes the first Plebański equation, its Lax pair and Lie-bracket integrability,
spectral eigenfunctions and twistor spectral slices, and a global 4-dimensional two-slice twistor
quotient and induced-coordinate realization for the quadratic solution
$u(x) = x^0 x^2 + x^1 x^3$ from Wojciech Kryński, *Deformations of dispersionless Lax systems*
(`arXiv:2212.11013v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11013.plebanskiDet`,
  `Papers.arxiv_2212_11013.IsPlebanskiSolutionOn`: first Plebański determinant
  $u_{13} u_{24} - u_{14} u_{23}$ and solution predicate.
* `Papers.arxiv_2212_11013.plebanskiLaxPair`,
  `Papers.arxiv_2212_11013.plebanskiLaxOperator`,
  `Papers.arxiv_2212_11013.lieBracket_plebanskiLaxPair`,
  `Papers.arxiv_2212_11013.isLaxSolutionOn_plebanski_of_isPlebanskiSolutionOn`,
  `Papers.arxiv_2212_11013.lieBracket_plebanskiLaxPair_mem_span_iff`: Plebański Lax pair,
  germ-locality, exact Lie-bracket identity, and Lax involutivity characterization.
* `Papers.arxiv_2212_11013.IsSpectralEigenfunction`,
  `Papers.arxiv_2212_11013.twistorSpectralSlice`,
  `Papers.arxiv_2212_11013.twistorSpectralSlice_eigenfunction_characterization`: spectral
  eigenfunctions and twistor surface characterization.
* `Papers.arxiv_2212_11013.exists_smooth_plebanski_solution`,
  `Papers.arxiv_2212_11013.plebanskiQuadTwistorMap`,
  `Papers.arxiv_2212_11013.plebanskiQuadInducedDiffeomorph`,
  `Papers.arxiv_2212_11013.isTwistorQuotient_plebanskiQuad`,
  `Papers.arxiv_2212_11013.isTransversalSubmanifoldFamily_plebanskiQuadSlice`,
  `Papers.arxiv_2212_11013.isInducedCoordinates_plebanskiQuad`,
  `Papers.arxiv_2212_11013.isSpectralEigenfunction_plebanskiQuadInducedDiffeomorph`: global
  smooth solution and 4-dimensional two-slice twistor quotient, transversal family, induced
  coordinates, and spectral eigenfunction verification.

## Source correspondence

* `deformations.tex`, lines 283–303 (Section 3.3, first
  Plebański equation `\eqref{eq_plebanski}`, Lax pair, spectral eigenfunctions `\eqref{eq_eigen}`,
  twistor spectral slices $T_{\lambda^*}$, and two-slice induced coordinates).
-/

public section

namespace Papers.arxiv_2212_11013

open Filter Set
open scoped ContDiff Manifold Topology

/-! ### First Plebański equation, Lax pair, and Lie-bracket integrability -/

section Plebanski

/-- The first Plebański determinant `u_{13} u_{24} - u_{14} u_{23}` (written in `0`-indexed
coordinates on `Fin 4 → ℝ` as `u_{02} u_{13} - u_{03} u_{12}`). -/
noncomputable def plebanskiDet (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  coordDeriv2 0 2 u x * coordDeriv2 1 3 u x - coordDeriv2 0 3 u x * coordDeriv2 1 2 u x

theorem plebanskiDet_def (u : (Fin 4 → ℝ) → ℝ) :
    plebanskiDet u = fun x ↦
      coordDeriv2 0 2 u x * coordDeriv2 1 3 u x - coordDeriv2 0 3 u x * coordDeriv2 1 2 u x := by
  rfl

@[simp] theorem plebanskiDet_apply (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    plebanskiDet u x =
      coordDeriv2 0 2 u x * coordDeriv2 1 3 u x - coordDeriv2 0 3 u x * coordDeriv2 1 2 u x := by
  rfl

/-- A function `u : (Fin 4 → ℝ) → ℝ` solves the first Plebański equation on `U` if
`plebanskiDet u x = 1` for every `x ∈ U`. -/
def IsPlebanskiSolutionOn (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, plebanskiDet u x = 1

theorem isPlebanskiSolutionOn_def (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) :
    IsPlebanskiSolutionOn U u ↔ ∀ x ∈ U, plebanskiDet u x = 1 := by rfl

@[simp] theorem isPlebanskiSolutionOn_iff (U : Set (Fin 4 → ℝ)) (u : (Fin 4 → ℝ) → ℝ) :
    IsPlebanskiSolutionOn U u ↔ ∀ x ∈ U, plebanskiDet u x = 1 := by rfl

/-- The Lax pair `L_0, L_1` on `(Fin 4 → ℝ) × ℝ` associated with the first Plebański equation:
`L_0 = -∂_3 + λ (u_{13} ∂_2 - u_{23} ∂_1)` and `L_1 = -∂_4 + λ (u_{14} ∂_2 - u_{24} ∂_1)`. -/
noncomputable def plebanskiLaxPair (u : (Fin 4 → ℝ) → ℝ) (a : Fin 2)
    (b : (Fin 4 → ℝ) × ℝ) : (Fin 4 → ℝ) × ℝ :=
  if a = 0 then
    (-stdBasisVec 2 +
      b.2 • (coordDeriv2 0 2 u b.1 • stdBasisVec 1 - coordDeriv2 1 2 u b.1 • stdBasisVec 0), 0)
  else
    (-stdBasisVec 3 +
      b.2 • (coordDeriv2 0 3 u b.1 • stdBasisVec 1 - coordDeriv2 1 3 u b.1 • stdBasisVec 0), 0)

theorem plebanskiLaxPair_def (u : (Fin 4 → ℝ) → ℝ) (a : Fin 2) (b : (Fin 4 → ℝ) × ℝ) :
    plebanskiLaxPair u a b =
      if a = 0 then
        (-stdBasisVec 2 +
          b.2 • (coordDeriv2 0 2 u b.1 • stdBasisVec 1 - coordDeriv2 1 2 u b.1 • stdBasisVec 0),
          0)
      else
        (-stdBasisVec 3 +
          b.2 • (coordDeriv2 0 3 u b.1 • stdBasisVec 1 - coordDeriv2 1 3 u b.1 • stdBasisVec 0),
          0) := by rfl

@[simp] theorem plebanskiLaxPair_zero_apply (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (lam : ℝ) :
    plebanskiLaxPair u 0 (x, lam) =
      (-stdBasisVec 2 +
        lam • (coordDeriv2 0 2 u x • stdBasisVec 1 - coordDeriv2 1 2 u x • stdBasisVec 0),
        0) := by rfl

@[simp] theorem plebanskiLaxPair_one_apply (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (lam : ℝ) :
    plebanskiLaxPair u 1 (x, lam) =
      (-stdBasisVec 3 +
        lam • (coordDeriv2 0 3 u x • stdBasisVec 1 - coordDeriv2 1 3 u x • stdBasisVec 0),
        0) := by rfl

@[simp] theorem plebanskiLaxPair_snd (u : (Fin 4 → ℝ) → ℝ) (a : Fin 2) (b : (Fin 4 → ℝ) × ℝ) :
    (plebanskiLaxPair u a b).2 = 0 := by fin_cases a <;> rfl

/-- Bundle-level Lax operator acting on sections of the trivial scalar pullback bundle over
`π_M = Prod.fst : (Fin 4 → ℝ) × ℝ → (Fin 4 → ℝ)`. -/
noncomputable def plebanskiLaxOperator (a : Fin 2)
    (s : ∀ b : (Fin 4 → ℝ) × ℝ, (Prod.fst *ᵖ fun _ : Fin 4 → ℝ ↦ ℝ) b)
    (b : (Fin 4 → ℝ) × ℝ) : TangentSpace 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) b :=
  plebanskiLaxPair (fun y ↦ s (y, b.2)) a b

theorem plebanskiLaxOperator_def (a : Fin 2)
    (s : ∀ b : (Fin 4 → ℝ) × ℝ, (Prod.fst *ᵖ fun _ : Fin 4 → ℝ ↦ ℝ) b) :
    plebanskiLaxOperator a s = fun b ↦ plebanskiLaxPair (fun y ↦ s (y, b.2)) a b := by rfl

@[simp] theorem plebanskiLaxOperator_apply (a : Fin 2)
    (s : ∀ b : (Fin 4 → ℝ) × ℝ, (Prod.fst *ᵖ fun _ : Fin 4 → ℝ ↦ ℝ) b) (b : (Fin 4 → ℝ) × ℝ) :
    plebanskiLaxOperator a s b = plebanskiLaxPair (fun y ↦ s (y, b.2)) a b := by rfl

theorem plebanskiLaxOperator_pullbackBundleSection (a : Fin 2) (u : (Fin 4 → ℝ) → ℝ)
    (b : (Fin 4 → ℝ) × ℝ) :
    plebanskiLaxOperator a (pullbackBundleSection Prod.fst (U := fun _ ↦ ℝ) u) b =
      plebanskiLaxPair u a b := by
  have heq : (fun y : Fin 4 → ℝ ↦
      (pullbackBundleSection Prod.fst (U := fun _ ↦ ℝ) u (y, b.2) : ℝ)) = u := by
    ext y; exact pullbackBundleSection_apply Prod.fst u (y, b.2)
  exact congr_arg (fun f ↦ plebanskiLaxPair f a b) heq

/-- Both Plebański Lax generators are germ-local differential operators on `(Fin 4 → ℝ) × ℝ`. -/
theorem isLocalLaxOperator_plebanskiLaxOperator (a : Fin 2) :
    IsLocalLaxOperator (IB := 𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) (plebanskiLaxOperator a) := by
  rw [isLocalLaxOperator_def]; intro s₁ s₂ ⟨x, lam⟩ hs
  let g₁ : (Fin 4 → ℝ) → ℝ := fun y ↦ s₁ (y, lam)
  let g₂ : (Fin 4 → ℝ) → ℝ := fun y ↦ s₂ (y, lam)
  have hslice : g₁ =ᶠ[𝓝 x] g₂ :=
    (continuousAt_id.prodMk continuousAt_const :
      ContinuousAt (fun y : Fin 4 → ℝ ↦ (y, lam)) x).eventually hs
  change plebanskiLaxPair g₁ a (x, lam) = plebanskiLaxPair g₂ a (x, lam)
  fin_cases a
  · simp only [Fin.zero_eta, plebanskiLaxPair_zero_apply]
    rw [coordDeriv2_congr_nhds 0 2 hslice, coordDeriv2_congr_nhds 1 2 hslice]
  · simp only [Fin.mk_one, plebanskiLaxPair_one_apply]
    rw [coordDeriv2_congr_nhds 0 3 hslice, coordDeriv2_congr_nhds 1 3 hslice]

/-- Differentiability of the Plebański Lax generator `plebanskiLaxPair u a` at `(x, lam)` when
`u` is `C^3` at `x`. -/
theorem differentiableAt_plebanskiLaxPair {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hu : ContDiffAt ℝ 3 u x) (a : Fin 2) (lam : ℝ) :
    DifferentiableAt ℝ (plebanskiLaxPair u a) (x, lam) := by
  have hd : ∀ i j : Fin 4,
      DifferentiableAt ℝ (fun b : (Fin 4 → ℝ) × ℝ ↦ coordDeriv2 i j u b.1) (x, lam) :=
    fun i j ↦ (differentiableAt_coordDeriv2 i j hu).comp (x, lam) differentiableAt_fst
  fin_cases a
  · exact ((differentiableAt_const (-stdBasisVec 2 : Fin 4 → ℝ)).add (differentiableAt_snd.smul
      (((hd 0 2).smul_const (stdBasisVec 1 : Fin 4 → ℝ)).sub
        ((hd 1 2).smul_const (stdBasisVec 0 : Fin 4 → ℝ))))).prodMk
      (differentiableAt_const (0 : ℝ))
  · exact ((differentiableAt_const (-stdBasisVec 3 : Fin 4 → ℝ)).add (differentiableAt_snd.smul
      (((hd 0 3).smul_const (stdBasisVec 1 : Fin 4 → ℝ)).sub
        ((hd 1 3).smul_const (stdBasisVec 0 : Fin 4 → ℝ))))).prodMk
      (differentiableAt_const (0 : ℝ))

/-- Exact Lie-bracket identity for the Plebański Lax pair: for any `C^3` function `u` at `x`,
`[L_0(u), L_1(u)](x, λ)` equals
`(λ^2 (∂_1(plebanskiDet u)(x) ∂_2 - ∂_2(plebanskiDet u)(x) ∂_1), 0)`. -/
theorem lieBracket_plebanskiLaxPair {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hu : ContDiffAt ℝ 3 u x) (lam : ℝ) :
    VectorField.lieBracket ℝ (plebanskiLaxPair u 0) (plebanskiLaxPair u 1) (x, lam) =
      (lam ^ 2 • (coordDeriv 0 (plebanskiDet u) x • stdBasisVec 1 -
        coordDeriv 1 (plebanskiDet u) x • stdBasisVec 0), 0) := by
  let F₀ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ := fun y μ ↦
    -stdBasisVec 2 +
      μ • (coordDeriv2 0 2 u y • stdBasisVec 1 - coordDeriv2 1 2 u y • stdBasisVec 0)
  let F₁ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ := fun y μ ↦
    -stdBasisVec 3 +
      μ • (coordDeriv2 0 3 u y • stdBasisVec 1 - coordDeriv2 1 3 u y • stdBasisVec 0)
  have hF₀ : plebanskiLaxPair u 0 = fun b ↦ (F₀ b.1 b.2, (0 : ℝ)) := by rfl
  have hF₁ : plebanskiLaxPair u 1 = fun b ↦ (F₁ b.1 b.2, (0 : ℝ)) := by rfl
  rw [hF₀, hF₁, lieBracket_spatial (differentiableAt_plebanskiLaxPair hu 0 lam)
    (differentiableAt_plebanskiLaxPair hu 1 lam)]
  have hdet_deriv : ∀ k : Fin 4, coordDeriv k (plebanskiDet u) x =
      coordDeriv k (coordDeriv2 0 2 u) x * coordDeriv2 1 3 u x +
        coordDeriv2 0 2 u x * coordDeriv k (coordDeriv2 1 3 u) x -
      (coordDeriv k (coordDeriv2 0 3 u) x * coordDeriv2 1 2 u x +
        coordDeriv2 0 3 u x * coordDeriv k (coordDeriv2 1 2 u) x) := fun k ↦ by
    rw [plebanskiDet_def,
      coordDeriv_sub k
        ((differentiableAt_coordDeriv2 0 2 hu).fun_mul (differentiableAt_coordDeriv2 1 3 hu))
        ((differentiableAt_coordDeriv2 0 3 hu).fun_mul (differentiableAt_coordDeriv2 1 2 hu)),
      coordDeriv_mul k (differentiableAt_coordDeriv2 0 2 hu)
        (differentiableAt_coordDeriv2 1 3 hu),
      coordDeriv_mul k (differentiableAt_coordDeriv2 0 3 hu)
        (differentiableAt_coordDeriv2 1 2 hu)]
  have hs_032 := coordDeriv_coordDeriv2_swap23 0 3 2 hu
  have hs_132 := coordDeriv_coordDeriv2_swap23 1 3 2 hu
  have hs_130 : coordDeriv 0 (coordDeriv2 1 3 u) x = coordDeriv 1 (coordDeriv2 0 3 u) x := by
    rw [coordDeriv_coordDeriv2_swap12 1 3 0 hu, coordDeriv_coordDeriv2_swap23 3 1 0 hu,
      coordDeriv_coordDeriv2_swap12 3 0 1 hu]
  have hs_120 : coordDeriv 0 (coordDeriv2 1 2 u) x = coordDeriv 1 (coordDeriv2 0 2 u) x := by
    rw [coordDeriv_coordDeriv2_swap12 1 2 0 hu, coordDeriv_coordDeriv2_swap23 2 1 0 hu,
      coordDeriv_coordDeriv2_swap12 2 0 1 hu]
  have hneg : ∀ (k i j : Fin 4),
      coordDeriv k (fun y ↦ -(lam * coordDeriv2 i j u y)) x =
        -(lam * coordDeriv k (coordDeriv2 i j u) x) := fun k i j ↦ by
    rw [coordDeriv_neg _
        ((differentiableAt_const lam).fun_mul (differentiableAt_coordDeriv2 i j hu)),
      coordDeriv_const_mul _ _ (differentiableAt_coordDeriv2 i j hu)]
  have hmul : ∀ (k i j : Fin 4),
      coordDeriv k (fun y ↦ lam * coordDeriv2 i j u y) x =
        lam * coordDeriv k (coordDeriv2 i j u) x :=
    fun k i j ↦ coordDeriv_const_mul _ _ (differentiableAt_coordDeriv2 i j hu)
  ext m
  · dsimp only; fin_cases m
    · have hF₀0 : (fun y ↦ F₀ y lam 0) = fun y ↦ -(lam * coordDeriv2 1 2 u y) := by
        ext y; simp [F₀, stdBasisVec_def]
      have hF₁0 : (fun y ↦ F₁ y lam 0) = fun y ↦ -(lam * coordDeriv2 1 3 u y) := by
        ext y; simp [F₁, stdBasisVec_def]
      simp only [Fin.zero_eta, Fin.sum_univ_four]
      rw [hF₀0, hF₁0]
      simp only [F₀, F₁, stdBasisVec_def, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        Pi.sub_apply, Pi.single_apply, smul_eq_mul]
      norm_num
      rw [hneg 0 1 3, hneg 0 1 2, hneg 1 1 3, hneg 1 1 2, hneg 2 1 3, hneg 3 1 2,
        hdet_deriv 1, hs_132, ← hs_130, ← hs_120]; ring
    · have hF₀1 : (fun y ↦ F₀ y lam 1) = fun y ↦ lam * coordDeriv2 0 2 u y := by
        ext y; simp [F₀, stdBasisVec_def]
      have hF₁1 : (fun y ↦ F₁ y lam 1) = fun y ↦ lam * coordDeriv2 0 3 u y := by
        ext y; simp [F₁, stdBasisVec_def]
      simp only [Fin.mk_one, Fin.sum_univ_four]
      rw [hF₀1, hF₁1]
      simp only [F₀, F₁, stdBasisVec_def, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        Pi.sub_apply, Pi.single_apply, smul_eq_mul]
      norm_num
      rw [hmul 0 0 3, hmul 0 0 2, hmul 1 0 3, hmul 1 0 2, hmul 2 0 3, hmul 3 0 2,
        hdet_deriv 0, hs_032, hs_130, hs_120]; ring
    · have hF₀2 : (fun y ↦ F₀ y lam 2) = fun _ ↦ (-1 : ℝ) := by ext y; simp [F₀, stdBasisVec_def]
      have hF₁2 : (fun y ↦ F₁ y lam 2) = fun _ ↦ (0 : ℝ) := by ext y; simp [F₁, stdBasisVec_def]
      simp [hF₀2, hF₁2, coordDeriv_const, stdBasisVec_def]
    · have hF₀3 : (fun y ↦ F₀ y lam 3) = fun _ ↦ (0 : ℝ) := by ext y; simp [F₀, stdBasisVec_def]
      have hF₁3 : (fun y ↦ F₁ y lam 3) = fun _ ↦ (-1 : ℝ) := by ext y; simp [F₁, stdBasisVec_def]
      simp [hF₀3, hF₁3, coordDeriv_const, stdBasisVec_def]
  · rfl

/-- For any `C^3` solution `u` of the first Plebański equation on an open set `U`, the Plebański
Lax generators commute (`[L_0(u), L_1(u)] = 0`) at every `(x, λ) ∈ U × ℝ`. -/
theorem lieBracket_plebanskiLaxPair_eq_zero_of_isPlebanskiSolutionOn {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hsol : IsPlebanskiSolutionOn U u) {x : Fin 4 → ℝ} (hx : x ∈ U) (lam : ℝ) :
    VectorField.lieBracket ℝ (plebanskiLaxPair u 0) (plebanskiLaxPair u 1) (x, lam) = 0 := by
  have hev : plebanskiDet u =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun y hy ↦ hsol y hy⟩
  rw [lieBracket_plebanskiLaxPair (hu.contDiffAt (hU.mem_nhds hx)) lam,
    coordDeriv_congr_nhds 0 hev, coordDeriv_congr_nhds 1 hev, coordDeriv_const, coordDeriv_const]
  simp

/-- Every `C^3` solution `u` of the first Plebański equation on an open set `U` is a Lax solution
on `U ×ˢ Set.univ`. -/
theorem isLaxSolutionOn_plebanski_of_isPlebanskiSolutionOn {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiffOn ℝ 3 u U)
    (hsol : IsPlebanskiSolutionOn U u) :
    IsLaxSolutionOn 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      plebanskiLaxOperator u (U ×ˢ Set.univ) := by
  rw [isLaxSolutionOn_def]
  have hdist : laxDistribution 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      plebanskiLaxOperator u =
      fun b ↦ Submodule.span ℝ (Set.range fun a ↦
        (plebanskiLaxPair u a b : TangentSpace 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) b)) := by
    ext b v; rw [laxDistribution_def]; simp only [plebanskiLaxOperator_pullbackBundleSection]; rfl
  rw [hdist]
  refine involutiveOn_of_two_frame_coords (hU.prod isOpen_univ)
    (fun a b hb ↦ (differentiableAt_plebanskiLaxPair
      (hu.contDiffAt (hU.mem_nhds hb.1)) a b.2).differentiableWithinAt)
    (fun b hb ↦ ?_) (c₀ := fun _ ↦ -1) (c₁ := fun _ ↦ -1)
    (differentiableOn_const (-1)) (differentiableOn_const (-1))
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun ⟨_, _⟩ _ ↦ by simp [stdBasisVec_def]) (fun ⟨_, _⟩ _ ↦ by simp [stdBasisVec_def])
    (fun ⟨_, _⟩ _ ↦ by simp [stdBasisVec_def]) (fun ⟨_, _⟩ _ ↦ by simp [stdBasisVec_def])
  rw [lieBracket_plebanskiLaxPair_eq_zero_of_isPlebanskiSolutionOn hU hu hsol hb.1 b.2]
  exact Submodule.zero_mem _

/-- Every smooth (`C^∞`) solution `u` of the first Plebański equation on an open set `U` is a Lax
solution on `U ×ˢ Set.univ`. -/
theorem isLaxSolutionOn_plebanski_of_contDiffOn_infty {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u U)
    (hsol : IsPlebanskiSolutionOn U u) :
    IsLaxSolutionOn 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      plebanskiLaxOperator u (U ×ˢ Set.univ) :=
  isLaxSolutionOn_plebanski_of_isPlebanskiSolutionOn hU (hu.of_le (by simp)) hsol

/-- For a `C^3` function `u` at `x`, the Lie bracket `[L_0(u), L_1(u)](x, λ)` lies in
`span {L_0(u)(x, λ), L_1(u)(x, λ)}` for all `λ ∈ ℝ` if and only if both
`∂_1(plebanskiDet u)(x) = 0` and `∂_2(plebanskiDet u)(x) = 0`. -/
theorem lieBracket_plebanskiLaxPair_mem_span_iff {u : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hu : ContDiffAt ℝ 3 u x) :
    (∀ lam : ℝ, VectorField.lieBracket ℝ (plebanskiLaxPair u 0) (plebanskiLaxPair u 1) (x, lam) ∈
      Submodule.span ℝ (Set.range fun a ↦ plebanskiLaxPair u a (x, lam))) ↔
      coordDeriv 0 (plebanskiDet u) x = 0 ∧ coordDeriv 1 (plebanskiDet u) x = 0 := by
  constructor
  · intro h
    have h1 := h 1; rw [lieBracket_plebanskiLaxPair hu 1] at h1
    have hr : (Set.range fun a : Fin 2 ↦ plebanskiLaxPair u a (x, 1)) =
        {plebanskiLaxPair u 0 (x, 1), plebanskiLaxPair u 1 (x, 1)} := by
      ext z; simp [Fin.exists_fin_two, eq_comm]
    rw [hr, Submodule.mem_span_pair] at h1
    obtain ⟨c₀, c₁, hc⟩ := h1
    have hc₀ : c₀ = 0 := by
      have h2 := congr_arg (fun z : (Fin 4 → ℝ) × ℝ ↦ z.1 2) hc
      simp only [plebanskiLaxPair_zero_apply, plebanskiLaxPair_one_apply, stdBasisVec_def,
        Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul] at h2
      norm_num at h2; linarith
    have hc₁ : c₁ = 0 := by
      have h3 := congr_arg (fun z : (Fin 4 → ℝ) × ℝ ↦ z.1 3) hc
      simp only [plebanskiLaxPair_zero_apply, plebanskiLaxPair_one_apply, stdBasisVec_def,
        Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul] at h3
      norm_num at h3; linarith
    subst hc₀ hc₁
    have h0 := congr_arg (fun z : (Fin 4 → ℝ) × ℝ ↦ z.1 1) hc.symm
    have h0' := congr_arg (fun z : (Fin 4 → ℝ) × ℝ ↦ z.1 0) hc.symm
    simp only [zero_smul, add_zero, Prod.fst_zero, Pi.zero_apply, one_pow,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_def, Pi.single_apply] at h0 h0'
    norm_num at h0 h0'; exact ⟨h0, h0'⟩
  · rintro ⟨hd0, hd1⟩ lam
    rw [lieBracket_plebanskiLaxPair hu lam, hd0, hd1]
    simp only [zero_smul, sub_self, smul_zero]; exact Submodule.zero_mem _

end Plebanski

/-! ### Spectral eigenfunctions and twistor spectral slices -/

section SpectralEigenfunctions

/-- A function `ψ : (Fin 4 → ℝ) → ℝ` is a spectral eigenfunction on `U` for a Lax pair `L` at
spectral value `λ_star : (Fin 4 → ℝ) → ℝ` if both spatial operators `L_0|_{λ = λ_star}` and
`L_1|_{λ = λ_star}` annihilate `ψ` at every `x ∈ U`. -/
def IsSpectralEigenfunction (L : Fin 2 → ((Fin 4 → ℝ) × ℝ) → ((Fin 4 → ℝ) × ℝ))
    (lamStar : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) (ψ : (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ a : Fin 2, fderiv ℝ ψ x (L a (x, lamStar x)).1 = 0

theorem isSpectralEigenfunction_def (L : Fin 2 → ((Fin 4 → ℝ) × ℝ) → ((Fin 4 → ℝ) × ℝ))
    (lamStar : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) (ψ : (Fin 4 → ℝ) → ℝ) :
    IsSpectralEigenfunction L lamStar U ψ ↔
      ∀ x ∈ U, ∀ a : Fin 2, fderiv ℝ ψ x (L a (x, lamStar x)).1 = 0 := by rfl

@[simp] theorem isSpectralEigenfunction_iff (L : Fin 2 → ((Fin 4 → ℝ) × ℝ) → ((Fin 4 → ℝ) × ℝ))
    (lamStar : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) (ψ : (Fin 4 → ℝ) → ℝ) :
    IsSpectralEigenfunction L lamStar U ψ ↔
      ∀ x ∈ U, ∀ a : Fin 2, fderiv ℝ ψ x (L a (x, lamStar x)).1 = 0 := by rfl

/-- The spectral slice `T_{λ*} = { p ∈ Tw | λ_T(p) = λ* }` in a twistor space `Tw` equipped with
a spectral coordinate function `λ_T : Tw → ℝ`. -/
def twistorSpectralSlice {Tw : Type*} (lamT : Tw → ℝ) (lam₀ : ℝ) : Set Tw :=
  {p : Tw | lamT p = lam₀}

theorem twistorSpectralSlice_def {Tw : Type*} (lamT : Tw → ℝ) (lam₀ : ℝ) :
    twistorSpectralSlice lamT lam₀ = {p : Tw | lamT p = lam₀} := by rfl

@[simp] theorem mem_twistorSpectralSlice {Tw : Type*} (lamT : Tw → ℝ) (lam₀ : ℝ) (p : Tw) :
    p ∈ twistorSpectralSlice lamT lam₀ ↔ lamT p = lam₀ := by rfl

/-- Twistor surface characterization of spectral eigenfunctions: if `π_T(x, λ) = (I(x, λ), λ)`
projects `(Fin 4 → ℝ) × ℝ` to a twistor space `Tw × ℝ` with `ker(dπ_T) = span {L_0, L_1}` and
`(L_a(x, λ*)).2 = 0`, then `π_T(x, λ*) ∈ T_{λ*}`, every differentiable function `g : Tw × ℝ → ℝ`
pulls back via `ψ(x) := g(π_T(x, λ*))` to a spectral eigenfunction depending only on
`g|_{T_{λ*}}`, and conversely any differentiable spectral eigenfunction `ψ` satisfies
`ker(dπ_T) ≤ ker(d(ψ ∘ π_M))` along `λ = λ*`. -/
theorem twistorSpectralSlice_eigenfunction_characterization
    {Tw : Type*} [NormedAddCommGroup Tw] [NormedSpace ℝ Tw]
    {L : Fin 2 → ((Fin 4 → ℝ) × ℝ) → ((Fin 4 → ℝ) × ℝ)}
    {I : ((Fin 4 → ℝ) × ℝ) → Tw} {U : Set (Fin 4 → ℝ)} {lam₀ : ℝ}
    (hI : ∀ x ∈ U, DifferentiableAt ℝ I (x, lam₀))
    (hsnd : ∀ x ∈ U, ∀ a : Fin 2, (L a (x, lam₀)).2 = 0)
    (hker : ∀ x ∈ U,
      LinearMap.ker (fderiv ℝ (fun b : (Fin 4 → ℝ) × ℝ ↦ (I b, b.2)) (x, lam₀)).toLinearMap =
        Submodule.span ℝ (Set.range fun a ↦ L a (x, lam₀))) :
    (∀ x ∈ U, (I (x, lam₀), lam₀) ∈ twistorSpectralSlice Prod.snd lam₀) ∧
      (∀ g : Tw × ℝ → ℝ, (∀ x ∈ U, DifferentiableAt ℝ g (I (x, lam₀), lam₀)) →
        IsSpectralEigenfunction L (fun _ ↦ lam₀) U (fun x ↦ g (I (x, lam₀), lam₀))) ∧
      (∀ g₁ g₂ : Tw × ℝ → ℝ, Set.EqOn g₁ g₂ (twistorSpectralSlice Prod.snd lam₀) →
        Set.EqOn (fun x ↦ g₁ (I (x, lam₀), lam₀)) (fun x ↦ g₂ (I (x, lam₀), lam₀)) U) ∧
      (∀ ψ : (Fin 4 → ℝ) → ℝ, (∀ x ∈ U, DifferentiableAt ℝ ψ x) →
        IsSpectralEigenfunction L (fun _ ↦ lam₀) U ψ →
        ∀ x ∈ U,
          LinearMap.ker
            (fderiv ℝ (fun b : (Fin 4 → ℝ) × ℝ ↦ (I b, b.2)) (x, lam₀)).toLinearMap ≤
            LinearMap.ker
              (fderiv ℝ (fun b : (Fin 4 → ℝ) × ℝ ↦ ψ b.1) (x, lam₀)).toLinearMap) := by
  refine ⟨fun _ _ ↦ rfl, ?_, fun _ _ hgg _ _ ↦ hgg rfl, ?_⟩
  · intro g hg x hx a
    let π_T : ((Fin 4 → ℝ) × ℝ) → Tw × ℝ := fun b ↦ (I b, b.2)
    have hπ : DifferentiableAt ℝ π_T (x, lam₀) := (hI x hx).prodMk differentiableAt_snd
    have hinl : HasFDerivAt (fun y : Fin 4 → ℝ ↦ (y, lam₀))
        (ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const lam₀ x)
    have hcomp : HasFDerivAt (fun y : Fin 4 → ℝ ↦ g (π_T (y, lam₀)))
        ((fderiv ℝ g (π_T (x, lam₀))).comp
          ((fderiv ℝ π_T (x, lam₀)).comp (ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) ℝ))) x :=
      (hg x hx).hasFDerivAt.comp x (hπ.hasFDerivAt.comp x hinl)
    rw [hcomp.fderiv]
    have hL0 : fderiv ℝ π_T (x, lam₀) (L a (x, lam₀)) = 0 :=
      LinearMap.mem_ker.mp (by rw [hker x hx]; exact Submodule.subset_span ⟨a, rfl⟩)
    have hinl_eq : (ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) ℝ) (L a (x, lam₀)).1 = L a (x, lam₀) :=
      Prod.ext rfl (hsnd x hx a).symm
    simp only [ContinuousLinearMap.comp_apply, hinl_eq, hL0, map_zero]
  · intro ψ hψ heig x hx
    rw [hker x hx, Submodule.span_le]
    rintro v ⟨a, rfl⟩
    have hpb : HasFDerivAt (fun b : (Fin 4 → ℝ) × ℝ ↦ ψ b.1)
        ((fderiv ℝ ψ x).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)) (x, lam₀) :=
      (hψ x hx).hasFDerivAt.comp (x, lam₀)
        (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ).hasFDerivAt
    rw [SetLike.mem_coe, LinearMap.mem_ker, hpb.fderiv]
    exact heig x hx a

end SpectralEigenfunctions

/-! ### Global smooth solution and four-dimensional two-slice twistor realization -/

section QuadraticRealization

private theorem coordDeriv_plebanskiQuad_zero :
    coordDeriv 0 (fun x : Fin 4 → ℝ ↦ x 0 * x 2 + x 1 * x 3) = fun x ↦ x 2 := by
  ext x
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y i) x :=
    fun i ↦ (coordProj i).differentiableAt
  rw [coordDeriv_add 0 ((hd 0).fun_mul (hd 2)) ((hd 1).fun_mul (hd 3)),
    coordDeriv_mul 0 (hd 0) (hd 2), coordDeriv_mul 0 (hd 1) (hd 3)]
  simp [coordDeriv_id_apply, stdBasisVec_def]

private theorem coordDeriv_plebanskiQuad_one :
    coordDeriv 1 (fun x : Fin 4 → ℝ ↦ x 0 * x 2 + x 1 * x 3) = fun x ↦ x 3 := by
  ext x
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y i) x :=
    fun i ↦ (coordProj i).differentiableAt
  rw [coordDeriv_add 1 ((hd 0).fun_mul (hd 2)) ((hd 1).fun_mul (hd 3)),
    coordDeriv_mul 1 (hd 0) (hd 2), coordDeriv_mul 1 (hd 1) (hd 3)]
  simp [coordDeriv_id_apply, stdBasisVec_def]

private theorem plebanskiLaxPair_quad_zero (x : Fin 4 → ℝ) (lam : ℝ) :
    plebanskiLaxPair (fun y ↦ y 0 * y 2 + y 1 * y 3) 0 (x, lam) = (![0, lam, -1, 0], 0) := by
  rw [plebanskiLaxPair_zero_apply]
  congr 1
  ext i
  simp only [coordDeriv2_def, coordDeriv_plebanskiQuad_zero, coordDeriv_plebanskiQuad_one,
    coordDeriv_id_apply, stdBasisVec_def]
  fin_cases i <;> simp

private theorem plebanskiLaxPair_quad_one (x : Fin 4 → ℝ) (lam : ℝ) :
    plebanskiLaxPair (fun y ↦ y 0 * y 2 + y 1 * y 3) 1 (x, lam) = (![-lam, 0, 0, -1], 0) := by
  rw [plebanskiLaxPair_one_apply]
  congr 1
  ext i
  simp only [coordDeriv2_def, coordDeriv_plebanskiQuad_zero, coordDeriv_plebanskiQuad_one,
    coordDeriv_id_apply, stdBasisVec_def]
  fin_cases i <;> simp

/-- Smooth global non-vacuity witness for the first Plebański equation on `ℝ^4`, yielding a
global Lax solution on `(Fin 4 → ℝ) × ℝ`. -/
theorem exists_smooth_plebanski_solution :
    ∃ u : (Fin 4 → ℝ) → ℝ,
      ContDiff ℝ ∞ u ∧
        IsPlebanskiSolutionOn Set.univ u ∧
        IsLaxSolution 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ) plebanskiLaxOperator u := by
  let u : (Fin 4 → ℝ) → ℝ := fun x ↦ x 0 * x 2 + x 1 * x 3
  have hu : ContDiff ℝ ∞ u := by dsimp [u]; fun_prop
  have hsol : IsPlebanskiSolutionOn Set.univ u := by
    intro x _
    simp only [plebanskiDet_apply, coordDeriv2_def, u,
      coordDeriv_plebanskiQuad_zero, coordDeriv_plebanskiQuad_one,
      coordDeriv_id_apply, stdBasisVec_def]
    norm_num
  refine ⟨u, hu, hsol, ?_⟩
  rw [← isLaxSolutionOn_univ]
  have huniv : (Set.univ : Set ((Fin 4 → ℝ) × ℝ)) = Set.univ ×ˢ Set.univ := by ext; simp
  rw [huniv]
  exact isLaxSolutionOn_plebanski_of_contDiffOn_infty isOpen_univ hu.contDiffOn hsol

/-- Global twistor quotient map `π_T : (Fin 4 → ℝ) × ℝ → Fin 3 → ℝ` associated with the
quadratic Plebański solution `u(x) = x 0 * x 2 + x 1 * x 3`. -/
noncomputable def plebanskiQuadTwistorMap (b : (Fin 4 → ℝ) × ℝ) : Fin 3 → ℝ :=
  ![b.1 1 + b.2 * b.1 2, b.1 0 - b.2 * b.1 3, b.2]

theorem plebanskiQuadTwistorMap_def :
    plebanskiQuadTwistorMap = fun b : (Fin 4 → ℝ) × ℝ ↦
      ![b.1 1 + b.2 * b.1 2, b.1 0 - b.2 * b.1 3, b.2] := by
  rfl

@[simp] theorem plebanskiQuadTwistorMap_apply (b : (Fin 4 → ℝ) × ℝ) :
    plebanskiQuadTwistorMap b = ![b.1 1 + b.2 * b.1 2, b.1 0 - b.2 * b.1 3, b.2] := by
  rfl

private noncomputable def plebanskiQuadInducedCLE {Θ : Fin 2 → ℝ} (hΘ : Θ 0 ≠ Θ 1) :
    (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦
        ![x 1 + Θ 0 * x 2, x 0 - Θ 0 * x 3, x 1 + Θ 1 * x 2, x 0 - Θ 1 * x 3]
      invFun := fun y ↦
        ![(Θ 0 * y 3 - Θ 1 * y 1) / (Θ 0 - Θ 1),
          (Θ 0 * y 2 - Θ 1 * y 0) / (Θ 0 - Θ 1),
          (y 0 - y 2) / (Θ 0 - Θ 1),
          (y 3 - y 1) / (Θ 0 - Θ 1)]
      left_inv := fun x ↦ by
        have hne : Θ 0 - Θ 1 ≠ 0 := sub_ne_zero.2 hΘ
        ext i; fin_cases i <;> simp <;> field_simp [hne] <;> ring
      right_inv := fun y ↦ by
        have hne : Θ 0 - Θ 1 ≠ 0 := sub_ne_zero.2 hΘ
        ext i; fin_cases i <;> simp <;> field_simp [hne] <;> ring
      map_add' := fun x₁ x₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Global smooth linear coordinate diffeomorphism on `Fin 4 → ℝ` induced by two distinct
spectral slices `Θ 0 ≠ Θ 1` in the quadratic Plebański twistor space. -/
noncomputable def plebanskiQuadInducedDiffeomorph {Θ : Fin 2 → ℝ} (hΘ : Θ 0 ≠ Θ 1) :
    (Fin 4 → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℝ), 𝓘(ℝ, Fin 4 → ℝ)⟯ (Fin 4 → ℝ) :=
  (plebanskiQuadInducedCLE hΘ).toDiffeomorph

@[simp] theorem plebanskiQuadInducedDiffeomorph_apply {Θ : Fin 2 → ℝ} (hΘ : Θ 0 ≠ Θ 1)
    (x : Fin 4 → ℝ) :
    plebanskiQuadInducedDiffeomorph hΘ x =
      ![x 1 + Θ 0 * x 2, x 0 - Θ 0 * x 3, x 1 + Θ 1 * x 2, x 0 - Θ 1 * x 3] := by
  rfl

@[simp] theorem plebanskiQuadInducedDiffeomorph_symm_apply {Θ : Fin 2 → ℝ} (hΘ : Θ 0 ≠ Θ 1)
    (y : Fin 4 → ℝ) :
    (plebanskiQuadInducedDiffeomorph hΘ).symm y =
      ![(Θ 0 * y 3 - Θ 1 * y 1) / (Θ 0 - Θ 1),
        (Θ 0 * y 2 - Θ 1 * y 0) / (Θ 0 - Θ 1),
        (y 0 - y 2) / (Θ 0 - Θ 1),
        (y 3 - y 1) / (Θ 0 - Θ 1)] := by
  rfl

private theorem contMDiff_plebanskiQuadTwistorMap :
    ContMDiff 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ plebanskiQuadTwistorMap := by
  refine contMDiff_iff_contDiff.2 (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i
  · change ContDiff ℝ ∞ (fun b : (Fin 4 → ℝ) × ℝ ↦ b.1 1 + b.2 * b.1 2)
    fun_prop
  · change ContDiff ℝ ∞ (fun b : (Fin 4 → ℝ) × ℝ ↦ b.1 0 - b.2 * b.1 3)
    fun_prop
  · change ContDiff ℝ ∞ (fun b : (Fin 4 → ℝ) × ℝ ↦ b.2)
    fun_prop

private noncomputable def plebanskiQuadTwistorCLM (b : (Fin 4 → ℝ) × ℝ) :
    ((Fin 4 → ℝ) × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![
    ((coordProj (1 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)) +
      b.2 • ((coordProj (2 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)) +
      b.1 2 • (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ),
    ((coordProj (0 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)) -
      b.2 • ((coordProj (3 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)) -
      b.1 3 • (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ),
    ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ]

private theorem hasFDerivAt_plebanskiQuadTwistorMap (b : (Fin 4 → ℝ) × ℝ) :
    HasFDerivAt plebanskiQuadTwistorMap (plebanskiQuadTwistorCLM b) b := by
  refine hasFDerivAt_pi.2 fun i ↦ ?_
  have hsnd := (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ).hasFDerivAt (x := b)
  have hx0 := ((coordProj (0 : Fin 4)).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)).hasFDerivAt (x := b)
  have hx1 := ((coordProj (1 : Fin 4)).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)).hasFDerivAt (x := b)
  have hx2 := ((coordProj (2 : Fin 4)).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)).hasFDerivAt (x := b)
  have hx3 := ((coordProj (3 : Fin 4)).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)).hasFDerivAt (x := b)
  fin_cases i
  · refine (hx1.add (hsnd.mul hx2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨v, r⟩ ↦ ?_
    simp
    ring
  · refine (hx0.sub (hsnd.mul hx3)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨v, r⟩ ↦ ?_
    simp
    ring
  · exact hsnd

private theorem surjective_plebanskiQuadTwistorCLM (b : (Fin 4 → ℝ) × ℝ) :
    Function.Surjective (plebanskiQuadTwistorCLM b) := by
  intro w
  refine ⟨(![w 1 + b.1 3 * w 2, w 0 - b.1 2 * w 2, 0, 0], w 2), ?_⟩
  ext i
  fin_cases i <;> simp [plebanskiQuadTwistorCLM]

private theorem ker_plebanskiQuadTwistorMap_eq (b : (Fin 4 → ℝ) × ℝ) :
    LinearMap.ker
        (mfderiv 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ) plebanskiQuadTwistorMap b).toLinearMap =
      trivialLaxDistribution 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst plebanskiLaxOperator
        (fun x ↦ x 0 * x 2 + x 1 * x 3) b := by
  have hmf := (hasFDerivAt_plebanskiQuadTwistorMap b).hasMFDerivAt.mfderiv
  have hd : trivialLaxDistribution 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst plebanskiLaxOperator
      (fun x ↦ x 0 * x 2 + x 1 * x 3) b =
      Submodule.span ℝ (Set.range fun a : Fin 2 ↦
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) b).symm
          (plebanskiLaxPair (fun x ↦ x 0 * x 2 + x 1 * x 3) a b)) := by
    have hdef := laxDistribution_def 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      plebanskiLaxOperator (fun x ↦ x 0 * x 2 + x 1 * x 3) b
    refine hdef.trans (congr_arg (Submodule.span ℝ) (congr_arg Set.range (funext fun a ↦ ?_)))
    exact plebanskiLaxOperator_pullbackBundleSection a _ b
  rw [hd]
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.2 ?_)
  · let v' : (Fin 4 → ℝ) × ℝ := v
    have hv' : plebanskiQuadTwistorCLM b v' = 0 := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hmf] at hv
      exact hv
    have hv0 : v'.1 1 + b.2 * v'.1 2 + b.1 2 * v'.2 = 0 :=
      congrArg (fun q : Fin 3 → ℝ ↦ q 0) hv'
    have hv1 : v'.1 0 - b.2 * v'.1 3 - b.1 3 * v'.2 = 0 :=
      congrArg (fun q : Fin 3 → ℝ ↦ q 1) hv'
    have hv2 : v'.2 = 0 := congrArg (fun q : Fin 3 → ℝ ↦ q 2) hv'
    have hv0' : v'.1 1 = -(b.2 * v'.1 2) := by rw [hv2, mul_zero, add_zero] at hv0; linarith
    have hv1' : v'.1 0 = b.2 * v'.1 3 := by rw [hv2, mul_zero, sub_zero] at hv1; linarith
    change v' ∈ Submodule.span ℝ (Set.range fun a : Fin 2 ↦
      plebanskiLaxPair (fun x ↦ x 0 * x 2 + x 1 * x 3) a b)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![-v'.1 2, -v'.1 3], ?_⟩
    rw [Fin.sum_univ_two, plebanskiLaxPair_quad_zero, plebanskiLaxPair_quad_one]
    refine Prod.ext (funext fun i ↦ ?_) (by simp [hv2])
    fin_cases i <;> simp [hv0', hv1'] <;> ring
  · rintro _ ⟨a, rfl⟩
    change mfderiv 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ) plebanskiQuadTwistorMap b
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) b).symm
        (plebanskiLaxPair (fun x ↦ x 0 * x 2 + x 1 * x 3) a b)) = 0
    rw [hmf]
    change plebanskiQuadTwistorCLM b
      (plebanskiLaxPair (fun x ↦ x 0 * x 2 + x 1 * x 3) a b) = 0
    fin_cases a <;> dsimp
    · rw [plebanskiLaxPair_quad_zero]
      ext i; fin_cases i <;> simp [plebanskiQuadTwistorCLM]
    · rw [plebanskiLaxPair_quad_one]
      ext i; fin_cases i <;> simp [plebanskiQuadTwistorCLM]

/-- Global 4-dimensional realization of `IsTwistorQuotient` for the quadratic Plebański solution
`u(x) = x 0 * x 2 + x 1 * x 3` on `M = Fin 4 → ℝ`, `B = (Fin 4 → ℝ) × ℝ`, and
`Tw = Fin 3 → ℝ`. -/
theorem isTwistorQuotient_plebanskiQuad :
    IsTwistorQuotient 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      Prod.fst plebanskiQuadTwistorMap
      (trivialLaxDistribution 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst plebanskiLaxOperator
        (fun x ↦ x 0 * x 2 + x 1 * x 3)) where
  isSubmersion_base := by
    have hf : ContMDiff 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞
        (@Prod.fst (Fin 4 → ℝ) ℝ) :=
      contMDiff_iff_contDiff.2 contDiff_fst
    refine (hf.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun b w ↦ ?_).isSubmersion
    refine ⟨(show (Fin 4 → ℝ) × ℝ from (w, 0)), ?_⟩
    change mfderiv 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ) b _ = w
    rw [((ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ).hasFDerivAt (x := b)).hasMFDerivAt.mfderiv]
    rfl
  surjective_base x := ⟨(x, 0), rfl⟩
  fiber_rank_one := by
    rw [Module.finrank_prod, Module.finrank_self]
  isSubmersion_twistor := by
    refine (contMDiff_plebanskiQuadTwistorMap.isSubmersionOfComplement_of_surjective_mfderiv
      (by simp) fun b ↦ ?_).isSubmersion
    rw [(hasFDerivAt_plebanskiQuadTwistorMap b).hasMFDerivAt.mfderiv]
    exact surjective_plebanskiQuadTwistorCLM b
  surjective_twistor p := by
    refine ⟨(![p 1, p 0, 0, 0], p 2), ?_⟩
    ext i
    fin_cases i <;> simp
  ker_twistor_eq := ker_plebanskiQuadTwistorMap_eq
  fibers_disjoint b := by
    rw [← ker_plebanskiQuadTwistorMap_eq b, Disjoint]
    intro S hS₁ hS₂ v hv
    rw [Submodule.mem_bot]
    have hvM : mfderiv 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 4 → ℝ)
        (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ) b v = 0 := hS₁ hv
    have hvT : mfderiv 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        plebanskiQuadTwistorMap b v = 0 := hS₂ hv
    rw [((ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ).hasFDerivAt (x := b)).hasMFDerivAt.mfderiv]
      at hvM
    rw [(hasFDerivAt_plebanskiQuadTwistorMap b).hasMFDerivAt.mfderiv] at hvT
    let v' : (Fin 4 → ℝ) × ℝ := v
    have hv1 : v'.1 = 0 := hvM
    have hv2 : v'.2 = 0 := congrArg (fun f : Fin 3 → ℝ ↦ f 2) hvT
    exact Prod.ext hv1 hv2

/-- Global 4-dimensional realization of `IsTransversalSubmanifoldFamily` for any spectral slice
pair `Θ : Fin 2 → ℝ` in `Tw = Fin 3 → ℝ` with respect to `plebanskiQuadTwistorMap`. -/
theorem isTransversalSubmanifoldFamily_plebanskiQuadSlice (Θ : Fin 2 → ℝ) :
    IsTransversalSubmanifoldFamily 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      Prod.fst plebanskiQuadTwistorMap
      (fun l : Fin 2 ↦ twistorSpectralSlice (fun p : Fin 3 → ℝ ↦ p 2) (Θ l)) := by
  have hf : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : Fin 3 → ℝ ↦ p 2) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  have hreg (l : Fin 2) :
      TauCeti.IsRegularValue 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (fun p : Fin 3 → ℝ ↦ p 2) (Θ l) := by
    rw [TauCeti.isRegularValue_iff]
    intro p _
    rw [TauCeti.isRegularPoint_iff]
    intro r
    refine ⟨(show Fin 3 → ℝ from ![0, 0, r]), ?_⟩
    change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (coordProj (2 : Fin 3)) p _ = r
    rw [((coordProj (2 : Fin 3)).hasFDerivAt (x := p)).hasMFDerivAt.mfderiv]
    rfl
  have hslice_eq (l : Fin 2) :
      twistorSpectralSlice (fun p : Fin 3 → ℝ ↦ p 2) (Θ l) =
        (fun p : Fin 3 → ℝ ↦ p 2) ⁻¹' {Θ l} := by
    ext p
    simp
  refine
    { one_le_dim := by simp
      isCorankOneSubmanifold := fun l ↦ ?_
      unique_intersection := ?_
      transverse_at_intersection := ?_ }
  · rw [hslice_eq l]
    simpa only [Module.finrank_self] using
      Manifold.isEmbeddedSubmanifold_preimage_regularValue (I := 𝓘(ℝ, Fin 3 → ℝ))
        (J := 𝓘(ℝ, ℝ)) (r := ∞) (by simp) hf (ModelWithCorners.isInteriorPoint_iff.2 (by simp))
        (hreg l) (by simp)
  · intro γ hγ l
    rw [mem_twistorCurveFamily] at hγ
    obtain ⟨x, rfl⟩ := hγ
    refine ⟨plebanskiQuadTwistorMap (x, Θ l),
      ⟨(mem_twistorCurve Prod.fst plebanskiQuadTwistorMap x _).2 ⟨(x, Θ l), rfl, rfl⟩, rfl⟩, ?_⟩
    rintro p ⟨hpγ, hpT⟩
    obtain ⟨⟨x', μ⟩, hx', htw⟩ :=
      (mem_twistorCurve Prod.fst plebanskiQuadTwistorMap x p).1 hpγ
    have hx'' : x' = x := hx'
    subst hx'' htw
    rw [mem_twistorSpectralSlice] at hpT
    have hμ : μ = Θ l := by simpa using hpT
    rw [hμ]
  · intro b l hb
    rw [hslice_eq l] at hb ⊢
    rw [Manifold.submanifoldTangentSubspace_preimage_regularValue (I := 𝓘(ℝ, Fin 3 → ℝ))
        (J := 𝓘(ℝ, ℝ)) (r := ∞) (by simp) hf (ModelWithCorners.isInteriorPoint_iff.2 (by simp))
        (hreg l) hb,
      eq_top_iff]
    intro w _
    let p := plebanskiQuadTwistorMap b
    let w' : Fin 3 → ℝ := w
    let vB : TangentSpace 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) b := ((0 : Fin 4 → ℝ), w' 2)
    have hvB_ker : vB ∈ LinearMap.ker
        (mfderiv 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 4 → ℝ) Prod.fst b).toLinearMap := by
      change mfderiv 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 4 → ℝ)
        (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ) b vB = 0
      rw [((ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ).hasFDerivAt (x := b)).hasMFDerivAt.mfderiv]
      rfl
    let u₁ : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p :=
      mfderiv 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ) plebanskiQuadTwistorMap b vB
    have hu₁_mem : u₁ ∈ (LinearMap.ker
        (mfderiv 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 4 → ℝ) Prod.fst b).toLinearMap).map
        (mfderiv 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ) plebanskiQuadTwistorMap b).toLinearMap :=
      ⟨vB, hvB_ker, rfl⟩
    have hu₁_snd : (show Fin 3 → ℝ from u₁) 2 = w' 2 := by
      change (mfderiv 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ) plebanskiQuadTwistorMap b vB :
        Fin 3 → ℝ) 2 = w' 2
      rw [(hasFDerivAt_plebanskiQuadTwistorMap b).hasMFDerivAt.mfderiv]
      rfl
    have hw_sub : w - u₁ ∈ LinearMap.ker
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (fun q : Fin 3 → ℝ ↦ q 2) p).toLinearMap := by
      change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (coordProj (2 : Fin 3)) p (w - u₁) = 0
      rw [((coordProj (2 : Fin 3)).hasFDerivAt (x := p)).hasMFDerivAt.mfderiv]
      exact sub_eq_zero.2 hu₁_snd.symm
    rw [(add_sub_cancel u₁ w).symm]
    exact Submodule.add_mem_sup hu₁_mem hw_sub

private theorem injective_plebanskiQuadTwistorCurve :
    Function.Injective (twistorCurve Prod.fst plebanskiQuadTwistorMap) := by
  intro x y hxy
  have hpt (μ : ℝ) : plebanskiQuadTwistorMap (x, μ) = plebanskiQuadTwistorMap (y, μ) := by
    have hmem :
        plebanskiQuadTwistorMap (x, μ) ∈ twistorCurve Prod.fst plebanskiQuadTwistorMap y := by
      rw [← hxy]
      exact (mem_twistorCurve Prod.fst plebanskiQuadTwistorMap x _).2 ⟨(x, μ), rfl, rfl⟩
    obtain ⟨⟨y', μ'⟩, rfl, htw⟩ :=
      (mem_twistorCurve Prod.fst plebanskiQuadTwistorMap y _).1 hmem
    have hμ' : μ' = μ := congrArg (fun p : Fin 3 → ℝ ↦ p 2) htw
    subst hμ'
    exact htw.symm
  have h0 := hpt 0
  have h1 := hpt 1
  have hx0 : x 0 = y 0 := by simpa using congrArg (fun p : Fin 3 → ℝ ↦ p 1) h0
  have hx1 : x 1 = y 1 := by simpa using congrArg (fun p : Fin 3 → ℝ ↦ p 0) h0
  have hx2 : x 1 + x 2 = y 1 + y 2 := by simpa using congrArg (fun p : Fin 3 → ℝ ↦ p 0) h1
  have hx3 : x 0 - x 3 = y 0 - y 3 := by simpa using congrArg (fun p : Fin 3 → ℝ ↦ p 1) h1
  ext i
  fin_cases i <;> dsimp
  · exact hx0
  · exact hx1
  · linarith
  · linarith

/-- Global 4-dimensional realization of `IsInducedCoordinates` for the quadratic Plebański
solution `u(x) = x 0 * x 2 + x 1 * x 3` with two distinct spectral slices `Θ 0 ≠ Θ 1`. -/
theorem isInducedCoordinates_plebanskiQuad {Θ : Fin 2 → ℝ} (hΘ : Θ 0 ≠ Θ 1) :
    IsInducedCoordinates 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      𝓘(ℝ, Fin 4 → ℝ) Prod.fst plebanskiQuadTwistorMap
      (trivialLaxDistribution 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) Prod.fst plebanskiLaxOperator
        (fun x ↦ x 0 * x 2 + x 1 * x 3))
      (fun l : Fin 2 ↦ twistorSpectralSlice (fun p : Fin 3 → ℝ ↦ p 2) (Θ l))
      (fun _ p ↦ ![p 0, p 1]) ![(0, 0), (0, 1), (1, 0), (1, 1)] id
      (plebanskiQuadInducedDiffeomorph hΘ) := by
  let hT := isTransversalSubmanifoldFamily_plebanskiQuadSlice Θ
  refine
    { twistorQuotient := isTwistorQuotient_plebanskiQuad
      transversal := hT
      curve_injective := injective_plebanskiQuadTwistorCurve
      sel_injective := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      target_coord_injective := Function.injective_id
      contMDiff_target_coord := contMDiff_id
      coord_eq := fun x ↦ ?_ }
  ext i
  have hp (l : Fin 2) : plebanskiQuadTwistorMap (x, Θ l) = pointIntersection hT x l :=
    pointIntersection_eq_of_mem hT
      ((mem_twistorCurve Prod.fst plebanskiQuadTwistorMap x _).2 ⟨_, rfl, rfl⟩) rfl
  simp only [id_eq, inducedCoordMap_apply]
  fin_cases i
  · simp [← hp 0]
  · simp [← hp 0]
  · simp [← hp 1]
  · simp [← hp 1]

/-- Each coordinate component of `plebanskiQuadInducedDiffeomorph hΘ` is a spectral
eigenfunction of the quadratic Plebański Lax pair at spectral parameter `Θ 0` (for components
`0, 1`) or `Θ 1` (for components `2, 3`). -/
theorem isSpectralEigenfunction_plebanskiQuadInducedDiffeomorph {Θ : Fin 2 → ℝ} (hΘ : Θ 0 ≠ Θ 1) :
    IsSpectralEigenfunction (plebanskiLaxPair fun x ↦ x 0 * x 2 + x 1 * x 3)
        (fun _ ↦ Θ 0) Set.univ (fun x ↦ plebanskiQuadInducedDiffeomorph hΘ x 0) ∧
      IsSpectralEigenfunction (plebanskiLaxPair fun x ↦ x 0 * x 2 + x 1 * x 3)
        (fun _ ↦ Θ 0) Set.univ (fun x ↦ plebanskiQuadInducedDiffeomorph hΘ x 1) ∧
      IsSpectralEigenfunction (plebanskiLaxPair fun x ↦ x 0 * x 2 + x 1 * x 3)
        (fun _ ↦ Θ 1) Set.univ (fun x ↦ plebanskiQuadInducedDiffeomorph hΘ x 2) ∧
      IsSpectralEigenfunction (plebanskiLaxPair fun x ↦ x 0 * x 2 + x 1 * x 3)
        (fun _ ↦ Θ 1) Set.univ (fun x ↦ plebanskiQuadInducedDiffeomorph hΘ x 3) := by
  have heig_plus (μ : ℝ) :
      IsSpectralEigenfunction (plebanskiLaxPair fun x ↦ x 0 * x 2 + x 1 * x 3)
        (fun _ ↦ μ) Set.univ (fun x ↦ x 1 + μ * x 2) := by
    intro x _ a
    have hf : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 1 + μ * y 2)
        (coordProj (1 : Fin 4) + μ • coordProj (2 : Fin 4)) x :=
      (coordProj (1 : Fin 4)).hasFDerivAt.add ((coordProj (2 : Fin 4)).hasFDerivAt.const_smul μ)
    rw [hf.fderiv]
    fin_cases a <;> dsimp
    · rw [plebanskiLaxPair_quad_zero]; simp
    · rw [plebanskiLaxPair_quad_one]; simp
  have heig_minus (μ : ℝ) :
      IsSpectralEigenfunction (plebanskiLaxPair fun x ↦ x 0 * x 2 + x 1 * x 3)
        (fun _ ↦ μ) Set.univ (fun x ↦ x 0 - μ * x 3) := by
    intro x _ a
    have hf : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0 - μ * y 3)
        (coordProj (0 : Fin 4) - μ • coordProj (3 : Fin 4)) x :=
      (coordProj (0 : Fin 4)).hasFDerivAt.sub ((coordProj (3 : Fin 4)).hasFDerivAt.const_smul μ)
    rw [hf.fderiv]
    fin_cases a <;> dsimp
    · rw [plebanskiLaxPair_quad_zero]; simp
    · rw [plebanskiLaxPair_quad_one]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using heig_plus (Θ 0)
  · simpa using heig_minus (Θ 0)
  · simpa using heig_plus (Θ 1)
  · simpa using heig_minus (Θ 1)

end QuadraticRealization

end Papers.arxiv_2212_11013
