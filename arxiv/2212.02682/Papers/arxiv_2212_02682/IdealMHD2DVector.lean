module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Kailiang Wu, "A New Locally Divergence-Free Path-Conservative Central-Upwind Scheme
   for Ideal and Shallow Water Magnetohydrodynamics", arXiv:2212.02682,
   https://arxiv.org/abs/2212.02682, DOI: https://doi.org/10.1137/22m1539009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02682.IdealMHD2D
public import Papers.arxiv_2212_02682.IdealMHD3D

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Augmented Vector Ideal MHD PDE Equivalence and 3D Lifting

Formalization of the 10-component two-dimensional augmented ideal MHD vector PDE (`\label{2.9}`–
`\label{2.10}`), its $C^2$ equivalence with the planar 8-component Godunov–Powell ideal MHD
system, its embedding into the 3D Godunov–Powell ideal MHD
system (`IdealMHD3D.IsClassicalGodunovPowellMHD3D`), and nontrivial positive and negative solution
witnesses from Chertock, Kurganov, Redle, and Wu (`arXiv:2212.02682v1`) under standard Lean axioms.

## Main declarations

- `IsClassicalGodunovPowellIdealMHD2D`, `IsClassicalVectorIdealMHD`, `idealMHDAugmentedField`.
- `isClassicalVectorIdealMHD_iff_godunovPowell2D_and_augmented`,
  `isClassicalVectorIdealMHD_iff_godunovPowell2D`, `isClassicalGodunovPowellMHD3D_of_planar`.
- `exists_nontrivial_isClassicalVectorIdealMHD`,
  `exists_nonzero_AB_isClassicalVectorIdealMHD`,
  `not_isClassicalVectorIdealMHD_nonzero_pressure_grad`.

## Source correspondence

- `main.tex` lines 294–367 (`arXiv:2212.02682v1`):
  `\label{2.4}`, `\label{2.10}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02682

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace PaperLib.PDE TauCeti.PDE
open scoped ContDiff Matrix RealInnerProductSpace

section VectorEquivalence

private lemma vecPartialX_eq_fderiv {f : (ℝ × ℝ × ℝ) → ℝ} (hf : Differentiable ℝ f)
    (z : ℝ × ℝ × ℝ) : planarPartialX f z = fderiv ℝ f z (1, 0, 0) := by
  have hline : HasDerivAt (fun ξ : ℝ ↦ (ξ, z.2.1, z.2.2)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 (z.2.1, z.2.2))
  exact ((hf z).hasFDerivAt.comp_hasDerivAt z.1 hline).deriv

private lemma vecPartialY_eq_fderiv {f : (ℝ × ℝ × ℝ) → ℝ} (hf : Differentiable ℝ f)
    (z : ℝ × ℝ × ℝ) : planarPartialY f z = fderiv ℝ f z (0, 1, 0) := by
  have hline : HasDerivAt (fun η : ℝ ↦ (z.1, η, z.2.2)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) z.2.1 :=
    (hasDerivAt_const z.2.1 z.1).prodMk
      ((hasDerivAt_id z.2.1).prodMk (hasDerivAt_const z.2.1 z.2.2))
  exact ((hf z).hasFDerivAt.comp_hasDerivAt z.2.1 hline).deriv

private lemma vecPartialT_eq_fderiv {f : (ℝ × ℝ × ℝ) → ℝ} (hf : Differentiable ℝ f)
    (z : ℝ × ℝ × ℝ) : planarPartialT f z = fderiv ℝ f z (0, 0, 1) := by
  have hline : HasDerivAt (fun τ : ℝ ↦ (z.1, z.2.1, τ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) z.2.2 :=
    (hasDerivAt_const z.2.2 z.1).prodMk
      ((hasDerivAt_const z.2.2 z.2.1).prodMk (hasDerivAt_id z.2.2))
  exact ((hf z).hasFDerivAt.comp_hasDerivAt z.2.2 hline).deriv

private lemma vecPartial_pi {Φ : (ℝ × ℝ × ℝ) → (Fin 10 → ℝ)} (hΦ : Differentiable ℝ Φ)
    (z dir : ℝ × ℝ × ℝ) (i : Fin 10) :
    fderiv ℝ Φ z dir i = fderiv ℝ (fun q ↦ Φ q i) z dir := by
  rw [fderiv_apply (hΦ z) i]; rfl

private lemma vecPartial_diff {f : (ℝ × ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (v : ℝ × ℝ × ℝ) :
    Differentiable ℝ (fun z ↦ fderiv ℝ f z v) :=
  ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma forall_fin10 {P : Fin 10 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) : ∀ i, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

/-- Classical pointwise 2D Godunov–Powell ideal MHD system on
planar space-time `(x, y, t) : ℝ × ℝ × ℝ` for primitive fields `ρ, u, v, w, b1, b2, b3, p`. -/
def IsClassicalGodunovPowellIdealMHD2D (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) : Prop :=
  γ ≠ 1 ∧ Differentiable ℝ ρ ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
    Differentiable ℝ w ∧ Differentiable ℝ b1 ∧ Differentiable ℝ b2 ∧
    Differentiable ℝ b3 ∧ Differentiable ℝ p ∧ ∀ z : ℝ × ℝ × ℝ,
      let divB := planarPartialX b1 z + planarPartialY b2 z
      let bSq : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ b1 q ^ 2 + b2 q ^ 2 + b3 q ^ 2
      let ub : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ u q * b1 q + v q * b2 q + w q * b3 q
      let E : (ℝ × ℝ × ℝ) → ℝ := fun q ↦
        p q / (γ - 1) + (1 / 2) * ρ q * (u q ^ 2 + v q ^ 2 + w q ^ 2) + (1 / 2) * bSq q
      planarPartialT ρ z + planarPartialX (fun q ↦ ρ q * u q) z +
          planarPartialY (fun q ↦ ρ q * v q) z = 0 ∧
        planarPartialT (fun q ↦ ρ q * u q) z +
          planarPartialX (fun q ↦ ρ q * u q ^ 2 + p q + (1 / 2) * bSq q - b1 q ^ 2) z +
          planarPartialY (fun q ↦ ρ q * u q * v q - b1 q * b2 q) z = -b1 z * divB ∧
        planarPartialT (fun q ↦ ρ q * v q) z +
          planarPartialX (fun q ↦ ρ q * u q * v q - b1 q * b2 q) z +
          planarPartialY (fun q ↦ ρ q * v q ^ 2 + p q + (1 / 2) * bSq q - b2 q ^ 2) z =
          -b2 z * divB ∧
        planarPartialT (fun q ↦ ρ q * w q) z +
          planarPartialX (fun q ↦ ρ q * u q * w q - b1 q * b3 q) z +
          planarPartialY (fun q ↦ ρ q * v q * w q - b2 q * b3 q) z = -b3 z * divB ∧
        planarPartialT b1 z + planarPartialY (fun q ↦ v q * b1 q - u q * b2 q) z =
          -u z * divB ∧
        planarPartialT b2 z + planarPartialX (fun q ↦ u q * b2 q - v q * b1 q) z =
          -v z * divB ∧
        planarPartialT b3 z +
          planarPartialX (fun q ↦ u q * b3 q - w q * b1 q) z +
          planarPartialY (fun q ↦ v q * b3 q - w q * b2 q) z = -w z * divB ∧
        planarPartialT E z +
          planarPartialX (fun q ↦ (E q + p q + (1 / 2) * bSq q) * u q - ub q * b1 q) z +
          planarPartialY (fun q ↦ (E q + p q + (1 / 2) * bSq q) * v q - ub q * b2 q) z =
          -ub z * divB

theorem isClassicalGodunovPowellIdealMHD2D_def (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) :
    IsClassicalGodunovPowellIdealMHD2D γ ρ u v w b1 b2 b3 p =
      (γ ≠ 1 ∧ Differentiable ℝ ρ ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
        Differentiable ℝ w ∧ Differentiable ℝ b1 ∧ Differentiable ℝ b2 ∧
        Differentiable ℝ b3 ∧ Differentiable ℝ p ∧ ∀ z : ℝ × ℝ × ℝ,
          let divB := planarPartialX b1 z + planarPartialY b2 z
          let bSq : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ b1 q ^ 2 + b2 q ^ 2 + b3 q ^ 2
          let ub : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ u q * b1 q + v q * b2 q + w q * b3 q
          let E : (ℝ × ℝ × ℝ) → ℝ := fun q ↦
            p q / (γ - 1) + (1 / 2) * ρ q * (u q ^ 2 + v q ^ 2 + w q ^ 2) + (1 / 2) * bSq q
          planarPartialT ρ z + planarPartialX (fun q ↦ ρ q * u q) z +
              planarPartialY (fun q ↦ ρ q * v q) z = 0 ∧
            planarPartialT (fun q ↦ ρ q * u q) z +
              planarPartialX (fun q ↦ ρ q * u q ^ 2 + p q + (1 / 2) * bSq q - b1 q ^ 2) z +
              planarPartialY (fun q ↦ ρ q * u q * v q - b1 q * b2 q) z = -b1 z * divB ∧
            planarPartialT (fun q ↦ ρ q * v q) z +
              planarPartialX (fun q ↦ ρ q * u q * v q - b1 q * b2 q) z +
              planarPartialY (fun q ↦ ρ q * v q ^ 2 + p q + (1 / 2) * bSq q - b2 q ^ 2) z =
              -b2 z * divB ∧
            planarPartialT (fun q ↦ ρ q * w q) z +
              planarPartialX (fun q ↦ ρ q * u q * w q - b1 q * b3 q) z +
              planarPartialY (fun q ↦ ρ q * v q * w q - b2 q * b3 q) z = -b3 z * divB ∧
            planarPartialT b1 z + planarPartialY (fun q ↦ v q * b1 q - u q * b2 q) z =
              -u z * divB ∧
            planarPartialT b2 z + planarPartialX (fun q ↦ u q * b2 q - v q * b1 q) z =
              -v z * divB ∧
            planarPartialT b3 z +
              planarPartialX (fun q ↦ u q * b3 q - w q * b1 q) z +
              planarPartialY (fun q ↦ v q * b3 q - w q * b2 q) z = -w z * divB ∧
            planarPartialT E z +
              planarPartialX (fun q ↦ (E q + p q + (1 / 2) * bSq q) * u q - ub q * b1 q) z +
              planarPartialY (fun q ↦ (E q + p q + (1 / 2) * bSq q) * v q - ub q * b2 q) z =
              -ub z * divB) := rfl

@[simp, grind =]
theorem isClassicalGodunovPowellIdealMHD2D_iff (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) :
    IsClassicalGodunovPowellIdealMHD2D γ ρ u v w b1 b2 b3 p ↔
      γ ≠ 1 ∧ Differentiable ℝ ρ ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
        Differentiable ℝ w ∧ Differentiable ℝ b1 ∧ Differentiable ℝ b2 ∧
        Differentiable ℝ b3 ∧ Differentiable ℝ p ∧ ∀ z : ℝ × ℝ × ℝ,
          let divB := planarPartialX b1 z + planarPartialY b2 z
          let bSq : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ b1 q ^ 2 + b2 q ^ 2 + b3 q ^ 2
          let ub : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ u q * b1 q + v q * b2 q + w q * b3 q
          let E : (ℝ × ℝ × ℝ) → ℝ := fun q ↦
            p q / (γ - 1) + (1 / 2) * ρ q * (u q ^ 2 + v q ^ 2 + w q ^ 2) + (1 / 2) * bSq q
          planarPartialT ρ z + planarPartialX (fun q ↦ ρ q * u q) z +
              planarPartialY (fun q ↦ ρ q * v q) z = 0 ∧
            planarPartialT (fun q ↦ ρ q * u q) z +
              planarPartialX (fun q ↦ ρ q * u q ^ 2 + p q + (1 / 2) * bSq q - b1 q ^ 2) z +
              planarPartialY (fun q ↦ ρ q * u q * v q - b1 q * b2 q) z = -b1 z * divB ∧
            planarPartialT (fun q ↦ ρ q * v q) z +
              planarPartialX (fun q ↦ ρ q * u q * v q - b1 q * b2 q) z +
              planarPartialY (fun q ↦ ρ q * v q ^ 2 + p q + (1 / 2) * bSq q - b2 q ^ 2) z =
              -b2 z * divB ∧
            planarPartialT (fun q ↦ ρ q * w q) z +
              planarPartialX (fun q ↦ ρ q * u q * w q - b1 q * b3 q) z +
              planarPartialY (fun q ↦ ρ q * v q * w q - b2 q * b3 q) z = -b3 z * divB ∧
            planarPartialT b1 z + planarPartialY (fun q ↦ v q * b1 q - u q * b2 q) z =
              -u z * divB ∧
            planarPartialT b2 z + planarPartialX (fun q ↦ u q * b2 q - v q * b1 q) z =
              -v z * divB ∧
            planarPartialT b3 z +
              planarPartialX (fun q ↦ u q * b3 q - w q * b1 q) z +
              planarPartialY (fun q ↦ v q * b3 q - w q * b2 q) z = -w z * divB ∧
            planarPartialT E z +
              planarPartialX (fun q ↦ (E q + p q + (1 / 2) * bSq q) * u q - ub q * b1 q) z +
              planarPartialY (fun q ↦ (E q + p q + (1 / 2) * bSq q) * v q - ub q * b2 q) z =
              -ub z * divB := Iff.rfl

/-- Classical 10-component 2D augmented vector ideal MHD PDE (`\label{2.9}`–`\label{2.10}`) on
`(x, y, t) : ℝ × ℝ × ℝ`:
$\bm U_t + \bm F(\bm U)_x + \bm G(\bm U)_y = Q(\bm U)\bm U_x + R(\bm U)\bm U_y$. -/
def IsClassicalVectorIdealMHD (γ : ℝ) (U : (ℝ × ℝ × ℝ) → (Fin 10 → ℝ)) : Prop :=
  (∀ z, U z 0 ≠ 0) ∧ γ ≠ 1 ∧ Differentiable ℝ U ∧
    Differentiable ℝ (planarPartialY (fun r ↦ U r 1 / U r 0)) ∧
    Differentiable ℝ (planarPartialX (fun r ↦ U r 2 / U r 0)) ∧
    ∀ z : ℝ × ℝ × ℝ,
      fderiv ℝ U z (0, 0, 1) +
        fderiv ℝ (fun q ↦ idealMHDFluxX γ
          (planarPartialY (fun r ↦ U r 1 / U r 0) q) (U q)) z (1, 0, 0) +
        fderiv ℝ (fun q ↦ idealMHDFluxY γ
          (planarPartialX (fun r ↦ U r 2 / U r 0) q) (U q)) z (0, 1, 0) =
      idealMHDNonconsQ (U z) *ᵥ fderiv ℝ U z (1, 0, 0) +
        idealMHDNonconsR (U z) *ᵥ fderiv ℝ U z (0, 1, 0)

theorem isClassicalVectorIdealMHD_def (γ : ℝ) (U : (ℝ × ℝ × ℝ) → (Fin 10 → ℝ)) :
    IsClassicalVectorIdealMHD γ U =
      ((∀ z, U z 0 ≠ 0) ∧ γ ≠ 1 ∧ Differentiable ℝ U ∧
        Differentiable ℝ (planarPartialY (fun r ↦ U r 1 / U r 0)) ∧
        Differentiable ℝ (planarPartialX (fun r ↦ U r 2 / U r 0)) ∧
        ∀ z : ℝ × ℝ × ℝ,
          fderiv ℝ U z (0, 0, 1) +
            fderiv ℝ (fun q ↦ idealMHDFluxX γ
              (planarPartialY (fun r ↦ U r 1 / U r 0) q) (U q)) z (1, 0, 0) +
            fderiv ℝ (fun q ↦ idealMHDFluxY γ
              (planarPartialX (fun r ↦ U r 2 / U r 0) q) (U q)) z (0, 1, 0) =
          idealMHDNonconsQ (U z) *ᵥ fderiv ℝ U z (1, 0, 0) +
            idealMHDNonconsR (U z) *ᵥ fderiv ℝ U z (0, 1, 0)) := rfl

@[simp, grind =]
theorem isClassicalVectorIdealMHD_iff (γ : ℝ) (U : (ℝ × ℝ × ℝ) → (Fin 10 → ℝ)) :
    IsClassicalVectorIdealMHD γ U ↔
      (∀ z, U z 0 ≠ 0) ∧ γ ≠ 1 ∧ Differentiable ℝ U ∧
        Differentiable ℝ (planarPartialY (fun r ↦ U r 1 / U r 0)) ∧
        Differentiable ℝ (planarPartialX (fun r ↦ U r 2 / U r 0)) ∧
        ∀ z : ℝ × ℝ × ℝ,
          fderiv ℝ U z (0, 0, 1) +
            fderiv ℝ (fun q ↦ idealMHDFluxX γ
              (planarPartialY (fun r ↦ U r 1 / U r 0) q) (U q)) z (1, 0, 0) +
            fderiv ℝ (fun q ↦ idealMHDFluxY γ
              (planarPartialX (fun r ↦ U r 2 / U r 0) q) (U q)) z (0, 1, 0) =
          idealMHDNonconsQ (U z) *ᵥ fderiv ℝ U z (1, 0, 0) +
            idealMHDNonconsR (U z) *ᵥ fderiv ℝ U z (0, 1, 0) := Iff.rfl

/-- Canonical 10-component augmented conservative field
$\bm U = (\rho, \rho u, \rho v, \rho w, b_1, b_2, b_3, \mathcal{E}, (b_1)_x, (b_2)_y)$
constructed from primitive fields via `idealMHDOfPrim`. -/
def idealMHDAugmentedField (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) : Fin 10 → ℝ :=
  idealMHDOfPrim γ
    ![ρ z, u z, v z, w z, b1 z, b2 z, b3 z, p z, planarPartialX b1 z, planarPartialY b2 z]

theorem idealMHDAugmentedField_def (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) :
    idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z =
      idealMHDOfPrim γ
        ![ρ z, u z, v z, w z, b1 z, b2 z, b3 z, p z, planarPartialX b1 z, planarPartialY b2 z] :=
  rfl

@[simp, grind =] lemma idealMHDAugmentedField_zero (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) :
    idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 0 = ρ z := rfl
@[simp, grind =] lemma idealMHDAugmentedField_one (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) :
    idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 1 = ρ z * u z := rfl
@[simp, grind =] lemma idealMHDAugmentedField_two (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) :
    idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 2 = ρ z * v z := rfl
@[simp, grind =] lemma idealMHDAugmentedField_three (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) :
    idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 3 = ρ z * w z := rfl
@[simp, grind =] lemma idealMHDAugmentedField_four (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) :
    idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 4 = b1 z := rfl
@[simp, grind =] lemma idealMHDAugmentedField_five (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) :
    idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 5 = b2 z := rfl
@[simp, grind =] lemma idealMHDAugmentedField_six (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) :
    idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 6 = b3 z := rfl
@[simp, grind =] lemma idealMHDAugmentedField_seven (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) :
    idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 7 =
      p z / (γ - 1) + (1 / 2) * ρ z * (u z ^ 2 + v z ^ 2 + w z ^ 2) +
        (1 / 2) * (b1 z ^ 2 + b2 z ^ 2 + b3 z ^ 2) := rfl
@[simp, grind =] lemma idealMHDAugmentedField_eight (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) :
    idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 8 = planarPartialX b1 z := rfl
@[simp, grind =] lemma idealMHDAugmentedField_nine (γ : ℝ)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (z : ℝ × ℝ × ℝ) :
    idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 9 = planarPartialY b2 z := rfl

private lemma idealMHDAugmentedField_fluxX_eq {γ : ℝ} (hγ : γ ≠ 1)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (hρ : ∀ z, ρ z ≠ 0) :
    let U := idealMHDAugmentedField γ ρ u v w b1 b2 b3 p
    let bSq : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ b1 q ^ 2 + b2 q ^ 2 + b3 q ^ 2
    let ub : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ u q * b1 q + v q * b2 q + w q * b3 q
    let E : (ℝ × ℝ × ℝ) → ℝ := fun q ↦
      p q / (γ - 1) + (1 / 2) * ρ q * (u q ^ 2 + v q ^ 2 + w q ^ 2) + (1 / 2) * bSq q
    (fun q ↦ idealMHDFluxX γ (planarPartialY (fun r ↦ U r 1 / U r 0) q) (U q)) = fun q ↦
      ![ρ q * u q, ρ q * u q ^ 2 + p q + (1 / 2) * bSq q - b1 q ^ 2,
        ρ q * u q * v q - b1 q * b2 q, ρ q * u q * w q - b1 q * b3 q, 0,
        u q * b2 q - v q * b1 q, u q * b3 q - w q * b1 q,
        (E q + p q + (1 / 2) * bSq q) * u q - ub q * b1 q,
        u q * planarPartialX b1 q - b2 q * planarPartialY u q,
        u q * planarPartialY b2 q + b2 q * planarPartialY u q] := by
  intro U bSq ub E
  ext q i
  have h1 : (fun r ↦ idealMHDAugmentedField γ ρ u v w b1 b2 b3 p r 1 /
      idealMHDAugmentedField γ ρ u v w b1 b2 b3 p r 0) = u := by
    ext r; simp [mul_div_cancel_left₀ _ (hρ r)]
  have hp : idealMHDPressure γ (idealMHDAugmentedField γ ρ u v w b1 b2 b3 p q) = p q := by
    rw [idealMHDAugmentedField_def, idealMHDPressure_idealMHDOfPrim _ hγ]; rfl
  have hρq : ρ q ≠ 0 := hρ q
  rw [h1]
  dsimp only [U]
  fin_cases i
  · simp [idealMHDFluxX_zero]
  · dsimp only [bSq]
    simp [idealMHDFluxX_one, hp, mul_div_cancel_left₀ _ hρq]
  · simp [idealMHDFluxX_two, mul_div_cancel_left₀ _ hρq]
  · simp [idealMHDFluxX_three, mul_div_cancel_left₀ _ hρq]
  · rfl
  · simp [idealMHDFluxX_five, mul_div_cancel_left₀ _ hρq]
  · simp [idealMHDFluxX_six, mul_div_cancel_left₀ _ hρq]
  · change idealMHDFluxX γ (planarPartialY u q)
      (idealMHDAugmentedField γ ρ u v w b1 b2 b3 p q) 7 =
      (E q + p q + (1 / 2) * bSq q) * u q - ub q * b1 q
    rw [idealMHDFluxX_seven, hp]
    simp only [idealMHDAugmentedField_zero, idealMHDAugmentedField_one,
      idealMHDAugmentedField_two, idealMHDAugmentedField_three, idealMHDAugmentedField_four,
      idealMHDAugmentedField_five, idealMHDAugmentedField_six, idealMHDAugmentedField_seven,
      mul_div_cancel_left₀ _ hρq]
    dsimp only [E, bSq, ub]
  · simp [idealMHDFluxX_eight, mul_div_cancel_left₀ _ hρq]
  · simp [idealMHDFluxX_nine, mul_div_cancel_left₀ _ hρq]

private lemma idealMHDAugmentedField_fluxY_eq {γ : ℝ} (hγ : γ ≠ 1)
    (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ) (hρ : ∀ z, ρ z ≠ 0) :
    let U := idealMHDAugmentedField γ ρ u v w b1 b2 b3 p
    let bSq : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ b1 q ^ 2 + b2 q ^ 2 + b3 q ^ 2
    let ub : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ u q * b1 q + v q * b2 q + w q * b3 q
    let E : (ℝ × ℝ × ℝ) → ℝ := fun q ↦
      p q / (γ - 1) + (1 / 2) * ρ q * (u q ^ 2 + v q ^ 2 + w q ^ 2) + (1 / 2) * bSq q
    (fun q ↦ idealMHDFluxY γ (planarPartialX (fun r ↦ U r 2 / U r 0) q) (U q)) = fun q ↦
      ![ρ q * v q, ρ q * u q * v q - b1 q * b2 q,
        ρ q * v q ^ 2 + p q + (1 / 2) * bSq q - b2 q ^ 2,
        ρ q * v q * w q - b2 q * b3 q, v q * b1 q - u q * b2 q, 0,
        v q * b3 q - w q * b2 q,
        (E q + p q + (1 / 2) * bSq q) * v q - ub q * b2 q,
        v q * planarPartialX b1 q + b1 q * planarPartialX v q,
        v q * planarPartialY b2 q - b1 q * planarPartialX v q] := by
  intro U bSq ub E
  ext q i
  have h2 : (fun r ↦ idealMHDAugmentedField γ ρ u v w b1 b2 b3 p r 2 /
      idealMHDAugmentedField γ ρ u v w b1 b2 b3 p r 0) = v := by
    ext r; simp [mul_div_cancel_left₀ _ (hρ r)]
  have hp : idealMHDPressure γ (idealMHDAugmentedField γ ρ u v w b1 b2 b3 p q) = p q := by
    rw [idealMHDAugmentedField_def, idealMHDPressure_idealMHDOfPrim _ hγ]; rfl
  have hρq : ρ q ≠ 0 := hρ q
  rw [h2]
  dsimp only [U]
  fin_cases i
  · simp [idealMHDFluxY_zero]
  · simp [idealMHDFluxY_one, mul_div_cancel_left₀ _ hρq]
  · dsimp only [bSq]
    simp [idealMHDFluxY_two, hp, mul_div_cancel_left₀ _ hρq]
  · simp [idealMHDFluxY_three, mul_div_cancel_left₀ _ hρq]
  · simp [idealMHDFluxY_four, mul_div_cancel_left₀ _ hρq]
  · rfl
  · simp [idealMHDFluxY_six, mul_div_cancel_left₀ _ hρq]
  · change idealMHDFluxY γ (planarPartialX v q)
      (idealMHDAugmentedField γ ρ u v w b1 b2 b3 p q) 7 =
      (E q + p q + (1 / 2) * bSq q) * v q - ub q * b2 q
    rw [idealMHDFluxY_seven, hp]
    simp only [idealMHDAugmentedField_zero, idealMHDAugmentedField_one,
      idealMHDAugmentedField_two, idealMHDAugmentedField_three, idealMHDAugmentedField_four,
      idealMHDAugmentedField_five, idealMHDAugmentedField_six, idealMHDAugmentedField_seven,
      mul_div_cancel_left₀ _ hρq]
    dsimp only [E, bSq, ub]
  · simp [idealMHDFluxY_eight, mul_div_cancel_left₀ _ hρq]
  · simp [idealMHDFluxY_nine, mul_div_cancel_left₀ _ hρq]

/-- Exact equivalence between the 10-component augmented vector PDE (`\label{2.9}`–`\label{2.10}`)
for `idealMHDAugmentedField` and the 8-equation planar Godunov–Powell ideal MHD system plus the
two augmented `(A, B)` equations for $C^2$ positive-density fields with
$\gamma \ne 1$. -/
theorem isClassicalVectorIdealMHD_iff_godunovPowell2D_and_augmented {γ : ℝ} (hγ : γ ≠ 1)
    {ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hb1 : ContDiff ℝ 2 b1) (hb2 : ContDiff ℝ 2 b2) (hb3 : ContDiff ℝ 2 b3) (hp : ContDiff ℝ 2 p)
    (hρ_pos : ∀ z, 0 < ρ z) :
    IsClassicalVectorIdealMHD γ (idealMHDAugmentedField γ ρ u v w b1 b2 b3 p) ↔
      IsClassicalGodunovPowellIdealMHD2D γ ρ u v w b1 b2 b3 p ∧
        ∀ z : ℝ × ℝ × ℝ,
          planarPartialT (planarPartialX b1) z +
              planarPartialX (fun q ↦ u q * planarPartialX b1 q - b2 q * planarPartialY u q) z +
              planarPartialY (fun q ↦ v q * planarPartialX b1 q + b1 q * planarPartialX v q) z =
                0 ∧
            planarPartialT (planarPartialY b2) z +
              planarPartialX (fun q ↦ u q * planarPartialY b2 q + b2 q * planarPartialY u q) z +
              planarPartialY (fun q ↦ v q * planarPartialY b2 q - b1 q * planarPartialX v q) z =
                0 := by
  have hρd := hρ.differentiable (by norm_num)
  have hud := hu.differentiable (by norm_num)
  have hvd := hv.differentiable (by norm_num)
  have hwd := hw.differentiable (by norm_num)
  have hb1d := hb1.differentiable (by norm_num)
  have hb2d := hb2.differentiable (by norm_num)
  have hb3d := hb3.differentiable (by norm_num)
  have hpd := hp.differentiable (by norm_num)
  have hAx_eq : planarPartialX b1 = fun q ↦ fderiv ℝ b1 q (1, 0, 0) :=
    funext (vecPartialX_eq_fderiv hb1d)
  have hBy_eq : planarPartialY b2 = fun q ↦ fderiv ℝ b2 q (0, 1, 0) :=
    funext (vecPartialY_eq_fderiv hb2d)
  have huy_eq : planarPartialY u = fun q ↦ fderiv ℝ u q (0, 1, 0) :=
    funext (vecPartialY_eq_fderiv hud)
  have hvx_eq : planarPartialX v = fun q ↦ fderiv ℝ v q (1, 0, 0) :=
    funext (vecPartialX_eq_fderiv hvd)
  have hAd : Differentiable ℝ (planarPartialX b1) := by
    rw [hAx_eq]; exact vecPartial_diff hb1 (1, 0, 0)
  have hBd : Differentiable ℝ (planarPartialY b2) := by
    rw [hBy_eq]; exact vecPartial_diff hb2 (0, 1, 0)
  have huyd : Differentiable ℝ (planarPartialY u) := by
    rw [huy_eq]; exact vecPartial_diff hu (0, 1, 0)
  have hvxd : Differentiable ℝ (planarPartialX v) := by
    rw [hvx_eq]; exact vecPartial_diff hv (1, 0, 0)
  let U := idealMHDAugmentedField γ ρ u v w b1 b2 b3 p
  let bSq : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ b1 q ^ 2 + b2 q ^ 2 + b3 q ^ 2
  let ub : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ u q * b1 q + v q * b2 q + w q * b3 q
  let E : (ℝ × ℝ × ℝ) → ℝ := fun q ↦
    p q / (γ - 1) + (1 / 2) * ρ q * (u q ^ 2 + v q ^ 2 + w q ^ 2) + (1 / 2) * bSq q
  have hbSqd : Differentiable ℝ bSq := ((hb1d.pow 2).add (hb2d.pow 2)).add (hb3d.pow 2)
  have hubd : Differentiable ℝ ub :=
    ((hud.mul hb1d).add (hvd.mul hb2d)).add (hwd.mul hb3d)
  have hEp : Differentiable ℝ (fun q ↦ p q / (γ - 1)) := by
    simpa [div_eq_mul_inv] using hpd.mul_const (γ - 1)⁻¹
  have hEd : Differentiable ℝ E :=
    (hEp.add (((hρd.const_mul (1 / 2)).mul
      (((hud.pow 2).add (hvd.pow 2)).add (hwd.pow 2))))).add (hbSqd.const_mul (1 / 2))
  have hU_diff : Differentiable ℝ U := fun z ↦ differentiableAt_pi.2 fun i ↦ by
    fin_cases i
    · exact hρd z
    · exact (hρd z).mul (hud z)
    · exact (hρd z).mul (hvd z)
    · exact (hρd z).mul (hwd z)
    · exact hb1d z
    · exact hb2d z
    · exact hb3d z
    · exact hEd z
    · exact hAd z
    · exact hBd z
  have hvelU : (fun r ↦ U r 1 / U r 0) = u := by
    ext r; simp [U, mul_div_cancel_left₀ _ (hρ_pos r).ne']
  have hvelV : (fun r ↦ U r 2 / U r 0) = v := by
    ext r; simp [U, mul_div_cancel_left₀ _ (hρ_pos r).ne']
  have hFX_eq := idealMHDAugmentedField_fluxX_eq hγ ρ u v w b1 b2 b3 p (fun z ↦ (hρ_pos z).ne')
  have hFY_eq := idealMHDAugmentedField_fluxY_eq hγ ρ u v w b1 b2 b3 p (fun z ↦ (hρ_pos z).ne')
  have hFX_diff : Differentiable ℝ
      (fun q ↦ idealMHDFluxX γ (planarPartialY (fun r ↦ U r 1 / U r 0) q) (U q)) := by
    rw [hFX_eq]; intro z; refine differentiableAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact (hρd z).mul (hud z)
    · exact ((((hρd z).mul ((hud z).pow 2)).add (hpd z)).add ((hbSqd z).const_mul _)).sub
        ((hb1d z).pow 2)
    · exact (((hρd z).mul (hud z)).mul (hvd z)).sub ((hb1d z).mul (hb2d z))
    · exact (((hρd z).mul (hud z)).mul (hwd z)).sub ((hb1d z).mul (hb3d z))
    · exact differentiableAt_const 0
    · exact ((hud z).mul (hb2d z)).sub ((hvd z).mul (hb1d z))
    · exact ((hud z).mul (hb3d z)).sub ((hwd z).mul (hb1d z))
    · exact ((((hEd z).add (hpd z)).add ((hbSqd z).const_mul _)).mul (hud z)).sub
        ((hubd z).mul (hb1d z))
    · exact ((hud z).mul (hAd z)).sub ((hb2d z).mul (huyd z))
    · exact ((hud z).mul (hBd z)).add ((hb2d z).mul (huyd z))
  have hFY_diff : Differentiable ℝ
      (fun q ↦ idealMHDFluxY γ (planarPartialX (fun r ↦ U r 2 / U r 0) q) (U q)) := by
    rw [hFY_eq]; intro z; refine differentiableAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact (hρd z).mul (hvd z)
    · exact (((hρd z).mul (hud z)).mul (hvd z)).sub ((hb1d z).mul (hb2d z))
    · exact ((((hρd z).mul ((hvd z).pow 2)).add (hpd z)).add ((hbSqd z).const_mul _)).sub
        ((hb2d z).pow 2)
    · exact (((hρd z).mul (hvd z)).mul (hwd z)).sub ((hb2d z).mul (hb3d z))
    · exact ((hvd z).mul (hb1d z)).sub ((hud z).mul (hb2d z))
    · exact differentiableAt_const 0
    · exact ((hvd z).mul (hb3d z)).sub ((hwd z).mul (hb2d z))
    · exact ((((hEd z).add (hpd z)).add ((hbSqd z).const_mul _)).mul (hvd z)).sub
        ((hubd z).mul (hb2d z))
    · exact ((hvd z).mul (hAd z)).add ((hb1d z).mul (hvxd z))
    · exact ((hvd z).mul (hBd z)).sub ((hb1d z).mul (hvxd z))
  have hFX_i : ∀ i, (fun q ↦ idealMHDFluxX γ
      (planarPartialY (fun r ↦ U r 1 / U r 0) q) (U q) i) = fun q ↦
      ![ρ q * u q, ρ q * u q ^ 2 + p q + (1 / 2) * bSq q - b1 q ^ 2,
        ρ q * u q * v q - b1 q * b2 q, ρ q * u q * w q - b1 q * b3 q, 0,
        u q * b2 q - v q * b1 q, u q * b3 q - w q * b1 q,
        (E q + p q + (1 / 2) * bSq q) * u q - ub q * b1 q,
        u q * planarPartialX b1 q - b2 q * planarPartialY u q,
        u q * planarPartialY b2 q + b2 q * planarPartialY u q] i :=
    fun i ↦ by ext q; exact congr_fun (congr_fun hFX_eq q) i
  have hFY_i : ∀ i, (fun q ↦ idealMHDFluxY γ
      (planarPartialX (fun r ↦ U r 2 / U r 0) q) (U q) i) = fun q ↦
      ![ρ q * v q, ρ q * u q * v q - b1 q * b2 q,
        ρ q * v q ^ 2 + p q + (1 / 2) * bSq q - b2 q ^ 2,
        ρ q * v q * w q - b2 q * b3 q, v q * b1 q - u q * b2 q, 0,
        v q * b3 q - w q * b2 q,
        (E q + p q + (1 / 2) * bSq q) * v q - ub q * b2 q,
        v q * planarPartialX b1 q + b1 q * planarPartialX v q,
        v q * planarPartialY b2 q - b1 q * planarPartialX v q] i :=
    fun i ↦ by ext q; exact congr_fun (congr_fun hFY_eq q) i
  have hU_i : ∀ i : Fin 10, Differentiable ℝ (fun q ↦ U q i) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) i).differentiable.comp hU_diff
  have hFX_id : ∀ i : Fin 10, Differentiable ℝ (fun q ↦
      idealMHDFluxX γ (planarPartialY (fun r ↦ U r 1 / U r 0) q) (U q) i) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) i).differentiable.comp hFX_diff
  have hFY_id : ∀ i : Fin 10, Differentiable ℝ (fun q ↦
      idealMHDFluxY γ (planarPartialX (fun r ↦ U r 2 / U r 0) q) (U q) i) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) i).differentiable.comp hFY_diff
  rw [isClassicalVectorIdealMHD_iff, isClassicalGodunovPowellIdealMHD2D_iff]
  constructor
  · rintro ⟨_, _, _, _, _, hvec⟩
    refine ⟨⟨hγ, hρd, hud, hvd, hwd, hb1d, hb2d, hb3d, hpd, fun z ↦ ?_⟩, fun z ↦ ?_⟩
    · have hz : fderiv ℝ U z (0, 0, 1) +
          fderiv ℝ (fun q ↦ idealMHDFluxX γ
            (planarPartialY (fun r ↦ U r 1 / U r 0) q) (U q)) z (1, 0, 0) +
          fderiv ℝ (fun q ↦ idealMHDFluxY γ
            (planarPartialX (fun r ↦ U r 2 / U r 0) q) (U q)) z (0, 1, 0) =
          idealMHDNonconsQ (U z) *ᵥ fderiv ℝ U z (1, 0, 0) +
            idealMHDNonconsR (U z) *ᵥ fderiv ℝ U z (0, 1, 0) := hvec z
      have h0 := congr_fun hz 0; have h1 := congr_fun hz 1; have h2 := congr_fun hz 2
      have h3 := congr_fun hz 3; have h4 := congr_fun hz 4; have h5 := congr_fun hz 5
      have h6 := congr_fun hz 6; have h7 := congr_fun hz 7
      simp only [Pi.add_apply, vecPartial_pi hU_diff, vecPartial_pi hFX_diff,
        vecPartial_pi hFY_diff] at h0 h1 h2 h3 h4 h5 h6 h7
      rw [← vecPartialT_eq_fderiv (hU_i _), ← vecPartialX_eq_fderiv (hFX_id _),
        ← vecPartialY_eq_fderiv (hFY_id _)] at h0 h1 h2 h3 h4 h5 h6 h7
      rw [hFX_i, hFY_i] at h0 h1 h2 h3 h4 h5 h6 h7
      have hρz : ρ z ≠ 0 := (hρ_pos z).ne'
      have hz0 : U z 0 = ρ z := rfl
      have hz1 : U z 1 = ρ z * u z := rfl
      have hz2 : U z 2 = ρ z * v z := rfl
      have hz3 : U z 3 = ρ z * w z := rfl
      have hz4 : U z 4 = b1 z := rfl
      have hz5 : U z 5 = b2 z := rfl
      have hz6 : U z 6 = b3 z := rfl
      simp only [idealMHDNonconsQ_mulVec_apply, idealMHDNonconsR_mulVec_apply,
        idealMHDNonconsQ_apply, idealMHDNonconsR_apply, ↓reduceIte, Matrix.cons_val,
        vecPartial_pi hU_diff, ← vecPartialX_eq_fderiv (hU_i 4), ← vecPartialY_eq_fderiv (hU_i 5),
        hz0, hz1, hz2, hz3, hz4, hz5, hz6, mul_div_cancel_left₀ _ hρz, zero_mul, add_zero]
        at h0 h1 h2 h3 h4 h5 h6 h7
      have hU0 : (fun q ↦ U q 0) = ρ := rfl
      have hU1 : (fun q ↦ U q 1) = fun q ↦ ρ q * u q := rfl
      have hU2 : (fun q ↦ U q 2) = fun q ↦ ρ q * v q := rfl
      have hU3 : (fun q ↦ U q 3) = fun q ↦ ρ q * w q := rfl
      have hU4 : (fun q ↦ U q 4) = b1 := rfl
      have hU5 : (fun q ↦ U q 5) = b2 := rfl
      have hU6 : (fun q ↦ U q 6) = b3 := rfl
      have hU7 : (fun q ↦ U q 7) = E := rfl
      rw [hU0] at h0; rw [hU1, hU4, hU5] at h1; rw [hU2, hU4, hU5] at h2
      rw [hU3, hU4, hU5] at h3; rw [hU4, hU5] at h4 h5; rw [hU6, hU4, hU5] at h6
      rw [hU7, hU4, hU5] at h7
      have hf4 : planarPartialX (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) z = 0 := by
        simp [planarPartialX_def]
      have hf5 : planarPartialY (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) z = 0 := by
        simp [planarPartialY_def]
      rw [hf4, add_zero] at h4; rw [hf5, add_zero] at h5
      refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · have hz : fderiv ℝ U z (0, 0, 1) +
          fderiv ℝ (fun q ↦ idealMHDFluxX γ
            (planarPartialY (fun r ↦ U r 1 / U r 0) q) (U q)) z (1, 0, 0) +
          fderiv ℝ (fun q ↦ idealMHDFluxY γ
            (planarPartialX (fun r ↦ U r 2 / U r 0) q) (U q)) z (0, 1, 0) =
          idealMHDNonconsQ (U z) *ᵥ fderiv ℝ U z (1, 0, 0) +
            idealMHDNonconsR (U z) *ᵥ fderiv ℝ U z (0, 1, 0) := hvec z
      have h8 := congr_fun hz 8; have h9 := congr_fun hz 9
      simp only [Pi.add_apply, vecPartial_pi hU_diff, vecPartial_pi hFX_diff,
        vecPartial_pi hFY_diff, idealMHDNonconsQ_mulVec_eight, idealMHDNonconsR_mulVec_eight,
        idealMHDNonconsQ_mulVec_nine, idealMHDNonconsR_mulVec_nine, add_zero] at h8 h9
      rw [← vecPartialT_eq_fderiv (hU_i 8), ← vecPartialX_eq_fderiv (hFX_id 8),
        ← vecPartialY_eq_fderiv (hFY_id 8)] at h8
      rw [← vecPartialT_eq_fderiv (hU_i 9), ← vecPartialX_eq_fderiv (hFX_id 9),
        ← vecPartialY_eq_fderiv (hFY_id 9)] at h9
      rw [hFX_i, hFY_i] at h8 h9
      exact ⟨by simpa [U] using h8, by simpa [U] using h9⟩
  · rintro ⟨⟨_, _, _, _, _, _, _, _, _, hgp⟩, haug⟩
    have hdu : Differentiable ℝ (planarPartialY (fun r ↦
        idealMHDAugmentedField γ ρ u v w b1 b2 b3 p r 1 /
        idealMHDAugmentedField γ ρ u v w b1 b2 b3 p r 0)) := by
      change Differentiable ℝ (planarPartialY (fun r ↦ U r 1 / U r 0))
      rw [hvelU]; exact huyd
    have hdv : Differentiable ℝ (planarPartialX (fun r ↦
        idealMHDAugmentedField γ ρ u v w b1 b2 b3 p r 2 /
        idealMHDAugmentedField γ ρ u v w b1 b2 b3 p r 0)) := by
      change Differentiable ℝ (planarPartialX (fun r ↦ U r 2 / U r 0))
      rw [hvelV]; exact hvxd
    refine ⟨fun z ↦ (hρ_pos z).ne', hγ, hU_diff, hdu, hdv, fun z ↦ ?_⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hgp z
    obtain ⟨h8, h9⟩ := haug z
    change fderiv ℝ U z (0, 0, 1) +
        fderiv ℝ (fun q ↦ idealMHDFluxX γ
          (planarPartialY (fun r ↦ U r 1 / U r 0) q) (U q)) z (1, 0, 0) +
        fderiv ℝ (fun q ↦ idealMHDFluxY γ
          (planarPartialX (fun r ↦ U r 2 / U r 0) q) (U q)) z (0, 1, 0) =
      idealMHDNonconsQ (U z) *ᵥ fderiv ℝ U z (1, 0, 0) +
        idealMHDNonconsR (U z) *ᵥ fderiv ℝ U z (0, 1, 0)
    refine funext fun i ↦ ?_
    simp only [Pi.add_apply, vecPartial_pi hU_diff, vecPartial_pi hFX_diff,
      vecPartial_pi hFY_diff]
    rw [← vecPartialT_eq_fderiv (hU_i _), ← vecPartialX_eq_fderiv (hFX_id _),
      ← vecPartialY_eq_fderiv (hFY_id _)]
    have hρz : ρ z ≠ 0 := (hρ_pos z).ne'
    have hz0 : U z 0 = ρ z := rfl
    have hz1 : U z 1 = ρ z * u z := rfl
    have hz2 : U z 2 = ρ z * v z := rfl
    have hz3 : U z 3 = ρ z * w z := rfl
    have hz4 : U z 4 = b1 z := rfl
    have hz5 : U z 5 = b2 z := rfl
    have hz6 : U z 6 = b3 z := rfl
    have hx4 : fderiv ℝ U z (1, 0, 0) 4 = planarPartialX b1 z := by
      rw [vecPartial_pi hU_diff, ← vecPartialX_eq_fderiv (hU_i 4)]; rfl
    have hy5 : fderiv ℝ U z (0, 1, 0) 5 = planarPartialY b2 z := by
      rw [vecPartial_pi hU_diff, ← vecPartialY_eq_fderiv (hU_i 5)]; rfl
    revert i
    refine forall_fin10 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hFX_i, hFY_i]; simpa [U] using h0
    · rw [hFX_i, hFY_i]
      simp only [idealMHDNonconsQ_mulVec_apply, idealMHDNonconsR_mulVec_apply,
        idealMHDNonconsQ_apply, idealMHDNonconsR_apply, ↓reduceIte, hx4, hy5, hz4,
        Matrix.cons_val]
      change planarPartialT (fun q ↦ ρ q * u q) z + _ + _ = _
      linarith
    · rw [hFX_i, hFY_i]
      simp only [idealMHDNonconsQ_mulVec_apply, idealMHDNonconsR_mulVec_apply,
        idealMHDNonconsQ_apply, idealMHDNonconsR_apply, ↓reduceIte, hx4, hy5, hz5,
        Matrix.cons_val]
      change planarPartialT (fun q ↦ ρ q * v q) z + _ + _ = _
      linarith
    · rw [hFX_i, hFY_i]
      simp only [idealMHDNonconsQ_mulVec_apply, idealMHDNonconsR_mulVec_apply,
        idealMHDNonconsQ_apply, idealMHDNonconsR_apply, ↓reduceIte, hx4, hy5, hz6,
        Matrix.cons_val]
      change planarPartialT (fun q ↦ ρ q * w q) z + _ + _ = _
      linarith
    · rw [hFX_i, hFY_i]
      simp only [idealMHDNonconsQ_mulVec_apply, idealMHDNonconsR_mulVec_apply,
        idealMHDNonconsQ_apply, idealMHDNonconsR_apply, ↓reduceIte, hx4, hy5,
        hz0, hz1, mul_div_cancel_left₀ _ hρz, Matrix.cons_val,
        show planarPartialX (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) z = 0 by simp [planarPartialX_def]]
      change planarPartialT b1 z + 0 + _ = _
      linarith
    · rw [hFX_i, hFY_i]
      simp only [idealMHDNonconsQ_mulVec_apply, idealMHDNonconsR_mulVec_apply,
        idealMHDNonconsQ_apply, idealMHDNonconsR_apply, ↓reduceIte, hx4, hy5,
        hz0, hz2, mul_div_cancel_left₀ _ hρz, Matrix.cons_val,
        show planarPartialY (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) z = 0 by simp [planarPartialY_def]]
      change planarPartialT b2 z + _ + 0 = _
      linarith
    · rw [hFX_i, hFY_i]
      simp only [idealMHDNonconsQ_mulVec_apply, idealMHDNonconsR_mulVec_apply,
        idealMHDNonconsQ_apply, idealMHDNonconsR_apply, ↓reduceIte, hx4, hy5,
        hz0, hz3, mul_div_cancel_left₀ _ hρz, Matrix.cons_val]
      change planarPartialT b3 z + _ + _ = _
      linarith
    · rw [hFX_i, hFY_i]
      simp only [idealMHDNonconsQ_mulVec_apply, idealMHDNonconsR_mulVec_apply,
        idealMHDNonconsQ_apply, idealMHDNonconsR_apply, ↓reduceIte, hx4, hy5,
        hz0, hz1, hz2, hz3, hz4, hz5, hz6, mul_div_cancel_left₀ _ hρz, Matrix.cons_val]
      change planarPartialT E z + _ + _ = _
      linarith
    · rw [hFX_i, hFY_i]
      simp only [idealMHDNonconsQ_mulVec_eight, idealMHDNonconsR_mulVec_eight, add_zero]
      simpa [U] using h8
    · rw [hFX_i, hFY_i]
      simp only [idealMHDNonconsQ_mulVec_nine, idealMHDNonconsR_mulVec_nine, add_zero]
      simpa [U] using h9

/-- For $C^2$ positive-density fields with $\gamma \ne 1$, the 10-component augmented vector PDE
(`\label{2.9}`–`\label{2.10}`) holds for `idealMHDAugmentedField` if and only if the 2D
Godunov–Powell ideal MHD system holds. -/
theorem isClassicalVectorIdealMHD_iff_godunovPowell2D {γ : ℝ} (hγ : γ ≠ 1)
    {ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hb1 : ContDiff ℝ 2 b1) (hb2 : ContDiff ℝ 2 b2) (hb3 : ContDiff ℝ 2 b3) (hp : ContDiff ℝ 2 p)
    (hρ_pos : ∀ z, 0 < ρ z) :
    IsClassicalVectorIdealMHD γ (idealMHDAugmentedField γ ρ u v w b1 b2 b3 p) ↔
      IsClassicalGodunovPowellIdealMHD2D γ ρ u v w b1 b2 b3 p := by
  rw [isClassicalVectorIdealMHD_iff_godunovPowell2D_and_augmented hγ hρ hu hv hw hb1 hb2 hb3 hp
    hρ_pos]
  refine ⟨fun h ↦ h.1, fun hgp ↦ ⟨hgp, fun z ↦ ?_⟩⟩
  have hgp1 : ∀ q, planarPartialT b1 q + planarPartialY (fun r ↦ v r * b1 r - u r * b2 r) q =
      -u q * (planarPartialX b1 q + planarPartialY b2 q) := fun q ↦
    (hgp.2.2.2.2.2.2.2.2.2 q).2.2.2.2.1
  have hgp2 : ∀ q, planarPartialT b2 q + planarPartialX (fun r ↦ u r * b2 r - v r * b1 r) q =
      -v q * (planarPartialX b1 q + planarPartialY b2 q) := fun q ↦
    (hgp.2.2.2.2.2.2.2.2.2 q).2.2.2.2.2.1
  exact ⟨augmented_induction_A_eq_zero hu hv hb1 hb2 hgp1 z,
    augmented_induction_B_eq_zero hu hv hb1 hb2 hgp2 z⟩

end VectorEquivalence

section PlanarTo3DLifting

private def planarProj : Spacetime3 →L[ℝ] (ℝ × ℝ × ℝ) where
  toFun z := (z.1 0, z.1 1, z.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  cont := by
    have h0 : Continuous (fun z : Spacetime3 ↦ z.1 0) :=
      (proj 0 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst
    have h1 : Continuous (fun z : Spacetime3 ↦ z.1 1) :=
      (proj 1 : Vec3 →L[ℝ] ℝ).continuous.comp continuous_fst
    exact h0.prodMk (h1.prodMk continuous_snd)

private lemma planarProj_apply (z : Spacetime3) : planarProj z = (z.1 0, z.1 1, z.2) := rfl

private lemma deriv_time_comp_planarProj {f : (ℝ × ℝ × ℝ) → ℝ} (hf : Differentiable ℝ f)
    (x : Vec3) (t : ℝ) :
    deriv (fun s ↦ f (planarProj (x, s))) t = planarPartialT f (x 0, x 1, t) := by
  have hline : HasDerivAt (fun s : ℝ ↦ ((x 0, x 1, s) : ℝ × ℝ × ℝ)) (0, 0, 1) t :=
    (hasDerivAt_const t (x 0)).prodMk ((hasDerivAt_const t (x 1)).prodMk (hasDerivAt_id t))
  have hd := ((hf (x 0, x 1, t)).hasFDerivAt.comp_hasDerivAt t hline).deriv
  rw [vecPartialT_eq_fderiv hf]
  exact hd

private lemma fderiv_space_comp_planarProj {f : (ℝ × ℝ × ℝ) → ℝ} (hf : Differentiable ℝ f)
    (x : Vec3) (t : ℝ) (i : Fin 3) :
    fderiv ℝ (fun y : Vec3 ↦ f (planarProj (y, t))) x (single i 1) =
      match i with
      | 0 => planarPartialX f (x 0, x 1, t)
      | 1 => planarPartialY f (x 0, x 1, t)
      | 2 => 0 := by
  let L : Vec3 →L[ℝ] (ℝ × ℝ × ℝ) :=
    ((proj 0 : Vec3 →L[ℝ] ℝ).prod ((proj 1 : Vec3 →L[ℝ] ℝ).prod 0))
  have hfn : (fun y : Vec3 ↦ f (planarProj (y, t))) =
      f ∘ fun y ↦ L y + (0, 0, t) := by
    ext y
    exact congrArg f (by rw [planarProj_apply]; ext <;> simp [L])
  have hL : HasFDerivAt (fun y ↦ L y + (0, 0, t)) L x :=
    (L.hasFDerivAt).add_const (0, 0, t)
  have hd := ((hf (L x + (0, 0, t))).hasFDerivAt.comp x hL).fderiv
  have hpt : L x + (0, 0, t) = (x 0, x 1, t) := by ext <;> simp [L]
  rw [hfn, hd, ContinuousLinearMap.comp_apply, hpt]
  fin_cases i
  · rw [vecPartialX_eq_fderiv hf]; simp [L]
  · rw [vecPartialY_eq_fderiv hf]; simp [L]
  · change (fderiv ℝ f (x.ofLp 0, x.ofLp 1, t)) (L (single (2 : Fin 3) 1)) = 0
    have hL2 : L (single (2 : Fin 3) 1) = 0 := by ext <;> simp [L]
    rw [hL2, map_zero]

private lemma spatialDiv_planar_vec {fx fy fz : (ℝ × ℝ × ℝ) → ℝ}
    (hfx : Differentiable ℝ fx) (hfy : Differentiable ℝ fy) (hfz : Differentiable ℝ fz)
    (x : Vec3) (t : ℝ) :
    spatialDiv (fun y : Vec3 ↦ WithLp.toLp 2
        ![fx (planarProj (y, t)), fy (planarProj (y, t)), fz (planarProj (y, t))]) x =
      planarPartialX fx (x 0, x 1, t) + planarPartialY fy (x 0, x 1, t) := by
  rw [spatialDiv_apply, Fin.sum_univ_three]
  have h0 : (fun y : Vec3 ↦ WithLp.toLp 2
      ![fx (planarProj (y, t)), fy (planarProj (y, t)), fz (planarProj (y, t))] 0) =
      fun y ↦ fx (planarProj (y, t)) := rfl
  have h1 : (fun y : Vec3 ↦ WithLp.toLp 2
      ![fx (planarProj (y, t)), fy (planarProj (y, t)), fz (planarProj (y, t))] 1) =
      fun y ↦ fy (planarProj (y, t)) := rfl
  have h2 : (fun y : Vec3 ↦ WithLp.toLp 2
      ![fx (planarProj (y, t)), fy (planarProj (y, t)), fz (planarProj (y, t))] 2) =
      fun y ↦ fz (planarProj (y, t)) := rfl
  rw [h0, h1, h2, fderiv_space_comp_planarProj hfx x t 0, fderiv_space_comp_planarProj hfy x t 1,
    fderiv_space_comp_planarProj hfz x t 2, add_zero]

private lemma vecCurl_planar_vec {fx fy fz : (ℝ × ℝ × ℝ) → ℝ}
    (hfx : Differentiable ℝ fx) (hfy : Differentiable ℝ fy) (hfz : Differentiable ℝ fz)
    (x : Vec3) (t : ℝ) :
    vecCurl (fun y : Vec3 ↦ WithLp.toLp 2
        ![fx (planarProj (y, t)), fy (planarProj (y, t)), fz (planarProj (y, t))]) x =
      WithLp.toLp 2 ![planarPartialY fz (x 0, x 1, t), -planarPartialX fz (x 0, x 1, t),
        planarPartialX fy (x 0, x 1, t) - planarPartialY fx (x 0, x 1, t)] := by
  ext m
  rw [vecCurl_apply]
  fin_cases m
  · change fderiv ℝ (fun y ↦ fz (planarProj (y, t))) x (single 1 1) -
        fderiv ℝ (fun y ↦ fy (planarProj (y, t))) x (single 2 1) = _
    rw [fderiv_space_comp_planarProj hfz x t 1, fderiv_space_comp_planarProj hfy x t 2, sub_zero]
    rfl
  · change fderiv ℝ (fun y ↦ fx (planarProj (y, t))) x (single 2 1) -
        fderiv ℝ (fun y ↦ fz (planarProj (y, t))) x (single 0 1) = _
    rw [fderiv_space_comp_planarProj hfx x t 2, fderiv_space_comp_planarProj hfz x t 0, zero_sub]
    rfl
  · change fderiv ℝ (fun y ↦ fy (planarProj (y, t))) x (single 0 1) -
        fderiv ℝ (fun y ↦ fx (planarProj (y, t))) x (single 1 1) = _
    rw [fderiv_space_comp_planarProj hfy x t 0, fderiv_space_comp_planarProj hfx x t 1]
    rfl

/-- Any classical solution `(ρ, u, v, w, b1, b2, b3, p)` of the 2D planar Godunov–Powell ideal
MHD system lifts via `(x, t) ↦ (x 0, x 1, t)` to a $z$-independent classical solution of the 3D
Godunov–Powell ideal MHD system `IsClassicalGodunovPowellMHD3D`. -/
theorem isClassicalGodunovPowellMHD3D_of_planar {γ : ℝ}
    {ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ}
    (h2d : IsClassicalGodunovPowellIdealMHD2D γ ρ u v w b1 b2 b3 p) :
    let bSq : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ b1 q ^ 2 + b2 q ^ 2 + b3 q ^ 2
    let E : (ℝ × ℝ × ℝ) → ℝ := fun q ↦
      p q / (γ - 1) + (1 / 2) * ρ q * (u q ^ 2 + v q ^ 2 + w q ^ 2) + (1 / 2) * bSq q
    let ρ3 : Spacetime3 → ℝ := fun z ↦ ρ (z.1 0, z.1 1, z.2)
    let p3 : Spacetime3 → ℝ := fun z ↦ p (z.1 0, z.1 1, z.2)
    let E3 : Spacetime3 → ℝ := fun z ↦ E (z.1 0, z.1 1, z.2)
    let u3 : Spacetime3 → Vec3 := fun z ↦
      WithLp.toLp 2 ![u (z.1 0, z.1 1, z.2), v (z.1 0, z.1 1, z.2), w (z.1 0, z.1 1, z.2)]
    let b3Vec : Spacetime3 → Vec3 := fun z ↦
      WithLp.toLp 2 ![b1 (z.1 0, z.1 1, z.2), b2 (z.1 0, z.1 1, z.2), b3 (z.1 0, z.1 1, z.2)]
    IsClassicalGodunovPowellMHD3D γ ρ3 p3 E3 u3 b3Vec := by
  rcases h2d with ⟨hγ, hρd, hud, hvd, hwd, hb1d, hb2d, hb3d, hpd, hpde⟩
  let bSq : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ b1 q ^ 2 + b2 q ^ 2 + b3 q ^ 2
  let ub : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ u q * b1 q + v q * b2 q + w q * b3 q
  let E : (ℝ × ℝ × ℝ) → ℝ := fun q ↦
    p q / (γ - 1) + (1 / 2) * ρ q * (u q ^ 2 + v q ^ 2 + w q ^ 2) + (1 / 2) * bSq q
  have hbSqd : Differentiable ℝ bSq := ((hb1d.pow 2).add (hb2d.pow 2)).add (hb3d.pow 2)
  have hubd : Differentiable ℝ ub := ((hud.mul hb1d).add (hvd.mul hb2d)).add (hwd.mul hb3d)
  have hEp : Differentiable ℝ (fun q ↦ p q / (γ - 1)) := by
    simpa [div_eq_mul_inv] using hpd.mul_const (γ - 1)⁻¹
  have hEd : Differentiable ℝ E :=
    (hEp.add ((hρd.const_mul _).mul
      (((hud.pow 2).add (hvd.pow 2)).add (hwd.pow 2)))).add (hbSqd.const_mul _)
  let ρ3 : Spacetime3 → ℝ := fun z ↦ ρ (planarProj z)
  let p3 : Spacetime3 → ℝ := fun z ↦ p (planarProj z)
  let E3 : Spacetime3 → ℝ := fun z ↦ E (planarProj z)
  let u3 : Spacetime3 → Vec3 := fun z ↦
    WithLp.toLp 2 ![u (planarProj z), v (planarProj z), w (planarProj z)]
  let b3Vec : Spacetime3 → Vec3 := fun z ↦
    WithLp.toLp 2 ![b1 (planarProj z), b2 (planarProj z), b3 (planarProj z)]
  have hρ3 : Differentiable ℝ ρ3 := hρd.comp planarProj.differentiable
  have hp3 : Differentiable ℝ p3 := hpd.comp planarProj.differentiable
  have hE3 : Differentiable ℝ E3 := hEd.comp planarProj.differentiable
  have hu3 : Differentiable ℝ u3 :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.differentiable.comp
      (differentiable_pi.2 fun i ↦ by
        fin_cases i
        · exact hud.comp planarProj.differentiable
        · exact hvd.comp planarProj.differentiable
        · exact hwd.comp planarProj.differentiable)
  have hb3Vec : Differentiable ℝ b3Vec :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.differentiable.comp
      (differentiable_pi.2 fun i ↦ by
        fin_cases i
        · exact hb1d.comp planarProj.differentiable
        · exact hb2d.comp planarProj.differentiable
        · exact hb3d.comp planarProj.differentiable)
  change IsClassicalGodunovPowellMHD3D γ ρ3 p3 E3 u3 b3Vec
  rw [isClassicalGodunovPowellMHD3D_iff]
  refine ⟨hγ, hρ3, hp3, hE3, hu3, hb3Vec, fun z ↦ ?_⟩
  obtain ⟨hmass, hmx, hmy, hmz, hb1eq, hb2eq, hb3eq, heeq⟩ := hpde (z.1 0, z.1 1, z.2)
  have hnorm_u : ‖u3 z‖ ^ 2 =
      u (z.1 0, z.1 1, z.2) ^ 2 + v (z.1 0, z.1 1, z.2) ^ 2 + w (z.1 0, z.1 1, z.2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [u3, planarProj_apply, Real.norm_eq_abs, sq_abs]
  have hnorm_b : ‖b3Vec z‖ ^ 2 = bSq (z.1 0, z.1 1, z.2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [b3Vec, planarProj_apply, bSq, Real.norm_eq_abs, sq_abs]
  have hinner_ub : ⟪u3 z, b3Vec z⟫_ℝ = ub (z.1 0, z.1 1, z.2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [u3, b3Vec, planarProj_apply, ub]; ring
  have hdiv_b : spatialDiv (fun y ↦ b3Vec (y, z.2)) z.1 =
      planarPartialX b1 (z.1 0, z.1 1, z.2) + planarPartialY b2 (z.1 0, z.1 1, z.2) :=
    spatialDiv_planar_vec hb1d hb2d hb3d z.1 z.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [idealMHDEnergy3D_def, hnorm_u, hnorm_b]
    dsimp [E3, E, bSq, ρ3, p3]
    rw [planarProj_apply]
    ring
  · have hm_eq : (fun y : Vec3 ↦ ρ3 (y, z.2) • u3 (y, z.2)) = fun y ↦ WithLp.toLp 2
        ![(fun q ↦ ρ q * u q) (planarProj (y, z.2)),
          (fun q ↦ ρ q * v q) (planarProj (y, z.2)),
          (fun q ↦ ρ q * w q) (planarProj (y, z.2))] := by
      ext y i; fin_cases i <;> rfl
    rw [hm_eq, deriv_time_comp_planarProj hρd z.1 z.2,
      spatialDiv_planar_vec (fx := fun q ↦ ρ q * u q) (fy := fun q ↦ ρ q * v q)
        (fz := fun q ↦ ρ q * w q) (hρd.mul hud) (hρd.mul hvd) (hρd.mul hwd) z.1 z.2,
      ← add_assoc]
    exact hmass
  · have hdt_i : ∀ i : Fin 3, deriv (fun s ↦ ρ3 (z.1, s) • u3 (z.1, s)) z.2 i =
        match i with
        | 0 => planarPartialT (fun q ↦ ρ q * u q) (z.1 0, z.1 1, z.2)
        | 1 => planarPartialT (fun q ↦ ρ q * v q) (z.1 0, z.1 1, z.2)
        | 2 => planarPartialT (fun q ↦ ρ q * w q) (z.1 0, z.1 1, z.2) := fun i ↦ by
      have hcd : Differentiable ℝ (fun s ↦ ρ3 (z.1, s) • u3 (z.1, s)) := fun s ↦
        (hρ3.comp ((differentiable_const z.1).prodMk differentiable_id) s).smul
          (hu3.comp ((differentiable_const z.1).prodMk differentiable_id) s)
      have hp_eq : deriv (fun s ↦ ρ3 (z.1, s) • u3 (z.1, s)) z.2 i =
          deriv (fun s ↦ (ρ3 (z.1, s) • u3 (z.1, s)) i) z.2 :=
        ((proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt z.2 (hcd z.2).hasDerivAt).deriv.symm
      rw [hp_eq]
      fin_cases i
      · exact deriv_time_comp_planarProj (hρd.mul hud) z.1 z.2
      · exact deriv_time_comp_planarProj (hρd.mul hvd) z.1 z.2
      · exact deriv_time_comp_planarProj (hρd.mul hwd) z.1 z.2
    ext i
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, hdt_i, hdiv_b]
    revert i
    refine forall_fin3 ?_ ?_ ?_
    · have hrow : (fun y : Vec3 ↦ idealMHDMomFluxRow3D (ρ3 (y, z.2)) (p3 (y, z.2))
          (u3 (y, z.2)) (b3Vec (y, z.2)) 0) = fun y ↦ WithLp.toLp 2
          ![(fun q ↦ ρ q * u q ^ 2 + p q + (1 / 2) * bSq q - b1 q ^ 2) (planarProj (y, z.2)),
            (fun q ↦ ρ q * u q * v q - b1 q * b2 q) (planarProj (y, z.2)),
            (fun q ↦ ρ q * u q * w q - b1 q * b3 q) (planarProj (y, z.2))] := by
        ext y j
        rw [idealMHDMomFluxRow3D_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        fin_cases j <;> simp [ρ3, p3, u3, b3Vec, bSq, planarProj_apply, Real.norm_eq_abs, sq_abs]
          ; ring
      rw [hrow, spatialDiv_planar_vec
        (fx := fun q ↦ ρ q * u q ^ 2 + p q + (1 / 2) * bSq q - b1 q ^ 2)
        (fy := fun q ↦ ρ q * u q * v q - b1 q * b2 q)
        (fz := fun q ↦ ρ q * u q * w q - b1 q * b3 q)
        ((((hρd.mul (hud.pow 2)).add hpd).add (hbSqd.const_mul _)).sub (hb1d.pow 2))
        (((hρd.mul hud).mul hvd).sub (hb1d.mul hb2d))
        (((hρd.mul hud).mul hwd).sub (hb1d.mul hb3d)) z.1 z.2, ← add_assoc,
        mul_comm (planarPartialX b1 _ + _)]
      simpa [b3Vec, planarProj_apply, bSq, neg_mul] using hmx
    · have hrow : (fun y : Vec3 ↦ idealMHDMomFluxRow3D (ρ3 (y, z.2)) (p3 (y, z.2))
          (u3 (y, z.2)) (b3Vec (y, z.2)) 1) = fun y ↦ WithLp.toLp 2
          ![(fun q ↦ ρ q * u q * v q - b1 q * b2 q) (planarProj (y, z.2)),
            (fun q ↦ ρ q * v q ^ 2 + p q + (1 / 2) * bSq q - b2 q ^ 2) (planarProj (y, z.2)),
            (fun q ↦ ρ q * v q * w q - b2 q * b3 q) (planarProj (y, z.2))] := by
        ext y j
        rw [idealMHDMomFluxRow3D_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        fin_cases j <;> simp [ρ3, p3, u3, b3Vec, bSq, planarProj_apply, Real.norm_eq_abs, sq_abs]
          <;> ring
      rw [hrow, spatialDiv_planar_vec
        (fx := fun q ↦ ρ q * u q * v q - b1 q * b2 q)
        (fy := fun q ↦ ρ q * v q ^ 2 + p q + (1 / 2) * bSq q - b2 q ^ 2)
        (fz := fun q ↦ ρ q * v q * w q - b2 q * b3 q)
        (((hρd.mul hud).mul hvd).sub (hb1d.mul hb2d))
        ((((hρd.mul (hvd.pow 2)).add hpd).add (hbSqd.const_mul _)).sub (hb2d.pow 2))
        (((hρd.mul hvd).mul hwd).sub (hb2d.mul hb3d)) z.1 z.2, ← add_assoc,
        mul_comm (planarPartialX b1 _ + _)]
      simpa [b3Vec, planarProj_apply, bSq, neg_mul] using hmy
    · have hrow : (fun y : Vec3 ↦ idealMHDMomFluxRow3D (ρ3 (y, z.2)) (p3 (y, z.2))
          (u3 (y, z.2)) (b3Vec (y, z.2)) 2) = fun y ↦ WithLp.toLp 2
          ![(fun q ↦ ρ q * u q * w q - b1 q * b3 q) (planarProj (y, z.2)),
            (fun q ↦ ρ q * v q * w q - b2 q * b3 q) (planarProj (y, z.2)),
            (fun q ↦ ρ q * w q ^ 2 + p q + (1 / 2) * bSq q - b3 q ^ 2)
              (planarProj (y, z.2))] := by
        ext y j
        rw [idealMHDMomFluxRow3D_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        fin_cases j <;> simp [ρ3, p3, u3, b3Vec, bSq, planarProj_apply, Real.norm_eq_abs, sq_abs]
          <;> ring
      rw [hrow, spatialDiv_planar_vec
        (fx := fun q ↦ ρ q * u q * w q - b1 q * b3 q)
        (fy := fun q ↦ ρ q * v q * w q - b2 q * b3 q)
        (fz := fun q ↦ ρ q * w q ^ 2 + p q + (1 / 2) * bSq q - b3 q ^ 2)
        (((hρd.mul hud).mul hwd).sub (hb1d.mul hb3d))
        (((hρd.mul hvd).mul hwd).sub (hb2d.mul hb3d))
        ((((hρd.mul (hwd.pow 2)).add hpd).add (hbSqd.const_mul _)).sub (hb3d.pow 2)) z.1 z.2,
        ← add_assoc, mul_comm (planarPartialX b1 _ + _)]
      simpa [b3Vec, planarProj_apply, bSq, neg_mul] using hmz
  · have hdt_b : ∀ i : Fin 3, deriv (fun s ↦ b3Vec (z.1, s)) z.2 i =
        match i with
        | 0 => planarPartialT b1 (z.1 0, z.1 1, z.2)
        | 1 => planarPartialT b2 (z.1 0, z.1 1, z.2)
        | 2 => planarPartialT b3 (z.1 0, z.1 1, z.2) := fun i ↦ by
      have hcd : Differentiable ℝ (fun s ↦ b3Vec (z.1, s)) :=
        hb3Vec.comp ((differentiable_const z.1).prodMk differentiable_id)
      have hp_eq : deriv (fun s ↦ b3Vec (z.1, s)) z.2 i =
          deriv (fun s ↦ b3Vec (z.1, s) i) z.2 :=
        ((proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt z.2 (hcd z.2).hasDerivAt).deriv.symm
      rw [hp_eq]
      fin_cases i
      · exact deriv_time_comp_planarProj hb1d z.1 z.2
      · exact deriv_time_comp_planarProj hb2d z.1 z.2
      · exact deriv_time_comp_planarProj hb3d z.1 z.2
    have hcross : (fun y : Vec3 ↦ crossProduct3D (u3 (y, z.2)) (b3Vec (y, z.2))) =
        fun y ↦ WithLp.toLp 2
          ![(fun q ↦ v q * b3 q - w q * b2 q) (planarProj (y, z.2)),
            (fun q ↦ w q * b1 q - u q * b3 q) (planarProj (y, z.2)),
            (fun q ↦ u q * b2 q - v q * b1 q) (planarProj (y, z.2))] := by
      ext y i; fin_cases i
      · simp [crossProduct3D_apply_zero, u3, b3Vec, planarProj_apply]
      · simp [crossProduct3D_apply_one, u3, b3Vec, planarProj_apply]
      · simp [crossProduct3D_apply_two, u3, b3Vec, planarProj_apply]
    rw [hcross, vecCurl_planar_vec
      (fx := fun q ↦ v q * b3 q - w q * b2 q)
      (fy := fun q ↦ w q * b1 q - u q * b3 q)
      (fz := fun q ↦ u q * b2 q - v q * b1 q)
      ((hvd.mul hb3d).sub (hwd.mul hb2d)) ((hwd.mul hb1d).sub (hud.mul hb3d))
      ((hud.mul hb2d).sub (hvd.mul hb1d)) z.1 z.2]
    ext i
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, hdt_b, hdiv_b]
    revert i
    refine forall_fin3 ?_ ?_ ?_
    · simp only [Matrix.cons_val, u3, planarProj_apply]
      have hneg : planarPartialT b1 (z.1 0, z.1 1, z.2) -
          planarPartialY (fun q ↦ u q * b2 q - v q * b1 q) (z.1 0, z.1 1, z.2) =
          planarPartialT b1 (z.1 0, z.1 1, z.2) +
            planarPartialY (fun q ↦ v q * b1 q - u q * b2 q) (z.1 0, z.1 1, z.2) := by
        have h1 : Differentiable ℝ (fun q ↦ u q * b2 q - v q * b1 q) :=
          (hud.mul hb2d).sub (hvd.mul hb1d)
        have h2 : Differentiable ℝ (fun q ↦ v q * b1 q - u q * b2 q) :=
          (hvd.mul hb1d).sub (hud.mul hb2d)
        rw [vecPartialY_eq_fderiv h1, vecPartialY_eq_fderiv h2]
        have hsub : (fun q ↦ v q * b1 q - u q * b2 q) =
            -(fun q ↦ u q * b2 q - v q * b1 q) := by ext q; simp
        rw [hsub, fderiv_neg]; simp; ring
      rw [hneg, mul_comm (planarPartialX b1 _ + _)]
      simpa [neg_mul] using hb1eq
    · simp only [Matrix.cons_val, u3, planarProj_apply]
      rw [sub_neg_eq_add, mul_comm (planarPartialX b1 _ + _)]
      simpa [neg_mul] using hb2eq
    · simp only [Matrix.cons_val, u3, planarProj_apply]
      have hneg : -(planarPartialX (fun q ↦ w q * b1 q - u q * b3 q) (z.1 0, z.1 1, z.2)) =
          planarPartialX (fun q ↦ u q * b3 q - w q * b1 q) (z.1 0, z.1 1, z.2) := by
        have h1 : Differentiable ℝ (fun q ↦ w q * b1 q - u q * b3 q) :=
          (hwd.mul hb1d).sub (hud.mul hb3d)
        have h2 : Differentiable ℝ (fun q ↦ u q * b3 q - w q * b1 q) :=
          (hud.mul hb3d).sub (hwd.mul hb1d)
        rw [vecPartialX_eq_fderiv h1, vecPartialX_eq_fderiv h2]
        have hsub : (fun q ↦ u q * b3 q - w q * b1 q) =
            -(fun q ↦ w q * b1 q - u q * b3 q) := by ext q; simp
        rw [hsub, fderiv_neg]; simp
      rw [mul_comm (planarPartialX b1 _ + _)]
      have hneg2 : -(w (z.1 0, z.1 1, z.2) *
            (planarPartialX b1 (z.1 0, z.1 1, z.2) + planarPartialY b2 (z.1 0, z.1 1, z.2))) =
          -w (z.1 0, z.1 1, z.2) *
            (planarPartialX b1 (z.1 0, z.1 1, z.2) + planarPartialY b2 (z.1 0, z.1 1, z.2)) := by
        ring
      rw [hneg2]
      linarith
  · have hflux_eq : (fun y : Vec3 ↦ idealMHDEnergyFlux3D (p3 (y, z.2)) (E3 (y, z.2))
          (u3 (y, z.2)) (b3Vec (y, z.2))) = fun y ↦ WithLp.toLp 2
        ![(fun q ↦ (E q + p q + (1 / 2) * bSq q) * u q - ub q * b1 q) (planarProj (y, z.2)),
          (fun q ↦ (E q + p q + (1 / 2) * bSq q) * v q - ub q * b2 q) (planarProj (y, z.2)),
          (fun q ↦ (E q + p q + (1 / 2) * bSq q) * w q - ub q * b3 q)
            (planarProj (y, z.2))] := by
      ext y i; revert i; refine forall_fin3 ?_ ?_ ?_
      all_goals
        rw [idealMHDEnergyFlux3D_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          PiLp.inner_apply, Fin.sum_univ_three]
        dsimp [E3, p3, u3, b3Vec, bSq, ub]
        simp only [planarProj_apply, sq_abs, starRingEnd_apply, star_trivial]
        ring
    rw [hflux_eq, deriv_time_comp_planarProj hEd z.1 z.2,
      spatialDiv_planar_vec
        (fx := fun q ↦ (E q + p q + (1 / 2) * bSq q) * u q - ub q * b1 q)
        (fy := fun q ↦ (E q + p q + (1 / 2) * bSq q) * v q - ub q * b2 q)
        (fz := fun q ↦ (E q + p q + (1 / 2) * bSq q) * w q - ub q * b3 q)
        ((((hEd.add hpd).add (hbSqd.const_mul _)).mul hud).sub (hubd.mul hb1d))
        ((((hEd.add hpd).add (hbSqd.const_mul _)).mul hvd).sub (hubd.mul hb2d))
        ((((hEd.add hpd).add (hbSqd.const_mul _)).mul hwd).sub (hubd.mul hb3d)) z.1 z.2,
      hinner_ub, hdiv_b, ← add_assoc]
    simpa [E, bSq, ub, neg_mul] using heeq

end PlanarTo3DLifting

section Witnesses

/-- Positive time-dependent, spatially varying, divergence-free circularly polarized Alfvén-wave
solution of `IsClassicalGodunovPowellIdealMHD2D`, `IsClassicalVectorIdealMHD`, and
`IsClassicalGodunovPowellMHD3D` for every $\gamma > 1$: $\rho = 1$, $u = 1$, $b_1 = 1$, $p = 1$,
$v = -b_2 = \sin(x - 2t)$, $w = -b_3 = \cos(x - 2t)$. -/
theorem exists_nontrivial_isClassicalVectorIdealMHD {γ : ℝ} (hγ : 1 < γ) :
    ∃ (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ),
      (∀ z, 0 < ρ z ∧ 0 < p z) ∧
      IsClassicalGodunovPowellIdealMHD2D γ ρ u v w b1 b2 b3 p ∧
      IsClassicalVectorIdealMHD γ (idealMHDAugmentedField γ ρ u v w b1 b2 b3 p) ∧
      (∀ z, planarPartialX b1 z + planarPartialY b2 z = 0) ∧
      (v (0, 0, 0) ≠ v (Real.pi / 2, 0, 0)) := by
  let ρ : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 1
  let u : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 1
  let v : (ℝ × ℝ × ℝ) → ℝ := fun z ↦ Real.sin (z.1 - 2 * z.2.2)
  let w : (ℝ × ℝ × ℝ) → ℝ := fun z ↦ Real.cos (z.1 - 2 * z.2.2)
  let b1 : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 1
  let b2 : (ℝ × ℝ × ℝ) → ℝ := fun z ↦ -Real.sin (z.1 - 2 * z.2.2)
  let b3 : (ℝ × ℝ × ℝ) → ℝ := fun z ↦ -Real.cos (z.1 - 2 * z.2.2)
  let p : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 1
  have hv_cd : ContDiff ℝ 2 v := Real.contDiff_sin.comp
    (contDiff_fst.sub (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
  have hw_cd : ContDiff ℝ 2 w := Real.contDiff_cos.comp
    (contDiff_fst.sub (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
  have hθ_d : Differentiable ℝ (fun z : ℝ × ℝ × ℝ ↦ z.1 - 2 * z.2.2) :=
    differentiable_fst.sub (differentiable_snd.snd.const_mul 2)
  have hv_x : ∀ z, planarPartialX v z = Real.cos (z.1 - 2 * z.2.2) := fun z ↦ by
    rw [planarPartialX_def]
    have h : HasDerivAt (fun ξ ↦ Real.sin (ξ - 2 * z.2.2))
        (Real.cos (z.1 - 2 * z.2.2) * (1 - 0)) z.1 :=
      ((hasDerivAt_id z.1).fun_sub (hasDerivAt_const z.1 (2 * z.2.2))).sin
    rw [h.deriv]; ring
  have hv_t : ∀ z, planarPartialT v z = -2 * Real.cos (z.1 - 2 * z.2.2) := fun z ↦ by
    rw [planarPartialT_def]
    have h : HasDerivAt (fun τ ↦ Real.sin (z.1 - 2 * τ))
        (Real.cos (z.1 - 2 * z.2.2) * (0 - 2 * 1)) z.2.2 :=
      ((hasDerivAt_const z.2.2 z.1).fun_sub ((hasDerivAt_id z.2.2).const_mul 2)).sin
    rw [h.deriv]; ring
  have hw_x : ∀ z, planarPartialX w z = -Real.sin (z.1 - 2 * z.2.2) := fun z ↦ by
    rw [planarPartialX_def]
    have h : HasDerivAt (fun ξ ↦ Real.cos (ξ - 2 * z.2.2))
        (-Real.sin (z.1 - 2 * z.2.2) * (1 - 0)) z.1 :=
      ((hasDerivAt_id z.1).fun_sub (hasDerivAt_const z.1 (2 * z.2.2))).cos
    rw [h.deriv]; ring
  have hw_t : ∀ z, planarPartialT w z = 2 * Real.sin (z.1 - 2 * z.2.2) := fun z ↦ by
    rw [planarPartialT_def]
    have h : HasDerivAt (fun τ ↦ Real.cos (z.1 - 2 * τ))
        (-Real.sin (z.1 - 2 * z.2.2) * (0 - 2 * 1)) z.2.2 :=
      ((hasDerivAt_const z.2.2 z.1).fun_sub ((hasDerivAt_id z.2.2).const_mul 2)).cos
    rw [h.deriv]; ring
  have hconst_y : ∀ (g : ℝ → ℝ) (z : ℝ × ℝ × ℝ),
      planarPartialY (fun q ↦ g (q.1 - 2 * q.2.2)) z = 0 := fun g z ↦ by
    simp [planarPartialY_def, deriv_const]
  have hbSq : ∀ q, b1 q ^ 2 + b2 q ^ 2 + b3 q ^ 2 = 2 := fun q ↦ by
    dsimp [b1, b2, b3]
    have hsc := Real.sin_sq_add_cos_sq (q.1 - 2 * q.2.2); ring_nf at hsc ⊢; linarith
  have huSq : ∀ q, u q ^ 2 + v q ^ 2 + w q ^ 2 = 2 := fun q ↦ by
    dsimp [u, v, w]
    have hsc := Real.sin_sq_add_cos_sq (q.1 - 2 * q.2.2); ring_nf at hsc ⊢; linarith
  have hub : ∀ q, u q * b1 q + v q * b2 q + w q * b3 q = 0 := fun q ↦ by
    dsimp [u, v, w, b1, b2, b3]
    have hsc := Real.sin_sq_add_cos_sq (q.1 - 2 * q.2.2); linarith
  have hgp : IsClassicalGodunovPowellIdealMHD2D γ ρ u v w b1 b2 b3 p := by
    rw [isClassicalGodunovPowellIdealMHD2D_iff]
    refine ⟨hγ.ne', differentiable_const _, differentiable_const _,
      hv_cd.differentiable (by norm_num), hw_cd.differentiable (by norm_num),
      differentiable_const _, hv_cd.neg.differentiable (by norm_num),
      hw_cd.neg.differentiable (by norm_num), differentiable_const _, fun z ↦ ?_⟩
    dsimp only
    have hdiv : planarPartialX b1 z + planarPartialY b2 z = 0 := by
      have h1 : planarPartialX b1 z = 0 := by simp [planarPartialX_def, b1]
      have h2 : planarPartialY b2 z = 0 := hconst_y (fun r ↦ -Real.sin r) z
      rw [h1, h2, add_zero]
    rw [hdiv]
    simp_rw [hbSq, huSq, hub]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : planarPartialT ρ z = 0 := by simp [planarPartialT_def, ρ]
      have h2 : planarPartialX (fun q ↦ ρ q * u q) z = 0 := by simp [planarPartialX_def, ρ, u]
      have h3 : planarPartialY (fun q ↦ ρ q * v q) z = 0 := by
        simpa [ρ] using hconst_y Real.sin z
      linarith
    · have h1 : planarPartialT (fun q ↦ ρ q * u q) z = 0 := by simp [planarPartialT_def, ρ, u]
      have h2 : planarPartialX (fun q ↦ ρ q * u q ^ 2 + p q + 1 / 2 * (2 : ℝ) - b1 q ^ 2) z =
          0 := by simp [planarPartialX_def, ρ, u, p, b1]
      have h3 : planarPartialY (fun q ↦ ρ q * u q * v q - b1 q * b2 q) z = 0 := by
        have hfn : (fun q ↦ ρ q * u q * v q - b1 q * b2 q) =
            fun q ↦ 2 * Real.sin (q.1 - 2 * q.2.2) := by
          ext q; simp [ρ, u, v, b1, b2]; ring
        rw [hfn]; exact hconst_y (fun r ↦ 2 * Real.sin r) z
      rw [h1, h2, h3]; ring
    · have h1 : planarPartialT (fun q ↦ ρ q * v q) z = planarPartialT v z := by
        simp [ρ]
      have h2 : planarPartialX (fun q ↦ ρ q * u q * v q - b1 q * b2 q) z =
          2 * planarPartialX v z := by
        have hfn : (fun q ↦ ρ q * u q * v q - b1 q * b2 q) = fun q ↦ 2 * v q := by
          ext q; simp [ρ, u, v, b1, b2]; ring
        have hvd_x : DifferentiableAt ℝ (fun ξ : ℝ ↦ v (ξ, z.2.1, z.2.2)) z.1 :=
          (hv_cd.differentiable (by norm_num) _).comp z.1
            (differentiableAt_id.prodMk (differentiableAt_const _))
        rw [hfn, planarPartialX_def, deriv_const_mul (2 : ℝ) hvd_x]; rfl
      have h3 : planarPartialY (fun q ↦ ρ q * v q ^ 2 + p q + 1 / 2 * (2 : ℝ) - b2 q ^ 2) z =
          0 := by
        have hfn : (fun q ↦ ρ q * v q ^ 2 + p q + 1 / 2 * (2 : ℝ) - b2 q ^ 2) = fun _ ↦ 2 := by
          ext q; simp [ρ, v, p, b2]; ring
        rw [hfn]; simp [planarPartialY_def]
      rw [h1, h2, h3, hv_t, hv_x]; ring
    · have h1 : planarPartialT (fun q ↦ ρ q * w q) z = planarPartialT w z := by simp [ρ]
      have h2 : planarPartialX (fun q ↦ ρ q * u q * w q - b1 q * b3 q) z =
          2 * planarPartialX w z := by
        have hfn : (fun q ↦ ρ q * u q * w q - b1 q * b3 q) = fun q ↦ 2 * w q := by
          ext q; simp [ρ, u, w, b1, b3]; ring
        have hwd_x : DifferentiableAt ℝ (fun ξ : ℝ ↦ w (ξ, z.2.1, z.2.2)) z.1 :=
          (hw_cd.differentiable (by norm_num) _).comp z.1
            (differentiableAt_id.prodMk (differentiableAt_const _))
        rw [hfn, planarPartialX_def, deriv_const_mul (2 : ℝ) hwd_x]; rfl
      have h3 : planarPartialY (fun q ↦ ρ q * v q * w q - b2 q * b3 q) z = 0 := by
        have hfn : (fun q ↦ ρ q * v q * w q - b2 q * b3 q) = fun _ ↦ 0 := by
          ext q; simp [ρ, v, w, b2, b3]
        rw [hfn]; simp [planarPartialY_def]
      rw [h1, h2, h3, hw_t, hw_x]; ring
    · have h1 : planarPartialT b1 z = 0 := by simp [planarPartialT_def, b1]
      have h2 : planarPartialY (fun q ↦ v q * b1 q - u q * b2 q) z = 0 := by
        have hfn : (fun q ↦ v q * b1 q - u q * b2 q) =
            fun q ↦ 2 * Real.sin (q.1 - 2 * q.2.2) := by
          ext q; simp [u, v, b1, b2]; ring
        rw [hfn]; exact hconst_y (fun r ↦ 2 * Real.sin r) z
      rw [h1, h2]; ring
    · have h1 : planarPartialT b2 z = -planarPartialT v z := by
        have hfn : b2 = fun q ↦ -v q := rfl
        rw [hfn, planarPartialT_def]; simp [planarPartialT_def]
      have h2 : planarPartialX (fun q ↦ u q * b2 q - v q * b1 q) z = -2 * planarPartialX v z := by
        have hfn : (fun q ↦ u q * b2 q - v q * b1 q) = fun q ↦ (-2 : ℝ) * v q := by
          ext q; simp [u, v, b1, b2]; ring
        have hvd_x : DifferentiableAt ℝ (fun ξ : ℝ ↦ v (ξ, z.2.1, z.2.2)) z.1 :=
          (hv_cd.differentiable (by norm_num) _).comp z.1
            (differentiableAt_id.prodMk (differentiableAt_const _))
        rw [hfn, planarPartialX_def, deriv_const_mul (-2 : ℝ) hvd_x]; rfl
      rw [h1, h2, hv_t, hv_x]; ring
    · have h1 : planarPartialT b3 z = -planarPartialT w z := by
        have hfn : b3 = fun q ↦ -w q := rfl
        rw [hfn, planarPartialT_def]; simp [planarPartialT_def]
      have h2 : planarPartialX (fun q ↦ u q * b3 q - w q * b1 q) z = -2 * planarPartialX w z := by
        have hfn : (fun q ↦ u q * b3 q - w q * b1 q) = fun q ↦ (-2 : ℝ) * w q := by
          ext q; simp [u, w, b1, b3]; ring
        have hwd_x : DifferentiableAt ℝ (fun ξ : ℝ ↦ w (ξ, z.2.1, z.2.2)) z.1 :=
          (hw_cd.differentiable (by norm_num) _).comp z.1
            (differentiableAt_id.prodMk (differentiableAt_const _))
        rw [hfn, planarPartialX_def, deriv_const_mul (-2 : ℝ) hwd_x]; rfl
      have h3 : planarPartialY (fun q ↦ v q * b3 q - w q * b2 q) z = 0 := by
        have hfn : (fun q ↦ v q * b3 q - w q * b2 q) = fun _ ↦ 0 := by
          ext q; simp [v, w, b2, b3]; ring
        rw [hfn]; simp [planarPartialY_def]
      rw [h1, h2, h3, hw_t, hw_x]; ring
    · have hc1 : (fun q ↦ p q / (γ - 1) + 1 / 2 * ρ q * (2 : ℝ) + 1 / 2 * (2 : ℝ)) =
          fun _ ↦ 1 / (γ - 1) + 2 := by ext q; simp [p, ρ]; ring
      have hc2 : (fun q ↦ (p q / (γ - 1) + 1 / 2 * ρ q * (2 : ℝ) + 1 / 2 * (2 : ℝ) +
            p q + 1 / 2 * (2 : ℝ)) * u q - (0 : ℝ) * b1 q) =
          fun _ ↦ 1 / (γ - 1) + 4 := by ext q; simp [p, ρ, u]; ring
      have hc3 : (fun q ↦ (p q / (γ - 1) + 1 / 2 * ρ q * (2 : ℝ) + 1 / 2 * (2 : ℝ) +
            p q + 1 / 2 * (2 : ℝ)) * v q - (0 : ℝ) * b2 q) =
          fun q ↦ (1 / (γ - 1) + 4) * Real.sin (q.1 - 2 * q.2.2) := by
        ext q; dsimp [p, ρ, v]; ring
      rw [hc1, hc2, hc3]
      simp only [planarPartialT_def, planarPartialX_def, deriv_const, zero_add]
      rw [hconst_y (fun r ↦ (1 / (γ - 1) + 4) * Real.sin r) z]; ring
  have hvec := (isClassicalVectorIdealMHD_iff_godunovPowell2D hγ.ne' contDiff_const contDiff_const
    hv_cd hw_cd contDiff_const hv_cd.neg hw_cd.neg contDiff_const (fun _ ↦ zero_lt_one)).mpr hgp
  refine ⟨ρ, u, v, w, b1, b2, b3, p, fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, hgp, hvec, fun z ↦ ?_, ?_⟩
  · have h1 : planarPartialX b1 z = 0 := by simp [planarPartialX_def, b1]
    have h2 : planarPartialY b2 z = 0 := hconst_y (fun r ↦ -Real.sin r) z
    rw [h1, h2, add_zero]
  · simp [v, Real.sin_pi_div_two]

/-- Positive divergence-free linear-potential witness for `IsClassicalVectorIdealMHD` with strictly
nonzero derivative components $A = 1 \ne 0$, $B = -1 \ne 0$, $A + B = 0$:
$(\rho, u, v, w, b_1, b_2, b_3, p) = (1, 0, 0, 0, x, -y, 0, 1)$. -/
theorem exists_nonzero_AB_isClassicalVectorIdealMHD {γ : ℝ} (hγ : 1 < γ) :
    ∃ (ρ u v w b1 b2 b3 p : (ℝ × ℝ × ℝ) → ℝ),
      (∀ z, 0 < ρ z ∧ 0 < p z) ∧
      IsClassicalVectorIdealMHD γ (idealMHDAugmentedField γ ρ u v w b1 b2 b3 p) ∧
      (∀ z, idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 8 = 1 ∧
        idealMHDAugmentedField γ ρ u v w b1 b2 b3 p z 9 = -1) := by
  let ρ : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 1
  let u : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 0
  let v : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 0
  let w : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 0
  let b1 : (ℝ × ℝ × ℝ) → ℝ := fun z ↦ z.1
  let b2 : (ℝ × ℝ × ℝ) → ℝ := fun z ↦ -z.2.1
  let b3 : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 0
  let p : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 1
  have hb1_cd : ContDiff ℝ 2 b1 := contDiff_fst
  have hb2_cd : ContDiff ℝ 2 b2 := (contDiff_fst.comp contDiff_snd).neg
  have hA : ∀ z, planarPartialX b1 z = 1 := fun z ↦ by simp [planarPartialX_def, b1]
  have hB : ∀ z, planarPartialY b2 z = -1 := fun z ↦ by simp [planarPartialY_def, b2]
  have hgp : IsClassicalGodunovPowellIdealMHD2D γ ρ u v w b1 b2 b3 p := by
    rw [isClassicalGodunovPowellIdealMHD2D_iff]
    refine ⟨hγ.ne', differentiable_const _, differentiable_const _, differentiable_const _,
      differentiable_const _, hb1_cd.differentiable (by norm_num),
      hb2_cd.differentiable (by norm_num), differentiable_const _, differentiable_const _,
      fun z ↦ ?_⟩
    dsimp only
    have hdiv : planarPartialX b1 z + planarPartialY b2 z = 0 := by rw [hA, hB]; ring
    rw [hdiv]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [planarPartialT_def, planarPartialX_def, planarPartialY_def, ρ, u, v]
    · have hx : planarPartialX (fun q : ℝ × ℝ × ℝ ↦
          1 * 0 ^ 2 + 1 + 1 / 2 * (q.1 ^ 2 + (-q.2.1) ^ 2 + 0 ^ 2) - q.1 ^ 2) z = -z.1 := by
        rw [planarPartialX_def]
        have hfn : (fun ξ : ℝ ↦ (1 : ℝ) * 0 ^ 2 + 1 + 1 / 2 * (ξ ^ 2 + (-z.2.1) ^ 2 + 0 ^ 2) -
            ξ ^ 2) = fun ξ ↦ (1 + 1 / 2 * z.2.1 ^ 2) + (-1 / 2 : ℝ) * (ξ * ξ) := by ext ξ; ring
        rw [hfn]
        have hhd : HasDerivAt (fun ξ ↦ (1 + 1 / 2 * z.2.1 ^ 2) + (-1 / 2 : ℝ) * (ξ * ξ))
            (0 + (-1 / 2 : ℝ) * (1 * z.1 + z.1 * 1)) z.1 :=
          (hasDerivAt_const z.1 (1 + 1 / 2 * z.2.1 ^ 2)).add
            (((hasDerivAt_id z.1).mul (hasDerivAt_id z.1)).const_mul (-1 / 2 : ℝ))
        rw [hhd.deriv]; ring
      have hy : planarPartialY (fun q : ℝ × ℝ × ℝ ↦ 1 * 0 * 0 - q.1 * (-q.2.1)) z = z.1 := by
        rw [planarPartialY_def]
        have hfn : (fun η : ℝ ↦ (1 : ℝ) * 0 * 0 - z.1 * (-η)) = fun η ↦ z.1 * η := by
          ext η; ring
        rw [hfn, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
      have ht : planarPartialT (fun q ↦ ρ q * u q) z = 0 := by simp [planarPartialT_def, u]
      dsimp [ρ, u, v, p, b1, b2, b3] at ht hx hy ⊢
      rw [ht, hx, hy]; ring
    · have hx : planarPartialX (fun q : ℝ × ℝ × ℝ ↦ 1 * 0 * 0 - q.1 * (-q.2.1)) z = z.2.1 := by
        rw [planarPartialX_def]
        have hfn : (fun ξ : ℝ ↦ (1 : ℝ) * 0 * 0 - ξ * (-z.2.1)) = fun ξ ↦ ξ * z.2.1 := by
          ext ξ; ring
        rw [hfn, deriv_mul_const differentiableAt_id, deriv_id'', one_mul]
      have hy : planarPartialY (fun q : ℝ × ℝ × ℝ ↦
          1 * 0 ^ 2 + 1 + 1 / 2 * (q.1 ^ 2 + (-q.2.1) ^ 2 + 0 ^ 2) - (-q.2.1) ^ 2) z =
          -z.2.1 := by
        rw [planarPartialY_def]
        have hfn : (fun η : ℝ ↦ (1 : ℝ) * 0 ^ 2 + 1 + 1 / 2 * (z.1 ^ 2 + (-η) ^ 2 + 0 ^ 2) -
            (-η) ^ 2) = fun η ↦ (1 + 1 / 2 * z.1 ^ 2) + (-1 / 2 : ℝ) * (η * η) := by ext η; ring
        rw [hfn]
        have hhd : HasDerivAt (fun η ↦ (1 + 1 / 2 * z.1 ^ 2) + (-1 / 2 : ℝ) * (η * η))
            (0 + (-1 / 2 : ℝ) * (1 * z.2.1 + z.2.1 * 1)) z.2.1 :=
          (hasDerivAt_const z.2.1 (1 + 1 / 2 * z.1 ^ 2)).add
            (((hasDerivAt_id z.2.1).mul (hasDerivAt_id z.2.1)).const_mul (-1 / 2 : ℝ))
        rw [hhd.deriv]; ring
      have ht : planarPartialT (fun q ↦ ρ q * v q) z = 0 := by simp [planarPartialT_def, v]
      dsimp [ρ, u, v, p, b1, b2, b3] at ht hx hy ⊢
      rw [ht, hx, hy]; ring
    · simp [planarPartialT_def, planarPartialX_def, planarPartialY_def, ρ, w, b3]
    · simp [planarPartialT_def, planarPartialY_def, b1, u, v]
    · simp [planarPartialT_def, planarPartialX_def, b2, u, v]
    · simp [planarPartialT_def, planarPartialX_def, planarPartialY_def, b3, u, v, w]
    · simp [planarPartialT_def, planarPartialX_def, planarPartialY_def, ρ, u, v, w, b1, b2, b3, p]
  have hvec := (isClassicalVectorIdealMHD_iff_godunovPowell2D hγ.ne' contDiff_const contDiff_const
    contDiff_const contDiff_const hb1_cd hb2_cd contDiff_const contDiff_const
    (fun _ ↦ zero_lt_one)).mpr hgp
  exact ⟨ρ, u, v, w, b1, b2, b3, p, fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, hvec,
    fun z ↦ ⟨hA z, hB z⟩⟩

/-- Negative witness: static constant-density, zero-velocity, zero-magnetic-field data with
nonconstant pressure $p(x, y, t) = 1 + x$ violates both `IsClassicalGodunovPowellIdealMHD2D` and
`IsClassicalVectorIdealMHD` for every $\gamma \ne 1$. -/
theorem not_isClassicalVectorIdealMHD_nonzero_pressure_grad {γ : ℝ} (hγ : γ ≠ 1) :
    let ρ : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 1
    let z0 : (ℝ × ℝ × ℝ) → ℝ := fun _ ↦ 0
    let p : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ 1 + q.1
    ¬ IsClassicalGodunovPowellIdealMHD2D γ ρ z0 z0 z0 z0 z0 z0 p ∧
      ¬ IsClassicalVectorIdealMHD γ (idealMHDAugmentedField γ ρ z0 z0 z0 z0 z0 z0 p) := by
  intro ρ z0 p
  have hnot_gp : ¬ IsClassicalGodunovPowellIdealMHD2D γ ρ z0 z0 z0 z0 z0 z0 p := by
    intro hgp
    have hmx := (hgp.2.2.2.2.2.2.2.2.2 (0, 0, 0)).2.1
    simp [ρ, z0, p, planarPartialT_def, planarPartialX_def, planarPartialY_def] at hmx
  have hnot_vec : ¬ IsClassicalVectorIdealMHD γ
      (idealMHDAugmentedField γ ρ z0 z0 z0 z0 z0 z0 p) := by
    rw [isClassicalVectorIdealMHD_iff_godunovPowell2D hγ contDiff_const contDiff_const
      contDiff_const contDiff_const contDiff_const contDiff_const contDiff_const
      (contDiff_const.add contDiff_fst) (fun _ ↦ zero_lt_one)]
    exact hnot_gp
  exact ⟨hnot_gp, hnot_vec⟩

end Witnesses

end Papers.arxiv_2212_02682
