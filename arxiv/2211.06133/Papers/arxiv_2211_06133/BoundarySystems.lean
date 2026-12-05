module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Local-basis Difference
   Potentials Method for elliptic PDEs in complex geometry", arXiv:2211.06133 (v1),
   https://arxiv.org/abs/2211.06133, DOI: https://doi.org/10.1016/j.jcp.2023.112246. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06133.DifferencePotentials

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Assembled 1D/2D Local-Basis Boundary Systems and Concrete Auxiliary Problem Instances

Formalization of the coupled 1D and 2D second- and fourth-order local-basis boundary equation
systems, concrete fast-Poisson `AuxProblem` instances on uniform 1D and 2D grids, unconditional
reduced BEP equivalence for Poisson and modified Helmholtz (`σ ≥ 0`), and sharpness witnesses for
indefinite Helmholtz (`σ < 0`) and augmented `ω`-components from Qing Xia, *Local-basis Difference
Potentials Method for elliptic PDEs in complex geometry* (`arXiv:2211.06133v1`, `schemes.tex`),
proved under standard Lean axioms.

## Main declarations

- **Assembled 1D/2D O2 & O4 local-basis boundary systems**:
  `Papers.arxiv_2211_06133.BoundaryEqs1DO2`,
  `Papers.arxiv_2211_06133.BoundaryEqs1DO4Base`,
  `Papers.arxiv_2211_06133.BoundaryEqs1DO4Compat`,
  `Papers.arxiv_2211_06133.BoundaryEqs1DO4`,
  `Papers.arxiv_2211_06133.BoundaryEqs2DO2Simple`,
  `Papers.arxiv_2211_06133.BoundaryEqs2DO2`,
  `Papers.arxiv_2211_06133.BoundaryEqs2DO2GenBC`,
  `Papers.arxiv_2211_06133.BoundaryEqs2DO4`,
  `Papers.arxiv_2211_06133.boundaryEqs2DO2_square_card`,
  `Papers.arxiv_2211_06133.boundaryEqs2DO4_square_card`.
- **Concrete 1D and 2D O2 modified-Helmholtz & Poisson `AuxProblem` instances (`σ ≥ 0`)**:
  `Papers.arxiv_2211_06133.op1DO2`, `Papers.arxiv_2211_06133.op1DO2Helmholtz`,
  `Papers.arxiv_2211_06133.auxProblem1DO2Helmholtz`, `Papers.arxiv_2211_06133.auxProblem1DO2`,
  `Papers.arxiv_2211_06133.exteriorUnique_auxProblem1DO2Helmholtz`,
  `Papers.arxiv_2211_06133.exteriorUnique_auxProblem1DO2`,
  `Papers.arxiv_2211_06133.bep_reduced_1dO2_iff`,
  `Papers.arxiv_2211_06133.op2DO2Helmholtz`, `Papers.arxiv_2211_06133.op2DO2`,
  `Papers.arxiv_2211_06133.auxProblem2DO2Helmholtz`, `Papers.arxiv_2211_06133.auxProblem2DO2`,
  `Papers.arxiv_2211_06133.exteriorUnique_auxProblem2DO2Helmholtz`,
  `Papers.arxiv_2211_06133.bep_reduced_2dO2_iff`.
- **Source-errata counterexamples & sharpness witnesses**:
  `Papers.arxiv_2211_06133.auxProblem1DO2HelmholtzResonant`,
  `Papers.arxiv_2211_06133.bep_reduced_helmholtz_exterior_resonance_counterexample`,
  `Papers.arxiv_2211_06133.new_bep_omega_ne_particularSol_witness`.

## Source correspondence

- `schemes.tex:158-164`: `bep_reduced_1dO2_iff`,
  `bep_reduced_2dO2_iff`, `bep_reduced_helmholtz_exterior_resonance_counterexample`.
- `schemes.tex:229-236`: `BoundaryEqs1DO2`,
  `boundaryEqs1DO2_iff_exists_sol`, `boundaryEqs1DO2_1dO2_iff_exists_sol`.
- `schemes.tex:468-509`: `BoundaryEqs1DO4Base`, `BoundaryEqs1DO4Compat`,
  `BoundaryEqs1DO4`, `BoundaryEqs2DO2Simple`.
- `schemes.tex:674-737`:
  `BoundaryEqs2DO2`, `BoundaryEqs2DO2GenBC`, `boundaryEqs2DO2_square_card`,
  `new_bep_omega_ne_particularSol_witness`.
- `schemes.tex:952-975`: `BoundaryEqs2DO4`,
  `boundaryEqs2DO4_square_card`.

## Formalization Notes

- `schemes.tex:158-164`: while unconditional for `σ ≥ 0`
  (`bep_reduced_1dO2_iff`, `bep_reduced_2dO2_iff`), for an indefinite Helmholtz auxiliary operator
  `Δ u - σ u` (`σ < 0`) that is well-posed on `M⁰`, exterior resonance on `M⁻` can violate
  full-trace recovery on `γ⁻` (`bep_reduced_helmholtz_exterior_resonance_counterexample` at
  `N = 4, h = 1, σ = -2`).
- `schemes.tex:692` ( proof conclusion):
  `new_bep_omega_ne_particularSol_witness` exhibits `u_ζ(3) = 1 ≠ 0 = (G_h f)(3)` at `3 ∈ ω` on
  `uniform1DGrid 6 1`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2211_06133

/-! ### 1. Assembled 1D and 2D Second- and Fourth-Order Boundary Equation Systems -/

section BoundarySystems

/-- Coupled 1D second-order local-basis Dirichlet boundary equation system coupling the reduced
BEP on `γ⁺` with degree-1 local-basis collocation at boundary endpoints `a` and `b`
(`schemes.tex:229-235`, ). -/
def BoundaryEqs1DO2 {N : ℕ} (aux : AuxProblem (uniform1DGrid N 1)) (mPlus : Finset ℤ)
    (x₀ h a b u_a u_b : ℝ) (f : ℤ → ℝ)
    (u_γ : gamma (uniform1DGrid N 1) mPlus → ℝ) : Prop :=
  (gammaToGammaPlus (uniform1DGrid N 1) mPlus u_γ - projGammaPlus aux mPlus u_γ =
      traceOn (gammaPlus (uniform1DGrid N 1) mPlus) (particularSol aux mPlus f)) ∧
    (∑ x : gamma (uniform1DGrid N 1) mPlus, u_γ x * phi1Node x₀ h x.1 a = u_a) ∧
    (∑ x : gamma (uniform1DGrid N 1) mPlus, u_γ x * phi1Node x₀ h x.1 b = u_b)

@[simp, grind =]
theorem boundaryEqs1DO2_iff {N : ℕ} (aux : AuxProblem (uniform1DGrid N 1)) (mPlus : Finset ℤ)
    (x₀ h a b u_a u_b : ℝ) (f : ℤ → ℝ)
    (u_γ : gamma (uniform1DGrid N 1) mPlus → ℝ) :
    BoundaryEqs1DO2 aux mPlus x₀ h a b u_a u_b f u_γ ↔
      (gammaToGammaPlus (uniform1DGrid N 1) mPlus u_γ - projGammaPlus aux mPlus u_γ =
          traceOn (gammaPlus (uniform1DGrid N 1) mPlus) (particularSol aux mPlus f)) ∧
        (∑ x : gamma (uniform1DGrid N 1) mPlus, u_γ x * phi1Node x₀ h x.1 a = u_a) ∧
        (∑ x : gamma (uniform1DGrid N 1) mPlus, u_γ x * phi1Node x₀ h x.1 b = u_b) := by rfl

/-- Under `ExteriorUnique`, `BoundaryEqs1DO2` is equivalent to existence of an interior solution
`u` on `M⁺` with boundary trace `u_γ` satisfying the local-basis Dirichlet conditions at `a, b`. -/
theorem boundaryEqs1DO2_iff_exists_sol {N : ℕ} (aux : AuxProblem (uniform1DGrid N 1))
    {mPlus : Finset ℤ} (hmPlus : mPlus ⊆ (uniform1DGrid N 1).m0)
    (hnPlus : nPlus (uniform1DGrid N 1) mPlus ⊆ (uniform1DGrid N 1).m0)
    (hext : ExteriorUnique aux mPlus) (x₀ h a b u_a u_b : ℝ) (f : ℤ → ℝ)
    (u_γ : gamma (uniform1DGrid N 1) mPlus → ℝ) :
    BoundaryEqs1DO2 aux mPlus x₀ h a b u_a u_b f u_γ ↔
      (∃ u : ℤ → ℝ, (∀ x ∈ mPlus, aux.op u x = f x) ∧
        traceOn (gamma (uniform1DGrid N 1) mPlus) u = u_γ) ∧
      (∑ x : gamma (uniform1DGrid N 1) mPlus, u_γ x * phi1Node x₀ h x.1 a = u_a) ∧
      (∑ x : gamma (uniform1DGrid N 1) mPlus, u_γ x * phi1Node x₀ h x.1 b = u_b) := by
  rw [boundaryEqs1DO2_iff, bep_reduced_exteriorUnique_iff aux hmPlus hnPlus hext u_γ f]

/-- Base 1D fourth-order boundary equations coupling reduced BEP on `γ⁺` with degree-3 local-basis
Dirichlet conditions at `a` and `b` (`schemes.tex:468-474`, ). -/
def BoundaryEqs1DO4Base {N : ℕ} (aux : AuxProblem (uniform1DGrid N 2)) (mPlus : Finset ℤ)
    (x₀ h a b u_a u_b : ℝ) (f : ℤ → ℝ)
    (u_γ : gamma (uniform1DGrid N 2) mPlus → ℝ) : Prop :=
  (gammaToGammaPlus (uniform1DGrid N 2) mPlus u_γ - projGammaPlus aux mPlus u_γ =
      traceOn (gammaPlus (uniform1DGrid N 2) mPlus) (particularSol aux mPlus f)) ∧
    (∑ x : gamma (uniform1DGrid N 2) mPlus, u_γ x * phi3Node x₀ h x.1 a = u_a) ∧
    (∑ x : gamma (uniform1DGrid N 2) mPlus, u_γ x * phi3Node x₀ h x.1 b = u_b)

@[simp, grind =]
theorem boundaryEqs1DO4Base_iff {N : ℕ} (aux : AuxProblem (uniform1DGrid N 2)) (mPlus : Finset ℤ)
    (x₀ h a b u_a u_b : ℝ) (f : ℤ → ℝ)
    (u_γ : gamma (uniform1DGrid N 2) mPlus → ℝ) :
    BoundaryEqs1DO4Base aux mPlus x₀ h a b u_a u_b f u_γ ↔
      (gammaToGammaPlus (uniform1DGrid N 2) mPlus u_γ - projGammaPlus aux mPlus u_γ =
          traceOn (gammaPlus (uniform1DGrid N 2) mPlus) (particularSol aux mPlus f)) ∧
        (∑ x : gamma (uniform1DGrid N 2) mPlus, u_γ x * phi3Node x₀ h x.1 a = u_a) ∧
        (∑ x : gamma (uniform1DGrid N 2) mPlus, u_γ x * phi3Node x₀ h x.1 b = u_b) := by rfl

/-- Compatibility boundary equations in 1D fourth-order Poisson discretization enforcing second
derivatives of `phi3Node` at `a` and `b`
(`schemes.tex:480-484`, ). -/
def BoundaryEqs1DO4Compat {N : ℕ} (mPlus : Finset ℤ) (x₀ h a b : ℝ) (fCont : ℝ → ℝ)
    (u_γ : gamma (uniform1DGrid N 2) mPlus → ℝ) : Prop :=
  (∑ x : gamma (uniform1DGrid N 2) mPlus,
      u_γ x * iteratedDeriv 2 (phi3Node x₀ h x.1) a = fCont a) ∧
    (∑ x : gamma (uniform1DGrid N 2) mPlus,
      u_γ x * iteratedDeriv 2 (phi3Node x₀ h x.1) b = fCont b)

@[simp, grind =]
theorem boundaryEqs1DO4Compat_iff {N : ℕ} (mPlus : Finset ℤ) (x₀ h a b : ℝ) (fCont : ℝ → ℝ)
    (u_γ : gamma (uniform1DGrid N 2) mPlus → ℝ) :
    BoundaryEqs1DO4Compat mPlus x₀ h a b fCont u_γ ↔
      (∑ x : gamma (uniform1DGrid N 2) mPlus,
          u_γ x * iteratedDeriv 2 (phi3Node x₀ h x.1) a = fCont a) ∧
        (∑ x : gamma (uniform1DGrid N 2) mPlus,
          u_γ x * iteratedDeriv 2 (phi3Node x₀ h x.1) b = fCont b) := by rfl

/-- Full square 1D fourth-order local-basis boundary equation system combining
`BoundaryEqs1DO4Base` and `BoundaryEqs1DO4Compat`. -/
def BoundaryEqs1DO4 {N : ℕ} (aux : AuxProblem (uniform1DGrid N 2)) (mPlus : Finset ℤ)
    (x₀ h a b u_a u_b : ℝ) (f : ℤ → ℝ) (fCont : ℝ → ℝ)
    (u_γ : gamma (uniform1DGrid N 2) mPlus → ℝ) : Prop :=
  BoundaryEqs1DO4Base aux mPlus x₀ h a b u_a u_b f u_γ ∧
    BoundaryEqs1DO4Compat mPlus x₀ h a b fCont u_γ

@[simp, grind =]
theorem boundaryEqs1DO4_iff {N : ℕ} (aux : AuxProblem (uniform1DGrid N 2)) (mPlus : Finset ℤ)
    (x₀ h a b u_a u_b : ℝ) (f : ℤ → ℝ) (fCont : ℝ → ℝ)
    (u_γ : gamma (uniform1DGrid N 2) mPlus → ℝ) :
    BoundaryEqs1DO4 aux mPlus x₀ h a b u_a u_b f fCont u_γ ↔
      BoundaryEqs1DO4Base aux mPlus x₀ h a b u_a u_b f u_γ ∧
        BoundaryEqs1DO4Compat mPlus x₀ h a b fCont u_γ := by rfl

/-- Unaugmented 2D second-order Dirichlet boundary equations on `γ` at boundary intersection
points `x_b` (`schemes.tex:504-509`, ). -/
def BoundaryEqs2DO2Simple {ι_b : Type*} {grid : StencilGrid (ℤ × ℤ)}
    (aux : AuxProblem grid) (mPlus : Finset (ℤ × ℤ)) (x₀ y₀ h : ℝ)
    (x_b : ι_b → EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℤ × ℤ → ℝ) (u_γ : gamma grid mPlus → ℝ) : Prop :=
  (gammaToGammaPlus grid mPlus u_γ - projGammaPlus aux mPlus u_γ =
      traceOn (gammaPlus grid mPlus) (particularSol aux mPlus f)) ∧
    (∀ i : ι_b, ∑ p : gamma grid mPlus, u_γ p * phi11Node x₀ y₀ h p.1.1 p.1.2 (x_b i) = g (x_b i))

@[simp, grind =]
theorem boundaryEqs2DO2Simple_iff {ι_b : Type*} {grid : StencilGrid (ℤ × ℤ)}
    (aux : AuxProblem grid) (mPlus : Finset (ℤ × ℤ)) (x₀ y₀ h : ℝ)
    (x_b : ι_b → EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : ℤ × ℤ → ℝ) (u_γ : gamma grid mPlus → ℝ) :
    BoundaryEqs2DO2Simple aux mPlus x₀ y₀ h x_b g f u_γ ↔
      (gammaToGammaPlus grid mPlus u_γ - projGammaPlus aux mPlus u_γ =
          traceOn (gammaPlus grid mPlus) (particularSol aux mPlus f)) ∧
        (∀ i : ι_b,
          ∑ p : gamma grid mPlus, u_γ p * phi11Node x₀ y₀ h p.1.1 p.1.2 (x_b i) = g (x_b i)) := by
  rfl

/-- Assembled 2D second-order augmented boundary equation system on `ζ = γ ∪ η ∪ ω` combining
augmented BEP on `ζ⁺`, bilinear local-basis Dirichlet collocation at `x_b`, and extrapolation
`R u_ζ = 0` (`schemes.tex:707-722`, ). -/
def BoundaryEqs2DO2 {ι_b ι_R : Type*} {grid : StencilGrid (ℤ × ℤ)}
    (aux : AuxProblem grid) (mPlus S : Finset (ℤ × ℤ)) (x₀ y₀ h : ℝ)
    (x_b : ι_b → EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (R : (zetaPoints grid mPlus S → ℝ) → ι_R → ℝ)
    (f : ℤ × ℤ → ℝ) (u_ζ : zetaPoints grid mPlus S → ℝ) : Prop :=
  (zetaToZetaPlus grid mPlus S u_ζ - projZetaPlus aux mPlus S u_ζ =
      traceOn (zetaPlus grid mPlus S) (particularSol aux mPlus f)) ∧
    (∀ i : ι_b,
      ∑ p : zetaPoints grid mPlus S, u_ζ p * phi11Node x₀ y₀ h p.1.1 p.1.2 (x_b i) = g (x_b i)) ∧
    R u_ζ = 0

@[simp, grind =]
theorem boundaryEqs2DO2_iff {ι_b ι_R : Type*} {grid : StencilGrid (ℤ × ℤ)}
    (aux : AuxProblem grid) (mPlus S : Finset (ℤ × ℤ)) (x₀ y₀ h : ℝ)
    (x_b : ι_b → EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (R : (zetaPoints grid mPlus S → ℝ) → ι_R → ℝ)
    (f : ℤ × ℤ → ℝ) (u_ζ : zetaPoints grid mPlus S → ℝ) :
    BoundaryEqs2DO2 aux mPlus S x₀ y₀ h x_b g R f u_ζ ↔
      (zetaToZetaPlus grid mPlus S u_ζ - projZetaPlus aux mPlus S u_ζ =
          traceOn (zetaPlus grid mPlus S) (particularSol aux mPlus f)) ∧
        (∀ i : ι_b,
          ∑ p : zetaPoints grid mPlus S,
            u_ζ p * phi11Node x₀ y₀ h p.1.1 p.1.2 (x_b i) = g (x_b i)) ∧
        R u_ζ = 0 := by rfl

/-- General boundary-operator variant of the 2D second-order augmented boundary system for an
arbitrary linear boundary operator `ell` (`schemes.tex:731-737`). -/
def BoundaryEqs2DO2GenBC {ι_b ι_R : Type*} {grid : StencilGrid (ℤ × ℤ)}
    (aux : AuxProblem grid) (mPlus S : Finset (ℤ × ℤ)) (x₀ y₀ h : ℝ)
    (ell : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_b : ι_b → EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (R : (zetaPoints grid mPlus S → ℝ) → ι_R → ℝ)
    (f : ℤ × ℤ → ℝ) (u_ζ : zetaPoints grid mPlus S → ℝ) : Prop :=
  (zetaToZetaPlus grid mPlus S u_ζ - projZetaPlus aux mPlus S u_ζ =
      traceOn (zetaPlus grid mPlus S) (particularSol aux mPlus f)) ∧
    (∀ i : ι_b,
      ∑ p : zetaPoints grid mPlus S,
        u_ζ p * ell (phi11Node x₀ y₀ h p.1.1 p.1.2) (x_b i) = g (x_b i)) ∧
    R u_ζ = 0

@[simp, grind =]
theorem boundaryEqs2DO2GenBC_iff {ι_b ι_R : Type*} {grid : StencilGrid (ℤ × ℤ)}
    (aux : AuxProblem grid) (mPlus S : Finset (ℤ × ℤ)) (x₀ y₀ h : ℝ)
    (ell : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_b : ι_b → EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (R : (zetaPoints grid mPlus S → ℝ) → ι_R → ℝ)
    (f : ℤ × ℤ → ℝ) (u_ζ : zetaPoints grid mPlus S → ℝ) :
    BoundaryEqs2DO2GenBC aux mPlus S x₀ y₀ h ell x_b g R f u_ζ ↔
      (zetaToZetaPlus grid mPlus S u_ζ - projZetaPlus aux mPlus S u_ζ =
          traceOn (zetaPlus grid mPlus S) (particularSol aux mPlus f)) ∧
        (∀ i : ι_b,
          ∑ p : zetaPoints grid mPlus S,
            u_ζ p * ell (phi11Node x₀ y₀ h p.1.1 p.1.2) (x_b i) = g (x_b i)) ∧
        R u_ζ = 0 := by rfl

/-- Square-system equation balance for `BoundaryEqs2DO2`: `|ζ⁺| + |γ⁻| + |η| = |ζ|`. -/
theorem boundaryEqs2DO2_square_card {G : Type*} [DecidableEq G] {grid : StencilGrid G}
    {mPlus : Finset G} (hnPlus : nPlus grid mPlus ⊆ grid.m0) (S : Finset G) :
    (zetaPlus grid mPlus S).card + (gammaMinus grid mPlus).card +
        (etaPoints grid mPlus S).card =
      (zetaPoints grid mPlus S).card := by
  rw [card_zetaPlus_eq, card_zeta_eq hnPlus S]; omega

/-- Assembled 2D fourth-order augmented boundary equation system on `ζ = γ ∪ η ∪ ω` combining
augmented BEP on `ζ⁺`, bicubic Dirichlet collocation at first-layer points `x_b`, bicubic Laplacian
compatibility at second-layer points `x'_b`, and extrapolation `R u_ζ = 0`
(`schemes.tex:952-975`, ). -/
def BoundaryEqs2DO4 {ι_b1 ι_b2 ι_R : Type*} {grid : StencilGrid (ℤ × ℤ)}
    (aux : AuxProblem grid) (mPlus S : Finset (ℤ × ℤ)) (x₀ y₀ h : ℝ)
    (x_b : ι_b1 → EuclideanSpace ℝ (Fin 2)) (x'_b : ι_b2 → EuclideanSpace ℝ (Fin 2))
    (g fCont : EuclideanSpace ℝ (Fin 2) → ℝ)
    (R : (zetaPoints grid mPlus S → ℝ) → ι_R → ℝ)
    (f : ℤ × ℤ → ℝ) (u_ζ : zetaPoints grid mPlus S → ℝ) : Prop :=
  (zetaToZetaPlus grid mPlus S u_ζ - projZetaPlus aux mPlus S u_ζ =
      traceOn (zetaPlus grid mPlus S) (particularSol aux mPlus f)) ∧
    (∀ i : ι_b1,
      ∑ p : zetaPoints grid mPlus S,
        u_ζ p * phi33Node x₀ y₀ h p.1.1 p.1.2 (x_b i) = g (x_b i)) ∧
    (∀ i : ι_b2,
      ∑ p : zetaPoints grid mPlus S,
        u_ζ p * Laplacian.laplacian (phi33Node x₀ y₀ h p.1.1 p.1.2) (x'_b i) = fCont (x'_b i)) ∧
    R u_ζ = 0

@[simp, grind =]
theorem boundaryEqs2DO4_iff {ι_b1 ι_b2 ι_R : Type*} {grid : StencilGrid (ℤ × ℤ)}
    (aux : AuxProblem grid) (mPlus S : Finset (ℤ × ℤ)) (x₀ y₀ h : ℝ)
    (x_b : ι_b1 → EuclideanSpace ℝ (Fin 2)) (x'_b : ι_b2 → EuclideanSpace ℝ (Fin 2))
    (g fCont : EuclideanSpace ℝ (Fin 2) → ℝ)
    (R : (zetaPoints grid mPlus S → ℝ) → ι_R → ℝ)
    (f : ℤ × ℤ → ℝ) (u_ζ : zetaPoints grid mPlus S → ℝ) :
    BoundaryEqs2DO4 aux mPlus S x₀ y₀ h x_b x'_b g fCont R f u_ζ ↔
      (zetaToZetaPlus grid mPlus S u_ζ - projZetaPlus aux mPlus S u_ζ =
          traceOn (zetaPlus grid mPlus S) (particularSol aux mPlus f)) ∧
        (∀ i : ι_b1,
          ∑ p : zetaPoints grid mPlus S,
            u_ζ p * phi33Node x₀ y₀ h p.1.1 p.1.2 (x_b i) = g (x_b i)) ∧
        (∀ i : ι_b2,
          ∑ p : zetaPoints grid mPlus S,
            u_ζ p * Laplacian.laplacian (phi33Node x₀ y₀ h p.1.1 p.1.2) (x'_b i) =
              fCont (x'_b i)) ∧
        R u_ζ = 0 := by rfl

/-- Square-system equation balance for `BoundaryEqs2DO4`:
`|ζ⁺| + |γ⁻₁| + |γ⁻₂| + |η| = |ζ|`. -/
theorem boundaryEqs2DO4_square_card {G : Type*} [DecidableEq G]
    (gridO2 : StencilGrid G) {gridO4 : StencilGrid G} {mPlus : Finset G}
    (hnPlus : nPlus gridO4 mPlus ⊆ gridO4.m0) (S : Finset G) :
    (zetaPlus gridO4 mPlus S).card + (gammaMinusLayer1 gridO2 gridO4 mPlus).card +
        (gammaMinusLayer2 gridO2 gridO4 mPlus).card + (etaPoints gridO4 mPlus S).card =
      (zetaPoints gridO4 mPlus S).card := by
  have hlayer := card_gammaMinus_eq_layer1_add_layer2 gridO2 gridO4 mPlus
  rw [card_zetaPlus_eq, card_zeta_eq hnPlus S]; omega

end BoundarySystems

/-! ### 2. Concrete 1D and 2D Fast-Poisson Auxiliary Instances and Unconditional Reduced BEP -/

section ConcreteAuxInstances

/-- Centered second-order 1D finite-difference Laplacian `(u_{j-1} - 2 u_j + u_{j+1}) / h²` on
`ℤ → ℝ`. -/
noncomputable def op1DO2 (h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (u (j - 1) - 2 * u j + u (j + 1)) / h ^ 2

theorem op1DO2_def (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    op1DO2 h u j = (u (j - 1) - 2 * u j + u (j + 1)) / h ^ 2 := by rfl

@[simp, grind =]
theorem op1DO2_apply (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    op1DO2 h u j = (u (j - 1) - 2 * u j + u (j + 1)) / h ^ 2 := by rfl

/-- Centered second-order 1D modified-Helmholtz difference operator
`(u_{j-1} - 2 u_j + u_{j+1}) / h² - σ u_j` (`schemes.tex:11`). -/
noncomputable def op1DO2Helmholtz (h σ : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  op1DO2 h u j - σ * u j

theorem op1DO2Helmholtz_def (h σ : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    op1DO2Helmholtz h σ u j = op1DO2 h u j - σ * u j := by rfl

@[simp, grind =]
theorem op1DO2Helmholtz_apply (h σ : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    op1DO2Helmholtz h σ u j = op1DO2 h u j - σ * u j := by rfl

@[simp]
theorem op1DO2Helmholtz_zero (h : ℝ) : op1DO2Helmholtz h 0 = op1DO2 h := by
  ext u j; simp [op1DO2Helmholtz_apply]

/-- Homogeneous Dirichlet auxiliary boundary condition `u = 0` on `N⁰ \ M⁰` for
`uniform1DGrid N 1`. -/
def homBC1DO2 (N : ℕ) (u : ℤ → ℝ) : Prop :=
  ∀ j ∈ nZero (uniform1DGrid N 1) \ (uniform1DGrid N 1).m0, u j = 0

theorem homBC1DO2_iff (N : ℕ) (u : ℤ → ℝ) :
    homBC1DO2 N u ↔ ∀ j ∈ nZero (uniform1DGrid N 1) \ (uniform1DGrid N 1).m0, u j = 0 := by rfl

/-- Auxiliary fast-Poisson solver on `uniform1DGrid N 1` built from `fst1d2hSolve N`. -/
noncomputable def solve1DO2 (N : ℕ) (h : ℝ) (q : ℤ → ℝ) (j : ℤ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ (N : ℤ) then
    fst1d2hSolve N (fun i ↦ h ^ 2 * q ((i.1 : ℤ) + 1)) ⟨(j - 1).toNat, by omega⟩
  else 0

theorem solve1DO2_def (N : ℕ) (h : ℝ) (q : ℤ → ℝ) (j : ℤ) :
    solve1DO2 N h q j =
      if hj : 1 ≤ j ∧ j ≤ (N : ℤ) then
        fst1d2hSolve N (fun i ↦ h ^ 2 * q ((i.1 : ℤ) + 1)) ⟨(j - 1).toNat, by omega⟩
      else 0 := by rfl

/-- Auxiliary modified-Helmholtz solver on `uniform1DGrid N 1` via `(l1d2h N h σ)⁻¹`. -/
noncomputable def solve1DO2Helmholtz (N : ℕ) (h σ : ℝ) (q : ℤ → ℝ) (j : ℤ) : ℝ :=
  if hj : 1 ≤ j ∧ j ≤ (N : ℤ) then
    ((l1d2h N h σ)⁻¹ *ᵥ fun i : Fin N ↦ q ((i.1 : ℤ) + 1)) ⟨(j - 1).toNat, by omega⟩
  else 0

theorem solve1DO2Helmholtz_def (N : ℕ) (h σ : ℝ) (q : ℤ → ℝ) (j : ℤ) :
    solve1DO2Helmholtz N h σ q j =
      if hj : 1 ≤ j ∧ j ≤ (N : ℤ) then
        ((l1d2h N h σ)⁻¹ *ᵥ fun i : Fin N ↦ q ((i.1 : ℤ) + 1)) ⟨(j - 1).toNat, by omega⟩
      else 0 := by rfl

private lemma zero_mem_sdiff_uniform1DGrid {N : ℕ} (hN : 0 < N) :
    (0 : ℤ) ∈ nZero (uniform1DGrid N 1) \ (uniform1DGrid N 1).m0 := by
  rw [Finset.mem_sdiff, nZero_uniform1DGrid hN 1, uniform1DGrid_m0, Finset.mem_Icc,
    Finset.mem_Icc]
  omega

private lemma succ_mem_sdiff_uniform1DGrid {N : ℕ} (hN : 0 < N) :
    (N : ℤ) + 1 ∈ nZero (uniform1DGrid N 1) \ (uniform1DGrid N 1).m0 := by
  rw [Finset.mem_sdiff, nZero_uniform1DGrid hN 1, uniform1DGrid_m0, Finset.mem_Icc,
    Finset.mem_Icc]
  omega

/-- Identification of `(l1d2h N h σ *ᵥ ·)` with `op1DO2Helmholtz h σ` under homogeneous Dirichlet
BC `homBC1DO2 N u`. -/
theorem l1d2h_mulVec_eq_op1DO2Helmholtz (N : ℕ) {h : ℝ} (hh : h ≠ 0) (σ : ℝ) {u : ℤ → ℝ}
    (hu_bc : homBC1DO2 N u) (i : Fin N) :
    (l1d2h N h σ *ᵥ fun k : Fin N ↦ u ((k.1 : ℤ) + 1)) i =
      op1DO2Helmholtz h σ u ((i.1 : ℤ) + 1) := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  let v : Fin N → ℝ := fun k ↦ u ((k.1 : ℤ) + 1)
  have hL : dirichletExt v ((i.1 : ℤ) - 1) = u ((i.1 : ℤ) + 1 - 1) := by
    by_cases hi0 : i.1 = 0
    · rw [hi0, Nat.cast_zero, zero_sub, dirichletExt_neg_one, zero_add, sub_self,
        hu_bc 0 (zero_mem_sdiff_uniform1DGrid hN)]
    · let km : Fin N := ⟨i.1 - 1, by omega⟩
      have hcast : (i.1 : ℤ) - 1 = (km.1 : ℤ) := by dsimp [km]; omega
      rw [hcast, dirichletExt_cast]; dsimp [v, km]; congr 1; omega
  have hR : dirichletExt v ((i.1 : ℤ) + 1) = u ((i.1 : ℤ) + 1 + 1) := by
    by_cases hiN : i.1 + 1 = N
    · have hcast : (i.1 : ℤ) + 1 = (N : ℤ) := by exact_mod_cast hiN
      rw [hcast, dirichletExt_length, hu_bc ((N : ℤ) + 1) (succ_mem_sdiff_uniform1DGrid hN)]
    · have hilt : i.1 + 1 < N := by omega
      let kp : Fin N := ⟨i.1 + 1, hilt⟩
      have hcast : (i.1 : ℤ) + 1 = (kp.1 : ℤ) := by dsimp [kp]
      rw [hcast, dirichletExt_cast]
  rw [l1d2h_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, k1d2h_mulVec, hL, hR,
    op1DO2Helmholtz_apply, op1DO2_apply]
  change (1 / h ^ 2) * (u ((i.1 : ℤ) + 1 - 1) - 2 * u ((i.1 : ℤ) + 1) + u ((i.1 : ℤ) + 1 + 1)) -
      σ * u ((i.1 : ℤ) + 1) = _
  field_simp [hh]

/-- Identification of `(l1d2h N h 0 *ᵥ ·)` with `op1DO2 h` under `homBC1DO2 N u`. -/
theorem l1d2h_zero_mulVec_eq_op1DO2 (N : ℕ) {h : ℝ} (hh : h ≠ 0) {u : ℤ → ℝ}
    (hu_bc : homBC1DO2 N u) (i : Fin N) :
    (l1d2h N h 0 *ᵥ fun k : Fin N ↦ u ((k.1 : ℤ) + 1)) i = op1DO2 h u ((i.1 : ℤ) + 1) := by
  simpa using l1d2h_mulVec_eq_op1DO2Helmholtz N hh 0 hu_bc i

/-- Concrete well-posed 1D O2 modified-Helmholtz `AuxProblem` on `uniform1DGrid N 1` (`σ ≥ 0`). -/
noncomputable def auxProblem1DO2Helmholtz (N : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ) :
    AuxProblem (uniform1DGrid N 1) where
  op := op1DO2Helmholtz h σ
  op_add := fun u v x ↦ by simp only [op1DO2Helmholtz_apply, op1DO2_apply, Pi.add_apply]; ring
  op_smul := fun c u x ↦ by
    simp only [op1DO2Helmholtz_apply, op1DO2_apply, Pi.smul_apply, smul_eq_mul]; ring
  op_local := fun x _ u v huv ↦ by
    have hm1 : x - 1 ∈ (uniform1DGrid N 1).stencil x := by
      rw [uniform1DGrid_stencil, mem_stencil1D]; omega
    have h0 : x ∈ (uniform1DGrid N 1).stencil x := by
      rw [uniform1DGrid_stencil, mem_stencil1D]; omega
    have hp1 : x + 1 ∈ (uniform1DGrid N 1).stencil x := by
      rw [uniform1DGrid_stencil, mem_stencil1D]; omega
    rw [op1DO2Helmholtz_apply, op1DO2Helmholtz_apply, op1DO2_apply, op1DO2_apply,
      huv _ hm1, huv _ h0, huv _ hp1]
  homBC := homBC1DO2 N
  homBC_zero := fun _ _ ↦ rfl
  homBC_add := fun u v hu hv j hj ↦ by rw [Pi.add_apply, hu j hj, hv j hj, add_zero]
  homBC_smul := fun c u hu j hj ↦ by rw [Pi.smul_apply, smul_eq_mul, hu j hj, mul_zero]
  homBC_of_eq_zero_outside_m0 := fun u hu j hj ↦ hu j (Finset.mem_sdiff.mp hj).2
  solve := solve1DO2Helmholtz N h σ
  op_solve := fun q j hj ↦ by
    rw [uniform1DGrid_m0, Finset.mem_Icc] at hj
    let idx : Fin N := ⟨(j - 1).toNat, by omega⟩
    have hj_eq : j = (idx.1 : ℤ) + 1 := by dsimp [idx]; omega
    have hbc : homBC1DO2 N (solve1DO2Helmholtz N h σ q) := fun z hz ↦ by
      have hzm : z ∉ (uniform1DGrid N 1).m0 := (Finset.mem_sdiff.mp hz).2
      rw [uniform1DGrid_m0, Finset.mem_Icc] at hzm
      rw [solve1DO2Helmholtz_def]; split_ifs with h1
      · exact absurd h1 hzm
      · rfl
    have hvec : (fun k : Fin N ↦ solve1DO2Helmholtz N h σ q ((k.1 : ℤ) + 1)) =
        (l1d2h N h σ)⁻¹ *ᵥ fun i : Fin N ↦ q ((i.1 : ℤ) + 1) := by
      ext k; rw [solve1DO2Helmholtz_def]
      have hk : 1 ≤ (k.1 : ℤ) + 1 ∧ (k.1 : ℤ) + 1 ≤ (N : ℤ) := ⟨by omega, by omega⟩
      rw [dite_eq_left hk]
      congr 1; ext; simp
    have hunit : IsUnit (l1d2h N h σ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_l1d2h N hh hσ)
    rw [hj_eq, ← l1d2h_mulVec_eq_op1DO2Helmholtz N hh σ hbc idx, hvec,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  homBC_solve := fun q z hz ↦ by
    have hzm : z ∉ (uniform1DGrid N 1).m0 := (Finset.mem_sdiff.mp hz).2
    rw [uniform1DGrid_m0, Finset.mem_Icc] at hzm
    rw [solve1DO2Helmholtz_def]; split_ifs with h1
    · exact absurd h1 hzm
    · rfl
  unique_of_op_eq_zero := fun u hu_op hu_bc z hz ↦ by
    rw [← nZero_def] at hz
    by_cases hzm : z ∈ (uniform1DGrid N 1).m0
    · rw [uniform1DGrid_m0, Finset.mem_Icc] at hzm
      let idx : Fin N := ⟨(z - 1).toNat, by omega⟩
      have hz_eq : z = (idx.1 : ℤ) + 1 := by dsimp [idx]; omega
      let v : Fin N → ℝ := fun k ↦ u ((k.1 : ℤ) + 1)
      have hlv : l1d2h N h σ *ᵥ v = 0 := by
        ext k
        rw [l1d2h_mulVec_eq_op1DO2Helmholtz N hh σ hu_bc k]
        exact hu_op _ (by rw [uniform1DGrid_m0, Finset.mem_Icc]; omega)
      have hunit : IsUnit (l1d2h N h σ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_l1d2h N hh hσ)
      have hv0 : v = 0 := by
        calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
          _ = ((l1d2h N h σ)⁻¹ * l1d2h N h σ) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hunit]
          _ = (l1d2h N h σ)⁻¹ *ᵥ (l1d2h N h σ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hlv, Matrix.mulVec_zero]
      rw [hz_eq]; exact congr_fun hv0 idx
    · exact hu_bc z (Finset.mem_sdiff.mpr ⟨hz, hzm⟩)

/-- Concrete well-posed `AuxProblem` on `uniform1DGrid N 1` built from `l1d2h N h 0` and the
DST-I fast solver `fst1d2hSolve N`. -/
noncomputable def auxProblem1DO2 (N : ℕ) {h : ℝ} (hh : h ≠ 0) :
    AuxProblem (uniform1DGrid N 1) where
  op := op1DO2 h
  op_add := fun u v x ↦ by simp only [op1DO2_apply, Pi.add_apply]; ring
  op_smul := fun c u x ↦ by simp only [op1DO2_apply, Pi.smul_apply, smul_eq_mul]; ring
  op_local := fun x _ u v huv ↦ by
    have hm1 : x - 1 ∈ (uniform1DGrid N 1).stencil x := by
      rw [uniform1DGrid_stencil, mem_stencil1D]; omega
    have h0 : x ∈ (uniform1DGrid N 1).stencil x := by
      rw [uniform1DGrid_stencil, mem_stencil1D]; omega
    have hp1 : x + 1 ∈ (uniform1DGrid N 1).stencil x := by
      rw [uniform1DGrid_stencil, mem_stencil1D]; omega
    rw [op1DO2_apply, op1DO2_apply, huv _ hm1, huv _ h0, huv _ hp1]
  homBC := homBC1DO2 N
  homBC_zero := fun _ _ ↦ rfl
  homBC_add := fun u v hu hv j hj ↦ by rw [Pi.add_apply, hu j hj, hv j hj, add_zero]
  homBC_smul := fun c u hu j hj ↦ by rw [Pi.smul_apply, smul_eq_mul, hu j hj, mul_zero]
  homBC_of_eq_zero_outside_m0 := fun u hu j hj ↦ hu j (Finset.mem_sdiff.mp hj).2
  solve := solve1DO2 N h
  op_solve := fun q j hj ↦ by
    rw [uniform1DGrid_m0, Finset.mem_Icc] at hj
    let idx : Fin N := ⟨(j - 1).toNat, by omega⟩
    have hj_eq : j = (idx.1 : ℤ) + 1 := by dsimp [idx]; omega
    have hbc : homBC1DO2 N (solve1DO2 N h q) := fun z hz ↦ by
      have hzm : z ∉ (uniform1DGrid N 1).m0 := (Finset.mem_sdiff.mp hz).2
      rw [uniform1DGrid_m0, Finset.mem_Icc] at hzm
      rw [solve1DO2_def]; split_ifs with h1
      · exact absurd h1 hzm
      · rfl
    have hvec : (fun k : Fin N ↦ solve1DO2 N h q ((k.1 : ℤ) + 1)) =
        fst1d2hSolve N (fun i ↦ h ^ 2 * q ((i.1 : ℤ) + 1)) := by
      ext k; rw [solve1DO2_def]
      have hk : 1 ≤ (k.1 : ℤ) + 1 ∧ (k.1 : ℤ) + 1 ≤ (N : ℤ) := ⟨by omega, by omega⟩
      rw [dite_eq_left hk]
      congr 1; ext; simp
    rw [hj_eq, ← l1d2h_zero_mulVec_eq_op1DO2 N hh hbc idx, hvec,
      l1d2h_def, zero_smul, sub_zero, Matrix.smul_mulVec,
      k1d2h_mulVec_fst1d2hSolve, Pi.smul_apply, smul_eq_mul]
    field_simp [hh]
  homBC_solve := fun q z hz ↦ by
    have hzm : z ∉ (uniform1DGrid N 1).m0 := (Finset.mem_sdiff.mp hz).2
    rw [uniform1DGrid_m0, Finset.mem_Icc] at hzm
    rw [solve1DO2_def]; split_ifs with h1
    · exact absurd h1 hzm
    · rfl
  unique_of_op_eq_zero := fun u hu_op hu_bc z hz ↦ by
    rw [← nZero_def] at hz
    by_cases hzm : z ∈ (uniform1DGrid N 1).m0
    · rw [uniform1DGrid_m0, Finset.mem_Icc] at hzm
      let idx : Fin N := ⟨(z - 1).toNat, by omega⟩
      have hz_eq : z = (idx.1 : ℤ) + 1 := by dsimp [idx]; omega
      let v : Fin N → ℝ := fun k ↦ u ((k.1 : ℤ) + 1)
      have hkv : k1d2h N *ᵥ v = 0 := by
        ext k
        have hlk := l1d2h_zero_mulVec_eq_op1DO2 N hh hu_bc k
        have hk_m0 : (k.1 : ℤ) + 1 ∈ (uniform1DGrid N 1).m0 := by
          rw [uniform1DGrid_m0, Finset.mem_Icc]; omega
        rw [hu_op _ hk_m0, l1d2h_def, zero_smul, sub_zero, Matrix.smul_mulVec,
          Pi.smul_apply, smul_eq_mul] at hlk
        exact (mul_eq_zero.mp hlk).resolve_left (one_div_ne_zero (pow_ne_zero 2 hh))
      have hv0 : v = 0 := by
        rw [eq_fst1d2hSolve_of_k1d2h_mulVec (u := v) hkv, fst1d2hSolve_def]
        ext i; simp [Matrix.mulVec, dotProduct]
      rw [hz_eq]; exact congr_fun hv0 idx
    · exact hu_bc z (Finset.mem_sdiff.mpr ⟨hz, hzm⟩)

@[simp, grind =]
theorem auxProblem1DO2_op (N : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (auxProblem1DO2 N hh).op = op1DO2 h := by rfl

@[simp, grind =]
theorem auxProblem1DO2_homBC (N : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (auxProblem1DO2 N hh).homBC = homBC1DO2 N := by rfl

@[simp, grind =]
theorem auxProblem1DO2_solve (N : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (auxProblem1DO2 N hh).solve = solve1DO2 N h := by rfl

/-- `auxProblem1DO2Helmholtz N hh hσ` satisfies `ExteriorUnique` for every interior grid subset
`mPlus` via positive definiteness of `-l1d2h N h σ` (`σ ≥ 0`). -/
theorem exteriorUnique_auxProblem1DO2Helmholtz (N : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ)
    (mPlus : Finset ℤ) :
    ExteriorUnique (auxProblem1DO2Helmholtz N hh hσ) mPlus := by
  rw [exteriorUnique_iff]
  intro w hw_minus hw_plus hw_bc z hz
  let v : Fin N → ℝ := fun k ↦ w ((k.1 : ℤ) + 1)
  have hdot : star v ⬝ᵥ ((-l1d2h N h σ) *ᵥ v) = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Pi.star_apply, star_trivial, Matrix.neg_mulVec, Pi.neg_apply,
      l1d2h_mulVec_eq_op1DO2Helmholtz N hh σ hw_bc k]
    by_cases hkp : (k.1 : ℤ) + 1 ∈ mPlus
    · have hwk : v k = 0 := hw_plus _ hkp
      rw [hwk, zero_mul]
    · have hkm : (k.1 : ℤ) + 1 ∈ mMinus (uniform1DGrid N 1) mPlus := by
        rw [mem_mMinus, uniform1DGrid_m0, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hkp⟩
      have hop0 : op1DO2Helmholtz h σ w ((k.1 : ℤ) + 1) = 0 := hw_minus _ hkm
      rw [hop0, neg_zero, mul_zero]
  have hmul0 : (-l1d2h N h σ) *ᵥ v = 0 :=
    (posDef_neg_l1d2h N hh hσ).posSemidef.dotProduct_mulVec_zero_iff.mp hdot
  have hlv : l1d2h N h σ *ᵥ v = 0 := by
    ext k
    have hk := congr_fun hmul0 k
    rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at hk
    exact hk
  have hunit : IsUnit (l1d2h N h σ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_l1d2h N hh hσ)
  have hv0 : v = 0 := by
    calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((l1d2h N h σ)⁻¹ * l1d2h N h σ) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (l1d2h N h σ)⁻¹ *ᵥ (l1d2h N h σ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hlv, Matrix.mulVec_zero]
  have hzm0 : z ∈ (uniform1DGrid N 1).m0 :=
    mMinus_subset_m0 _ _ (gammaMinus_subset_mMinus _ _ hz)
  rw [uniform1DGrid_m0, Finset.mem_Icc] at hzm0
  let idx : Fin N := ⟨(z - 1).toNat, by omega⟩
  have hz_eq : z = (idx.1 : ℤ) + 1 := by dsimp [idx]; omega
  rw [hz_eq]; exact congr_fun hv0 idx

/-- `auxProblem1DO2 N hh` satisfies `ExteriorUnique` for every interior grid subset `mPlus`. -/
theorem exteriorUnique_auxProblem1DO2 (N : ℕ) {h : ℝ} (hh : h ≠ 0) (mPlus : Finset ℤ) :
    ExteriorUnique (auxProblem1DO2 N hh) mPlus := by
  rw [exteriorUnique_iff]
  intro w hw_minus hw_plus hw_bc z hz
  have hw_minus' : ∀ x ∈ mMinus (uniform1DGrid N 1) mPlus,
      (auxProblem1DO2Helmholtz N hh (le_rfl : (0 : ℝ) ≤ 0)).op w x = 0 := by
    intro x hx
    change op1DO2Helmholtz h 0 w x = 0
    rw [op1DO2Helmholtz_zero]
    exact hw_minus x hx
  exact (exteriorUnique_iff _ _).mp
    (exteriorUnique_auxProblem1DO2Helmholtz N hh le_rfl mPlus) w hw_minus' hw_plus hw_bc z hz

/-- Unconditional reduced BEP equivalence on `auxProblem1DO2 N hh`. -/
theorem bep_reduced_1dO2_iff {N : ℕ} {h : ℝ} (hh : h ≠ 0) {mPlus : Finset ℤ}
    (hmPlus : mPlus ⊆ (uniform1DGrid N 1).m0)
    (hnPlus : nPlus (uniform1DGrid N 1) mPlus ⊆ (uniform1DGrid N 1).m0)
    (u_γ : gamma (uniform1DGrid N 1) mPlus → ℝ) (f : ℤ → ℝ) :
    gammaToGammaPlus (uniform1DGrid N 1) mPlus u_γ -
        projGammaPlus (auxProblem1DO2 N hh) mPlus u_γ =
        traceOn (gammaPlus (uniform1DGrid N 1) mPlus)
          (particularSol (auxProblem1DO2 N hh) mPlus f) ↔
      ∃ u : ℤ → ℝ, (∀ x ∈ mPlus, op1DO2 h u x = f x) ∧
        traceOn (gamma (uniform1DGrid N 1) mPlus) u = u_γ :=
  bep_reduced_exteriorUnique_iff (auxProblem1DO2 N hh) hmPlus hnPlus
    (exteriorUnique_auxProblem1DO2 N hh mPlus) u_γ f

/-- Unconditional PDE-trace equivalence for `BoundaryEqs1DO2` on `auxProblem1DO2 N hh`. -/
theorem boundaryEqs1DO2_1dO2_iff_exists_sol {N : ℕ} {h : ℝ} (hh : h ≠ 0) {mPlus : Finset ℤ}
    (hmPlus : mPlus ⊆ (uniform1DGrid N 1).m0)
    (hnPlus : nPlus (uniform1DGrid N 1) mPlus ⊆ (uniform1DGrid N 1).m0)
    (x₀ a b u_a u_b : ℝ) (f : ℤ → ℝ)
    (u_γ : gamma (uniform1DGrid N 1) mPlus → ℝ) :
    BoundaryEqs1DO2 (auxProblem1DO2 N hh) mPlus x₀ h a b u_a u_b f u_γ ↔
      (∃ u : ℤ → ℝ, (∀ x ∈ mPlus, op1DO2 h u x = f x) ∧
        traceOn (gamma (uniform1DGrid N 1) mPlus) u = u_γ) ∧
      (∑ x : gamma (uniform1DGrid N 1) mPlus, u_γ x * phi1Node x₀ h x.1 a = u_a) ∧
      (∑ x : gamma (uniform1DGrid N 1) mPlus, u_γ x * phi1Node x₀ h x.1 b = u_b) :=
  boundaryEqs1DO2_iff_exists_sol (auxProblem1DO2 N hh) hmPlus hnPlus
    (exteriorUnique_auxProblem1DO2 N hh mPlus) x₀ h a b u_a u_b f u_γ

/-- Centered second-order 2D 5-point modified-Helmholtz operator on `ℤ × ℤ → ℝ`. -/
noncomputable def op2DO2Helmholtz (h σ : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (u (p.1 - 1, p.2) + u (p.1 + 1, p.2) + u (p.1, p.2 - 1) + u (p.1, p.2 + 1) - 4 * u p) /
      h ^ 2 - σ * u p

theorem op2DO2Helmholtz_def (h σ : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    op2DO2Helmholtz h σ u p =
      (u (p.1 - 1, p.2) + u (p.1 + 1, p.2) + u (p.1, p.2 - 1) + u (p.1, p.2 + 1) - 4 * u p) /
          h ^ 2 - σ * u p := by rfl

@[simp, grind =]
theorem op2DO2Helmholtz_apply (h σ : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    op2DO2Helmholtz h σ u p =
      (u (p.1 - 1, p.2) + u (p.1 + 1, p.2) + u (p.1, p.2 - 1) + u (p.1, p.2 + 1) - 4 * u p) /
          h ^ 2 - σ * u p := by rfl

/-- Centered second-order 2D 5-point Laplacian (`σ = 0`) on `ℤ × ℤ → ℝ`. -/
noncomputable def op2DO2 (h : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  op2DO2Helmholtz h 0 u p

@[simp, grind =]
theorem op2DO2_apply (h : ℝ) (u : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    op2DO2 h u p =
      (u (p.1 - 1, p.2) + u (p.1 + 1, p.2) + u (p.1, p.2 - 1) + u (p.1, p.2 + 1) - 4 * u p) /
        h ^ 2 := by
  simp [op2DO2, op2DO2Helmholtz_apply]

/-- Homogeneous Dirichlet auxiliary boundary condition `u = 0` on `N⁰ \ M⁰` for
`uniform2DGrid Nx Ny 1`. -/
def homBC2DO2 (Nx Ny : ℕ) (u : ℤ × ℤ → ℝ) : Prop :=
  ∀ p ∈ nZero (uniform2DGrid Nx Ny 1) \ (uniform2DGrid Nx Ny 1).m0, u p = 0

theorem homBC2DO2_iff (Nx Ny : ℕ) (u : ℤ × ℤ → ℝ) :
    homBC2DO2 Nx Ny u ↔
      ∀ p ∈ nZero (uniform2DGrid Nx Ny 1) \ (uniform2DGrid Nx Ny 1).m0, u p = 0 := by rfl

/-- Auxiliary 2D O2 modified-Helmholtz solver on `uniform2DGrid Nx Ny 1` via
`(l2d2h Nx Ny h σ)⁻¹`. -/
noncomputable def solve2DO2Helmholtz (Nx Ny : ℕ) (h σ : ℝ) (q : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  if hp : (1 ≤ p.1 ∧ p.1 ≤ (Nx : ℤ)) ∧ (1 ≤ p.2 ∧ p.2 ≤ (Ny : ℤ)) then
    ((l2d2h Nx Ny h σ)⁻¹ *ᵥ fun r : Fin Ny × Fin Nx ↦ q ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1))
      (⟨(p.2 - 1).toNat, by omega⟩, ⟨(p.1 - 1).toNat, by omega⟩)
  else 0

theorem solve2DO2Helmholtz_def (Nx Ny : ℕ) (h σ : ℝ) (q : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    solve2DO2Helmholtz Nx Ny h σ q p =
      if hp : (1 ≤ p.1 ∧ p.1 ≤ (Nx : ℤ)) ∧ (1 ≤ p.2 ∧ p.2 ≤ (Ny : ℤ)) then
        ((l2d2h Nx Ny h σ)⁻¹ *ᵥ fun r : Fin Ny × Fin Nx ↦ q ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1))
          (⟨(p.2 - 1).toNat, by omega⟩, ⟨(p.1 - 1).toNat, by omega⟩)
      else 0 := by rfl

private lemma mem_sdiff_uniform2DGrid_of_neighbor {Nx Ny : ℕ} {p q : ℤ × ℤ}
    (hp : p ∈ (uniform2DGrid Nx Ny 1).m0) (hq_st : q ∈ stencil2D 1 p)
    (hq_not : q ∉ (uniform2DGrid Nx Ny 1).m0) :
    q ∈ nZero (uniform2DGrid Nx Ny 1) \ (uniform2DGrid Nx Ny 1).m0 := by
  rw [Finset.mem_sdiff, mem_nZero]
  exact ⟨⟨p, hp, hq_st⟩, hq_not⟩

/-- Identification of `(l2d2h Nx Ny h σ *ᵥ ·)` with `op2DO2Helmholtz h σ` under `homBC2DO2`. -/
theorem l2d2h_mulVec_eq_op2DO2Helmholtz (Nx Ny : ℕ) {h : ℝ} (hh : h ≠ 0) (σ : ℝ)
    {u : ℤ × ℤ → ℝ} (hu_bc : homBC2DO2 Nx Ny u) (i : Fin Ny × Fin Nx) :
    (l2d2h Nx Ny h σ *ᵥ fun r : Fin Ny × Fin Nx ↦ u ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1)) i =
      op2DO2Helmholtz h σ u ((i.2.1 : ℤ) + 1, (i.1.1 : ℤ) + 1) := by
  let v : Fin Ny × Fin Nx → ℝ := fun r ↦ u ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1)
  let vx : Fin Nx → ℝ := fun kx ↦ u ((kx.1 : ℤ) + 1, (i.1.1 : ℤ) + 1)
  let vy : Fin Ny → ℝ := fun ky ↦ u ((i.2.1 : ℤ) + 1, (ky.1 : ℤ) + 1)
  have hp_m0 : ((i.2.1 : ℤ) + 1, (i.1.1 : ℤ) + 1) ∈ (uniform2DGrid Nx Ny 1).m0 := by
    rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have h1 : ((k1d2h Ny ⊗ₖ (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) *ᵥ v) i =
      (k1d2h Ny *ᵥ vy) i.1 := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ky _ ↦ ?_
    rw [Finset.sum_eq_single i.2]
    · simp [Matrix.kroneckerMap_apply, v, vy]
    · intro kx _ hkx
      simp [Matrix.kroneckerMap_apply, Ne.symm hkx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : (((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ k1d2h Nx) *ᵥ v) i =
      (k1d2h Nx *ᵥ vx) i.2 := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
    · refine Finset.sum_congr rfl fun kx _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, v, vx]
    · intro ky _ hky
      refine Finset.sum_eq_zero fun kx _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, Ne.symm hky]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hxL : dirichletExt vx ((i.2.1 : ℤ) - 1) = u ((i.2.1 : ℤ) + 1 - 1, (i.1.1 : ℤ) + 1) := by
    by_cases hx0 : i.2.1 = 0
    · rw [hx0, Nat.cast_zero, zero_sub, dirichletExt_neg_one, zero_add, sub_self]
      symm; refine hu_bc _ (mem_sdiff_uniform2DGrid_of_neighbor hp_m0 ?_ ?_)
      · rw [mem_stencil2D]; dsimp; omega
      · rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
    · let km : Fin Nx := ⟨i.2.1 - 1, by omega⟩
      have hcast : (i.2.1 : ℤ) - 1 = (km.1 : ℤ) := by dsimp [km]; omega
      rw [hcast, dirichletExt_cast]; dsimp [vx, km]; congr 1; ext <;> simp; omega
  have hxR : dirichletExt vx ((i.2.1 : ℤ) + 1) = u ((i.2.1 : ℤ) + 1 + 1, (i.1.1 : ℤ) + 1) := by
    by_cases hxN : i.2.1 + 1 = Nx
    · have hcast : (i.2.1 : ℤ) + 1 = (Nx : ℤ) := by exact_mod_cast hxN
      rw [hcast, dirichletExt_length]
      symm; refine hu_bc _ (mem_sdiff_uniform2DGrid_of_neighbor hp_m0 ?_ ?_)
      · rw [mem_stencil2D]; dsimp; omega
      · rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
    · let kp : Fin Nx := ⟨i.2.1 + 1, by omega⟩
      have hcast : (i.2.1 : ℤ) + 1 = (kp.1 : ℤ) := by dsimp [kp]
      rw [hcast, dirichletExt_cast]
  have hyL : dirichletExt vy ((i.1.1 : ℤ) - 1) = u ((i.2.1 : ℤ) + 1, (i.1.1 : ℤ) + 1 - 1) := by
    by_cases hy0 : i.1.1 = 0
    · rw [hy0, Nat.cast_zero, zero_sub, dirichletExt_neg_one, zero_add, sub_self]
      symm; refine hu_bc _ (mem_sdiff_uniform2DGrid_of_neighbor hp_m0 ?_ ?_)
      · rw [mem_stencil2D]; dsimp; omega
      · rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
    · let km : Fin Ny := ⟨i.1.1 - 1, by omega⟩
      have hcast : (i.1.1 : ℤ) - 1 = (km.1 : ℤ) := by dsimp [km]; omega
      rw [hcast, dirichletExt_cast]; dsimp [vy, km]; congr 1; ext <;> simp; omega
  have hyR : dirichletExt vy ((i.1.1 : ℤ) + 1) = u ((i.2.1 : ℤ) + 1, (i.1.1 : ℤ) + 1 + 1) := by
    by_cases hyN : i.1.1 + 1 = Ny
    · have hcast : (i.1.1 : ℤ) + 1 = (Ny : ℤ) := by exact_mod_cast hyN
      rw [hcast, dirichletExt_length]
      symm; refine hu_bc _ (mem_sdiff_uniform2DGrid_of_neighbor hp_m0 ?_ ?_)
      · rw [mem_stencil2D]; dsimp; omega
      · rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
    · let kp : Fin Ny := ⟨i.1.1 + 1, by omega⟩
      have hcast : (i.1.1 : ℤ) + 1 = (kp.1 : ℤ) := by dsimp [kp]
      rw [hcast, dirichletExt_cast]
  rw [l2d2h_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, h1, h2, k1d2h_mulVec, k1d2h_mulVec, hxL, hxR, hyL, hyR, op2DO2Helmholtz_apply]
  change (1 / h ^ 2) *
      ((u ((i.2.1 : ℤ) + 1, (i.1.1 : ℤ) + 1 - 1) - 2 * u ((i.2.1 : ℤ) + 1, (i.1.1 : ℤ) + 1) +
        u ((i.2.1 : ℤ) + 1, (i.1.1 : ℤ) + 1 + 1)) +
       (u ((i.2.1 : ℤ) + 1 - 1, (i.1.1 : ℤ) + 1) - 2 * u ((i.2.1 : ℤ) + 1, (i.1.1 : ℤ) + 1) +
        u ((i.2.1 : ℤ) + 1 + 1, (i.1.1 : ℤ) + 1))) -
      σ * u ((i.2.1 : ℤ) + 1, (i.1.1 : ℤ) + 1) = _
  field_simp [hh]; ring

/-- Concrete well-posed 2D O2 modified-Helmholtz `AuxProblem` on `uniform2DGrid Nx Ny 1`
(`σ ≥ 0`). -/
noncomputable def auxProblem2DO2Helmholtz (Nx Ny : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ) :
    AuxProblem (uniform2DGrid Nx Ny 1) where
  op := op2DO2Helmholtz h σ
  op_add := fun u v p ↦ by simp only [op2DO2Helmholtz_apply, Pi.add_apply]; ring
  op_smul := fun c u p ↦ by simp only [op2DO2Helmholtz_apply, Pi.smul_apply, smul_eq_mul]; ring
  op_local := fun p _ u v huv ↦ by
    have hst (dx dy : ℤ) (hdx : -1 ≤ dx ∧ dx ≤ 1) (hdy : -1 ≤ dy ∧ dy ≤ 1) :
        (p.1 + dx, p.2 + dy) ∈ (uniform2DGrid Nx Ny 1).stencil p := by
      rw [uniform2DGrid_stencil, mem_stencil2D]; dsimp; omega
    have hxm : u (p.1 - 1, p.2) = v (p.1 - 1, p.2) := by
      simpa [sub_eq_add_neg] using
        huv (p.1 + (-1), p.2 + 0) (hst (-1) 0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    have hxp : u (p.1 + 1, p.2) = v (p.1 + 1, p.2) := by
      simpa using huv (p.1 + 1, p.2 + 0) (hst 1 0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    have hym : u (p.1, p.2 - 1) = v (p.1, p.2 - 1) := by
      simpa [sub_eq_add_neg] using
        huv (p.1 + 0, p.2 + (-1)) (hst 0 (-1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    have hyp : u (p.1, p.2 + 1) = v (p.1, p.2 + 1) := by
      simpa using huv (p.1 + 0, p.2 + 1) (hst 0 1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    have h00 : u p = v p := by
      simpa using huv (p.1 + 0, p.2 + 0) (hst 0 0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    rw [op2DO2Helmholtz_apply, op2DO2Helmholtz_apply, hxm, hxp, hym, hyp, h00]
  homBC := homBC2DO2 Nx Ny
  homBC_zero := fun _ _ ↦ rfl
  homBC_add := fun u v hu hv p hp ↦ by rw [Pi.add_apply, hu p hp, hv p hp, add_zero]
  homBC_smul := fun c u hu p hp ↦ by rw [Pi.smul_apply, smul_eq_mul, hu p hp, mul_zero]
  homBC_of_eq_zero_outside_m0 := fun u hu p hp ↦ hu p (Finset.mem_sdiff.mp hp).2
  solve := solve2DO2Helmholtz Nx Ny h σ
  op_solve := fun q p hp ↦ by
    rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    let idx : Fin Ny × Fin Nx := (⟨(p.2 - 1).toNat, by omega⟩, ⟨(p.1 - 1).toNat, by omega⟩)
    have hp_eq : p = ((idx.2.1 : ℤ) + 1, (idx.1.1 : ℤ) + 1) := by
      ext <;> dsimp [idx] <;> omega
    have hbc : homBC2DO2 Nx Ny (solve2DO2Helmholtz Nx Ny h σ q) := fun z hz ↦ by
      have hzm : z ∉ (uniform2DGrid Nx Ny 1).m0 := (Finset.mem_sdiff.mp hz).2
      rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hzm
      rw [solve2DO2Helmholtz_def]; split_ifs with h1
      · exact absurd h1 hzm
      · rfl
    have hvec : (fun r : Fin Ny × Fin Nx ↦
          solve2DO2Helmholtz Nx Ny h σ q ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1)) =
        (l2d2h Nx Ny h σ)⁻¹ *ᵥ
          fun r : Fin Ny × Fin Nx ↦ q ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1) := by
      ext r; rw [solve2DO2Helmholtz_def]
      have hr : (1 ≤ (r.2.1 : ℤ) + 1 ∧ (r.2.1 : ℤ) + 1 ≤ (Nx : ℤ)) ∧
          (1 ≤ (r.1.1 : ℤ) + 1 ∧ (r.1.1 : ℤ) + 1 ≤ (Ny : ℤ)) :=
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      rw [dite_eq_left (by dsimp; exact hr)]
      congr 1; ext <;> simp
    have hunit : IsUnit (l2d2h Nx Ny h σ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_l2d2h Nx Ny hh hσ)
    rw [hp_eq, ← l2d2h_mulVec_eq_op2DO2Helmholtz Nx Ny hh σ hbc idx, hvec,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  homBC_solve := fun q z hz ↦ by
    have hzm : z ∉ (uniform2DGrid Nx Ny 1).m0 := (Finset.mem_sdiff.mp hz).2
    rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hzm
    rw [solve2DO2Helmholtz_def]; split_ifs with h1
    · exact absurd h1 hzm
    · rfl
  unique_of_op_eq_zero := fun u hu_op hu_bc z hz ↦ by
    rw [← nZero_def] at hz
    by_cases hzm : z ∈ (uniform2DGrid Nx Ny 1).m0
    · rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hzm
      let idx : Fin Ny × Fin Nx := (⟨(z.2 - 1).toNat, by omega⟩, ⟨(z.1 - 1).toNat, by omega⟩)
      have hz_eq : z = ((idx.2.1 : ℤ) + 1, (idx.1.1 : ℤ) + 1) := by
        ext <;> dsimp [idx] <;> omega
      let v : Fin Ny × Fin Nx → ℝ := fun r ↦ u ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1)
      have hlv : l2d2h Nx Ny h σ *ᵥ v = 0 := by
        ext r
        rw [l2d2h_mulVec_eq_op2DO2Helmholtz Nx Ny hh σ hu_bc r]
        refine hu_op _ ?_
        rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hunit : IsUnit (l2d2h Nx Ny h σ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_l2d2h Nx Ny hh hσ)
      have hv0 : v = 0 := by
        calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
          _ = ((l2d2h Nx Ny h σ)⁻¹ * l2d2h Nx Ny h σ) *ᵥ v := by
              rw [Matrix.nonsing_inv_mul _ hunit]
          _ = (l2d2h Nx Ny h σ)⁻¹ *ᵥ (l2d2h Nx Ny h σ *ᵥ v) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hlv, Matrix.mulVec_zero]
      rw [hz_eq]; exact congr_fun hv0 idx
    · exact hu_bc z (Finset.mem_sdiff.mpr ⟨hz, hzm⟩)

/-- Concrete 2D O2 Poisson (`σ = 0`) `AuxProblem` on `uniform2DGrid Nx Ny 1`. -/
noncomputable def auxProblem2DO2 (Nx Ny : ℕ) {h : ℝ} (hh : h ≠ 0) :
    AuxProblem (uniform2DGrid Nx Ny 1) :=
  auxProblem2DO2Helmholtz Nx Ny hh (le_rfl : (0 : ℝ) ≤ 0)

@[simp, grind =]
theorem auxProblem2DO2_op (Nx Ny : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (auxProblem2DO2 Nx Ny hh).op = op2DO2Helmholtz h 0 := by rfl

@[simp, grind =]
theorem auxProblem2DO2_homBC (Nx Ny : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (auxProblem2DO2 Nx Ny hh).homBC = homBC2DO2 Nx Ny := by rfl

@[simp, grind =]
theorem auxProblem2DO2_solve (Nx Ny : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (auxProblem2DO2 Nx Ny hh).solve = solve2DO2Helmholtz Nx Ny h 0 := by rfl

/-- `auxProblem2DO2Helmholtz Nx Ny hh hσ` satisfies `ExteriorUnique` for *every* 2D domain subset
`mPlus : Finset (ℤ × ℤ)` via positive definiteness of `-l2d2h Nx Ny h σ` (`σ ≥ 0`). -/
theorem exteriorUnique_auxProblem2DO2Helmholtz (Nx Ny : ℕ) {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ)
    (mPlus : Finset (ℤ × ℤ)) :
    ExteriorUnique (auxProblem2DO2Helmholtz Nx Ny hh hσ) mPlus := by
  rw [exteriorUnique_iff]
  intro w hw_minus hw_plus hw_bc z hz
  let v : Fin Ny × Fin Nx → ℝ := fun r ↦ w ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1)
  have hdot : star v ⬝ᵥ ((-l2d2h Nx Ny h σ) *ᵥ v) = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Pi.star_apply, star_trivial, Matrix.neg_mulVec, Pi.neg_apply,
      l2d2h_mulVec_eq_op2DO2Helmholtz Nx Ny hh σ hw_bc r]
    by_cases hrp : ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1) ∈ mPlus
    · have hwr : v r = 0 := hw_plus _ hrp
      rw [hwr, zero_mul]
    · have hrm : ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1) ∈
          mMinus (uniform2DGrid Nx Ny 1) mPlus := by
        rw [mem_mMinus, uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hrp⟩
      have hop0 : op2DO2Helmholtz h σ w ((r.2.1 : ℤ) + 1, (r.1.1 : ℤ) + 1) = 0 :=
        hw_minus _ hrm
      rw [hop0, neg_zero, mul_zero]
  have hmul0 : (-l2d2h Nx Ny h σ) *ᵥ v = 0 :=
    (posDef_neg_l2d2h Nx Ny hh hσ).posSemidef.dotProduct_mulVec_zero_iff.mp hdot
  have hlv : l2d2h Nx Ny h σ *ᵥ v = 0 := by
    ext r
    have hr := congr_fun hmul0 r
    rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at hr
    exact hr
  have hunit : IsUnit (l2d2h Nx Ny h σ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_l2d2h Nx Ny hh hσ)
  have hv0 : v = 0 := by
    calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((l2d2h Nx Ny h σ)⁻¹ * l2d2h Nx Ny h σ) *ᵥ v := by
          rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (l2d2h Nx Ny h σ)⁻¹ *ᵥ (l2d2h Nx Ny h σ *ᵥ v) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hlv, Matrix.mulVec_zero]
  have hzm0 : z ∈ (uniform2DGrid Nx Ny 1).m0 :=
    mMinus_subset_m0 _ _ (gammaMinus_subset_mMinus _ _ hz)
  rw [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hzm0
  let idx : Fin Ny × Fin Nx := (⟨(z.2 - 1).toNat, by omega⟩, ⟨(z.1 - 1).toNat, by omega⟩)
  have hz_eq : z = ((idx.2.1 : ℤ) + 1, (idx.1.1 : ℤ) + 1) := by
    ext <;> dsimp [idx] <;> omega
  rw [hz_eq]; exact congr_fun hv0 idx

/-- Unconditional 2D O2 reduced BEP equivalence for arbitrary 2D
complex geometry `mPlus` and `σ ≥ 0`. -/
theorem bep_reduced_2dO2_iff {Nx Ny : ℕ} {h σ : ℝ} (hh : h ≠ 0) (hσ : 0 ≤ σ)
    {mPlus : Finset (ℤ × ℤ)}
    (hmPlus : mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    (hnPlus : nPlus (uniform2DGrid Nx Ny 1) mPlus ⊆ (uniform2DGrid Nx Ny 1).m0)
    (u_γ : gamma (uniform2DGrid Nx Ny 1) mPlus → ℝ) (f : ℤ × ℤ → ℝ) :
    gammaToGammaPlus (uniform2DGrid Nx Ny 1) mPlus u_γ -
        projGammaPlus (auxProblem2DO2Helmholtz Nx Ny hh hσ) mPlus u_γ =
        traceOn (gammaPlus (uniform2DGrid Nx Ny 1) mPlus)
          (particularSol (auxProblem2DO2Helmholtz Nx Ny hh hσ) mPlus f) ↔
      ∃ u : ℤ × ℤ → ℝ, (∀ p ∈ mPlus, op2DO2Helmholtz h σ u p = f p) ∧
        traceOn (gamma (uniform2DGrid Nx Ny 1) mPlus) u = u_γ :=
  bep_reduced_exteriorUnique_iff (auxProblem2DO2Helmholtz Nx Ny hh hσ) hmPlus hnPlus
    (exteriorUnique_auxProblem2DO2Helmholtz Nx Ny hh hσ mPlus) u_γ f

end ConcreteAuxInstances

/-! ### 3. Indefinite Helmholtz Exterior-Resonance Counterexample & Augmented BEP `ω`-Witness -/

section ErrataWitnesses

/-- Well-posed indefinite Helmholtz (`h = 1, σ = -2`) auxiliary problem on `uniform1DGrid 4 1`
(`op u j = op1DO2Helmholtz 1 (-2) u j = u (j - 1) + u (j + 1)`). On `M⁰ = {1, 2, 3, 4}` with
homogeneous Dirichlet BC `u(0) = u(5) = 0`, the system matrix
`[[0,1,0,0],[1,0,1,0],[0,1,0,1],[0,0,1,0]]` has determinant `1` and exact inverse
`(q 2 - q 4, q 1, q 4, q 3 - q 1)`. -/
noncomputable def auxProblem1DO2HelmholtzResonant : AuxProblem (uniform1DGrid 4 1) where
  op := op1DO2Helmholtz 1 (-2)
  op_add := fun u v x ↦ by simp only [op1DO2Helmholtz_apply, op1DO2_apply, Pi.add_apply]; ring
  op_smul := fun c u x ↦ by
    simp only [op1DO2Helmholtz_apply, op1DO2_apply, Pi.smul_apply, smul_eq_mul]; ring
  op_local := fun x _ u v huv ↦ by
    have hm1 : x - 1 ∈ (uniform1DGrid 4 1).stencil x := by
      rw [uniform1DGrid_stencil, mem_stencil1D]; omega
    have h0 : x ∈ (uniform1DGrid 4 1).stencil x := by
      rw [uniform1DGrid_stencil, mem_stencil1D]; omega
    have hp1 : x + 1 ∈ (uniform1DGrid 4 1).stencil x := by
      rw [uniform1DGrid_stencil, mem_stencil1D]; omega
    rw [op1DO2Helmholtz_apply, op1DO2Helmholtz_apply, op1DO2_apply, op1DO2_apply,
      huv _ hm1, huv _ h0, huv _ hp1]
  homBC := homBC1DO2 4
  homBC_zero := fun _ _ ↦ rfl
  homBC_add := fun u v hu hv j hj ↦ by rw [Pi.add_apply, hu j hj, hv j hj, add_zero]
  homBC_smul := fun c u hu j hj ↦ by rw [Pi.smul_apply, smul_eq_mul, hu j hj, mul_zero]
  homBC_of_eq_zero_outside_m0 := fun u hu j hj ↦ hu j (Finset.mem_sdiff.mp hj).2
  solve := fun q j ↦
    if j = 1 then q 2 - q 4
    else if j = 2 then q 1
    else if j = 3 then q 4
    else if j = 4 then q 3 - q 1
    else 0
  op_solve := fun q j hj ↦ by
    rw [uniform1DGrid_m0, Finset.mem_Icc] at hj
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl <;>
      · simp only [op1DO2Helmholtz_apply, op1DO2_apply]
        norm_num only [Int.reduceSub, Int.reduceAdd, Int.reduceEq, ↓reduceIte, one_pow, div_one]
        ring
  homBC_solve := fun q z hz ↦ by
    have hzm : z ∉ (uniform1DGrid 4 1).m0 := (Finset.mem_sdiff.mp hz).2
    rw [uniform1DGrid_m0, Finset.mem_Icc] at hzm
    dsimp only; split_ifs <;> first | rfl | omega
  unique_of_op_eq_zero := fun u hu_op hu_bc z hz ↦ by
    rw [← nZero_def, nZero_uniform1DGrid (by omega : 1 ≤ 4) 1, Finset.mem_Icc] at hz
    have hu0 : u 0 = 0 := hu_bc 0 (zero_mem_sdiff_uniform1DGrid (by omega : 0 < 4))
    have hu5 : u 5 = 0 := by
      simpa using hu_bc ((4 : ℤ) + 1) (succ_mem_sdiff_uniform1DGrid (by omega : 0 < 4))
    have hop1 := hu_op 1 (by rw [uniform1DGrid_m0, Finset.mem_Icc]; omega)
    have hop2 := hu_op 2 (by rw [uniform1DGrid_m0, Finset.mem_Icc]; omega)
    have hop3 := hu_op 3 (by rw [uniform1DGrid_m0, Finset.mem_Icc]; omega)
    have hop4 := hu_op 4 (by rw [uniform1DGrid_m0, Finset.mem_Icc]; omega)
    simp only [op1DO2Helmholtz_apply, op1DO2_apply] at hop1 hop2 hop3 hop4
    norm_num at hop1 hop2 hop3 hop4
    have hz_cases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
    rcases hz_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- **Source erratum counterexample (`schemes.tex:158-164`, )**:
for the well-posed indefinite Helmholtz auxiliary problem `auxProblem1DO2HelmholtzResonant`
(`h = 1, σ = -2` on `uniform1DGrid 4 1`, `mPlus = {2, 3}`, `N⁺ = {1, 2, 3, 4} = M⁰`), the boundary
density `u_γ(1) = 1`, `u_γ(2) = u_γ(3) = u_γ(4) = 0` satisfies the reduced BEP
`u_{γ⁺} - P_{γ⁺} u_γ = Tr_{γ⁺} (G_h 0)` on `γ⁺ = {2, 3}`, yet there is *no* grid function `u`
solving `aux.op u = 0` on `M⁺` with full boundary trace `Tr_γ u = u_γ` (demonstrating the
necessity of `ExteriorUnique` when `σ < 0`). -/
theorem bep_reduced_helmholtz_exterior_resonance_counterexample :
    let grid := uniform1DGrid 4 1
    let aux := auxProblem1DO2HelmholtzResonant
    let mPlus := Finset.Icc (2 : ℤ) 3
    let u_γ : gamma grid mPlus → ℝ := fun x ↦ if x.1 = 1 then 1 else 0
    mPlus ⊆ grid.m0 ∧ nPlus grid mPlus ⊆ grid.m0 ∧
      (gammaToGammaPlus grid mPlus u_γ - projGammaPlus aux mPlus u_γ =
        traceOn (gammaPlus grid mPlus) (particularSol aux mPlus 0)) ∧
      ¬ (∃ u : ℤ → ℝ, (∀ x ∈ mPlus, aux.op u x = (0 : ℤ → ℝ) x) ∧
          traceOn (gamma grid mPlus) u = u_γ) := by
  intro grid aux mPlus u_γ
  have hmPlus : mPlus ⊆ grid.m0 := fun x hx ↦ by
    dsimp only [grid, mPlus] at hx ⊢
    rw [Finset.mem_Icc] at hx
    rw [uniform1DGrid_m0, Finset.mem_Icc]; omega
  have hnPlus : nPlus grid mPlus ⊆ grid.m0 := by
    dsimp only [grid, mPlus]
    have hnp := nPlus_uniform1DGrid_strip (N := 4) (n := 1) (by omega)
    norm_num at hnp
    intro x hx; rw [hnp] at hx; rw [uniform1DGrid_m0]; exact hx
  have h1_gamma : (1 : ℤ) ∈ gamma grid mPlus := by
    dsimp only [grid, mPlus]
    have hg := gamma_uniform1DGrid_strip (N := 4) (n := 1) le_rfl le_rfl
    norm_num at hg; rw [hg]; decide
  have hop_v0 : ∀ y ∈ mMinus grid mPlus,
      aux.op (zeroExtOn (gamma grid mPlus) u_γ) y = 0 := by
    intro y hy
    rcases mem_mMinus.mp hy with ⟨hym0, hynp⟩
    dsimp only [grid, mPlus] at hym0 hynp
    rw [uniform1DGrid_m0, Finset.mem_Icc] at hym0
    rw [Finset.mem_Icc] at hynp
    have hy_cases : y = 1 ∨ y = 4 := by omega
    have hv0_0 : zeroExtOn (gamma grid mPlus) u_γ 0 = 0 := by
      refine zeroExtOn_of_notMem _ fun h0 ↦ ?_
      have h0m := gamma_subset_m0 hnPlus h0
      dsimp only [grid] at h0m; rw [uniform1DGrid_m0, Finset.mem_Icc] at h0m; omega
    have hv0_2 : zeroExtOn (gamma grid mPlus) u_γ 2 = 0 := by
      by_cases h2 : (2 : ℤ) ∈ gamma grid mPlus
      · rw [zeroExtOn_of_mem _ h2]; simp [u_γ]
      · exact zeroExtOn_of_notMem _ h2
    have hv0_3 : zeroExtOn (gamma grid mPlus) u_γ 3 = 0 := by
      by_cases h3 : (3 : ℤ) ∈ gamma grid mPlus
      · rw [zeroExtOn_of_mem _ h3]; simp [u_γ]
      · exact zeroExtOn_of_notMem _ h3
    have hv0_5 : zeroExtOn (gamma grid mPlus) u_γ 5 = 0 := by
      refine zeroExtOn_of_notMem _ fun h5 ↦ ?_
      have h5m := gamma_subset_m0 hnPlus h5
      dsimp only [grid] at h5m; rw [uniform1DGrid_m0, Finset.mem_Icc] at h5m; omega
    rcases hy_cases with rfl | rfl
    · change op1DO2Helmholtz 1 (-2) (zeroExtOn (gamma grid mPlus) u_γ) 1 = 0
      rw [op1DO2Helmholtz_apply, op1DO2_apply]
      norm_num only [Int.reduceSub, Int.reduceAdd, one_pow, div_one]
      rw [hv0_0, hv0_2]; ring
    · change op1DO2Helmholtz 1 (-2) (zeroExtOn (gamma grid mPlus) u_γ) 4 = 0
      rw [op1DO2Helmholtz_apply, op1DO2_apply]
      norm_num only [Int.reduceSub, Int.reduceAdd, one_pow, div_one]
      rw [hv0_3, hv0_5]; ring
  have hred : gammaToGammaPlus grid mPlus u_γ - projGammaPlus aux mPlus u_γ =
      traceOn (gammaPlus grid mPlus) (particularSol aux mPlus 0) := by
    ext x
    have hxp : x.1 ∈ mPlus := gammaPlus_subset_mPlus grid mPlus x.2
    have hxn0 : x.1 ∈ grid.m0.biUnion grid.stencil := by
      rw [← nZero_def]
      exact nPlus_subset_nZero hmPlus (mPlus_subset_nPlus hmPlus hxp)
    have hdp0 : diffPotential aux mPlus u_γ x.1 = 0 := by
      rw [diffPotential_apply]
      refine aux.solve_eq_zero_on_nZero_of_eq_zero (fun y _ ↦ ?_) x.1 hxn0
      by_cases hym : y ∈ mMinus grid mPlus
      · rw [hop_v0 y hym, mul_zero]
      · rw [indicatorOn_of_notMem hym, zero_mul]
    have hps0 : particularSol aux mPlus 0 x.1 = 0 := by
      rw [particularSol_apply]
      exact aux.solve_eq_zero_on_nZero_of_eq_zero (fun _ _ ↦ mul_zero _) x.1 hxn0
    have hx_ne1 : x.1 ≠ 1 := by
      dsimp only [mPlus] at hxp; rw [Finset.mem_Icc] at hxp; omega
    simp only [Pi.sub_apply, gammaToGammaPlus_apply, projGammaPlus_apply, traceOn_apply, hdp0, hps0,
      u_γ, ite_eq_right_iff.mpr fun h ↦ absurd h hx_ne1, sub_zero]
  refine ⟨hmPlus, hnPlus, hred, ?_⟩
  rintro ⟨u, hu_op, hu_tr⟩
  have h2_mPlus : (2 : ℤ) ∈ mPlus := by dsimp [mPlus]; decide
  have h3_gamma : (3 : ℤ) ∈ gamma grid mPlus := by
    dsimp only [grid, mPlus]
    have hg := gamma_uniform1DGrid_strip (N := 4) (n := 1) le_rfl le_rfl
    norm_num at hg; rw [hg]; decide
  have hu1 : u 1 = 1 := by
    have h := congr_fun hu_tr ⟨1, h1_gamma⟩
    simpa [traceOn_apply, u_γ] using h
  have hu3 : u 3 = 0 := by
    have h := congr_fun hu_tr ⟨3, h3_gamma⟩
    simpa [traceOn_apply, u_γ] using h
  have hop2 := hu_op 2 h2_mPlus
  change op1DO2Helmholtz 1 (-2) u 2 = 0 at hop2
  rw [op1DO2Helmholtz_apply, op1DO2_apply] at hop2
  norm_num only [Int.reduceSub, Int.reduceAdd, one_pow, div_one] at hop2
  linarith [hop2, hu1, hu3]

/-- Concrete real-carrier witness on `uniform1DGrid 6 1` (`mPlus = [2, 5]`, `S = {3}`, `f = 0`)
demonstrating that the constant harmonic density `u_ζ = 1` satisfies the augmented BEP
`u_{ζ⁺} - P_{ζ⁺} u_ζ = Tr_{ζ⁺} (G_h f)` while at `3 ∈ ω`, `u_ζ(3) = 1 ≠ 0 = (G_h f)(3)`
(`schemes.tex:692`, ). -/
theorem new_bep_omega_ne_particularSol_witness :
    let grid := uniform1DGrid 6 1
    let aux := auxProblem1DO2 6 one_ne_zero
    let mPlus := Finset.Icc (2 : ℤ) 5
    let S : Finset ℤ := {3}
    let u_ζ : zetaPoints grid mPlus S → ℝ := fun _ ↦ 1
    ∃ h3 : (3 : ℤ) ∈ omegaPoints grid mPlus S,
      (zetaToZetaPlus grid mPlus S u_ζ - projZetaPlus aux mPlus S u_ζ =
        traceOn (zetaPlus grid mPlus S) (particularSol aux mPlus 0)) ∧
      particularSol aux mPlus 0 3 = 0 ∧
      u_ζ ⟨3, mem_zetaPoints.mpr (Or.inr (Or.inr h3))⟩ = 1 ∧
      u_ζ ⟨3, mem_zetaPoints.mpr (Or.inr (Or.inr h3))⟩ ≠ particularSol aux mPlus 0 3 := by
  intro grid aux mPlus S u_ζ
  have hmPlus : mPlus ⊆ grid.m0 := fun x hx ↦ by
    dsimp only [grid, mPlus] at hx ⊢
    rw [Finset.mem_Icc] at hx
    rw [uniform1DGrid_m0, Finset.mem_Icc]; omega
  have hnPlus : nPlus grid mPlus ⊆ grid.m0 := (witness_uniform1DGrid_6_1).1
  have h3 : (3 : ℤ) ∈ omegaPoints grid mPlus S := by
    rw [mem_omegaPoints]
    refine ⟨by simp [mPlus], by simp [S], ?_⟩
    have hgp := gammaPlus_uniform1DGrid_strip (N := 6) (n := 1) le_rfl (by omega)
    norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.reduceAdd, Int.reduceSub, Int.reduceMul] at hgp
    change (3 : ℤ) ∉ gammaPlus (uniform1DGrid 6 1) (Finset.Icc 2 5)
    rw [hgp]; simp
  have hop1 : ∀ x ∈ mPlus, aux.op (fun _ : ℤ ↦ (1 : ℝ)) x = (0 : ℤ → ℝ) x := fun x _ ↦ by
    rw [auxProblem1DO2_op, op1DO2_apply, Pi.zero_apply]; ring
  have htr_eq : zetaToGamma grid mPlus S u_ζ = traceOn (gamma grid mPlus) (fun _ ↦ (1 : ℝ)) := by
    ext x; simp [zetaToGamma_apply, traceOn_apply, u_ζ]
  have hred : gammaToGammaPlus grid mPlus (zetaToGamma grid mPlus S u_ζ) -
      projGammaPlus aux mPlus (zetaToGamma grid mPlus S u_ζ) =
      traceOn (gammaPlus grid mPlus) (particularSol aux mPlus 0) :=
    reduced_bep_of_exists_sol aux hmPlus hnPlus ⟨fun _ ↦ 1, hop1, htr_eq.symm⟩
  have homega : ∀ x (hx : x ∈ omegaPoints grid mPlus S),
      u_ζ ⟨x, mem_zetaPoints.mpr (Or.inr (Or.inr hx))⟩ =
        discreteGreen aux mPlus (zetaToGamma grid mPlus S u_ζ) 0 x := fun x hx ↦ by
    have hxn : x ∈ nPlus grid mPlus := mPlus_subset_nPlus hmPlus (mem_omegaPoints.mp hx).1
    rw [htr_eq, discreteGreen_eq_on_nPlus aux hmPlus hnPlus hop1 hxn]
  have hps0 : particularSol aux mPlus 0 3 = 0 := by
    have h3n0 : (3 : ℤ) ∈ grid.m0.biUnion grid.stencil := by
      rw [← nZero_def, nZero_uniform1DGrid (by omega : 1 ≤ 6) 1, Finset.mem_Icc]; omega
    rw [particularSol_apply]
    exact aux.solve_eq_zero_on_nZero_of_eq_zero (fun _ _ ↦ mul_zero _) 3 h3n0
  refine ⟨h3, (new_bep_iff aux hmPlus S u_ζ 0).mpr ⟨hred, homega⟩, hps0, rfl, ?_⟩
  rw [hps0]; exact one_ne_zero

end ErrataWitnesses

end Papers.arxiv_2211_06133
