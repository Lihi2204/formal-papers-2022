module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.Hyperspherical
public import Mathlib.Data.Matrix.Basic

/-!
# Three-Body Coulomb Pair Potentials and Charge Matrix Definitions

Pairwise Coulomb potentials $V_\beta(\bm{x}) = c_\beta / \|\bm{x}\|$, total three-body Coulomb
interaction, hyperspherical charge matrix elements $C_{K,K'}$ (`Eq. C-KK`), and the finite-channel
Coulomb charge matrix $\mathbb{C}$ (`Eq. CCE-Matr`), from Section 3 of S. L. Yakovlev, *Wave
function asymptotics for scattering of three particles with Coulomb interaction*
(`arXiv:2206.07374`).

## Main declarations

* `coulombPairPotential`, `threeBodyCoulombPotential`, `coulombChargeEntry`, `coulombChargeMatrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_07374

/-- Pair Coulomb potential $V_\beta(\bm{x}) = c_\beta / \|\bm{x}\|$ in channel $\beta$. -/
def coulombPairPotential (c : Fin 3 → ℝ) (β : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (c β : ℂ) / (‖x‖ : ℂ)

theorem coulombPairPotential_def (c : Fin 3 → ℝ) (β : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    coulombPairPotential c β x = (c β : ℂ) / (‖x‖ : ℂ) := by rfl

@[simp, grind =]
theorem coulombPairPotential_apply (c : Fin 3 → ℝ) (β : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    coulombPairPotential c β x = (c β : ℂ) / (‖x‖ : ℂ) := by rfl

/-- Total three-body Coulomb interaction $\sum_{\beta=0}^{2} c_\beta / \|\bm{x}_\beta(X)\|$. -/
def threeBodyCoulombPotential (frame : JacobiFrame) (c : Fin 3 → ℝ) (X : ConfigSpace) : ℂ :=
  threeBodyPotential frame (coulombPairPotential c) X

theorem threeBodyCoulombPotential_def (frame : JacobiFrame) (c : Fin 3 → ℝ)
    (X : ConfigSpace) :
    threeBodyCoulombPotential frame c X =
      threeBodyPotential frame (coulombPairPotential c) X := by rfl

/-- Charge matrix element
$C_{K, K'} = \sum_{\beta=0}^{2} c_\beta \int_{S^5}
\frac{Y^*_K(\hat X) Y_{K'}(\hat X)}{\cos \alpha_\beta(\hat X)} \, d\hat X$. -/
def coulombChargeEntry (frame : JacobiFrame) (B : HypersphericalHarmonicBasis)
    (c : Fin 3 → ℝ) (K K' : ℕ) : ℂ :=
  ∑ β : Fin 3, (c β : ℂ) * ∫ u : HyperSphere,
    (star (B.Y K u) * B.Y K' u) /
      (Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)) : ℂ)
    ∂hyperSphereMeasure

theorem coulombChargeEntry_def (frame : JacobiFrame) (B : HypersphericalHarmonicBasis)
    (c : Fin 3 → ℝ) (K K' : ℕ) :
    coulombChargeEntry frame B c K K' = ∑ β : Fin 3, (c β : ℂ) * ∫ u : HyperSphere,
      (star (B.Y K u) * B.Y K' u) /
        (Real.cos (hyperangle (jacobiXβ frame β u) (jacobiYβ frame β u)) : ℂ)
      ∂hyperSphereMeasure := by rfl

/-- Finite-channel Coulomb charge matrix $[\mathbb{C}]_{i, j} = C_{\mathrm{modes}(i),
\mathrm{modes}(j)}$. -/
def coulombChargeMatrix {ι : Type*} (frame : JacobiFrame) (B : HypersphericalHarmonicBasis)
    (c : Fin 3 → ℝ) (modes : ι → ℕ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ coulombChargeEntry frame B c (modes i) (modes j)

theorem coulombChargeMatrix_def {ι : Type*} (frame : JacobiFrame)
    (B : HypersphericalHarmonicBasis) (c : Fin 3 → ℝ) (modes : ι → ℕ) :
    coulombChargeMatrix frame B c modes =
      Matrix.of fun i j ↦ coulombChargeEntry frame B c (modes i) (modes j) := by rfl

@[simp, grind =]
theorem coulombChargeMatrix_apply {ι : Type*} (frame : JacobiFrame)
    (B : HypersphericalHarmonicBasis) (c : Fin 3 → ℝ) (modes : ι → ℕ) (i j : ι) :
    coulombChargeMatrix frame B c modes i j =
      coulombChargeEntry frame B c (modes i) (modes j) := by rfl

end Papers.arxiv_2206_07374
