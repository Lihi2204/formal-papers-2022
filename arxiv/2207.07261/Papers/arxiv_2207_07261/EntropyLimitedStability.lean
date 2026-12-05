module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hennes Hajduk, Dmitri Kuzmin,
   "Bound-preserving and entropy-stable algebraic flux correction schemes for the shallow water
   equations with topography", arXiv:2207.07261, https://arxiv.org/abs/2207.07261v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07261.ContinuousAndTargetSWE
public import Papers.arxiv_2207_07261.LowOrder
public import Papers.arxiv_2207_07261.EntropyStability
public import Papers.arxiv_2207_07261.EntropyFix
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.P1Nodal
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flux-Corrected Semi-Discrete Entropy Stability and Simplicial $P_1$ Instantiation

Formalizes Theorem 9 part (iv) (`iccfd11-3003.tex`,
`arXiv:2207.07261v1`, `L842–852`) under standard Lean axioms:
1. Flux-corrected numerical entropy fluxes `fluxCorrectedEntropyFlux` and consistency errors
   `fluxCorrectedEntropyConsistencyErr` (`L846–848`), skew-symmetry, and vanishing lemmas.
2. Local and abstract global semi-discrete entropy inequalities for any symmetric $\beta_{ij} =
\beta_{ji}$ satisfying
   `\eqref{eq-tadmor-swe}`, and explicitly for `entropyLimiterCoeff`.
3. Concrete `ConformingMesh` $P_1$ nodal instantiation on any
   conforming simplicial mesh with `IsTriangulationSimplicialComplex`.

## Source correspondence
- `iccfd11-3003.tex`, Section 3.4 (`L842–852`).

## Formalization notes
None for the declarations in this module.
-/

public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_07261

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Flux-Corrected Semi-Discrete Entropy Inequalities (`L842–852`) -/

section FluxCorrectedEntropy

variable {ι : Type*} {d : ℕ}

/-- Flux-corrected numerical entropy flux $G_{ij}^*$ (`L846–847`). -/
def fluxCorrectedEntropyFlux (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) (i j : ι) : ℝ :=
  lowOrderEntropyFlux g d_coeff c h b hv v i j + (β i j / 2) *
    ((g * (h i + b i + h j + b j) - (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) * fStar_h i j +
      ⟪v i + v j, fStar_hv i j⟫)

@[grind =]
theorem fluxCorrectedEntropyFlux_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    (i j : ι) :
    fluxCorrectedEntropyFlux g d_coeff c h b hv v β fStar_h fStar_hv i j =
      lowOrderEntropyFlux g d_coeff c h b hv v i j + (β i j / 2) *
        ((g * (h i + b i + h j + b j) - (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) * fStar_h i j +
          ⟪v i + v j, fStar_hv i j⟫) := by unfold fluxCorrectedEntropyFlux; rfl

/-- Skew-symmetry $G_{ij}^* = -G_{ji}^*$. -/
theorem fluxCorrectedEntropyFlux_skew (g : ℝ) {d_coeff : ι → ι → ℝ} {c : ι → ι → Euc[d]}
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    {i j : ι} (hd : d_coeff i j = d_coeff j i) (hc : c i j = -c j i) (hβ : β i j = β j i)
    (hfh : fStar_h i j = -fStar_h j i) (hfhv : fStar_hv i j = -fStar_hv j i) :
    fluxCorrectedEntropyFlux g d_coeff c h b hv v β fStar_h fStar_hv i j =
      -fluxCorrectedEntropyFlux g d_coeff c h b hv v β fStar_h fStar_hv j i := by
  rw [fluxCorrectedEntropyFlux_apply, fluxCorrectedEntropyFlux_apply,
    lowOrderEntropyFlux_skew g h b hv v hd hc, hβ, hfh, hfhv, inner_neg_right, add_comm (v i)]
  ring

/-- Vanishing of $G_{ij}^*$ when states and bathymetry coincide and limited fluxes vanish. -/
theorem fluxCorrectedEntropyFlux_eq_zero_of_eq (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    {i j : ι} (hh : h i = h j) (hv_eq : v i = v j) (hb : b i = b j) (hhv : hv i = hv j)
    (hfh : β i j * fStar_h i j = 0) (hfhv : β i j • fStar_hv i j = 0) :
    fluxCorrectedEntropyFlux g d_coeff c h b hv v β fStar_h fStar_hv i j = 0 := by
  rw [fluxCorrectedEntropyFlux_apply,
    lowOrderEntropyFlux_eq_zero_of_eq g d_coeff c h b hv v hh hv_eq hb hhv, zero_add, mul_add,
    show β i j / 2 * ⟪v i + v j, fStar_hv i j⟫ = 1 / 2 * ⟪v i + v j, β i j • fStar_hv i j⟫
      by rw [real_inner_smul_right]; ring, hfhv, inner_zero_right, mul_zero, add_zero]
  linear_combination ((g * (h i + b i + h j + b j) - (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) / 2) * hfh

/-- Cancellation $G_{ij}^* + G_{ji}^* = 0$ when $d_{ij} = d_{ji}$, $\beta_{ij} = \beta_{ji}$,
$f_{ij}^* = -f_{ji}^*$, and the nodal states coincide ($h_i = h_j$, $\mathbf{v}_i = \mathbf{v}_j$,
$(h\mathbf{v})_i = (h\mathbf{v})_j$), without requiring $b_i = b_j$. -/
theorem fluxCorrectedEntropyFlux_add_eq_zero_of_eq (g : ℝ) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (β fStar_h : ι → ι → ℝ)
    (fStar_hv : ι → ι → Euc[d]) {i j : ι} (hd : d_coeff i j = d_coeff j i)
    (hβ : β i j = β j i) (hfh : fStar_h i j = -fStar_h j i) (hfhv : fStar_hv i j = -fStar_hv j i)
    (hh : h i = h j) (hv_eq : v i = v j) (hhv : hv i = hv j) :
    fluxCorrectedEntropyFlux g d_coeff c h b hv v β fStar_h fStar_hv i j +
      fluxCorrectedEntropyFlux g d_coeff c h b hv v β fStar_h fStar_hv j i = 0 := by
  rw [fluxCorrectedEntropyFlux_apply, fluxCorrectedEntropyFlux_apply]
  have hG := lowOrderEntropyFlux_add_eq_zero_of_eq g d_coeff c h b hv v hd hh hv_eq hhv
  have hD : (β i j / 2) * ((g * (h i + b i + h j + b j) - (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) *
        fStar_h i j + ⟪v i + v j, fStar_hv i j⟫) +
      (β j i / 2) * ((g * (h j + b j + h i + b i) - (‖v j‖ ^ 2 + ‖v i‖ ^ 2) / 2) *
        fStar_h j i + ⟪v j + v i, fStar_hv j i⟫) = 0 := by
    rw [hβ, hfh, hfhv, inner_neg_right, add_comm (v i)]; ring
  linarith

/-- Flux-corrected bathymetry-limiting consistency error $W_{ij}^*$ (`L848`). -/
def fluxCorrectedEntropyConsistencyErr (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (i j : ι) : ℝ :=
  lowOrderEntropyConsistencyErr g d_coeff c h b hv i j +
    g / 2 * (1 - bathymetryLimiter d_coeff c h b hv i j) * (b i - b j) * (β i j * fStar_h i j)

@[grind =]
theorem fluxCorrectedEntropyConsistencyErr_apply (g : ℝ) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (i j : ι) :
    fluxCorrectedEntropyConsistencyErr g d_coeff c h b hv β fStar_h i j =
      lowOrderEntropyConsistencyErr g d_coeff c h b hv i j +
        g / 2 * (1 - bathymetryLimiter d_coeff c h b hv i j) * (b i - b j) *
          (β i j * fStar_h i j) := by unfold fluxCorrectedEntropyConsistencyErr; rfl

/-- When $\alpha_{ij}^b = 1$, $W_{ij}^*$ vanishes (`L848`). -/
theorem fluxCorrectedEntropyConsistencyErr_eq_zero_of_alpha_one (g : ℝ) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) {i j : ι}
    (hα : bathymetryLimiter d_coeff c h b hv i j = 1) :
    fluxCorrectedEntropyConsistencyErr g d_coeff c h b hv β fStar_h i j = 0 := by
  rw [fluxCorrectedEntropyConsistencyErr_apply,
    lowOrderEntropyConsistencyErr_eq_zero_of_alpha_one g d_coeff c h b hv hα, hα]; simp

/-- Fundamental edge identity for the entropy-limited scheme (`L842–850`). -/
theorem local_entropyLimited_edge_identity (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    {i j : ι} (hhvi : hv i = h i • v i) (hhvj : hv j = h j • v j) :
    (sweEntropyVar g (h i) (b i) (v i)).1 *
        (d_coeff i j * (h j - h i + bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) -
          ⟪hv j - hv i, c i j⟫ + entropyLimitedMassFlux β fStar_h i j) +
      ⟪(sweEntropyVar g (h i) (b i) (v i)).2,
        d_coeff i j • (hv j - hv i +
          ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) • (v i + v j)) -
        (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j)) -
        (g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) • c i j +
        entropyLimitedMomFlux β fStar_hv i j⟫ =
      fluxCorrectedEntropyFlux g d_coeff c h b hv v β fStar_h fStar_hv i j +
        fluxCorrectedEntropyConsistencyErr g d_coeff c h b hv β fStar_h i j -
        ⟪sweEntropyFlux g (h j) (v j) (b j) - sweEntropyFlux g (h i) (v i) (b i), c i j⟫ +
        ((d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j +
          (β i j / 2) * tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv i j -
          tadmorEntropyQ g d_coeff c h b hv v i j) := by
  have hf_id : ∀ (k : ι), hv k = h k • v k → ⟪sweEntropyFlux g (h k) (v k) (b k), c i j⟫ =
      (sweEntropyVar g (h k) (b k) (v k)).1 * ⟪hv k, c i j⟫ +
        ⟪(sweEntropyVar g (h k) (b k) (v k)).2, sweMomFlux g (h k) (hv k) (c i j)⟫ -
        ⟪sweEntropyPotential g (h k) (v k), c i j⟫ := fun k hk ↦ by
    linarith [sweEntropyVar_inner_sweFlux (g := g) hk (b k) (c i j)]
  simp only [inner_sub_left]; rw [hf_id i hhvi, hf_id j hhvj]
  simp only [fluxCorrectedEntropyFlux_apply, fluxCorrectedEntropyConsistencyErr_apply,
    lowOrderEntropyFlux_apply, lowOrderEntropyConsistencyErr_apply, lowOrderEdgeFlux_apply,
    lowOrderEdgeSource_apply, entropyLimitedMassFlux_apply, entropyLimitedMomFlux_apply,
    tadmorEntropyP_apply, tadmorEntropyP_of_alpha_apply, tadmorEntropyQ_apply,
    tadmorEntropyQ_of_alpha_apply, tadmorEntropyR_apply, sweFlux_apply, sweMassFlux_apply,
    sweEntropyVar_apply, inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Local semi-discrete entropy inequality (`L842–850`)**: holds for any $\beta$ satisfying
the entropy-limited Tadmor condition `\eqref{eq-tadmor-swe}`. -/
theorem local_entropyLimited_semidiscrete_entropy_ineq [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (m : ι → ℝ)
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    (i : ι) (hdot : ℝ) (hvdot : Euc[d]) (hhv : ∀ k, hv k = h k • v k)
    (hm_mass : m i * hdot = lowOrderMassRhs stencil d_coeff c h b hv i +
      ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux β fStar_h i j)
    (hm_mom : m i • hvdot = lowOrderMomRhs g stencil d_coeff c h b hv v i +
      ∑ j ∈ (stencil i).erase i, entropyLimitedMomFlux β fStar_hv i j)
    (htad : ∀ j ∈ (stencil i).erase i,
      (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j +
        (β i j / 2) * tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv i j ≤
        tadmorEntropyQ g d_coeff c h b hv v i j) :
    m i * ((sweEntropyVar g (h i) (b i) (v i)).1 * hdot +
        ⟪(sweEntropyVar g (h i) (b i) (v i)).2, hvdot⟫) ≤
      ∑ j ∈ (stencil i).erase i,
        (fluxCorrectedEntropyFlux g d_coeff c h b hv v β fStar_h fStar_hv i j +
          fluxCorrectedEntropyConsistencyErr g d_coeff c h b hv β fStar_h i j -
          ⟪sweEntropyFlux g (h j) (v j) (b j) - sweEntropyFlux g (h i) (v i) (b i), c i j⟫) := by
  rw [show m i * ((sweEntropyVar g (h i) (b i) (v i)).1 * hdot +
        ⟪(sweEntropyVar g (h i) (b i) (v i)).2, hvdot⟫) =
      (sweEntropyVar g (h i) (b i) (v i)).1 * (m i * hdot) +
        ⟪(sweEntropyVar g (h i) (b i) (v i)).2, m i • hvdot⟫ by
      rw [mul_add, real_inner_smul_right]; ring,
    hm_mass, hm_mom, lowOrderMassRhs_apply, lowOrderMomRhs_apply, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [local_entropyLimited_edge_identity g d_coeff c h b hv v β fStar_h fStar_hv
    (hhv i) (hhv j)]
  linarith [htad j hj]

/-- Explicit instantiation of `local_entropyLimited_semidiscrete_entropy_ineq` at $\beta =
\mathrm{entropyLimiterCoeff}$ under the low-order Tadmor condition `\eqref{eq-mod-tadmor}`. -/
theorem local_entropyLimiterCoeff_semidiscrete_entropy_ineq [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (m : ι → ℝ)
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    (i : ι) (hdot : ℝ) (hvdot : Euc[d]) (hhv : ∀ k, hv k = h k • v k)
    (hd_symm : ∀ j ∈ (stencil i).erase i, d_coeff i j = d_coeff j i)
    (hm_mass : m i * hdot = lowOrderMassRhs stencil d_coeff c h b hv i +
      ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux (entropyLimiterCoeff d_coeff
        (tadmorEntropyP g d_coeff c h b hv v) (tadmorEntropyQ g d_coeff c h b hv v)
        (tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv)) fStar_h i j)
    (hm_mom : m i • hvdot = lowOrderMomRhs g stencil d_coeff c h b hv v i +
      ∑ j ∈ (stencil i).erase i, entropyLimitedMomFlux (entropyLimiterCoeff d_coeff
        (tadmorEntropyP g d_coeff c h b hv v) (tadmorEntropyQ g d_coeff c h b hv v)
        (tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv)) fStar_hv i j)
    (htad_ij : ∀ j ∈ (stencil i).erase i,
      (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j ≤
        tadmorEntropyQ g d_coeff c h b hv v i j)
    (htad_ji : ∀ j ∈ (stencil i).erase i,
      (d_coeff j i / 2) * tadmorEntropyP g d_coeff c h b hv v j i ≤
        tadmorEntropyQ g d_coeff c h b hv v j i) :
    let β := entropyLimiterCoeff d_coeff (tadmorEntropyP g d_coeff c h b hv v)
      (tadmorEntropyQ g d_coeff c h b hv v) (tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv)
    m i * ((sweEntropyVar g (h i) (b i) (v i)).1 * hdot +
        ⟪(sweEntropyVar g (h i) (b i) (v i)).2, hvdot⟫) ≤
      ∑ j ∈ (stencil i).erase i,
        (fluxCorrectedEntropyFlux g d_coeff c h b hv v β fStar_h fStar_hv i j +
          fluxCorrectedEntropyConsistencyErr g d_coeff c h b hv β fStar_h i j -
          ⟪sweEntropyFlux g (h j) (v j) (b j) - sweEntropyFlux g (h i) (v i) (b i), c i j⟫) :=
  local_entropyLimited_semidiscrete_entropy_ineq g stencil d_coeff c m h b hv v _ fStar_h
    fStar_hv i hdot hvdot hhv hm_mass hm_mom fun j hj ↦
      swe_entropyLimiterCoeff_tadmor g d_coeff c h b hv v fStar_h fStar_hv (hd_symm j hj)
        (hhv i) (hhv j) (htad_ij j hj) (htad_ji j hj)

/-- Time-derivative form of `local_entropyLimited_semidiscrete_entropy_ineq`. -/
theorem local_entropyLimited_semidiscrete_entropy_deriv_ineq [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (m : ι → ℝ)
    (h : ℝ → ι → ℝ) (v : ℝ → ι → Euc[d]) (b : ι → ℝ) (i : ι) (t : ℝ)
    (β fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    (hh_diff : DifferentiableAt ℝ (fun τ ↦ h τ i) t)
    (hv_diff : DifferentiableAt ℝ (fun τ ↦ v τ i) t)
    (hm_mass : m i * deriv (fun τ ↦ h τ i) t =
      lowOrderMassRhs stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux β fStar_h i j)
    (hm_mom : m i • deriv (fun τ ↦ h τ i • v τ i) t =
      lowOrderMomRhs g stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMomFlux β fStar_hv i j)
    (htad : ∀ j ∈ (stencil i).erase i,
      (d_coeff i j / 2) * tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j +
        (β i j / 2) * tadmorEntropyR g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t)
          fStar_h fStar_hv i j ≤
        tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j) :
    DifferentiableAt ℝ (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t ∧
      m i * deriv (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t ≤
        ∑ j ∈ (stencil i).erase i,
          (fluxCorrectedEntropyFlux g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t)
              β fStar_h fStar_hv i j +
            fluxCorrectedEntropyConsistencyErr g d_coeff c (h t) b
              (fun k ↦ h t k • v t k) β fStar_h i j -
            ⟪sweEntropyFlux g (h t j) (v t j) (b j) - sweEntropyFlux g (h t i) (v t i) (b i),
              c i j⟫) := by
  have hchain := sweEntropy_chain_rule (g := g) (b := b i) hh_diff.hasDerivAt hv_diff.hasDerivAt
  have hsmul : deriv (fun τ ↦ h τ i • v τ i) t =
      deriv (fun τ ↦ h τ i) t • v t i + h t i • deriv (fun τ ↦ v τ i) t := by
    rw [(hh_diff.hasDerivAt.fun_smul hv_diff.hasDerivAt).deriv, add_comm]
  refine ⟨hchain.differentiableAt, ?_⟩
  rw [hchain.deriv, ← hsmul]
  exact local_entropyLimited_semidiscrete_entropy_ineq g stencil d_coeff c m (h t) b
    (fun k ↦ h t k • v t k) (v t) β fStar_h fStar_hv i (deriv (fun τ ↦ h τ i) t)
    (deriv (fun τ ↦ h τ i • v τ i) t) (fun _ ↦ rfl) hm_mass hm_mom htad

/-- Explicit instantiation of `local_entropyLimited_semidiscrete_entropy_deriv_ineq` at $\beta =
\mathrm{entropyLimiterCoeff}$ under the low-order Tadmor condition `\eqref{eq-mod-tadmor}`. -/
theorem local_entropyLimiterCoeff_semidiscrete_entropy_deriv_ineq [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (m : ι → ℝ)
    (h : ℝ → ι → ℝ) (v : ℝ → ι → Euc[d]) (b : ι → ℝ) (i : ι) (t : ℝ) (fStar_h : ι → ι → ℝ)
    (fStar_hv : ι → ι → Euc[d]) (hd_symm : ∀ j ∈ (stencil i).erase i, d_coeff i j = d_coeff j i)
    (hh_diff : DifferentiableAt ℝ (fun τ ↦ h τ i) t)
    (hv_diff : DifferentiableAt ℝ (fun τ ↦ v τ i) t)
    (hm_mass : m i * deriv (fun τ ↦ h τ i) t =
      lowOrderMassRhs stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux (entropyLimiterCoeff d_coeff
          (tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t))
          (tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t))
          (tadmorEntropyR g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) fStar_h fStar_hv))
          fStar_h i j)
    (hm_mom : m i • deriv (fun τ ↦ h τ i • v τ i) t =
      lowOrderMomRhs g stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMomFlux (entropyLimiterCoeff d_coeff
          (tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t))
          (tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t))
          (tadmorEntropyR g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) fStar_h fStar_hv))
          fStar_hv i j)
    (htad_ij : ∀ j ∈ (stencil i).erase i,
      (d_coeff i j / 2) * tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j ≤
        tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j)
    (htad_ji : ∀ j ∈ (stencil i).erase i,
      (d_coeff j i / 2) * tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) j i ≤
        tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) j i) :
    let β := entropyLimiterCoeff d_coeff
      (tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t))
      (tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t))
      (tadmorEntropyR g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) fStar_h fStar_hv)
    DifferentiableAt ℝ (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t ∧
      m i * deriv (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t ≤
        ∑ j ∈ (stencil i).erase i,
          (fluxCorrectedEntropyFlux g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t)
              β fStar_h fStar_hv i j +
            fluxCorrectedEntropyConsistencyErr g d_coeff c (h t) b
              (fun k ↦ h t k • v t k) β fStar_h i j -
            ⟪sweEntropyFlux g (h t j) (v t j) (b j) - sweEntropyFlux g (h t i) (v t i) (b i),
              c i j⟫) :=
  local_entropyLimited_semidiscrete_entropy_deriv_ineq g stencil d_coeff c m h v b i t _
    fStar_h fStar_hv hh_diff hv_diff hm_mass hm_mom fun j hj ↦
      swe_entropyLimiterCoeff_tadmor g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t)
        fStar_h fStar_hv (hd_symm j hj) rfl rfl (htad_ij j hj) (htad_ji j hj)

/-- **Abstract global semi-discrete entropy inequality (`L851`)**: extension of
`cor:entropy-swe` to symmetric $\beta_{ij} = \beta_{ji}$ and $f_{ij}^* = -f_{ji}^*$. -/
theorem global_entropyLimited_semidiscrete_entropy_ineq [DecidableEq ι] (g : ℝ) (S : Finset ι)
    (stencil : ι → Finset ι) (hstencil_sub : ∀ i ∈ S, stencil i ⊆ S)
    (hstencil_symm : ∀ i ∈ S, ∀ j ∈ S, j ∈ stencil i ↔ i ∈ stencil j)
    (d_coeff : ι → ι → ℝ) (hd_symm : ∀ i ∈ S, ∀ j ∈ S, d_coeff i j = d_coeff j i)
    (c : ι → ι → Euc[d]) (m : ι → ℝ) (h : ℝ → ι → ℝ) (v : ℝ → ι → Euc[d]) (b : ι → ℝ)
    (t : ℝ) (β fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    (hβ_symm : ∀ i ∈ S, ∀ j ∈ S, β i j = β j i)
    (hfh_skew : ∀ i ∈ S, ∀ j ∈ S, fStar_h i j = -fStar_h j i)
    (hfhv_skew : ∀ i ∈ S, ∀ j ∈ S, fStar_hv i j = -fStar_hv j i)
    (hh_diff : ∀ i ∈ S, DifferentiableAt ℝ (fun τ ↦ h τ i) t)
    (hv_diff : ∀ i ∈ S, DifferentiableAt ℝ (fun τ ↦ v τ i) t)
    (hm_mass : ∀ i ∈ S, m i * deriv (fun τ ↦ h τ i) t =
      lowOrderMassRhs stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux β fStar_h i j)
    (hm_mom : ∀ i ∈ S, m i • deriv (fun τ ↦ h τ i • v τ i) t =
      lowOrderMomRhs g stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMomFlux β fStar_hv i j)
    (htad : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff i j / 2) * tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j +
        (β i j / 2) * tadmorEntropyR g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t)
          fStar_h fStar_hv i j ≤
        tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j)
    (hα_one : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      bathymetryLimiter d_coeff c (h t) b (fun k ↦ h t k • v t k) i j = 1)
    (hbc : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      c i j = -c j i ∨ (h t i = h t j ∧ v t i = v t j))
    (hc_sum : ∀ i ∈ S, ∑ j ∈ stencil i, c i j = 0) (boundaryTerm : ℝ)
    (hGG : ∑ i ∈ S, ∑ j ∈ stencil i, ⟪sweEntropyFlux g (h t j) (v t j) (b j), c i j⟫ =
      boundaryTerm) :
    ∑ i ∈ S, m i * deriv (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t +
        boundaryTerm ≤ 0 := by
  let hv_t : ι → Euc[d] := fun k ↦ h t k • v t k
  let G := fluxCorrectedEntropyFlux g d_coeff c (h t) b hv_t (v t) β fStar_h fStar_hv
  let q : ι → Euc[d] := fun k ↦ sweEntropyFlux g (h t k) (v t k) (b k)
  have hsum_loc : ∑ i ∈ S, m i * deriv (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t ≤
      ∑ i ∈ S, ∑ j ∈ (stencil i).erase i, G i j -
        ∑ i ∈ S, ∑ j ∈ (stencil i).erase i, ⟪q j - q i, c i j⟫ := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ((local_entropyLimited_semidiscrete_entropy_deriv_ineq g
      stencil d_coeff c m h v b i t β fStar_h fStar_hv (hh_diff i hi) (hv_diff i hi)
      (hm_mass i hi) (hm_mom i hi) (htad i hi)).2).trans_eq (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [fluxCorrectedEntropyConsistencyErr_eq_zero_of_alpha_one g d_coeff c (h t) b hv_t β fStar_h
      (hα_one i hi j hj), add_zero]
  have hG_zero : ∑ i ∈ S, ∑ j ∈ (stencil i).erase i, G i j = 0 := by
    let F : ι → ι → ℝ := fun i j ↦ if j ∈ (stencil i).erase i then G i j else 0
    have hrew : ∑ i ∈ S, ∑ j ∈ (stencil i).erase i, G i j =
        ∑ i ∈ S, ∑ j ∈ S, F i j := Finset.sum_congr rfl fun i hi ↦ by
      simp only [F, Finset.sum_ite_mem, Finset.inter_eq_right.mpr
        ((Finset.erase_subset i (stencil i)).trans (hstencil_sub i hi))]
    have hpair : ∀ i ∈ S, ∀ j ∈ S, F i j + F j i = 0 := fun i hi j hj ↦ by
      have heqv : j ∈ (stencil i).erase i ↔ i ∈ (stencil j).erase j := by
        simp only [Finset.mem_erase, ne_comm, hstencil_symm i hi j hj]
      dsimp only [F]; by_cases hij : j ∈ (stencil i).erase i
      · have hji := heqv.mp hij
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, ite_eq_left_iff.mpr fun h ↦ absurd hji h]
        rcases hbc i hi j hij with hc | ⟨h1, h2⟩
        · dsimp only [G]
          rw [fluxCorrectedEntropyFlux_skew g (h t) b hv_t (v t) β fStar_h fStar_hv
            (hd_symm i hi j hj) hc (hβ_symm i hi j hj) (hfh_skew i hi j hj)
            (hfhv_skew i hi j hj), neg_add_cancel]
        · exact fluxCorrectedEntropyFlux_add_eq_zero_of_eq g d_coeff c (h t) b hv_t (v t)
            β fStar_h fStar_hv (hd_symm i hi j hj) (hβ_symm i hi j hj) (hfh_skew i hi j hj)
            (hfhv_skew i hi j hj) h1 h2 (by simp [hv_t, h1, h2])
      · simp [hij, mt heqv.mpr hij]
    have h2 : (∑ i ∈ S, ∑ j ∈ S, F i j) + ∑ i ∈ S, ∑ j ∈ S, F i j = 0 := by
      nth_rw 2 [Finset.sum_comm]; simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ hpair i hi j hj
    rw [hrew]; linarith
  have hflux_eq : ∑ i ∈ S, ∑ j ∈ (stencil i).erase i, ⟪q j - q i, c i j⟫ = boundaryTerm := by
    rw [← hGG]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_subset (Finset.erase_subset i (stencil i)) fun j hj hnj ↦ by
      have : j = i := by_contra fun hne ↦ hnj (Finset.mem_erase.mpr ⟨hne, hj⟩)
      subst this; simp]
    simp_rw [inner_sub_left, Finset.sum_sub_distrib, ← inner_sum, hc_sum i hi, inner_zero_right,
      sub_zero]; rfl
  linarith

/-- `global_entropyLimited_semidiscrete_entropy_ineq` at $\beta = \mathrm{entropyLimiterCoeff}$
under the low-order Tadmor condition `\eqref{eq-mod-tadmor}`. -/
theorem global_entropyLimiterCoeff_semidiscrete_entropy_ineq [DecidableEq ι] (g : ℝ)
    (S : Finset ι) (stencil : ι → Finset ι) (hstencil_sub : ∀ i ∈ S, stencil i ⊆ S)
    (hstencil_symm : ∀ i ∈ S, ∀ j ∈ S, j ∈ stencil i ↔ i ∈ stencil j)
    (d_coeff : ι → ι → ℝ) (hd_symm : ∀ i ∈ S, ∀ j ∈ S, d_coeff i j = d_coeff j i)
    (c : ι → ι → Euc[d]) (m : ι → ℝ) (h : ℝ → ι → ℝ) (v : ℝ → ι → Euc[d]) (b : ι → ℝ)
    (t : ℝ) (fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    (hfh_skew : ∀ i ∈ S, ∀ j ∈ S, fStar_h i j = -fStar_h j i)
    (hfhv_skew : ∀ i ∈ S, ∀ j ∈ S, fStar_hv i j = -fStar_hv j i)
    (hh_diff : ∀ i ∈ S, DifferentiableAt ℝ (fun τ ↦ h τ i) t)
    (hv_diff : ∀ i ∈ S, DifferentiableAt ℝ (fun τ ↦ v τ i) t)
    (hm_mass : ∀ i ∈ S, m i * deriv (fun τ ↦ h τ i) t =
      lowOrderMassRhs stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux (entropyLimiterCoeff d_coeff
          (tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t))
          (tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t))
          (tadmorEntropyR g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) fStar_h fStar_hv))
          fStar_h i j)
    (hm_mom : ∀ i ∈ S, m i • deriv (fun τ ↦ h τ i • v τ i) t =
      lowOrderMomRhs g stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMomFlux (entropyLimiterCoeff d_coeff
          (tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t))
          (tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t))
          (tadmorEntropyR g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) fStar_h fStar_hv))
          fStar_hv i j)
    (htad_low : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff i j / 2) * tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j ≤
        tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j)
    (hα_one : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      bathymetryLimiter d_coeff c (h t) b (fun k ↦ h t k • v t k) i j = 1)
    (hbc : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      c i j = -c j i ∨ (h t i = h t j ∧ v t i = v t j))
    (hc_sum : ∀ i ∈ S, ∑ j ∈ stencil i, c i j = 0) (boundaryTerm : ℝ)
    (hGG : ∑ i ∈ S, ∑ j ∈ stencil i, ⟪sweEntropyFlux g (h t j) (v t j) (b j), c i j⟫ =
      boundaryTerm) :
    ∑ i ∈ S, m i * deriv (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t +
        boundaryTerm ≤ 0 := by
  refine global_entropyLimited_semidiscrete_entropy_ineq g S stencil hstencil_sub hstencil_symm
    d_coeff hd_symm c m h v b t _ fStar_h fStar_hv
    (fun i hi j hj ↦ swe_entropyLimiterCoeff_symm g d_coeff c (h t) b (fun k ↦ h t k • v t k)
      (v t) fStar_h fStar_hv (hd_symm i hi j hj) rfl rfl (hfh_skew i hi j hj)
      (hfhv_skew i hi j hj))
    hfh_skew hfhv_skew hh_diff hv_diff hm_mass hm_mom (fun i hi j hj ↦ ?_) hα_one hbc hc_sum
    boundaryTerm hGG
  have hjS := hstencil_sub i hi (Finset.mem_of_mem_erase hj)
  exact swe_entropyLimiterCoeff_tadmor g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t)
    fStar_h fStar_hv (hd_symm i hi j hjS) rfl rfl (htad_low i hi j hj) (htad_low j hjS i
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm,
        (hstencil_symm i hi j hjS).mp (Finset.mem_of_mem_erase hj)⟩))

end FluxCorrectedEntropy

/-! ### 2. Concrete `ConformingMesh` $P_1$ Nodal Entropy-Limited Inequality (`L851`) -/

section ConcreteP1EntropyLimited

open FiniteElement

variable {d : ℕ} [NeZero d]

private lemma integrableOn_frontier_inner_normal {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst)
    {F : Euc[d] → Euc[d]} (hF : ContinuousOn F (closure Ω)) :
    IntegrableOn (fun x ↦ ⟪F x, boundaryOutwardNormal Ω mesh x⟫) (frontier Ω) μHE[d - 1] := by
  have hlt : μHE[d - 1] (frontier Ω) < ⊤ := by
    have hcov : frontier Ω = ⋃ p ∈ boundaryMeshFacets Ω mesh, simplexFace p.1 p.2 := by
      ext x; rw [hmesh.frontier_eq]
      simp only [Set.mem_iUnion, Prod.exists, mem_boundaryMeshFacets_iff]
      exact ⟨fun ⟨T, hT, i, hs, hx⟩ ↦ ⟨T, i, ⟨hT, hs⟩, hx⟩,
        fun ⟨T, i, ⟨hT, hs⟩, hx⟩ ↦ ⟨T, hT, i, hs, hx⟩⟩
    exact hcov ▸ lt_of_le_of_lt (measure_biUnion_finset_le _ _)
      (ENNReal.sum_lt_top.mpr fun p _ ↦ euclideanHausdorffMeasure_simplexFace_lt_top p.1 p.2)
  have _ : IsFiniteMeasure ((μHE[d - 1]).restrict (frontier Ω)) := ⟨by simp [hlt]⟩
  have hF_fr := hF.mono frontier_subset_closure
  obtain ⟨M, hM⟩ := (hmesh.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_bound_of_continuousOn hF_fr
  refine (memLp_top_of_bound ((hF_fr.aestronglyMeasurable isClosed_frontier.measurableSet).inner
      (measurable_boundaryOutwardNormal Ω mesh).aestronglyMeasurable)
    (max M 0 * (boundaryMeshFacets Ω mesh).card)
    ((ae_restrict_iff' isClosed_frontier.measurableSet).mpr (.of_forall fun x hx ↦ ?_))
    ).integrable le_top
  have hn : ‖boundaryOutwardNormal Ω mesh x‖ ≤ (boundaryMeshFacets Ω mesh).card := by
    rw [boundaryOutwardNormal_apply]
    have hterm : ∀ p ∈ boundaryMeshFacets Ω mesh,
        ‖(openSimplexFace p.1 p.2).indicator (fun _ ↦ simplexOutwardNormal p.1 p.2) x‖ ≤ 1 := by
      intro p _
      by_cases ho : x ∈ openSimplexFace p.1 p.2 <;> simp [ho, norm_simplexOutwardNormal]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (by simp))
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul ((hM x hx).trans (le_max_left M 0)) hn (norm_nonneg _) (le_max_right M 0))

private lemma scalarFE_grad_ae_piecewiseGrad {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst) {k : ℕ}
    (u : ConformingScalarFE hmesh k) :
    u.grad =ᵐ[volume.restrict Ω] piecewiseGrad (ConformingFE.toSubmoduleLM u) :=
  (gradient_scalarFEToW1p_ae hmesh u).symm.trans
    (gradient_lagrangeToW1p_ae hmesh (ConformingFE.toSubmoduleLM u))

private lemma integrableOn_p1NodalHat_smul_grad {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (P R : Euc[d]) :
    IntegrableOn (fun x ↦ p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
      Ω volume := by
  have _ : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  have hgrad : IntegrableOn (p1NodalHat hmesh htri R).grad Ω volume := ((memLp_piecewiseGrad hmesh
    (ConformingFE.toSubmoduleLM (p1NodalHat hmesh htri R))).integrable one_le_two).congr
    (scalarFE_grad_ae_piecewiseGrad hmesh _).symm
  obtain ⟨M, hM⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn
    (p1NodalHat hmesh htri P).continuousOn_closure
  refine (hgrad.norm.const_mul M).mono' ((((p1NodalHat hmesh htri P).continuousOn_closure.mono
    subset_closure).aestronglyMeasurable hmesh.isOpen.measurableSet).smul
    hgrad.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hmesh.isOpen.measurableSet] with x hx
  exact (norm_smul _ _).trans_le
    (mul_le_mul_of_nonneg_right (hM x (subset_closure hx)) (norm_nonneg _))

/-- **Global semi-discrete entropy inequality (`cor:entropy-swe`, `L851`)**: holds for the
entropy-limited scheme on `IsConformingMesh` with `IsTriangulationSimplicialComplex`. -/
theorem p1Nodal_entropyLimited_global_semidiscrete_entropy_ineq {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (g : ℝ) (stencil : Euc[d] → Finset Euc[d])
    (hstencil_sub : ∀ P ∈ meshVertices mesh, stencil P ⊆ meshVertices mesh)
    (hstencil_symm : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh,
      R ∈ stencil P ↔ P ∈ stencil R)
    (hc_zero : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh, R ∉ stencil P →
      ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x = 0)
    (d_coeff : Euc[d] → Euc[d] → ℝ)
    (hd_symm : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh, d_coeff P R = d_coeff R P)
    (h : ℝ → Euc[d] → ℝ) (v : ℝ → Euc[d] → Euc[d]) (b : Euc[d] → ℝ) (t : ℝ)
    (β fStar_h : Euc[d] → Euc[d] → ℝ) (fStar_hv : Euc[d] → Euc[d] → Euc[d])
    (hβ_symm : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh, β P R = β R P)
    (hfh_skew : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh, fStar_h P R = -fStar_h R P)
    (hfhv_skew : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh, fStar_hv P R = -fStar_hv R P)
    (hh_diff : ∀ P ∈ meshVertices mesh, DifferentiableAt ℝ (fun τ ↦ h τ P) t)
    (hv_diff : ∀ P ∈ meshVertices mesh, DifferentiableAt ℝ (fun τ ↦ v τ P) t)
    (hm_mass : ∀ P ∈ meshVertices mesh,
      (∫ x in Ω, p1NodalHat hmesh htri P x) * deriv (fun τ ↦ h τ P) t =
        lowOrderMassRhs stencil d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) P +
        ∑ R ∈ (stencil P).erase P, entropyLimitedMassFlux β fStar_h P R)
    (hm_mom : ∀ P ∈ meshVertices mesh,
      (∫ x in Ω, p1NodalHat hmesh htri P x) • deriv (fun τ ↦ h τ P • v τ P) t =
        lowOrderMomRhs g stencil d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) (v t) P +
        ∑ R ∈ (stencil P).erase P, entropyLimitedMomFlux β fStar_hv P R)
    (htad : ∀ P ∈ meshVertices mesh, ∀ R ∈ (stencil P).erase P,
      (d_coeff P R / 2) * tadmorEntropyP g d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) (v t) P R + (β P R / 2) * tadmorEntropyR g d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) (v t) fStar_h fStar_hv P R ≤ tadmorEntropyQ g d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) (v t) P R)
    (hα_one : ∀ P ∈ meshVertices mesh, ∀ R ∈ (stencil P).erase P,
      bathymetryLimiter d_coeff
        (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
        (h t) b (fun k ↦ h t k • v t k) P R = 1)
    (hbc : ∀ P ∈ meshVertices mesh, ∀ R ∈ (stencil P).erase P,
      (∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x) =
          -(∫ x in Ω, p1NodalHat hmesh htri R x • (p1NodalHat hmesh htri P).grad x) ∨
        (h t P = h t R ∧ v t P = v t R)) :
    deriv (fun τ ↦ ∫ x in Ω, ∑ P ∈ meshVertices mesh,
        sweEntropy g (h τ P) (h τ P • v τ P) (b P) * p1NodalHat hmesh htri P x) t +
      ∫ x in frontier Ω,
        ⟪∑ P ∈ meshVertices mesh,
            p1NodalHat hmesh htri P x • sweEntropyFlux g (h t P) (v t P) (b P),
          boundaryOutwardNormal Ω mesh x⟫ ∂μHE[d - 1] ≤ 0 := by
  classical
  have _ : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  let φ := p1NodalHat hmesh htri
  let m : Euc[d] → ℝ := fun P ↦ ∫ x in Ω, φ P x
  let c : Euc[d] → Euc[d] → Euc[d] := fun P R ↦ ∫ x in Ω, φ P x • (φ R).grad x
  let q : Euc[d] → Euc[d] := fun P ↦ sweEntropyFlux g (h t P) (v t P) (b P)
  have hc_sum : ∀ P ∈ meshVertices mesh, ∑ R ∈ stencil P, c P R = 0 := fun P hP ↦ by
    rw [Finset.sum_subset (hstencil_sub P hP) (hc_zero P hP)]
    exact p1Nodal_c_sum_eq_zero hmesh htri P
  let bTerm : ℝ := ∫ x in frontier Ω,
    ⟪∑ P ∈ meshVertices mesh, φ P x • q P, boundaryOutwardNormal Ω mesh x⟫ ∂μHE[d - 1]
  have hGG : ∑ P ∈ meshVertices mesh, ∑ R ∈ stencil P, ⟪q R, c P R⟫ = bTerm := by
    rw [Finset.sum_congr rfl fun P hP ↦ Finset.sum_subset (hstencil_sub P hP)
      fun R hRm hRn ↦ by dsimp only [c, φ]; rw [hc_zero P hP R hRm hRn, inner_zero_right],
      Finset.sum_comm]
    have hterm_R : ∀ R ∈ meshVertices mesh, ∑ P ∈ meshVertices mesh, ⟪q R, c P R⟫ =
        ∫ x in frontier Ω, ⟪φ R x • q R, boundaryOutwardNormal Ω mesh x⟫ ∂μHE[d - 1] :=
      fun R _ ↦ by
        have hsum_P : ∑ P ∈ meshVertices mesh, c P R = ∫ x in Ω, (φ R).grad x := by
          rw [← integral_finsetSum _ fun P _ ↦ integrableOn_p1NodalHat_smul_grad hmesh htri P R]
          refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦ ?_
          rw [← Finset.sum_smul, sum_p1NodalHat_eq_one hmesh htri (subset_closure hx), one_smul]
        have hgrad : IntegrableOn (φ R).grad Ω volume := ((memLp_piecewiseGrad hmesh
          (ConformingFE.toSubmoduleLM (φ R))).integrable one_le_two).congr
          (scalarFE_grad_ae_piecewiseGrad hmesh (φ R)).symm
        rw [← inner_sum, hsum_P, show ⟪q R, ∫ x in Ω, (φ R).grad x⟫ =
          ∫ x in Ω, ⟪q R, (φ R).grad x⟫ by simpa [innerSL_apply_apply] using
            ((innerSL ℝ (q R)).integral_comp_comm hgrad).symm]
        exact (conformingScalarFE_gaussGreen_const hmesh (φ R) (q R)).2
    have hfr_cont : ∀ R ∈ meshVertices mesh, ContinuousOn (fun x ↦ φ R x • q R) (closure Ω) :=
      fun R _ ↦ (φ R).continuousOn_closure.smul continuousOn_const
    rw [Finset.sum_congr rfl hterm_R, ← integral_finsetSum (meshVertices mesh) fun R hR ↦
      integrableOn_frontier_inner_normal hmesh (hfr_cont R hR)]
    exact setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ by rw [← sum_inner]
  rw [p1Nodal_deriv_integral_eq hmesh htri (fun τ P ↦ sweEntropy g (h τ P) (h τ P • v τ P) (b P))
    t fun P hP ↦ (sweEntropy_chain_rule (hh_diff P hP).hasDerivAt
      (hv_diff P hP).hasDerivAt).differentiableAt]
  exact global_entropyLimited_semidiscrete_entropy_ineq g (meshVertices mesh) stencil hstencil_sub
    hstencil_symm d_coeff hd_symm c m h v b t β fStar_h fStar_hv hβ_symm hfh_skew hfhv_skew
    hh_diff hv_diff hm_mass hm_mom htad hα_one hbc hc_sum bTerm hGG

/-- Instantiation of `p1Nodal_entropyLimited_global_semidiscrete_entropy_ineq` at
$\beta = \mathrm{entropyLimiterCoeff}$ under `\eqref{eq-mod-tadmor}`. -/
theorem p1Nodal_entropyLimiterCoeff_global_semidiscrete_entropy_ineq {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (g : ℝ) (stencil : Euc[d] → Finset Euc[d])
    (hstencil_sub : ∀ P ∈ meshVertices mesh, stencil P ⊆ meshVertices mesh)
    (hstencil_symm : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh,
      R ∈ stencil P ↔ P ∈ stencil R)
    (hc_zero : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh, R ∉ stencil P →
      ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x = 0)
    (d_coeff : Euc[d] → Euc[d] → ℝ)
    (hd_symm : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh, d_coeff P R = d_coeff R P)
    (h : ℝ → Euc[d] → ℝ) (v : ℝ → Euc[d] → Euc[d]) (b : Euc[d] → ℝ) (t : ℝ)
    (fStar_h : Euc[d] → Euc[d] → ℝ) (fStar_hv : Euc[d] → Euc[d] → Euc[d])
    (hfh_skew : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh, fStar_h P R = -fStar_h R P)
    (hfhv_skew : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh, fStar_hv P R = -fStar_hv R P)
    (hh_diff : ∀ P ∈ meshVertices mesh, DifferentiableAt ℝ (fun τ ↦ h τ P) t)
    (hv_diff : ∀ P ∈ meshVertices mesh, DifferentiableAt ℝ (fun τ ↦ v τ P) t)
    (hm_mass : ∀ P ∈ meshVertices mesh,
      (∫ x in Ω, p1NodalHat hmesh htri P x) * deriv (fun τ ↦ h τ P) t =
        lowOrderMassRhs stencil d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) P +
        ∑ R ∈ (stencil P).erase P, entropyLimitedMassFlux (entropyLimiterCoeff d_coeff
          (tadmorEntropyP g d_coeff
            (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
            (h t) b (fun k ↦ h t k • v t k) (v t)) (tadmorEntropyQ g d_coeff
            (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
            (h t) b (fun k ↦ h t k • v t k) (v t)) (tadmorEntropyR g d_coeff
            (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
            (h t) b (fun k ↦ h t k • v t k) (v t) fStar_h fStar_hv)) fStar_h P R)
    (hm_mom : ∀ P ∈ meshVertices mesh,
      (∫ x in Ω, p1NodalHat hmesh htri P x) • deriv (fun τ ↦ h τ P • v τ P) t =
        lowOrderMomRhs g stencil d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) (v t) P +
        ∑ R ∈ (stencil P).erase P, entropyLimitedMomFlux (entropyLimiterCoeff d_coeff
          (tadmorEntropyP g d_coeff
            (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
            (h t) b (fun k ↦ h t k • v t k) (v t)) (tadmorEntropyQ g d_coeff
            (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
            (h t) b (fun k ↦ h t k • v t k) (v t)) (tadmorEntropyR g d_coeff
            (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
            (h t) b (fun k ↦ h t k • v t k) (v t) fStar_h fStar_hv)) fStar_hv P R)
    (htad_low : ∀ P ∈ meshVertices mesh, ∀ R ∈ (stencil P).erase P,
      (d_coeff P R / 2) * tadmorEntropyP g d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) (v t) P R ≤ tadmorEntropyQ g d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) (v t) P R)
    (hα_one : ∀ P ∈ meshVertices mesh, ∀ R ∈ (stencil P).erase P,
      bathymetryLimiter d_coeff
        (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
        (h t) b (fun k ↦ h t k • v t k) P R = 1)
    (hbc : ∀ P ∈ meshVertices mesh, ∀ R ∈ (stencil P).erase P,
      (∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x) =
          -(∫ x in Ω, p1NodalHat hmesh htri R x • (p1NodalHat hmesh htri P).grad x) ∨
        (h t P = h t R ∧ v t P = v t R)) :
    deriv (fun τ ↦ ∫ x in Ω, ∑ P ∈ meshVertices mesh,
        sweEntropy g (h τ P) (h τ P • v τ P) (b P) * p1NodalHat hmesh htri P x) t +
      ∫ x in frontier Ω,
        ⟪∑ P ∈ meshVertices mesh,
            p1NodalHat hmesh htri P x • sweEntropyFlux g (h t P) (v t P) (b P),
          boundaryOutwardNormal Ω mesh x⟫ ∂μHE[d - 1] ≤ 0 := by
  classical
  let c : Euc[d] → Euc[d] → Euc[d] :=
    fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x
  refine p1Nodal_entropyLimited_global_semidiscrete_entropy_ineq hmesh htri g stencil hstencil_sub
    hstencil_symm hc_zero d_coeff hd_symm h v b t _ fStar_h fStar_hv
    (fun P hP R hR ↦ swe_entropyLimiterCoeff_symm g d_coeff c (h t) b (fun k ↦ h t k • v t k)
      (v t) fStar_h fStar_hv (hd_symm P hP R hR) rfl rfl (hfh_skew P hP R hR)
      (hfhv_skew P hP R hR))
    hfh_skew hfhv_skew hh_diff hv_diff hm_mass hm_mom (fun P hP R hR ↦ ?_) hα_one hbc
  have hRS := hstencil_sub P hP (Finset.mem_of_mem_erase hR)
  exact swe_entropyLimiterCoeff_tadmor g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t)
    fStar_h fStar_hv (hd_symm P hP R hRS) rfl rfl (htad_low P hP R hR) (htad_low R hRS P
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hR).symm,
        (hstencil_symm P hP R hRS).mp (Finset.mem_of_mem_erase hR)⟩))

end ConcreteP1EntropyLimited

end Papers.arxiv_2207_07261

end
