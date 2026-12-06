module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v1), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12274.BilayerEnergy
public import Papers.arxiv_2211_12274.DomainWallSoliton
public import Papers.arxiv_2211_12274.Geometry
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Straight-Interface Domain Wall Model, Bernal Graphene, and FWHM Scaling (`arXiv:2211.12274v1`)

Formalization of Sections 3.1, 3.2, and 5.2 of Cazeaux, Clark, Engelke, Kim, and Luskin,
"Relaxation and domain wall structure of bilayer moiré systems" (`arXiv:2211.12274v1`),
under standard Lean axioms.

## Main declarations

* `domainWallInitDisregistry12`, `domainWallInitDisregistry21`,
  `tendsto_domainWallInitDisregistry12_atTop`, `tendsto_domainWallInitDisregistry12_atBot`:
  straight-interface initial disregistry profiles $R_\phi(\mathbf{b}_{\mathrm{SP}} +
  \tanh(\eta y)\Delta\mathbf{b})$ and far-field limits $R_\phi(\mathbf{b}_{\mathrm{SP}} \pm
  \Delta\mathbf{b})$.
* `bernalSaddlePoint`, `bernalBurgersHalf`, `bernalTangentAngle`, `bernalNormalAngle`,
  `bernalBurgersHalf_norm_sq`, `rot2D_mulVec_bernalBurgersHalf_snd_sq_sin`,
  `rot2D_mulVec_bernalBurgersHalf_snd_sq`, `rot2D_two_pi_div_three_mulVec_bernalBurgersHalf_zero`,
  `rot2D_two_pi_div_three_mulVec_bernalBurgersHalf_one`, `bernalAB_sub_mem_latticeSubgroup`,
  `bernalBA_sub_mem_latticeSubgroup`, `bernalSaddlePoint_sub_not_mem_latticeSubgroup`: Bernal
  bilayer graphene saddle points and half-Burgers vectors, tangent/normal angles, normal
  projections, $2\pi/3$ rotation symmetry, and Bravais lattice coset structure.
* `domainWallAnsatz1`, `domainWallAnsatz2`, `two_mul_intralayerDensity_domainWallAnsatz`,
  `domainWall1DPotential`, `domainWallInitDisregistry12_add_ansatz_sub`,
  `domainWallInitDisregistry21_sub_ansatz_sub`, `tendsto_domainWallMisfitDensity_zero`,
  `normalizedDWPotential`, `isDoubleWellPotential_normalizedDWPotential`,
  `normalizedDWPotential_aldenSineGordon`: 2D-to-1D ansatz reduction, $\eta \to 0$ misfit-density
  reduction, and 1D double-well potential normalization (including Alden et al.'s sine-Gordon fit).
* `domainWallWidth`, `domainWallShearWidth`, `domainWallTensileWidth`,
  `domainWallShearWidth_le_domainWallWidth`, `domainWallWidth_le_domainWallTensileWidth`,
  `domainWallWidth_sq_mul_k_min_eq_stiffness`, `domainWallWidth_bernalBurgersHalf_stiffness`,
  `bernalBurgersHalf_zero_printed_theta0_counterexample`, `hasDerivAt_domainWallEnergy1D`,
  `domainWall_euler_lagrange_1D`, `isDomainWallKink_normalizedDWPotential_iff_rescaled`:
  characteristic widths $l_\perp \le l_\phi \le l_\parallel$, Bernal stiffness matching, 1D Gateaux
  first variation and Euler--Lagrange equation, and rescaled ODE equivalence.
* `domainWallFWHM`, `existsUnique_domainWallKink_half`, `existsUnique_domainWall_half_pos`,
  `existsUnique_domainWall_half_neg`, `domainWallFWHM_eq_two_mul_width`, `allenCahnKink_half_eq`,
  `sineGordonKink_half_eq`, `domainWallWidth_div_domainWallShearWidth`,
  `domainWallWidth_ratio_unsq_counterexample`, `table2_swapped_angle_labels_counterexample`:
  FWHM scaling $L = 2 l_\phi t_{1/2}$, Allen--Cahn/sine-Gordon FWHM constants, and width ratio.

## Source correspondence

* Section 3.1 (`Revision.tex:327--365`): `domainWallInitDisregistry12`,
  `domainWallInitDisregistry21`, `tendsto_domainWallInitDisregistry12_atTop`,
  `tendsto_domainWallInitDisregistry12_atBot`, `bernalSaddlePoint`, `bernalBurgersHalf`,
  `bernalTangentAngle`, `bernalNormalAngle`, `bernalBurgersHalf_norm_sq`,
  `rot2D_mulVec_bernalBurgersHalf_snd_sq_sin`, `rot2D_mulVec_bernalBurgersHalf_snd_sq`,
  `rot2D_two_pi_div_three_mulVec_bernalBurgersHalf_zero`,
  `rot2D_two_pi_div_three_mulVec_bernalBurgersHalf_one`, `bernalAB_sub_mem_latticeSubgroup`,
  `bernalBA_sub_mem_latticeSubgroup`, `bernalSaddlePoint_sub_not_mem_latticeSubgroup`.
* Section 3.2 (Eq. `(eq:DWrelax)`, `(eq:DWcharacteristics)`, `(eq:DW)`, Footnote 1,
  `Revision.tex:384--439`): `domainWallAnsatz1`, `domainWallAnsatz2`,
  `two_mul_intralayerDensity_domainWallAnsatz`, `domainWall1DPotential`,
  `domainWallInitDisregistry12_add_ansatz_sub`, `domainWallInitDisregistry21_sub_ansatz_sub`,
  `tendsto_domainWallMisfitDensity_zero`, `normalizedDWPotential`,
  `isDoubleWellPotential_normalizedDWPotential`, `normalizedDWPotential_aldenSineGordon`,
  `domainWallWidth`, `domainWallShearWidth`, `domainWallTensileWidth`,
  `domainWallShearWidth_le_domainWallWidth`, `domainWallWidth_le_domainWallTensileWidth`,
  `domainWallWidth_sq_mul_k_min_eq_stiffness`, `domainWallWidth_bernalBurgersHalf_stiffness`,
  `bernalBurgersHalf_zero_printed_theta0_counterexample`, `hasDerivAt_domainWallEnergy1D`,
  `domainWall_euler_lagrange_1D`, `isDomainWallKink_normalizedDWPotential_iff_rescaled`.
* Section 5.2 (Eq. `(eq:fwhm)`, Table `tab:table2`, `Revision.tex:841--872`):
  `domainWallFWHM`, `existsUnique_domainWallKink_half`, `existsUnique_domainWall_half_pos`,
  `existsUnique_domainWall_half_neg`, `domainWallFWHM_eq_two_mul_width`, `allenCahnKink_half_eq`,
  `sineGordonKink_half_eq`, `domainWallWidth_div_domainWallShearWidth`,
  `domainWallWidth_ratio_unsq_counterexample`, `table2_swapped_angle_labels_counterexample`.

## Formalization Notes

* In `Revision.tex` Section 3.2 (`Revision.tex:415--416`), Eq. `(eq:DWcharacteristics)` defines
  $\theta_0 + \phi$ as the angle between $R_\phi \Delta\mathbf{b}$ and the domain wall normal
  $\mathbf{e}_y = (0, 1)^{\mathsf{T}}$, yet assigns $\theta_0 \in \{0, 2\pi/3, 4\pi/3\}$
  (`bernalTangentAngle`), which are the angles of $\Delta\mathbf{b}_i$ (`Revision.tex:351--364`)
  with the wall tangent $\mathbf{e}_x = (1, 0)^{\mathsf{T}}$
  (`rot2D_mulVec_bernalBurgersHalf_snd_sq_sin`). Since $R_\phi \Delta\mathbf{b}_i \cdot
  \mathbf{e}_y = \|\Delta\mathbf{b}_i\|\sin(\theta_{\mathrm{tan},i}+\phi) =
  \|\Delta\mathbf{b}_i\|\cos(\theta_{\mathrm{norm},i}+\phi)$
  (`rot2D_mulVec_bernalBurgersHalf_snd_sq`), the normal offsets are $\theta_0^{\mathrm{norm}} \in
  \{-\pi/2, \pi/6, 5\pi/6\}$ (`bernalNormalAngle`). At $\phi = 0$ for Figure 5a ($i = 0$),
  $\Delta\mathbf{b}_0$ gives the shear width $l_\perp$, whereas $\theta_0 = 0$ gives the strictly
  larger tensile width $l_\parallel$ (`bernalBurgersHalf_zero_printed_theta0_counterexample`).
* In `Revision.tex` Section 5.2, Table 2 (`Revision.tex:855--859`) swaps the angle labels of the
  pure shear and pure tensile walls, writing "Shear domain wall, $\theta_0 + \phi = 0$" ($L_\perp$)
  and "Tensile domain wall, $\theta_0 + \phi = \pi/2$" ($L_\parallel$), contradicting Eq.
  `(eq:DWcharacteristics)` (`table2_swapped_angle_labels_counterexample`).
* In `Revision.tex` Section 5.2 (`Revision.tex:871`), the theoretical width ratio is printed as
  $l_\phi / l_\perp = \sqrt{1 + \frac{\lambda+\mu}{\mu}\cos(\theta_0+\phi)}$, omitting the square
  on $\cos(\theta_0+\phi)$ required by Eq. `(eq:DWcharacteristics)` (`Revision.tex:413`). At
  $\lambda = 37950$, $\mu = 47352$, and $\theta_0 + \phi = \pi/3$,
  `domainWallWidth_div_domainWallShearWidth` differs strictly from the un-squared formula
  (`domainWallWidth_ratio_unsq_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12274

open Filter Topology

/-! ### 1. Straight-Interface Initial Disregistry and Far-Field Limits -/

/-- Initial straight-interface disregistry $\mathbf{b}_{1 \to 2}(y) =
R_\phi(\mathbf{b}_{\mathrm{SP}} + \tanh(\eta y)\Delta\mathbf{b})$. -/
@[expose] def domainWallInitDisregistry12 (φ η : ℝ) (bSP Δb : Fin 2 → ℝ) (y : ℝ) : Fin 2 → ℝ :=
  (rot2D φ).mulVec (bSP + Real.tanh (η * y) • Δb)

/-- Definitional unfolding of `domainWallInitDisregistry12`. -/
theorem domainWallInitDisregistry12_def (φ η : ℝ) (bSP Δb : Fin 2 → ℝ) (y : ℝ) :
    domainWallInitDisregistry12 φ η bSP Δb y =
      (rot2D φ).mulVec (bSP + Real.tanh (η * y) • Δb) :=
  rfl

/-- Opposite-layer initial straight-interface disregistry
$\mathbf{b}_{2 \to 1}(y) = -\mathbf{b}_{1 \to 2}(y)$. -/
@[expose] def domainWallInitDisregistry21 (φ η : ℝ) (bSP Δb : Fin 2 → ℝ) (y : ℝ) : Fin 2 → ℝ :=
  -domainWallInitDisregistry12 φ η bSP Δb y

/-- Definitional unfolding of `domainWallInitDisregistry21`. -/
theorem domainWallInitDisregistry21_def (φ η : ℝ) (bSP Δb : Fin 2 → ℝ) (y : ℝ) :
    domainWallInitDisregistry21 φ η bSP Δb y = -domainWallInitDisregistry12 φ η bSP Δb y :=
  rfl

/-- At the interface center $y = 0$, $\mathbf{b}_{1 \to 2}(0) = R_\phi \mathbf{b}_{\mathrm{SP}}$. -/
theorem domainWallInitDisregistry12_zero (φ η : ℝ) (bSP Δb : Fin 2 → ℝ) :
    domainWallInitDisregistry12 φ η bSP Δb 0 = (rot2D φ).mulVec bSP := by
  simp [domainWallInitDisregistry12]

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (nhds 1) := by
  have heq : Real.tanh = fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
    ext u
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      show Real.exp (-2 * u) = Real.exp (-u) / Real.exp u by rw [← Real.exp_sub]; ring_nf]
    have hexp : Real.exp u ≠ 0 := Real.exp_ne_zero u
    field_simp
  rw [heq]
  have hexp_neg : Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
  simpa [Pi.div_def] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_neg).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hexp_neg) (by norm_num)

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (nhds (-1)) := by
  have heq : Real.tanh = fun u : ℝ ↦ (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
    ext u
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      show Real.exp (2 * u) = Real.exp u / Real.exp (-u) by rw [← Real.exp_sub]; ring_nf]
    have hexp : Real.exp (-u) ≠ 0 := Real.exp_ne_zero (-u)
    field_simp
  rw [heq]
  have hexp_pos : Tendsto (fun u : ℝ ↦ Real.exp (2 * u)) atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.pos_mul_atBot two_pos tendsto_id)
  simpa [Pi.div_def] using (hexp_pos.sub (tendsto_const_nhds (x := (1 : ℝ)))).div
    (hexp_pos.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)

private lemma continuous_mulVec_add_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (v w : Fin 2 → ℝ) :
    Continuous fun s : ℝ ↦ M.mulVec (v + s • w) := by
  rw [continuous_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  fun_prop

/-- As $y \to +\infty$ with $\eta > 0$, $\mathbf{b}_{1 \to 2}(y) \to
R_\phi(\mathbf{b}_{\mathrm{SP}} + \Delta\mathbf{b})$. -/
theorem tendsto_domainWallInitDisregistry12_atTop {φ η : ℝ} (hη : 0 < η) (bSP Δb : Fin 2 → ℝ) :
    Tendsto (domainWallInitDisregistry12 φ η bSP Δb) atTop
      (nhds ((rot2D φ).mulVec (bSP + Δb))) := by
  have hcont := (continuous_mulVec_add_smul (rot2D φ) bSP Δb).tendsto 1
  rw [one_smul] at hcont
  exact hcont.comp (tendsto_tanh_atTop.comp (tendsto_const_nhds.pos_mul_atTop hη tendsto_id))

/-- As $y \to -\infty$ with $\eta > 0$, $\mathbf{b}_{1 \to 2}(y) \to
R_\phi(\mathbf{b}_{\mathrm{SP}} - \Delta\mathbf{b})$. -/
theorem tendsto_domainWallInitDisregistry12_atBot {φ η : ℝ} (hη : 0 < η) (bSP Δb : Fin 2 → ℝ) :
    Tendsto (domainWallInitDisregistry12 φ η bSP Δb) atBot
      (nhds ((rot2D φ).mulVec (bSP - Δb))) := by
  have hcont := (continuous_mulVec_add_smul (rot2D φ) bSP Δb).tendsto (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at hcont
  exact hcont.comp (tendsto_tanh_atBot.comp (tendsto_const_nhds.pos_mul_atBot hη tendsto_id))

/-! ### 2. Bernal Bilayer Graphene Saddle Points and Half-Burgers Vectors -/

/-- The three non-translationally-equivalent saddle point disregistries
$\mathbf{b}_{\mathrm{SP}, i}$ ($i \in \{0, 1, 2\}$) of Bernal bilayer graphene. -/
@[expose] def bernalSaddlePoint (a₀ : ℝ) : Fin 3 → Fin 2 → ℝ
  | 0 => ((1 / 2 : ℝ) * a₀) • ![0, 1]
  | 1 => ((1 / 2 : ℝ) * a₀) • ![Real.sqrt 3 / 2, 1 / 2]
  | 2 => ((1 / 2 : ℝ) * a₀) • ![Real.sqrt 3 / 2, -1 / 2]

/-- The three half-Burgers vectors $\Delta\mathbf{b}_i$ ($i \in \{0, 1, 2\}$) connecting Bernal
AB and BA stacking configurations in bilayer graphene. -/
@[expose] def bernalBurgersHalf (a₀ : ℝ) : Fin 3 → Fin 2 → ℝ
  | 0 => (Real.sqrt 3 / 6 * a₀) • ![1, 0]
  | 1 => (Real.sqrt 3 / 6 * a₀) • ![-1 / 2, Real.sqrt 3 / 2]
  | 2 => (Real.sqrt 3 / 6 * a₀) • ![-1 / 2, -Real.sqrt 3 / 2]

/-- First Bernal saddle point
$\mathbf{b}_{\mathrm{SP}, 0} = \frac{1}{2} a_0 (0, 1)^{\mathsf{T}}$. -/
@[simp] theorem bernalSaddlePoint_zero (a₀ : ℝ) :
    bernalSaddlePoint a₀ 0 = ((1 / 2 : ℝ) * a₀) • ![0, 1] := rfl

/-- Second Bernal saddle point
$\mathbf{b}_{\mathrm{SP}, 1} = \frac{1}{2} a_0 (\sqrt{3}/2, 1/2)^{\mathsf{T}}$. -/
@[simp] theorem bernalSaddlePoint_one (a₀ : ℝ) :
    bernalSaddlePoint a₀ 1 = ((1 / 2 : ℝ) * a₀) • ![Real.sqrt 3 / 2, 1 / 2] := rfl

/-- Third Bernal saddle point
$\mathbf{b}_{\mathrm{SP}, 2} = \frac{1}{2} a_0 (\sqrt{3}/2, -1/2)^{\mathsf{T}}$. -/
@[simp] theorem bernalSaddlePoint_two (a₀ : ℝ) :
    bernalSaddlePoint a₀ 2 = ((1 / 2 : ℝ) * a₀) • ![Real.sqrt 3 / 2, -1 / 2] := rfl

/-- First Bernal half-Burgers vector
$\Delta\mathbf{b}_0 = \frac{\sqrt{3}}{6} a_0 (1, 0)^{\mathsf{T}}$. -/
@[simp] theorem bernalBurgersHalf_zero (a₀ : ℝ) :
    bernalBurgersHalf a₀ 0 = (Real.sqrt 3 / 6 * a₀) • ![1, 0] := rfl

/-- Second Bernal half-Burgers vector
$\Delta\mathbf{b}_1 = \frac{\sqrt{3}}{6} a_0 (-1/2, \sqrt{3}/2)^{\mathsf{T}}$. -/
@[simp] theorem bernalBurgersHalf_one (a₀ : ℝ) :
    bernalBurgersHalf a₀ 1 = (Real.sqrt 3 / 6 * a₀) • ![-1 / 2, Real.sqrt 3 / 2] := rfl

/-- Third Bernal half-Burgers vector
$\Delta\mathbf{b}_2 = \frac{\sqrt{3}}{6} a_0 (-1/2, -\sqrt{3}/2)^{\mathsf{T}}$. -/
@[simp] theorem bernalBurgersHalf_two (a₀ : ℝ) :
    bernalBurgersHalf a₀ 2 = (Real.sqrt 3 / 6 * a₀) • ![-1 / 2, -Real.sqrt 3 / 2] := rfl

/-- Angles $\theta_{\mathrm{tan}, i} \in \{0, 2\pi/3, 4\pi/3\}$ of the three Bernal half-Burgers
vectors $\Delta\mathbf{b}_i$ relative to the domain wall tangent $\mathbf{e}_x =
  (1, 0)^{\mathsf{T}}$. -/
@[expose] def bernalTangentAngle : Fin 3 → ℝ :=
  ![0, 2 * Real.pi / 3, 4 * Real.pi / 3]

/-- Definitional unfolding of `bernalTangentAngle`. -/
theorem bernalTangentAngle_def :
    bernalTangentAngle = ![0, 2 * Real.pi / 3, 4 * Real.pi / 3] :=
  rfl

/-- First Bernal tangent angle $\theta_{\mathrm{tan}, 0} = 0$. -/
@[simp] theorem bernalTangentAngle_zero : bernalTangentAngle 0 = 0 := rfl

/-- Second Bernal tangent angle $\theta_{\mathrm{tan}, 1} = 2\pi/3$. -/
@[simp] theorem bernalTangentAngle_one : bernalTangentAngle 1 = 2 * Real.pi / 3 := rfl

/-- Third Bernal tangent angle $\theta_{\mathrm{tan}, 2} = 4\pi/3$. -/
@[simp] theorem bernalTangentAngle_two : bernalTangentAngle 2 = 4 * Real.pi / 3 := rfl

/-- Angles $\theta_{\mathrm{norm}, i} \in \{-\pi/2, \pi/6, 5\pi/6\}$ of the three Bernal
half-Burgers vectors $\Delta\mathbf{b}_i$ relative to the domain wall normal $\mathbf{e}_y =
(0, 1)^{\mathsf{T}}$, satisfying $\theta_{\mathrm{norm}, i} = \theta_{\mathrm{tan}, i} -
\pi/2$. -/
@[expose] def bernalNormalAngle : Fin 3 → ℝ :=
  ![-Real.pi / 2, Real.pi / 6, 5 * Real.pi / 6]

/-- Definitional unfolding of `bernalNormalAngle`. -/
theorem bernalNormalAngle_def :
    bernalNormalAngle = ![-Real.pi / 2, Real.pi / 6, 5 * Real.pi / 6] :=
  rfl

/-- First Bernal normal angle $\theta_{\mathrm{norm}, 0} = -\pi/2$. -/
@[simp] theorem bernalNormalAngle_zero : bernalNormalAngle 0 = -Real.pi / 2 := rfl

/-- Second Bernal normal angle $\theta_{\mathrm{norm}, 1} = \pi/6$. -/
@[simp] theorem bernalNormalAngle_one : bernalNormalAngle 1 = Real.pi / 6 := rfl

/-- Third Bernal normal angle $\theta_{\mathrm{norm}, 2} = 5\pi/6$. -/
@[simp] theorem bernalNormalAngle_two : bernalNormalAngle 2 = 5 * Real.pi / 6 := rfl

/-- All three Bernal half-Burgers vectors have squared Euclidean length
$\|\Delta\mathbf{b}_i\|^2 = a_0^2 / 12$. -/
theorem bernalBurgersHalf_norm_sq (a₀ : ℝ) (i : Fin 3) :
    ∑ k : Fin 2, (bernalBurgersHalf a₀ i k) ^ 2 = a₀ ^ 2 / 12 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hsq3]; norm_num
  fin_cases i
  · rw [Fin.sum_univ_two, Fin.zero_eta, bernalBurgersHalf_zero]
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring_nf; rw [hsq3]; ring
  · rw [Fin.sum_univ_two, Fin.mk_one, bernalBurgersHalf_one]
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring_nf; rw [hsq3, hpow4]; ring
  · rw [Fin.sum_univ_two]
    change (bernalBurgersHalf a₀ 2 0) ^ 2 + (bernalBurgersHalf a₀ 2 1) ^ 2 = a₀ ^ 2 / 12
    rw [bernalBurgersHalf_two]
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring_nf; rw [hsq3, hpow4]; ring

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]
  ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_three]
  ring

/-- Exact squared normal component $(R_\phi \Delta\mathbf{b}_i \cdot \mathbf{e}_y)^2 =
\frac{a_0^2}{12} \sin^2(\theta_{\mathrm{tan}, i} + \phi)$ in terms of the tangent angle
$\theta_{\mathrm{tan}, i} \in \{0, 2\pi/3, 4\pi/3\}$. -/
theorem rot2D_mulVec_bernalBurgersHalf_snd_sq_sin (a₀ : ℝ) (i : Fin 3) (φ : ℝ) :
    ((rot2D φ).mulVec (bernalBurgersHalf a₀ i) 1) ^ 2 =
      (a₀ ^ 2 / 12) * Real.sin (bernalTangentAngle i + φ) ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsnd : (rot2D φ).mulVec (bernalBurgersHalf a₀ i) 1 =
      (Real.sqrt 3 / 6 * a₀) * Real.sin (bernalTangentAngle i + φ) := by
    fin_cases i
    · simp only [Fin.zero_eta, bernalTangentAngle_zero, zero_add, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, rot2D_apply_one_zero, rot2D_apply_one_one, bernalBurgersHalf_zero,
        Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      ring
    · simp only [Fin.mk_one, bernalTangentAngle_one, Real.sin_add, sin_two_pi_div_three,
        cos_two_pi_div_three, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rot2D_apply_one_zero,
        rot2D_apply_one_one, bernalBurgersHalf_one, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      ring
    · change (rot2D φ).mulVec (bernalBurgersHalf a₀ 2) 1 =
        (Real.sqrt 3 / 6 * a₀) * Real.sin (bernalTangentAngle 2 + φ)
      simp only [bernalTangentAngle_two, Real.sin_add, sin_four_pi_div_three,
        cos_four_pi_div_three, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rot2D_apply_one_zero,
        rot2D_apply_one_one, bernalBurgersHalf_two, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      ring
  rw [hsnd]
  ring_nf
  rw [hsq3]
  ring

/-- Exact squared normal component $(R_\phi \Delta\mathbf{b}_i \cdot \mathbf{e}_y)^2 =
\frac{a_0^2}{12} \cos^2(\theta_{\mathrm{norm}, i} + \phi)$ in terms of the true normal angle
offset $\theta_{\mathrm{norm}, i} \in \{-\pi/2, \pi/6, 5\pi/6\}$. -/
theorem rot2D_mulVec_bernalBurgersHalf_snd_sq (a₀ : ℝ) (i : Fin 3) (φ : ℝ) :
    ((rot2D φ).mulVec (bernalBurgersHalf a₀ i) 1) ^ 2 =
      (a₀ ^ 2 / 12) * Real.cos (bernalNormalAngle i + φ) ^ 2 := by
  have hshift : bernalNormalAngle i + φ = (bernalTangentAngle i + φ) - Real.pi / 2 := by
    fin_cases i <;> simp <;> ring
  have hcos : Real.cos (bernalNormalAngle i + φ) = Real.sin (bernalTangentAngle i + φ) := by
    rw [hshift, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [hcos, rot2D_mulVec_bernalBurgersHalf_snd_sq_sin]

/-- At $\phi = 0$, the first Bernal half-Burgers vector $\Delta\mathbf{b}_0$ is parallel to the
domain wall ($y$-component equals $0$). -/
theorem rot2D_zero_mulVec_bernalBurgersHalf_zero_snd (a₀ : ℝ) :
    (rot2D 0).mulVec (bernalBurgersHalf a₀ 0) 1 = 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Counterclockwise rotation by $2\pi/3$ maps $\Delta\mathbf{b}_0$ to $\Delta\mathbf{b}_1$. -/
theorem rot2D_two_pi_div_three_mulVec_bernalBurgersHalf_zero (a₀ : ℝ) :
    (rot2D (2 * Real.pi / 3)).mulVec (bernalBurgersHalf a₀ 0) = bernalBurgersHalf a₀ 1 := by
  ext k
  fin_cases k <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rot2D_apply_zero_zero,
      rot2D_apply_zero_one, rot2D_apply_one_zero, rot2D_apply_one_one,
      cos_two_pi_div_three, sin_two_pi_div_three]; ring)

/-- Counterclockwise rotation by $2\pi/3$ maps $\Delta\mathbf{b}_1$ to $\Delta\mathbf{b}_2$. -/
theorem rot2D_two_pi_div_three_mulVec_bernalBurgersHalf_one (a₀ : ℝ) :
    (rot2D (2 * Real.pi / 3)).mulVec (bernalBurgersHalf a₀ 1) = bernalBurgersHalf a₀ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpow3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hsq3]
  ext k
  fin_cases k
  · rw [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bernalBurgersHalf_one,
      bernalBurgersHalf_two, rot2D_apply_zero_zero, rot2D_apply_zero_one,
      cos_two_pi_div_three, sin_two_pi_div_three]
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring_nf; rw [hpow3]; ring
  · rw [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bernalBurgersHalf_one,
      bernalBurgersHalf_two, rot2D_apply_one_zero, rot2D_apply_one_one,
      cos_two_pi_div_three, sin_two_pi_div_three]
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring_nf

private lemma grapheneLatticeMatrix_mulVec_int (a₀ : ℝ) (n₀ n₁ : ℤ) :
    (grapheneLatticeMatrix a₀).mulVec (fun i : Fin 2 ↦ ((![n₀, n₁] i : ℤ) : ℝ)) =
      ![a₀ * (Real.sqrt 3 / 2) * (n₀ : ℝ), a₀ * (-1 / 2) * (n₀ : ℝ) + a₀ * (n₁ : ℝ)] := by
  ext k
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, grapheneLatticeMatrix_apply_zero_zero,
      grapheneLatticeMatrix_apply_zero_one, grapheneLatticeMatrix_apply_one_zero,
      grapheneLatticeMatrix_apply_one_one]

/-- All three AB endpoints $\mathbf{b}_{\mathrm{SP}, i} + \Delta\mathbf{b}_i$ lie in the same
coset of the graphene Bravais lattice $A\mathbb{Z}^2$. -/
theorem bernalAB_sub_mem_latticeSubgroup (a₀ : ℝ) (i j : Fin 3) :
    (bernalSaddlePoint a₀ i + bernalBurgersHalf a₀ i) -
      (bernalSaddlePoint a₀ j + bernalBurgersHalf a₀ j) ∈
        latticeSubgroup (grapheneLatticeMatrix a₀) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h01 : bernalSaddlePoint a₀ 0 + bernalBurgersHalf a₀ 0 =
      bernalSaddlePoint a₀ 1 + bernalBurgersHalf a₀ 1 := by
    ext k; fin_cases k
    · simp; ring
    · rw [Fin.mk_one, Pi.add_apply, Pi.add_apply, bernalSaddlePoint_zero, bernalBurgersHalf_zero,
        bernalSaddlePoint_one, bernalBurgersHalf_one]
      simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      ring_nf; rw [hsq3]; ring
  have h02 : (bernalSaddlePoint a₀ 0 + bernalBurgersHalf a₀ 0) -
      (bernalSaddlePoint a₀ 2 + bernalBurgersHalf a₀ 2) =
      (grapheneLatticeMatrix a₀).mulVec (fun k : Fin 2 ↦ ((![(0 : ℤ), 1] k : ℤ) : ℝ)) := by
    rw [grapheneLatticeMatrix_mulVec_int]
    ext k; fin_cases k
    · simp; ring
    · rw [Fin.mk_one, Pi.sub_apply, Pi.add_apply, Pi.add_apply, bernalSaddlePoint_zero,
        bernalBurgersHalf_zero, bernalSaddlePoint_two, bernalBurgersHalf_two]
      simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul,
        Int.cast_zero, Int.cast_one]
      ring_nf; rw [hsq3]; ring
  have hmem02 : (bernalSaddlePoint a₀ 0 + bernalBurgersHalf a₀ 0) -
      (bernalSaddlePoint a₀ 2 + bernalBurgersHalf a₀ 2) ∈
        latticeSubgroup (grapheneLatticeMatrix a₀) :=
    (mem_latticeSubgroup _ _).mpr ⟨![0, 1], h02.symm⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp
  · rw [← h01, sub_self]; exact zero_mem _
  · exact hmem02
  · rw [h01, sub_self]; exact zero_mem _
  · simp
  · rw [← h01]; exact hmem02
  · rw [← neg_sub]; exact neg_mem hmem02
  · rw [← h01, ← neg_sub]; exact neg_mem hmem02
  · simp

/-- All three BA endpoints $\mathbf{b}_{\mathrm{SP}, i} - \Delta\mathbf{b}_i$ lie in the same
coset of the graphene Bravais lattice $A\mathbb{Z}^2$. -/
theorem bernalBA_sub_mem_latticeSubgroup (a₀ : ℝ) (i j : Fin 3) :
    (bernalSaddlePoint a₀ i - bernalBurgersHalf a₀ i) -
      (bernalSaddlePoint a₀ j - bernalBurgersHalf a₀ j) ∈
        latticeSubgroup (grapheneLatticeMatrix a₀) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h12 : bernalSaddlePoint a₀ 1 - bernalBurgersHalf a₀ 1 =
      bernalSaddlePoint a₀ 2 - bernalBurgersHalf a₀ 2 := by
    ext k; fin_cases k
    · simp
    · rw [Fin.mk_one, Pi.sub_apply, Pi.sub_apply, bernalSaddlePoint_one, bernalBurgersHalf_one,
        bernalSaddlePoint_two, bernalBurgersHalf_two]
      simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      ring_nf; rw [hsq3]; ring
  have h10 : (bernalSaddlePoint a₀ 1 - bernalBurgersHalf a₀ 1) -
      (bernalSaddlePoint a₀ 0 - bernalBurgersHalf a₀ 0) =
      (grapheneLatticeMatrix a₀).mulVec (fun k : Fin 2 ↦ ((![(1 : ℤ), 0] k : ℤ) : ℝ)) := by
    rw [grapheneLatticeMatrix_mulVec_int]
    ext k; fin_cases k
    · simp; ring
    · rw [Fin.mk_one, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, bernalSaddlePoint_one,
        bernalBurgersHalf_one, bernalSaddlePoint_zero, bernalBurgersHalf_zero]
      simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul,
        Int.cast_one, Int.cast_zero]
      ring_nf; rw [hsq3]; ring
  have hmem10 : (bernalSaddlePoint a₀ 1 - bernalBurgersHalf a₀ 1) -
      (bernalSaddlePoint a₀ 0 - bernalBurgersHalf a₀ 0) ∈
        latticeSubgroup (grapheneLatticeMatrix a₀) :=
    (mem_latticeSubgroup _ _).mpr ⟨![1, 0], h10.symm⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp
  · rw [← neg_sub]; exact neg_mem hmem10
  · rw [← h12, ← neg_sub]; exact neg_mem hmem10
  · exact hmem10
  · simp
  · rw [h12, sub_self]; exact zero_mem _
  · rw [← h12]; exact hmem10
  · rw [← h12, sub_self]; exact zero_mem _
  · simp

private lemma not_intCast_eq_half (n : ℤ) : (n : ℝ) ≠ 1 / 2 ∧ (n : ℝ) ≠ -1 / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (0 : ℤ) < n := Int.cast_pos.mp (by rw [h]; norm_num)
    have h1 : n < (1 : ℤ) := by
      by_contra hge
      have hge' : ((1 : ℤ) : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr (not_lt.mp hge)
      rw [h, Int.cast_one] at hge'; norm_num at hge'
    omega
  · have hm1 : (-1 : ℤ) < n := by
      by_contra hle
      have hle' : (n : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.mpr (not_lt.mp hle)
      rw [h, Int.cast_neg, Int.cast_one] at hle'; norm_num at hle'
    have h0 : n < (0 : ℤ) := Int.cast_lt_zero.mp (by rw [h]; norm_num)
    omega

private lemma inv_grapheneLatticeMatrix_mulVec {a₀ : ℝ} (ha : a₀ ≠ 0) (v : Fin 2 → ℝ) :
    (grapheneLatticeMatrix a₀)⁻¹.mulVec v =
      ![a₀⁻¹ * (2 / Real.sqrt 3 * v 0), a₀⁻¹ * (1 / Real.sqrt 3 * v 0 + v 1)] := by
  rw [inv_grapheneLatticeMatrix ha]
  ext k; fin_cases k <;> (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)

/-- For $a_0 \neq 0$, the three Bernal saddle points $\mathbf{b}_{\mathrm{SP}, 0},
\mathbf{b}_{\mathrm{SP}, 1}, \mathbf{b}_{\mathrm{SP}, 2}$ are pairwise non-equivalent modulo
the graphene Bravais lattice $A\mathbb{Z}^2$. -/
theorem bernalSaddlePoint_sub_not_mem_latticeSubgroup {a₀ : ℝ} (ha : a₀ ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) :
    bernalSaddlePoint a₀ i - bernalSaddlePoint a₀ j ∉
      latticeSubgroup (grapheneLatticeMatrix a₀) := by
  intro hmem
  obtain ⟨n, hn⟩ :=
    (mem_latticeSubgroup_iff_inv (det_grapheneLatticeMatrix_ne_zero ha) _).mp hmem
  rw [inv_grapheneLatticeMatrix_mulVec ha] at hn
  have hsq3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hn
  · exact hij rfl
  · have h0 := congr_fun hn 0
    simp only [Matrix.cons_val_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      bernalSaddlePoint_zero, bernalSaddlePoint_one] at h0
    exact (not_intCast_eq_half (n 0)).2 (by rw [h0]; field_simp; ring)
  · have h0 := congr_fun hn 0
    simp only [Matrix.cons_val_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      bernalSaddlePoint_zero, bernalSaddlePoint_two] at h0
    exact (not_intCast_eq_half (n 0)).2 (by rw [h0]; field_simp; ring)
  · have h0 := congr_fun hn 0
    simp only [Matrix.cons_val_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      bernalSaddlePoint_zero, bernalSaddlePoint_one] at h0
    exact (not_intCast_eq_half (n 0)).1 (by rw [h0]; field_simp; ring)
  · exact hij rfl
  · have h1 := congr_fun hn 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      bernalSaddlePoint_one, bernalSaddlePoint_two] at h1
    exact (not_intCast_eq_half (n 1)).1 (by rw [h1]; field_simp; ring)
  · have h0 := congr_fun hn 0
    simp only [Matrix.cons_val_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      bernalSaddlePoint_zero, bernalSaddlePoint_two] at h0
    exact (not_intCast_eq_half (n 0)).1 (by rw [h0]; field_simp; ring)
  · have h1 := congr_fun hn 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      bernalSaddlePoint_one, bernalSaddlePoint_two] at h1
    exact (not_intCast_eq_half (n 1)).2 (by rw [h1]; field_simp; ring)
  · exact hij rfl

/-! ### 3. 2D-to-1D Domain Wall Ansatz Reduction and Non-Dimensionalization -/

/-- Layer-1 planar domain wall ansatz $\mathbf{u}_1(\mathbf{x}) =
\frac{u(y)}{2} R_\phi \Delta\mathbf{b}$. -/
@[expose] def domainWallAnsatz1 (φ : ℝ) (Δb : Fin 2 → ℝ) (u : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (u (x 1) / 2) • (rot2D φ).mulVec Δb

/-- Definitional unfolding of `domainWallAnsatz1`. -/
theorem domainWallAnsatz1_def (φ : ℝ) (Δb : Fin 2 → ℝ) (u : ℝ → ℝ) (x : Fin 2 → ℝ) :
    domainWallAnsatz1 φ Δb u x = (u (x 1) / 2) • (rot2D φ).mulVec Δb :=
  rfl

/-- Antisymmetric layer-2 planar domain wall ansatz
$\mathbf{u}_2(\mathbf{x}) = -\mathbf{u}_1(\mathbf{x})$. -/
@[expose] def domainWallAnsatz2 (φ : ℝ) (Δb : Fin 2 → ℝ) (u : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  -domainWallAnsatz1 φ Δb u x

/-- Definitional unfolding of `domainWallAnsatz2`. -/
theorem domainWallAnsatz2_def (φ : ℝ) (Δb : Fin 2 → ℝ) (u : ℝ → ℝ) (x : Fin 2 → ℝ) :
    domainWallAnsatz2 φ Δb u x = -domainWallAnsatz1 φ Δb u x :=
  rfl

private lemma rot2D_mulVec_norm_sq (φ : ℝ) (Δb : Fin 2 → ℝ) :
    ∑ i : Fin 2, ((rot2D φ).mulVec Δb i) ^ 2 = ∑ i : Fin 2, Δb i ^ 2 := by
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, rot2D_apply_zero_zero,
    rot2D_apply_zero_one, rot2D_apply_one_zero, rot2D_apply_one_one]
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  linear_combination (Δb 0 ^ 2 + Δb 1 ^ 2) * hsc

private lemma fderiv_domainWallAnsatz1_comp {φ : ℝ} {Δb : Fin 2 → ℝ} {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (x : Fin 2 → ℝ) (i j : Fin 2) :
    fderiv ℝ (fun y ↦ domainWallAnsatz1 φ Δb u y i) x (Pi.single j 1) =
      ((deriv u (x 1) / 2) * (rot2D φ).mulVec Δb i) *
        ((Pi.single j (1 : ℝ) : Fin 2 → ℝ) 1) := by
  have hproj : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1) (ContinuousLinearMap.proj (1 : Fin 2)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt
  have hu_comp : HasFDerivAt (fun y : Fin 2 → ℝ ↦ u (y 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv u (x 1))).comp
        (ContinuousLinearMap.proj (1 : Fin 2))) x :=
    (hu (x 1)).hasDerivAt.hasFDerivAt.comp x hproj
  have hcomp := hu_comp.const_smul ((1 / 2 : ℝ) * (rot2D φ).mulVec Δb i)
  have hfun : (fun y ↦ domainWallAnsatz1 φ Δb u y i) =
      ((1 / 2 : ℝ) * (rot2D φ).mulVec Δb i) • fun y ↦ u (y 1) := by
    ext y
    simp only [domainWallAnsatz1_def, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun, hcomp.fderiv]
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
    Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul]
  ring

/-- Reduction of the 2D intralayer elastic density $2 \mathcal{W}_{\mathrm{intra}}(\mathbf{u}_1)$
under the 1D ansatz $\mathbf{u}_1(\mathbf{x}) = \frac{u(y)}{2} R_\phi \Delta\mathbf{b}$ to the
1D gradient energy density. -/
theorem two_mul_intralayerDensity_domainWallAnsatz (lam mu φ : ℝ) (Δb : Fin 2 → ℝ)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (x : Fin 2 → ℝ) :
    2 * intralayerDensity lam mu (domainWallAnsatz1 φ Δb u) x =
      (1 / 2) * (((lam + mu) / 2) * ((rot2D φ).mulVec Δb 1) ^ 2 +
        (mu / 2) * (∑ i : Fin 2, Δb i ^ 2)) * (deriv u (x 1)) ^ 2 := by
  have hnorm := rot2D_mulVec_norm_sq φ Δb
  simp only [Fin.sum_univ_two] at hnorm
  rw [intralayerDensity_def, div2D_def, frobInner2D_explicit, linearStrain2D_def]
  simp only [symmStrainMat_apply, jacobianMatrix2D_def, Matrix.of_apply, Matrix.trace,
    Matrix.diag, Fin.sum_univ_two, fderiv_domainWallAnsatz1_comp hu x]
  simp only [Pi.single_apply, Fin.isValue, ↓reduceIte, mul_zero, mul_one, one_ne_zero]
  rw [← hnorm]
  ring

/-- Effective one-dimensional GSFE potential
$\Phi[s] = \Phi_1(R_\phi(\mathbf{b}_{\mathrm{SP}} + s \Delta\mathbf{b}))$. -/
@[expose] def domainWall1DPotential (Φ₁ : (Fin 2 → ℝ) → ℝ) (φ : ℝ)
    (bSP Δb : Fin 2 → ℝ) (s : ℝ) : ℝ :=
  Φ₁ ((rot2D φ).mulVec (bSP + s • Δb))

/-- Definitional unfolding of `domainWall1DPotential`. -/
theorem domainWall1DPotential_def (Φ₁ : (Fin 2 → ℝ) → ℝ) (φ : ℝ) (bSP Δb : Fin 2 → ℝ) (s : ℝ) :
    domainWall1DPotential Φ₁ φ bSP Δb s = Φ₁ ((rot2D φ).mulVec (bSP + s • Δb)) :=
  rfl

/-- Modulated layer-$1 \to 2$ disregistry identity:
$\mathbf{b}_{1 \to 2}(y) + (\mathbf{u}_1(\mathbf{x}) - \mathbf{u}_2(\mathbf{x})) =
R_\phi(\mathbf{b}_{\mathrm{SP}} + (\tanh(\eta y) + u(y))\Delta\mathbf{b})$. -/
theorem domainWallInitDisregistry12_add_ansatz_sub (φ η : ℝ) (bSP Δb : Fin 2 → ℝ)
    (u : ℝ → ℝ) (x : Fin 2 → ℝ) :
    domainWallInitDisregistry12 φ η bSP Δb (x 1) +
      (domainWallAnsatz1 φ Δb u x - domainWallAnsatz2 φ Δb u x) =
      (rot2D φ).mulVec (bSP + (Real.tanh (η * x 1) + u (x 1)) • Δb) := by
  ext i
  simp only [domainWallInitDisregistry12_def, domainWallAnsatz1_def, domainWallAnsatz2_def,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  ring

/-- Modulated layer-$2 \to 1$ disregistry identity:
$\mathbf{b}_{2 \to 1}(y) - (\mathbf{u}_1(\mathbf{x}) - \mathbf{u}_2(\mathbf{x})) =
-R_\phi(\mathbf{b}_{\mathrm{SP}} + (\tanh(\eta y) + u(y))\Delta\mathbf{b})$. -/
theorem domainWallInitDisregistry21_sub_ansatz_sub (φ η : ℝ) (bSP Δb : Fin 2 → ℝ)
    (u : ℝ → ℝ) (x : Fin 2 → ℝ) :
    domainWallInitDisregistry21 φ η bSP Δb (x 1) -
      (domainWallAnsatz1 φ Δb u x - domainWallAnsatz2 φ Δb u x) =
      -(rot2D φ).mulVec (bSP + (Real.tanh (η * x 1) + u (x 1)) • Δb) := by
  rw [domainWallInitDisregistry21_def, ← domainWallInitDisregistry12_add_ansatz_sub]
  ring

/-- Reduction of the interlayer misfit energy density to the effective 1D potential
`domainWall1DPotential` as $\eta \to 0$ (`Revision.tex:390--395`) under the interlayer symmetry
$\Phi_1[R_\phi(\mathbf{b}_{\mathrm{SP}} + s \Delta\mathbf{b})] =
\Phi_2[-R_\phi(\mathbf{b}_{\mathrm{SP}} + s \Delta\mathbf{b})]$. -/
theorem tendsto_domainWallMisfitDensity_zero {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ}
    (hΦ₁ : Continuous Φ₁) (hΦ₂ : Continuous Φ₂) (φ : ℝ) (bSP Δb : Fin 2 → ℝ)
    (hsymm : ∀ s : ℝ, Φ₁ ((rot2D φ).mulVec (bSP + s • Δb)) =
      Φ₂ (-(rot2D φ).mulVec (bSP + s • Δb)))
    (u : ℝ → ℝ) (x : Fin 2 → ℝ) :
    Tendsto
      (fun η : ℝ ↦ (1 / 2 : ℝ) *
        (Φ₁ (domainWallInitDisregistry12 φ η bSP Δb (x 1) +
          (domainWallAnsatz1 φ Δb u x - domainWallAnsatz2 φ Δb u x)) +
        Φ₂ (domainWallInitDisregistry21 φ η bSP Δb (x 1) -
          (domainWallAnsatz1 φ Δb u x - domainWallAnsatz2 φ Δb u x))))
      (nhds 0) (nhds (domainWall1DPotential Φ₁ φ bSP Δb (u (x 1)))) := by
  have htanh_cont : Continuous Real.tanh := by
    rw [show Real.tanh =
      fun t : ℝ ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun t ↦ (Real.cosh_pos t).ne'
  have hs_tend : Tendsto (fun η : ℝ ↦ Real.tanh (η * x 1) + u (x 1)) (nhds 0) (nhds (u (x 1))) := by
    simpa using ((htanh_cont.comp (continuous_id.mul_const (x 1))).add_const (u (x 1))).tendsto 0
  have h1 : Tendsto
      (fun η : ℝ ↦ Φ₁ ((rot2D φ).mulVec (bSP + (Real.tanh (η * x 1) + u (x 1)) • Δb)))
      (nhds 0) (nhds (Φ₁ ((rot2D φ).mulVec (bSP + u (x 1) • Δb)))) :=
    ((hΦ₁.comp (continuous_mulVec_add_smul (rot2D φ) bSP Δb)).tendsto (u (x 1))).comp hs_tend
  have h2 : Tendsto
      (fun η : ℝ ↦ Φ₂ (-(rot2D φ).mulVec (bSP + (Real.tanh (η * x 1) + u (x 1)) • Δb)))
      (nhds 0) (nhds (Φ₂ (-(rot2D φ).mulVec (bSP + u (x 1) • Δb)))) :=
    ((hΦ₂.comp (continuous_mulVec_add_smul (rot2D φ) bSP Δb).neg).tendsto (u (x 1))).comp hs_tend
  have hcomb := ((h1.add h2).const_mul (1 / 2 : ℝ))
  have hlim : (1 / 2 : ℝ) * (Φ₁ ((rot2D φ).mulVec (bSP + u (x 1) • Δb)) +
      Φ₂ (-(rot2D φ).mulVec (bSP + u (x 1) • Δb))) =
      domainWall1DPotential Φ₁ φ bSP Δb (u (x 1)) := by
    rw [← hsymm (u (x 1)), domainWall1DPotential_def]; ring
  rw [hlim] at hcomb
  refine hcomb.congr fun η ↦ ?_
  rw [domainWallInitDisregistry12_add_ansatz_sub, domainWallInitDisregistry21_sub_ansatz_sub]

/-- Right-hand ($\eta \to 0^+$) reduction of the interlayer misfit energy density to
`domainWall1DPotential`. -/
theorem tendsto_domainWallMisfitDensity_zero_right {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ}
    (hΦ₁ : Continuous Φ₁) (hΦ₂ : Continuous Φ₂) (φ : ℝ) (bSP Δb : Fin 2 → ℝ)
    (hsymm : ∀ s : ℝ, Φ₁ ((rot2D φ).mulVec (bSP + s • Δb)) =
      Φ₂ (-(rot2D φ).mulVec (bSP + s • Δb)))
    (u : ℝ → ℝ) (x : Fin 2 → ℝ) :
    Tendsto
      (fun η : ℝ ↦ (1 / 2 : ℝ) *
        (Φ₁ (domainWallInitDisregistry12 φ η bSP Δb (x 1) +
          (domainWallAnsatz1 φ Δb u x - domainWallAnsatz2 φ Δb u x)) +
        Φ₂ (domainWallInitDisregistry21 φ η bSP Δb (x 1) -
          (domainWallAnsatz1 φ Δb u x - domainWallAnsatz2 φ Δb u x))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (domainWall1DPotential Φ₁ φ bSP Δb (u (x 1)))) :=
  (tendsto_domainWallMisfitDensity_zero hΦ₁ hΦ₂ φ bSP Δb hsymm u x).mono_left nhdsWithin_le_nhds

/-- Normalized Ginzburg--Landau-type double-well potential
$U(s) = (\Phi(s) - \Phi_{\min}) / k_{\min}$. -/
@[expose] def normalizedDWPotential (Φ : ℝ → ℝ) (Φ_min k_min : ℝ) (s : ℝ) : ℝ :=
  (Φ s - Φ_min) / k_min

/-- Definitional unfolding of `normalizedDWPotential`. -/
theorem normalizedDWPotential_def (Φ : ℝ → ℝ) (Φ_min k_min : ℝ) (s : ℝ) :
    normalizedDWPotential Φ Φ_min k_min s = (Φ s - Φ_min) / k_min :=
  rfl

/-- Normalization of an even $C^2$ double-well potential $\Phi$ with global minimum $\Phi_{\min}$
at $\pm 1$ and curvature $k_{\min} = \Phi''(\pm 1) > 0$ satisfies `IsDoubleWellPotential`. -/
theorem isDoubleWellPotential_normalizedDWPotential {Φ : ℝ → ℝ} {Φ_min k_min : ℝ}
    (heven : ∀ s, Φ (-s) = Φ s) (hC2 : ContDiff ℝ 2 Φ)
    (hmin : ∀ s, Φ_min ≤ Φ s) (h1 : Φ 1 = Φ_min) (hm1 : Φ (-1) = Φ_min)
    (hpos : ∀ s, -1 < s → s < 1 → Φ_min < Φ s)
    (hk_pos : 0 < k_min) (hk1 : deriv (deriv Φ) 1 = k_min)
    (hkm1 : deriv (deriv Φ) (-1) = k_min) :
    IsDoubleWellPotential (normalizedDWPotential Φ Φ_min k_min) := by
  rw [isDoubleWellPotential_iff]
  have hΦ_diff := hC2.differentiable (by decide)
  have hΦ'1 : ContDiff ℝ 1 (deriv Φ) := (show ContDiff ℝ ((1 : ℕ∞) + 1) Φ from hC2).deriv'
  have hΦ'_diff := hΦ'1.differentiable (by decide)
  have hd1 : ∀ s, deriv (normalizedDWPotential Φ Φ_min k_min) s = deriv Φ s / k_min := fun s ↦
    (((hΦ_diff s).hasDerivAt.sub_const Φ_min).div_const k_min).deriv
  have hd2 : ∀ s, deriv (deriv (normalizedDWPotential Φ Φ_min k_min)) s =
      deriv (deriv Φ) s / k_min := fun s ↦ by
    rw [show deriv (normalizedDWPotential Φ Φ_min k_min) = fun y ↦ deriv Φ y / k_min from
      funext hd1]
    exact ((hΦ'_diff s).hasDerivAt.div_const k_min).deriv
  refine ⟨fun s ↦ by simp [normalizedDWPotential, heven s],
    (hC2.sub contDiff_const).div_const k_min,
    ⟨fun s ↦ div_nonneg (sub_nonneg.mpr (hmin s)) hk_pos.le,
      by simp [normalizedDWPotential, h1], by simp [normalizedDWPotential, hm1]⟩,
    fun s hs1 hs2 ↦ div_pos (sub_pos.mpr (hpos s hs1 hs2)) hk_pos,
    ⟨by rw [hd2 1, hk1, div_self hk_pos.ne'], by rw [hd2 (-1), hkm1, div_self hk_pos.ne']⟩⟩

/-- Bridge to Footnote 1 (`Revision.tex:436`): under the rescaled variable $u = 2\Delta u - 1 \in
[-1, 1]$, Alden et al.'s sine-Gordon potential $\Phi(u) = \frac{V_{\mathrm{SP}}}{2}(1 +
\cos(\pi u))$ has minimum $\Phi_{\min} = 0$ at $u = \pm 1$ and curvature $k_{\min} =
\frac{\pi^2}{2} V_{\mathrm{SP}}$, so `normalizedDWPotential` recovers `sineGordonPotential`
identically for any $V_{\mathrm{SP}} \neq 0$. -/
theorem normalizedDWPotential_aldenSineGordon {V_SP : ℝ} (hV : V_SP ≠ 0) :
    normalizedDWPotential (fun u ↦ (V_SP / 2) * (1 + Real.cos (Real.pi * u))) 0
      (Real.pi ^ 2 * V_SP / 2) = sineGordonPotential := by
  ext u
  change normalizedDWPotential (fun u ↦ (V_SP / 2) * (1 + Real.cos (Real.pi * u))) 0
      (Real.pi ^ 2 * V_SP / 2) u = (1 + Real.cos (Real.pi * u)) / Real.pi ^ 2
  rw [normalizedDWPotential_def]; field_simp; ring

/-- Characteristic domain wall width $l_\phi = \sqrt{\frac{(\lambda+\mu)\cos^2\alpha + \mu}
{2 k_{\min}}}\,\|\Delta\mathbf{b}\|$ with $\alpha = \theta_0 + \phi$. -/
@[expose] def domainWallWidth (lam mu k_min α normΔb : ℝ) : ℝ :=
  Real.sqrt (((lam + mu) * Real.cos α ^ 2 + mu) / (2 * k_min)) * normΔb

/-- Definitional unfolding of `domainWallWidth`. -/
theorem domainWallWidth_def (lam mu k_min α normΔb : ℝ) :
    domainWallWidth lam mu k_min α normΔb =
      Real.sqrt (((lam + mu) * Real.cos α ^ 2 + mu) / (2 * k_min)) * normΔb := rfl

/-- Characteristic width $l_\perp = \sqrt{\frac{\mu}{2 k_{\min}}}\,\|\Delta\mathbf{b}\|$ of a
pure shear boundary ($\alpha = \pi/2$). -/
@[expose] def domainWallShearWidth (mu k_min normΔb : ℝ) : ℝ :=
  Real.sqrt (mu / (2 * k_min)) * normΔb

/-- Definitional unfolding of `domainWallShearWidth`. -/
theorem domainWallShearWidth_def (mu k_min normΔb : ℝ) :
    domainWallShearWidth mu k_min normΔb = Real.sqrt (mu / (2 * k_min)) * normΔb := rfl

/-- Characteristic width $l_\parallel = \sqrt{\frac{\lambda + 2\mu}{2 k_{\min}}}\,
\|\Delta\mathbf{b}\|$ of a pure tensile boundary ($\alpha = 0$). -/
@[expose] def domainWallTensileWidth (lam mu k_min normΔb : ℝ) : ℝ :=
  Real.sqrt ((lam + 2 * mu) / (2 * k_min)) * normΔb

/-- Definitional unfolding of `domainWallTensileWidth`. -/
theorem domainWallTensileWidth_def (lam mu k_min normΔb : ℝ) :
    domainWallTensileWidth lam mu k_min normΔb =
      Real.sqrt ((lam + 2 * mu) / (2 * k_min)) * normΔb := rfl

/-- At $\alpha = 0$ (interlayer translation perpendicular to the wall), $l_\phi = l_\parallel$. -/
theorem domainWallWidth_zero (lam mu k_min normΔb : ℝ) :
    domainWallWidth lam mu k_min 0 normΔb = domainWallTensileWidth lam mu k_min normΔb := by
  simp only [domainWallWidth_def, domainWallTensileWidth_def, Real.cos_zero]; ring_nf

/-- At $\alpha = \pi/2$ (interlayer translation parallel to the wall), $l_\phi = l_\perp$. -/
theorem domainWallWidth_pi_div_two (lam mu k_min normΔb : ℝ) :
    domainWallWidth lam mu k_min (Real.pi / 2) normΔb =
      domainWallShearWidth mu k_min normΔb := by
  simp only [domainWallWidth_def, domainWallShearWidth_def, Real.cos_pi_div_two]; ring_nf

/-- Positivity of the shear domain wall width $l_\perp > 0$. -/
theorem domainWallShearWidth_pos {mu k_min normΔb : ℝ} (hmu : 0 < mu) (hk : 0 < k_min)
    (hb : 0 < normΔb) : 0 < domainWallShearWidth mu k_min normΔb := by
  rw [domainWallShearWidth_def]; positivity

/-- Lower bound $l_\perp \le l_\phi$ for $\lambda + \mu \ge 0$, $k_{\min} > 0$,
$\|\Delta\mathbf{b}\| \ge 0$. -/
theorem domainWallShearWidth_le_domainWallWidth {lam mu k_min α normΔb : ℝ}
    (hbulk : 0 ≤ lam + mu) (hk : 0 < k_min) (hb : 0 ≤ normΔb) :
    domainWallShearWidth mu k_min normΔb ≤ domainWallWidth lam mu k_min α normΔb := by
  rw [domainWallShearWidth_def, domainWallWidth_def]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hb
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.cos α)]) (by positivity)

/-- Upper bound $l_\phi \le l_\parallel$ for $\lambda + \mu \ge 0$, $k_{\min} > 0$,
$\|\Delta\mathbf{b}\| \ge 0$. -/
theorem domainWallWidth_le_domainWallTensileWidth {lam mu k_min α normΔb : ℝ}
    (hbulk : 0 ≤ lam + mu) (hk : 0 < k_min) (hb : 0 ≤ normΔb) :
    domainWallWidth lam mu k_min α normΔb ≤ domainWallTensileWidth lam mu k_min normΔb := by
  rw [domainWallWidth_def, domainWallTensileWidth_def]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hb
  have hcos : Real.cos α ^ 2 ≤ 1 := Real.cos_sq_le_one α
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- Strict inequality $l_\perp < l_\parallel$ when $\lambda + \mu > 0$, $\mu \ge 0$,
$k_{\min} > 0$, and $\|\Delta\mathbf{b}\| > 0$. -/
theorem domainWallShearWidth_lt_domainWallTensileWidth {lam mu k_min normΔb : ℝ}
    (hbulk : 0 < lam + mu) (hmu : 0 ≤ mu) (hk : 0 < k_min) (hb : 0 < normΔb) :
    domainWallShearWidth mu k_min normΔb < domainWallTensileWidth lam mu k_min normΔb := by
  rw [domainWallShearWidth_def, domainWallTensileWidth_def]
  refine mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by positivity) ?_) hb
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Stiffness matching $k_{\min} l_\phi^2 = \frac{\lambda+\mu}{2} (R_\phi \Delta\mathbf{b}
\cdot \mathbf{e}_y)^2 + \frac{\mu}{2} \|\Delta\mathbf{b}\|^2$ for the 1D gradient energy
coefficient. -/
theorem domainWallWidth_sq_mul_k_min_eq_stiffness {lam mu k_min α normΔb : ℝ} {Δb : Fin 2 → ℝ}
    {φ : ℝ} (hbulk : 0 ≤ lam + mu) (hmu : 0 ≤ mu) (hk : 0 < k_min)
    (hy : ((rot2D φ).mulVec Δb 1) ^ 2 = normΔb ^ 2 * Real.cos α ^ 2)
    (hnorm : ∑ i : Fin 2, Δb i ^ 2 = normΔb ^ 2) :
    k_min * (domainWallWidth lam mu k_min α normΔb) ^ 2 =
      ((lam + mu) / 2) * ((rot2D φ).mulVec Δb 1) ^ 2 + (mu / 2) * (∑ i : Fin 2, Δb i ^ 2) := by
  rw [domainWallWidth_def, mul_pow, Real.sq_sqrt (by positivity), hy, hnorm]
  have hk0 : k_min ≠ 0 := hk.ne'
  field_simp

/-- Instantiation of `domainWallWidth_sq_mul_k_min_eq_stiffness` on the Bernal half-Burgers
vectors $\Delta\mathbf{b}_i$ with $\|\Delta\mathbf{b}_i\| = \sqrt{a_0^2 / 12}$ and normal
angle offset `bernalNormalAngle i`. -/
theorem domainWallWidth_bernalBurgersHalf_stiffness {lam mu k_min : ℝ}
    (hbulk : 0 ≤ lam + mu) (hmu : 0 ≤ mu) (hk : 0 < k_min) (a₀ : ℝ) (i : Fin 3) (φ : ℝ) :
    k_min * (domainWallWidth lam mu k_min (bernalNormalAngle i + φ)
        (Real.sqrt (a₀ ^ 2 / 12))) ^ 2 =
      ((lam + mu) / 2) * ((rot2D φ).mulVec (bernalBurgersHalf a₀ i) 1) ^ 2 +
        (mu / 2) * (∑ k : Fin 2, (bernalBurgersHalf a₀ i k) ^ 2) := by
  have hnorm_sq : Real.sqrt (a₀ ^ 2 / 12) ^ 2 = a₀ ^ 2 / 12 := Real.sq_sqrt (by positivity)
  refine domainWallWidth_sq_mul_k_min_eq_stiffness hbulk hmu hk ?_ ?_
  · rw [hnorm_sq, rot2D_mulVec_bernalBurgersHalf_snd_sq]
  · rw [hnorm_sq, bernalBurgersHalf_norm_sq]

/-- Counterexample refuting the printed $\theta_0 = 0$ normal-angle assignment for Figure 5a
(`Revision.tex:415--416`): for $\Delta\mathbf{b}_0$ at $\phi = 0$ with $\lambda + \mu > 0$,
$\mu > 0$, $k_{\min} > 0$, and $a_0 > 0$, the true normal angle `bernalNormalAngle 0 + 0 =
-\pi/2` yields the pure shear width $l_\perp$, whereas plugging the printed $\theta_0 = 0$ into
Eq. `(eq:DWcharacteristics)` yields the strictly larger tensile width $l_\parallel$. -/
theorem bernalBurgersHalf_zero_printed_theta0_counterexample {lam mu k_min a₀ : ℝ}
    (hbulk : 0 < lam + mu) (hmu : 0 < mu) (hk : 0 < k_min) (ha₀ : 0 < a₀) :
    domainWallWidth lam mu k_min (bernalNormalAngle 0 + 0) (Real.sqrt (a₀ ^ 2 / 12)) =
      domainWallShearWidth mu k_min (Real.sqrt (a₀ ^ 2 / 12)) ∧
    domainWallWidth lam mu k_min ((0 : ℝ) + 0) (Real.sqrt (a₀ ^ 2 / 12)) =
      domainWallTensileWidth lam mu k_min (Real.sqrt (a₀ ^ 2 / 12)) ∧
    domainWallWidth lam mu k_min (bernalNormalAngle 0 + 0) (Real.sqrt (a₀ ^ 2 / 12)) <
      domainWallWidth lam mu k_min ((0 : ℝ) + 0) (Real.sqrt (a₀ ^ 2 / 12)) := by
  have hshear : domainWallWidth lam mu k_min (bernalNormalAngle 0 + 0)
      (Real.sqrt (a₀ ^ 2 / 12)) = domainWallShearWidth mu k_min (Real.sqrt (a₀ ^ 2 / 12)) := by
    rw [domainWallWidth_def, domainWallShearWidth_def, bernalNormalAngle_zero, add_zero, neg_div,
      Real.cos_neg, Real.cos_pi_div_two]
    ring_nf
  have htensile : domainWallWidth lam mu k_min ((0 : ℝ) + 0) (Real.sqrt (a₀ ^ 2 / 12)) =
      domainWallTensileWidth lam mu k_min (Real.sqrt (a₀ ^ 2 / 12)) := by
    rw [add_zero, domainWallWidth_zero]
  refine ⟨hshear, htensile, ?_⟩
  rw [hshear, htensile]
  exact domainWallShearWidth_lt_domainWallTensileWidth hbulk hmu.le hk
    (Real.sqrt_pos.mpr (by positivity))

private lemma hasDerivAt_domainWallEnergy1D_Ioc (a b c : ℝ) {Φ u η : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 1 η) (hΦ : ContDiff ℝ 1 Φ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ y in Set.Ioc a b,
        ((1 / 2 : ℝ) * c * (deriv (u + t • η) y) ^ 2 + Φ (u y + t * η y)))
      (∫ y in Set.Ioc a b, (c * deriv u y * deriv η y + deriv Φ (u y) * η y)) 0 := by
  have hu2 : ContDiff ℝ ((1 : ℕ∞) + 1) u := hu
  have hu_diff : Differentiable ℝ u := (contDiff_succ_iff_deriv.mp hu2).1
  have hu'_cont : Continuous (deriv u) := (contDiff_succ_iff_deriv.mp hu2).2.2.continuous
  have hη_diff : Differentiable ℝ η := (contDiff_one_iff_deriv.mp hη).1
  have hη'_cont : Continuous (deriv η) := (contDiff_one_iff_deriv.mp hη).2
  have hΦ_diff : Differentiable ℝ Φ := (contDiff_one_iff_deriv.mp hΦ).1
  have hΦ'_cont : Continuous (deriv Φ) := (contDiff_one_iff_deriv.mp hΦ).2
  have hderiv_add : ∀ (t y : ℝ), deriv (u + t • η) y = deriv u y + t * deriv η y := fun t y ↦
    ((hu_diff y).hasDerivAt.add ((hη_diff y).hasDerivAt.const_mul t)).deriv
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc a b)
  let F : ℝ → ℝ → ℝ := fun t y ↦ (1 / 2 : ℝ) * c * (deriv u y + t * deriv η y) ^ 2 +
    Φ (u y + t * η y)
  let g : ℝ × ℝ → ℝ := fun p ↦ c * (deriv u p.1 + p.2 * deriv η p.1) * deriv η p.1 +
    deriv Φ (u p.1 + p.2 * η p.1) * η p.1
  have hF_cont : ∀ t : ℝ, Continuous (F t) := fun t ↦
    (continuous_const.mul ((hu'_cont.add (continuous_const.mul hη'_cont)).pow 2)).add
      (hΦ.continuous.comp (hu.continuous.add (continuous_const.mul hη.continuous)))
  have hg_cont : Continuous g := by fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hg_cont.continuousOn
  have h_bound : ∀ᵐ y ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖g (y, t)‖ ≤ B := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun y hy t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact hB (y, t) ⟨Set.Ioc_subset_Icc_self hy,
      ⟨by linarith [abs_lt.mp ht], by linarith [abs_lt.mp ht]⟩⟩
  have h_diff : ∀ᵐ y ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (F · y) (g (y, t)) t := by
    refine Filter.Eventually.of_forall fun y t _ ↦ ?_
    have hd1 : HasDerivAt (fun s : ℝ ↦ deriv u y + s * deriv η y) (deriv η y) t := by
      simpa using ((hasDerivAt_id t).mul_const (deriv η y)).const_add (deriv u y)
    have hd_quad : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * c * (deriv u y + s * deriv η y) ^ 2)
        (c * (deriv u y + t * deriv η y) * deriv η y) t := by
      convert (hd1.pow 2).const_mul ((1 / 2 : ℝ) * c) using 1; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ u y + s * η y) (η y) t := by
      simpa using ((hasDerivAt_id t).mul_const (η y)).const_add (u y)
    exact hd_quad.add ((hΦ_diff (u y + t * η y)).hasDerivAt.comp t hd2)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    ((hF_cont 0).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hg_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    h_bound
    (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    h_diff).2
  convert hres using 1
  · ext t; exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      simp [F, hderiv_add])
  · simp [g]

/-- Directional Gateaux derivative of the 1D domain wall energy functional (Eq. `(eq:DWrelax)`)
on `[a, b]` at $t = 0$. -/
theorem hasDerivAt_domainWallEnergy1D (a b c : ℝ) {Φ u η : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 1 η) (hΦ : ContDiff ℝ 1 Φ) :
    HasDerivAt
      (fun t : ℝ ↦
        ∫ y in a..b, ((1 / 2 : ℝ) * c * (deriv (u + t • η) y) ^ 2 + Φ (u y + t * η y)))
      (∫ y in a..b, (c * deriv u y * deriv η y + deriv Φ (u y) * η y)) 0 := by
  rcases le_total a b with hab | hba
  · simp_rw [intervalIntegral.integral_of_le hab]
    exact hasDerivAt_domainWallEnergy1D_Ioc a b c hu hη hΦ
  · simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_of_le hba]
    exact (hasDerivAt_domainWallEnergy1D_Ioc b a c hu hη hΦ).neg

private def quadBump (y₀ δ y : ℝ) : ℝ :=
  (max (0 : ℝ) (δ ^ 2 - (y - y₀) ^ 2)) ^ 2

private lemma quadBump_nonneg (y₀ δ y : ℝ) : 0 ≤ quadBump y₀ δ y := sq_nonneg _

private lemma quadBump_self (y₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : quadBump y₀ δ y₀ = δ ^ 4 := by
  rw [quadBump, sub_self, zero_pow two_ne_zero, sub_zero, max_eq_right (sq_pos_of_pos hδ).le]
  ring

private lemma quadBump_eq_zero_of_le_abs {y₀ δ y : ℝ} (hδ : 0 < δ) (hy : δ ≤ |y - y₀|) :
    quadBump y₀ δ y = 0 := by
  have hsq : δ ^ 2 ≤ (y - y₀) ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hδ]; exact hy)
  rw [quadBump, max_eq_left (sub_nonpos.mpr hsq), zero_pow two_ne_zero]

private lemma hasCompactSupport_quadBump (y₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (quadBump y₀ δ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := y₀ - δ) (b := y₀ + δ))
    fun y hy ↦ ?_
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  exact hy (quadBump_eq_zero_of_le_abs hδ (by
    rcases hnot with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith))

private lemma hasDerivAt_quadBump (y₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    HasDerivAt (quadBump y₀ δ) (-4 * (y - y₀) * max (0 : ℝ) (δ ^ 2 - (y - y₀) ^ 2)) y := by
  rcases lt_trichotomy |y - y₀| δ with hlt | heq | hgt
  · have h1 : HasDerivAt (fun z : ℝ ↦ δ ^ 2 - (z - y₀) ^ 2) (-2 * (y - y₀)) y := by
      simpa using (((hasDerivAt_id y).sub_const y₀).pow 2).const_sub (δ ^ 2)
    have hp : HasDerivAt (fun z : ℝ ↦ (δ ^ 2 - (z - y₀) ^ 2) ^ 2)
        (-4 * (y - y₀) * (δ ^ 2 - (y - y₀) ^ 2)) y := by
      convert h1.pow 2 using 1; ring
    have hS : IsOpen {z : ℝ | |z - y₀| < δ} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hy_sq : (y - y₀) ^ 2 ≤ δ ^ 2 := (sq_lt_sq.mpr (by rw [abs_of_pos hδ]; exact hlt)).le
    rw [max_eq_right (sub_nonneg.mpr hy_sq)]
    refine hp.congr_of_eventuallyEq (Filter.Eventually.mono (hS.mem_nhds hlt) fun z hz ↦ ?_)
    have hz_sq : (z - y₀) ^ 2 ≤ δ ^ 2 := (sq_lt_sq.mpr (by rw [abs_of_pos hδ]; exact hz)).le
    rw [quadBump, max_eq_right (sub_nonneg.mpr hz_sq)]
  · have hy0 : quadBump y₀ δ y = 0 := quadBump_eq_zero_of_le_abs hδ heq.symm.le
    have hy_sq : δ ^ 2 - (y - y₀) ^ 2 = 0 := by
      have : (y - y₀) ^ 2 = δ ^ 2 := by rw [← sq_abs, heq]
      linarith
    rw [hy_sq, max_self, mul_zero, hasDerivAt_iff_tendsto]
    have hbound : ∀ z : ℝ,
        ‖z - y‖⁻¹ * ‖quadBump y₀ δ z - quadBump y₀ δ y - (z - y) • (0 : ℝ)‖ ≤
          (4 * δ ^ 2) * ‖z - y‖ := by
      intro z
      rw [hy0, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (quadBump_nonneg y₀ δ z)]
      by_cases hzy : z = y
      · subst hzy; simp
      · have hpos_zy : 0 < |z - y| := abs_pos.mpr (sub_ne_zero.mpr hzy)
        rcases le_or_gt δ |z - y₀| with hge | hlt'
        · rw [quadBump_eq_zero_of_le_abs hδ hge, mul_zero]; positivity
        · have hsub : δ - |z - y₀| ≤ |z - y| := by
            have h1 := abs_sub_abs_le_abs_sub (y - y₀) (z - y₀)
            rwa [heq, show (y - y₀) - (z - y₀) = -(z - y) by ring, abs_neg] at h1
          have hdiff_eq : δ ^ 2 - (z - y₀) ^ 2 = (δ - |z - y₀|) * (δ + |z - y₀|) := by
            rw [← sq_abs (z - y₀)]; ring
          have hnn : 0 ≤ δ ^ 2 - (z - y₀) ^ 2 := by rw [hdiff_eq]; nlinarith [abs_nonneg (z - y₀)]
          have hprod : δ ^ 2 - (z - y₀) ^ 2 ≤ |z - y| * (2 * δ) := by
            rw [hdiff_eq]; exact mul_le_mul hsub (by linarith) (by positivity) (by positivity)
          have hbump_le : quadBump y₀ δ z ≤ (|z - y| * (2 * δ)) ^ 2 := by
            rw [quadBump, max_eq_right hnn]
            exact pow_le_pow_left₀ hnn hprod 2
          calc |z - y|⁻¹ * quadBump y₀ δ z
            _ ≤ |z - y|⁻¹ * (|z - y| * (2 * δ)) ^ 2 :=
                mul_le_mul_of_nonneg_left hbump_le (inv_nonneg.mpr hpos_zy.le)
            _ = (4 * δ ^ 2) * |z - y| := by field_simp; ring
    have htend : Tendsto (fun z : ℝ ↦ (4 * δ ^ 2) * ‖z - y‖) (𝓝 y) (𝓝 0) := by
      have hc : Continuous (fun z : ℝ ↦ (4 * δ ^ 2) * ‖z - y‖) :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      simpa using hc.tendsto y
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun z ↦ by positivity) hbound
  · have hS : IsOpen {z : ℝ | δ < |z - y₀|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hy_sq : δ ^ 2 ≤ (y - y₀) ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hδ]; exact hgt.le)
    rw [max_eq_left (sub_nonpos.mpr hy_sq), mul_zero]
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 y] quadBump y₀ δ :=
      Filter.Eventually.mono (hS.mem_nhds hgt) fun z hz ↦ (quadBump_eq_zero_of_le_abs hδ hz.le).symm
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev.symm

private lemma contDiff_one_quadBump (y₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (quadBump y₀ δ) := by
  rw [contDiff_one_iff_deriv]
  have hd := hasDerivAt_quadBump y₀ hδ
  refine ⟨fun y ↦ (hd y).differentiableAt, ?_⟩
  rw [show deriv (quadBump y₀ δ) = fun y ↦ -4 * (y - y₀) * max (0 : ℝ) (δ ^ 2 - (y - y₀) ^ 2)
    from funext fun y ↦ (hd y).deriv]
  fun_prop

/-- One-dimensional Euler--Lagrange equation $c\, u''(y) = \Phi'(u(y))$ on $(a, b)$ derived via
integration by parts and localized $C^1$ perturbations from the domain wall energy functional
(Eq. `(eq:DWrelax)` → Eq. `(eq:DW)`). -/
theorem domainWall_euler_lagrange_1D {a b : ℝ} (hab : a < b) (c : ℝ) {Φ u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hΦ : ContDiff ℝ 1 Φ)
    (hmin : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η → η a = 0 → η b = 0 →
      IsLocalMin (fun t : ℝ ↦
        ∫ y in a..b, ((1 / 2 : ℝ) * c * (deriv (u + t • η) y) ^ 2 + Φ (u y + t * η y))) 0) :
    ∀ y ∈ Set.Ioo a b, c * deriv (deriv u) y = deriv Φ (u y) := by
  have hu2 : ContDiff ℝ ((1 : ℕ∞) + 1) u := hu
  have hu_C1' : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu2).2.2
  have hu'_diff : Differentiable ℝ (deriv u) := (contDiff_one_iff_deriv.mp hu_C1').1
  have hu'_cont : Continuous (deriv u) := hu_C1'.continuous
  have hu''_cont : Continuous (deriv (deriv u)) := (contDiff_one_iff_deriv.mp hu_C1').2
  have hΦ'_cont : Continuous (deriv Φ) := (contDiff_one_iff_deriv.mp hΦ).2
  have hweak : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η → η a = 0 → η b = 0 →
      ∫ y in a..b, (deriv Φ (u y) - c * deriv (deriv u) y) * η y = 0 := by
    intro η hη hη_supp hηa hηb
    have hη_diff : Differentiable ℝ η := (contDiff_one_iff_deriv.mp hη).1
    have hη'_cont : Continuous (deriv η) := (contDiff_one_iff_deriv.mp hη).2
    have hzero := (hmin η hη hη_supp hηa hηb).deriv_eq_zero
    rw [(hasDerivAt_domainWallEnergy1D a b c hu hη hΦ).deriv] at hzero
    have hibp : ∫ y in a..b, deriv u y * deriv η y = -∫ y in a..b, deriv (deriv u) y * η y := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ ↦ (hu'_diff x).hasDerivAt) (fun x _ ↦ (hη_diff x).hasDerivAt)
        (hu''_cont.intervalIntegrable a b) (hη'_cont.intervalIntegrable a b)
      rw [hηa, hηb, mul_zero, mul_zero, sub_zero, zero_sub] at h
      exact h
    have hi1 : IntervalIntegrable (fun y ↦ c * deriv u y * deriv η y) MeasureTheory.volume a b :=
      ((continuous_const.mul hu'_cont).mul hη'_cont).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun y ↦ deriv Φ (u y) * η y) MeasureTheory.volume a b :=
      ((hΦ'_cont.comp hu.continuous).mul hη.continuous).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun y ↦ c * deriv (deriv u) y * η y)
        MeasureTheory.volume a b :=
      ((continuous_const.mul hu''_cont).mul hη.continuous).intervalIntegrable a b
    have hc_ibp : ∫ y in a..b, c * deriv u y * deriv η y =
        -∫ y in a..b, c * deriv (deriv u) y * η y := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul, hibp, mul_neg]
    rw [intervalIntegral.integral_add hi1 hi2, hc_ibp] at hzero
    rw [show (fun y ↦ (deriv Φ (u y) - c * deriv (deriv u) y) * η y) =
        fun y ↦ deriv Φ (u y) * η y - c * deriv (deriv u) y * η y from funext fun y ↦ by ring,
      intervalIntegral.integral_sub hi2 hi3]
    linarith
  let g : ℝ → ℝ := fun y ↦ deriv Φ (u y) - c * deriv (deriv u) y
  have hg_cont : Continuous g :=
    (hΦ'_cont.comp hu.continuous).sub (continuous_const.mul hu''_cont)
  intro y₀ hy₀
  by_contra hne
  have hgy_ne : g y₀ ≠ 0 := fun heq ↦ hne (sub_eq_zero.mp heq).symm
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := y₀)) (|g y₀| / 2) (by positivity)
  let δ : ℝ := min (min (y₀ - a) (b - y₀)) δ₁
  have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr hy₀.1) (sub_pos.mpr hy₀.2)) hδ₁_pos
  have hδ_a : δ ≤ y₀ - a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_b : δ ≤ b - y₀ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_1 : δ ≤ δ₁ := min_le_right _ _
  let η : ℝ → ℝ := quadBump y₀ δ
  have hη_C1 : ContDiff ℝ 1 η := contDiff_one_quadBump y₀ hδ_pos
  have hint_zero : ∫ y in a..b, g y * η y = 0 :=
    hweak η hη_C1 (hasCompactSupport_quadBump y₀ hδ_pos)
      (quadBump_eq_zero_of_le_abs hδ_pos (by rw [abs_of_neg (by linarith [hy₀.1])]; linarith))
      (quadBump_eq_zero_of_le_abs hδ_pos (by rw [abs_of_nonneg (by linarith [hy₀.2])]; linarith))
  have hint_pos : 0 < ∫ y in a..b, η y := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (quadBump_nonneg y₀ δ))
      (hη_C1.continuous.intervalIntegrable a b)]
    refine ⟨hab, lt_of_lt_of_le (((isOpen_lt continuous_const hη_C1.continuous).inter
      isOpen_Ioo).measure_pos MeasureTheory.volume ⟨y₀, by simp [η, quadBump_self y₀ hδ_pos,
      pow_pos hδ_pos 4], hy₀⟩) (MeasureTheory.measure_mono fun y hy ↦
      ⟨hy.1.ne', Set.Ioo_subset_Ioc_self hy.2⟩)⟩
  let σ : ℝ := if 0 < g y₀ then 1 else -1
  have hσ_abs : |σ| = 1 := by by_cases hpos : 0 < g y₀ <;> simp [σ, hpos]
  have hσg : σ * g y₀ = |g y₀| := by
    rcases lt_or_gt_of_ne hgy_ne with hneg | hpos
    · simp [σ, not_lt.mpr hneg.le, abs_of_neg hneg]
    · simp [σ, hpos, abs_of_pos hpos]
  have hpw : ∀ y : ℝ, (|g y₀| / 2) * η y ≤ (σ * g y) * η y := by
    intro y
    rcases lt_or_ge |y - y₀| δ with hlt | hge
    · have hdist : dist (g y) (g y₀) < |g y₀| / 2 :=
        hδ₁ (by rw [Real.dist_eq]; exact lt_of_lt_of_le hlt hδ_1)
      rw [Real.dist_eq, ← one_mul |g y - g y₀|, ← hσ_abs, ← abs_mul, mul_sub, hσg] at hdist
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp hdist).1]) (quadBump_nonneg y₀ δ y)
    · simp [η, quadBump_eq_zero_of_le_abs hδ_pos hge]
  have hmono := intervalIntegral.integral_mono hab.le
    ((hη_C1.continuous.const_mul (|g y₀| / 2)).intervalIntegrable a b)
    ((((hg_cont.mul hη_C1.continuous).intervalIntegrable a b :
      IntervalIntegrable _ MeasureTheory.volume a b)).const_mul σ)
    (fun y ↦ by simpa [mul_assoc] using hpw y)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  dsimp only [Pi.mul_apply] at hmono
  rw [hint_zero, mul_zero] at hmono
  linarith [mul_pos (half_pos (abs_pos.mpr hgy_ne)) hint_pos]

/-- One-dimensional Euler--Lagrange equation $c\, u''(y) = \Phi'(u(y))$ on $(a, b)$ for a local
minimizer against all $C^1$ perturbations vanishing at the endpoints $a$ and $b$. -/
theorem domainWall_euler_lagrange_1D_of_isLocalMin {a b : ℝ} (hab : a < b) (c : ℝ) {Φ u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hΦ : ContDiff ℝ 1 Φ)
    (hmin : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η a = 0 → η b = 0 →
      IsLocalMin (fun t : ℝ ↦
        ∫ y in a..b, ((1 / 2 : ℝ) * c * (deriv (u + t • η) y) ^ 2 + Φ (u y + t * η y))) 0) :
    ∀ y ∈ Set.Ioo a b, c * deriv (deriv u) y = deriv Φ (u y) :=
  domainWall_euler_lagrange_1D hab c hu hΦ (fun η hη _ hηa hηb ↦ hmin η hη hηa hηb)

/-- Equivalence between the non-dimensionalized kink problem $\psi'' = U'(\psi)$ and the
physical-coordinate Euler--Lagrange boundary value problem $l^2 k_{\min} u''(y) = \Phi'(u(y))$
for $u(y) = \psi(y / l)$ with $l > 0$. -/
theorem isDomainWallKink_normalizedDWPotential_iff_rescaled {Φ : ℝ → ℝ} {Φ_min k_min l : ℝ}
    (hk : 0 < k_min) (hl : 0 < l) {ψ u : ℝ → ℝ} (hu_eq : ∀ y, u y = ψ (y / l)) :
    IsDomainWallKink (normalizedDWPotential Φ Φ_min k_min) ψ ↔
      ContDiff ℝ 2 u ∧ (∀ y, l ^ 2 * k_min * deriv (deriv u) y = deriv Φ (u y)) ∧
        u 0 = 0 ∧ Tendsto u atTop (nhds 1) ∧ Tendsto u atBot (nhds (-1)) := by
  have hl0 : l ≠ 0 := hl.ne'
  have hk0 : k_min ≠ 0 := hk.ne'
  have hψ_eq : ∀ t, ψ t = u (l * t) := fun t ↦ by rw [hu_eq (l * t), mul_div_cancel_left₀ t hl0]
  have hU_deriv : ∀ s, deriv (normalizedDWPotential Φ Φ_min k_min) s = deriv Φ s / k_min := by
    intro s
    by_cases hs : DifferentiableAt ℝ Φ s
    · exact ((hs.hasDerivAt.sub_const Φ_min).div_const k_min).deriv
    · have hnot : ¬ DifferentiableAt ℝ (normalizedDWPotential Φ Φ_min k_min) s := fun hdiff ↦
        hs ((show (fun x ↦ normalizedDWPotential Φ Φ_min k_min x * k_min + Φ_min) = Φ from
          funext fun x ↦ by simp [normalizedDWPotential, div_mul_cancel₀ _ hk0]) ▸
          (hdiff.mul_const k_min).add_const Φ_min)
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hs, zero_div]
  rw [isDomainWallKink_iff]
  constructor
  · rintro ⟨hψ2, hode, h0, htTop, htBot⟩
    have hu_fun : u = fun y ↦ ψ (y / l) := funext hu_eq
    have hψ_diff := hψ2.differentiable (by decide)
    have hψ'_diff := (show ContDiff ℝ ((1 : ℕ∞) + 1) ψ from hψ2).deriv'.differentiable (by decide)
    have hu1 : ∀ y, deriv u y = deriv ψ (y / l) / l := fun y ↦ by
      rw [hu_fun]
      exact (((hψ_diff (y / l)).hasDerivAt.comp y
        ((hasDerivAt_id' y).div_const l)).congr_deriv (by ring)).deriv
    have hu2_deriv : ∀ y, deriv (deriv u) y = deriv (deriv ψ) (y / l) / l ^ 2 := fun y ↦ by
      rw [show deriv u = fun z ↦ deriv ψ (z / l) / l from funext hu1]
      have hd1' :=
        ((hψ'_diff (y / l)).hasDerivAt.comp y ((hasDerivAt_id' y).div_const l)).div_const l
      change deriv (fun x ↦ (deriv ψ ∘ fun x ↦ x / l) x / l) y = _
      rw [hd1'.deriv]; field_simp
    refine ⟨hu_fun ▸ hψ2.comp (contDiff_id.div_const l), fun y ↦ ?_,
      by rw [hu_eq 0, zero_div, h0], hu_fun ▸ htTop.comp (tendsto_id.atTop_div_const hl),
      hu_fun ▸ htBot.comp (tendsto_id.atBot_div_const hl)⟩
    rw [hu2_deriv y, hode (y / l), hU_deriv (ψ (y / l)), hu_eq y]; field_simp
  · rintro ⟨hu2, hode, h0, htTop, htBot⟩
    have hψ_fun : ψ = fun t ↦ u (l * t) := funext hψ_eq
    have hu_diff := hu2.differentiable (by decide)
    have hu'_diff := (show ContDiff ℝ ((1 : ℕ∞) + 1) u from hu2).deriv'.differentiable (by decide)
    have hmul : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ l * s) l t := fun t ↦ by
      simpa using (hasDerivAt_id t).const_mul l
    have hψ1 : ∀ t, deriv ψ t = l * deriv u (l * t) := fun t ↦ by
      rw [hψ_fun]
      exact (((hu_diff (l * t)).hasDerivAt.comp t (hmul t)).congr_deriv (by ring)).deriv
    have hψ2_deriv : ∀ t, deriv (deriv ψ) t = l ^ 2 * deriv (deriv u) (l * t) := fun t ↦ by
      rw [show deriv ψ = fun s ↦ l * deriv u (l * s) from funext hψ1]
      exact ((((hu'_diff (l * t)).hasDerivAt.comp t (hmul t)).const_mul l).congr_deriv
        (by ring)).deriv
    refine ⟨hψ_fun ▸ hu2.comp (contDiff_const.mul contDiff_id), fun t ↦ ?_,
      by rw [hψ_eq 0, mul_zero, h0],
      hψ_fun ▸ htTop.comp (tendsto_const_nhds.pos_mul_atTop hl tendsto_id),
      hψ_fun ▸ htBot.comp (tendsto_const_nhds.pos_mul_atBot hl tendsto_id)⟩
    rw [hψ2_deriv t, hU_deriv (ψ t), hψ_eq t, ← hode (l * t)]; field_simp

/-! ### 4. Full Width at Half Maximum (FWHM) and Width Ratio -/

/-- Full width at half maximum $L = |y_+ - y_-|$ of a domain wall profile. -/
@[expose] def domainWallFWHM (y_neg y_pos : ℝ) : ℝ := |y_pos - y_neg|

/-- Definitional unfolding of `domainWallFWHM`. -/
theorem domainWallFWHM_def (y_neg y_pos : ℝ) :
    domainWallFWHM y_neg y_pos = |y_pos - y_neg| := rfl

private lemma domainWallKink_strictMono {U ψ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hψ : IsDomainWallKink U ψ) : StrictMono ψ := by
  have hmem := domainWallKink_mem_Ioo hU hψ
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [domainWallKink_deriv_eq_sqrt hU hψ t]
  exact Real.sqrt_pos.mpr (mul_pos two_pos (hU.2.2.2.1 (ψ t) (hmem t).1 (hmem t).2))

/-- Every domain wall kink $\psi$ attains the half-maximum value $1/2$ at a unique positive
coordinate $t_{1/2} > 0$. -/
theorem existsUnique_domainWallKink_half {U ψ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hψ : IsDomainWallKink U ψ) : ∃! t_half : ℝ, ψ t_half = 1 / 2 ∧ 0 < t_half := by
  have hmono := domainWallKink_strictMono hU hψ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hψ.2.2.2.1 (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨t_half, ht_mem, ht_eq⟩ := intermediate_value_Icc
    (le_trans zero_le_one (le_max_right T₀ 1)) hψ.1.continuous.continuousOn
    ⟨by linarith [hψ.2.2.1], (hT₀ (max T₀ 1) (le_max_left T₀ 1)).le⟩
  have ht_pos : 0 < t_half := by
    rcases eq_or_lt_of_le ht_mem.1 with rfl | hpos
    · linarith [hψ.2.2.1]
    · exact hpos
  exact ⟨t_half, ⟨ht_eq, ht_pos⟩, fun s hs ↦ hmono.injective (hs.1.trans ht_eq.symm)⟩

/-- For any characteristic width $l > 0$, the physical profile $u(y) = \psi(y / l)$ attains $+1/2$
at a unique coordinate $y_+ = l t_{1/2} > 0$. -/
theorem existsUnique_domainWall_half_pos {U ψ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hψ : IsDomainWallKink U ψ) {l : ℝ} (hl : 0 < l) :
    ∃! y_pos : ℝ, ψ (y_pos / l) = 1 / 2 := by
  obtain ⟨t_half, ⟨ht_eq, _⟩, ht_uniq⟩ := existsUnique_domainWallKink_half hU hψ
  have hl0 : l ≠ 0 := hl.ne'
  refine ⟨l * t_half, by simp [mul_div_cancel_left₀ t_half hl0, ht_eq], fun y hy ↦ ?_⟩
  have hpos : 0 < y / l := by
    by_contra hle
    linarith [hψ.2.2.1, (domainWallKink_strictMono hU hψ).monotone (not_lt.mp hle)]
  calc y = l * (y / l) := (mul_div_cancel₀ y hl0).symm
    _ = l * t_half := by rw [ht_uniq (y / l) ⟨hy, hpos⟩]

/-- For any characteristic width $l > 0$, the physical profile $u(y) = \psi(y / l)$ attains $-1/2$
at a unique coordinate $y_- = -l t_{1/2} < 0$. -/
theorem existsUnique_domainWall_half_neg {U ψ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hψ : IsDomainWallKink U ψ) {l : ℝ} (hl : 0 < l) :
    ∃! y_neg : ℝ, ψ (y_neg / l) = -(1 / 2) := by
  obtain ⟨y_pos, hy_pos, hy_uniq⟩ := existsUnique_domainWall_half_pos hU hψ hl
  refine ⟨-y_pos, by simp [neg_div, domainWallKink_odd hU hψ, hy_pos], fun y hy ↦ ?_⟩
  have hneg : ψ (-y / l) = 1 / 2 := by rw [neg_div, domainWallKink_odd hU hψ, hy, neg_neg]
  linarith [hy_uniq (-y) hneg]

/-- Proportionality of the domain wall FWHM $L = |y_+ - y_-| = 2 l t_{1/2}$ to the characteristic
width $l$, with profile-dependent factor $2 t_{1/2}$. -/
theorem domainWallFWHM_eq_two_mul_width {U ψ : ℝ → ℝ} (hU : IsDoubleWellPotential U)
    (hψ : IsDomainWallKink U ψ) {l t_half y_neg y_pos : ℝ} (hl : 0 < l)
    (ht : ψ t_half = 1 / 2) (hy_neg : ψ (y_neg / l) = -(1 / 2))
    (hy_pos : ψ (y_pos / l) = 1 / 2) :
    domainWallFWHM y_neg y_pos = 2 * l * t_half := by
  have hmono := domainWallKink_strictMono hU hψ
  have hl0 : l ≠ 0 := hl.ne'
  have ht_pos : 0 < t_half := by
    by_contra hle
    linarith [hψ.2.2.1, hmono.monotone (not_lt.mp hle)]
  have hy_pos_eq : y_pos = l * t_half := by
    calc y_pos = l * (y_pos / l) := (mul_div_cancel₀ y_pos hl0).symm
      _ = l * t_half := by rw [hmono.injective (hy_pos.trans ht.symm)]
  have hy_neg_eq : y_neg = -(l * t_half) := by
    have hodd : ψ (-t_half) = -(1 / 2) := by rw [domainWallKink_odd hU hψ, ht]
    calc y_neg = l * (y_neg / l) := (mul_div_cancel₀ y_neg hl0).symm
      _ = -(l * t_half) := by rw [hmono.injective (hy_neg.trans hodd.symm)]; ring
  rw [domainWallFWHM_def, hy_pos_eq, hy_neg_eq, sub_neg_eq_add, ← two_mul,
    abs_of_pos (mul_pos two_pos (mul_pos hl ht_pos))]
  ring

/-- Explicit half-maximum coordinate $t_{1/2} = \ln 3$ for the Allen--Cahn kink
$\psi(t) = \tanh(t / 2)$. -/
theorem allenCahnKink_half_eq : allenCahnKink (Real.log 3) = 1 / 2 := by
  change Real.tanh (Real.log 3 / 2) = 1 / 2
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set e := Real.exp (Real.log 3 / 2)
  have he_ne : e ≠ 0 := (Real.exp_pos _).ne'
  have he_sq : e * e = 3 := by
    dsimp [e]; rw [← Real.exp_add, add_halves, Real.exp_log (by norm_num)]
  have he_neg : Real.exp (-(Real.log 3 / 2)) = e⁻¹ := Real.exp_neg _
  rw [he_neg]
  field_simp
  nlinarith [he_sq]

/-- Explicit half-maximum coordinate $t_{1/2} = \ln(1 + \sqrt{2})$ for the sine-Gordon kink
$\psi(t) = \frac{2}{\pi}\arctan(\sinh t)$. -/
theorem sineGordonKink_half_eq : sineGordonKink (Real.log (1 + Real.sqrt 2)) = 1 / 2 := by
  change 2 / Real.pi * Real.arctan (Real.sinh (Real.log (1 + Real.sqrt 2))) = 1 / 2
  have ha_pos : 0 < 1 + Real.sqrt 2 := by positivity
  have ha_ne : 1 + Real.sqrt 2 ≠ 0 := ha_pos.ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsinh : Real.sinh (Real.log (1 + Real.sqrt 2)) = 1 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log ha_pos]
    field_simp; ring_nf; linarith [hsq2]
  rw [hsinh, Real.arctan_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; norm_num

/-- Exact ratio of characteristic domain wall widths $l_\phi / l_\perp =
\sqrt{1 + \frac{\lambda + \mu}{\mu} \cos^2 \alpha}$. -/
theorem domainWallWidth_div_domainWallShearWidth {lam mu k_min α normΔb : ℝ}
    (hbulk : 0 ≤ lam + mu) (hmu : 0 < mu) (hk : 0 < k_min) (hb : normΔb ≠ 0) :
    domainWallWidth lam mu k_min α normΔb / domainWallShearWidth mu k_min normΔb =
      Real.sqrt (1 + (lam + mu) / mu * Real.cos α ^ 2) := by
  rw [domainWallWidth_def, domainWallShearWidth_def, mul_div_mul_right _ _ hb,
    ← Real.sqrt_div (by positivity)]
  have hmu0 : mu ≠ 0 := hmu.ne'
  have hk0 : k_min ≠ 0 := hk.ne'
  congr 1; field_simp; ring

/-- At the graphene moduli $\lambda = 37950$, $\mu = 47352$ and oblique angle $\alpha = \pi/3$,
the exact width ratio $l_{\pi/3} / l_\perp$ differs strictly from the un-squared expression
$\sqrt{1 + \frac{\lambda+\mu}{\mu}\cos\alpha}$. -/
theorem domainWallWidth_ratio_unsq_counterexample :
    let lam : ℝ := 37950
    let mu : ℝ := 47352
    let k_min : ℝ := 1
    let normΔb : ℝ := 1
    let α : ℝ := Real.pi / 3
    domainWallWidth lam mu k_min α normΔb / domainWallShearWidth mu k_min normΔb ≠
      Real.sqrt (1 + (lam + mu) / mu * Real.cos α) := by
  intro lam mu k_min normΔb α
  rw [domainWallWidth_div_domainWallShearWidth (by dsimp [lam, mu]; norm_num)
    (by dsimp [mu]; norm_num) (by dsimp [k_min]; norm_num) (by dsimp [normΔb]; norm_num)]
  intro heq
  have hsq := (Real.sqrt_inj (by dsimp [lam, mu]; positivity)
    (by dsimp [lam, mu, α]; rw [Real.cos_pi_div_three]; norm_num)).mp heq
  dsimp [lam, mu, α] at hsq; rw [Real.cos_pi_div_three] at hsq; norm_num at hsq

/-- Counterexample refuting the swapped $\theta_0 + \phi \in \{0, \pi/2\}$ labels in Table 2
(`Revision.tex:855--859`): for $\lambda + \mu > 0$, $\mu > 0$, $k_{\min} > 0$, and
$\|\Delta\mathbf{b}\| > 0$, Eq. `(eq:DWcharacteristics)` gives the tensile width $l_\parallel$
at $\theta_0 + \phi = 0$ and the shear width $l_\perp$ at $\theta_0 + \phi = \pi/2$, whereas
Table 2 labels $\theta_0 + \phi = 0$ as "Shear domain wall" ($L_\perp$) and $\theta_0 + \phi =
\pi/2$ as "Tensile domain wall" ($L_\parallel$). -/
theorem table2_swapped_angle_labels_counterexample {lam mu k_min normΔb : ℝ}
    (hbulk : 0 < lam + mu) (hmu : 0 < mu) (hk : 0 < k_min) (hb : 0 < normΔb) :
    domainWallWidth lam mu k_min 0 normΔb = domainWallTensileWidth lam mu k_min normΔb ∧
    domainWallWidth lam mu k_min (Real.pi / 2) normΔb = domainWallShearWidth mu k_min normΔb ∧
    domainWallWidth lam mu k_min 0 normΔb ≠ domainWallShearWidth mu k_min normΔb ∧
    domainWallWidth lam mu k_min (Real.pi / 2) normΔb ≠
      domainWallTensileWidth lam mu k_min normΔb := by
  have hlt := domainWallShearWidth_lt_domainWallTensileWidth hbulk hmu.le hk hb
  rw [domainWallWidth_zero, domainWallWidth_pi_div_two]
  exact ⟨rfl, rfl, hlt.ne', hlt.ne⟩

end Papers.arxiv_2211_12274

end
