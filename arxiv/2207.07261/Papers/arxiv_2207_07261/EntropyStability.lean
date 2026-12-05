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

public import Papers.arxiv_2207_07261.ConservationLawAFC
public import Papers.arxiv_2207_07261.ContinuousAndTargetSWE
public import Papers.arxiv_2207_07261.LowOrder
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.P1Nodal
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Discrete Entropy Stability for the Low-Order Shallow Water Scheme

Formalizes the entropy stability analysis of Section 3.2 (`L495–672`) of `arXiv:2207.07261v1`
(`iccfd11-3003.tex`) under standard Lean axioms:

1. **Shallow water entropy pair, entropy variable, and potential**: `sweEntropy`,
`sweEntropyFlux`, `sweEntropyVar`, `sweEntropyPotential`,
   the chain rule (`sweEntropy_chain_rule`), and flux–potential compatibility
   (`sweEntropyVar_inner_sweFlux`).
2. **Generalized Tadmor condition, Lemma `lem:dij-suf`, and Remark
   `rem:tadmor`**: `tadmorEntropyP_of_alpha`, `tadmorEntropyP`, `tadmorEntropyQ_of_alpha`,
   `tadmorEntropyQ`, exact quadratic form `tadmorEntropyP_of_alpha_eq` (`P_{ij} \le 0`), dry/equal
   velocity vanishing `tadmorEntropyQ_of_alpha_eq_zero_of_eq`, flat-bottom reduction
   `rem_tadmor_flat_alpha_zero`, and existence of sufficiently large symmetric viscosity
   coefficients (`exists_rusanov_tadmor_coeff`).
3. **Edge decomposition and local semi-discrete entropy inequality**: `lowOrderEdgeFlux`,
`lowOrderEdgeSource`,
   `lowOrderEntropyFlux`, `lowOrderEntropyConsistencyErr`, skew/symmetry and vanishing lemmas,
   `local_semidiscrete_entropy_ineq`, and `local_semidiscrete_entropy_deriv_ineq`.
4. **Global semi-discrete entropy inequality**: abstract
   `global_semidiscrete_entropy_ineq` and concrete $P_1$ nodal instantiation
   `p1Nodal_global_semidiscrete_entropy_ineq` on any conforming simplicial mesh
   `IsConformingMesh Ω mesh σ qConst` via a finite element Gauss–Green identity on
   `ConformingScalarFE`.

## Source correspondence

- `iccfd11-3003.tex`, Section 3.2 (`L495–672`:
  `\label{eq-entropypair}`).

## Formalization notes

None for the definitions and results in this module.
-/

public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_07261

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. SWE Entropy Pair, Entropy Variable, and Potential -/

section EntropyPair

variable {d : ℕ}

/-- Shallow water entropy $\eta(u, b) = \frac{1}{2}(g h^2 + h^{-1} |h\mathbf{v}|^2) + g h b$. -/
def sweEntropy (g h : ℝ) (hv : Euc[d]) (b : ℝ) : ℝ :=
  1 / 2 * (g * h ^ 2 + h⁻¹ * ‖hv‖ ^ 2) + g * h * b

@[grind =]
theorem sweEntropy_apply (g h : ℝ) (hv : Euc[d]) (b : ℝ) :
    sweEntropy g h hv b = 1 / 2 * (g * h ^ 2 + h⁻¹ * ‖hv‖ ^ 2) + g * h * b := by
  unfold sweEntropy; rfl

/-- When $h\mathbf{v} = h \mathbf{v}$, `sweEntropy` equals
$\frac{1}{2}(g h^2 + h |\mathbf{v}|^2) + g h b$ for all $h \in \mathbb{R}$ (including $h = 0$). -/
theorem sweEntropy_eq_of_eq_smul {g h : ℝ} {hv v : Euc[d]} (hhv : hv = h • v) (b : ℝ) :
    sweEntropy g h hv b = 1 / 2 * (g * h ^ 2 + h * ‖v‖ ^ 2) + g * h * b := by
  rw [sweEntropy_apply, hhv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcoef : h⁻¹ * (h ^ 2 * ‖v‖ ^ 2) = h * ‖v‖ ^ 2 := by
    by_cases hh : h = 0
    · simp [hh]
    · field_simp [hh]
  rw [hcoef]

/-- Shallow water entropy flux $\vec{q}(u, b) = (g(h + b) + \frac{1}{2}|\mathbf{v}|^2)
h\mathbf{v}$. -/
def sweEntropyFlux (g h : ℝ) (v : Euc[d]) (b : ℝ) : Euc[d] :=
  (g * (h + b) + 1 / 2 * ‖v‖ ^ 2) • (h • v)

@[grind =]
theorem sweEntropyFlux_apply (g h : ℝ) (v : Euc[d]) (b : ℝ) :
    sweEntropyFlux g h v b = (g * (h + b) + 1 / 2 * ‖v‖ ^ 2) • (h • v) := by
  unfold sweEntropyFlux; rfl

/-- Rewrite of `sweEntropyFlux` in terms of discharge $h\mathbf{v} = h \mathbf{v}$. -/
theorem sweEntropyFlux_eq {g h : ℝ} {hv v : Euc[d]} (hhv : hv = h • v) (b : ℝ) :
    sweEntropyFlux g h v b = (g * (h + b) + 1 / 2 * ‖v‖ ^ 2) • hv := by
  rw [sweEntropyFlux_apply, hhv]

/-- Shallow water entropy variable $v(u, b) = (g(h + b) - \frac{1}{2}|\mathbf{v}|^2,\,
\mathbf{v})$. -/
def sweEntropyVar (g h b : ℝ) (v : Euc[d]) : ℝ × Euc[d] :=
  (g * (h + b) - 1 / 2 * ‖v‖ ^ 2, v)

@[grind =]
theorem sweEntropyVar_apply (g h b : ℝ) (v : Euc[d]) :
    sweEntropyVar g h b v = (g * (h + b) - 1 / 2 * ‖v‖ ^ 2, v) := by
  unfold sweEntropyVar; rfl

/-- Decomposition $v(u, b) = v(u, 0) + (g b,\, \vec{0})$. -/
theorem sweEntropyVar_eq_add (g h b : ℝ) (v : Euc[d]) :
    sweEntropyVar g h b v =
      ((sweEntropyVar g h 0 v).1 + g * b, (sweEntropyVar g h 0 v).2) := by
  simp only [sweEntropyVar_apply, add_zero]
  refine Prod.ext ?_ rfl
  ring

/-- Shallow water entropy potential $\vec{\psi}(u) = \frac{g}{2} h^2 \mathbf{v}$. -/
def sweEntropyPotential (g h : ℝ) (v : Euc[d]) : Euc[d] :=
  (g / 2 * h ^ 2) • v

@[grind =]
theorem sweEntropyPotential_apply (g h : ℝ) (v : Euc[d]) :
    sweEntropyPotential g h v = (g / 2 * h ^ 2) • v := by
  unfold sweEntropyPotential; rfl

/-- Chain rule for `sweEntropy`: $\frac{\mathrm{d}}{\mathrm{d}t} \eta(h, h\mathbf{v}, b) =
v(u, b) \cdot (\dot{h}, \dot{(h\mathbf{v})})$ for all differentiable $h(t), \mathbf{v}(t)$. -/
theorem sweEntropy_chain_rule {g b : ℝ} {h : ℝ → ℝ} {v : ℝ → Euc[d]}
    {hdot : ℝ} {vdot : Euc[d]} {t : ℝ}
    (hh : HasDerivAt h hdot t) (hv : HasDerivAt v vdot t) :
    HasDerivAt (fun τ ↦ sweEntropy g (h τ) (h τ • v τ) b)
      ((sweEntropyVar g (h t) b (v t)).1 * hdot +
        ⟪(sweEntropyVar g (h t) b (v t)).2, hdot • v t + h t • vdot⟫) t := by
  have heq : (fun τ ↦ sweEntropy g (h τ) (h τ • v τ) b) =
      fun τ ↦ 1 / 2 * (g * h τ ^ 2 + h τ * ⟪v τ, v τ⟫) + g * h τ * b := by
    funext τ
    rw [sweEntropy_eq_of_eq_smul rfl, real_inner_self_eq_norm_sq]
  rw [heq]
  have hh2 : HasDerivAt (fun τ ↦ h τ ^ 2) (2 * h t * hdot) t := by
    simpa [pow_one] using hh.fun_pow 2
  have hv2 : HasDerivAt (fun τ ↦ ⟪v τ, v τ⟫) (⟪v t, vdot⟫ + ⟪vdot, v t⟫) t := hv.inner ℝ hv
  have hhv2 : HasDerivAt (fun τ ↦ h τ * ⟪v τ, v τ⟫)
      (hdot * ⟪v t, v t⟫ + h t * (⟪v t, vdot⟫ + ⟪vdot, v t⟫)) t := hh.mul hv2
  have hmain : HasDerivAt (fun τ ↦ 1 / 2 * (g * h τ ^ 2 + h τ * ⟪v τ, v τ⟫) + g * h τ * b)
      (1 / 2 * (g * (2 * h t * hdot) +
        (hdot * ⟪v t, v t⟫ + h t * (⟪v t, vdot⟫ + ⟪vdot, v t⟫))) + g * hdot * b) t :=
    (((hh2.const_mul g).add hhv2).const_mul (1 / 2)).add ((hh.const_mul g).mul_const b)
  convert hmain using 1
  rw [sweEntropyVar_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm vdot (v t)]
  ring

/-- Fundamental entropy flux–potential relation:
$v(u, b)^\top (\mathbf{f}(u)\,\mathbf{c}) - \vec{q}(u, b) \cdot \mathbf{c} =
\vec{\psi}(u) \cdot \mathbf{c}$ whenever $h\mathbf{v} = h\mathbf{v}$. -/
theorem sweEntropyVar_inner_sweFlux {g h : ℝ} {hv v : Euc[d]} (hhv : hv = h • v) (b : ℝ)
    (c : Euc[d]) :
    (sweEntropyVar g h b v).1 * ⟪hv, c⟫ + ⟪(sweEntropyVar g h b v).2, sweMomFlux g h hv c⟫ -
        ⟪sweEntropyFlux g h v b, c⟫ =
      ⟪sweEntropyPotential g h v, c⟫ := by
  rw [sweEntropyVar_apply, sweMomFlux_eq_of_eq_smul hhv, sweEntropyFlux_eq hhv,
    sweEntropyPotential_apply, hhv]
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

end EntropyPair

/-! ### 2. Generalized Tadmor Stability Condition and `lem:dij-suf` -/

section TadmorCondition

variable {ι : Type*} {d : ℕ}

/-- Parameterized Tadmor quadratic entropy production term $P_{ij}(\alpha_b)$
(`\label{eq-mod-tadmor}`, `L520–527`). -/
def tadmorEntropyP_of_alpha (g α_b h_i h_j b_i b_j : ℝ) (hv_i hv_j v_i v_j : Euc[d]) : ℝ :=
  (g * (h_i - h_j + α_b * (b_i - b_j)) - (‖v_i‖ ^ 2 - ‖v_j‖ ^ 2) / 2) *
      (h_j - h_i + α_b * (b_j - b_i)) +
    ⟪v_i - v_j, hv_j - hv_i + (α_b * (b_j - b_i) / 2) • (v_i + v_j)⟫

@[grind =]
theorem tadmorEntropyP_of_alpha_apply (g α_b h_i h_j b_i b_j : ℝ)
    (hv_i hv_j v_i v_j : Euc[d]) :
    tadmorEntropyP_of_alpha g α_b h_i h_j b_i b_j hv_i hv_j v_i v_j =
      (g * (h_i - h_j + α_b * (b_i - b_j)) - (‖v_i‖ ^ 2 - ‖v_j‖ ^ 2) / 2) *
          (h_j - h_i + α_b * (b_j - b_i)) +
        ⟪v_i - v_j, hv_j - hv_i + (α_b * (b_j - b_i) / 2) • (v_i + v_j)⟫ := by
  unfold tadmorEntropyP_of_alpha; rfl

/-- Tadmor entropy dissipation factor $P_{ij}$ evaluated with $\alpha_{ij}^b$
(`bathymetryLimiter`). -/
def tadmorEntropyP (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) : ℝ :=
  tadmorEntropyP_of_alpha g (bathymetryLimiter d_coeff c h b hv i j) (h i) (h j) (b i) (b j)
    (hv i) (hv j) (v i) (v j)

@[grind =]
theorem tadmorEntropyP_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) :
    tadmorEntropyP g d_coeff c h b hv v i j =
      tadmorEntropyP_of_alpha g (bathymetryLimiter d_coeff c h b hv i j) (h i) (h j) (b i) (b j)
        (hv i) (hv j) (v i) (v j) := by
  unfold tadmorEntropyP; rfl

/-- Parameterized generalized Tadmor upper bound $Q_{ij}(\alpha_b)$
(`\label{eq-mod-tadmor}`, `L513–516`). -/
def tadmorEntropyQ_of_alpha (g α_b h_i h_j b_i b_j : ℝ)
    (hv_i hv_j v_i v_j c_ij : Euc[d]) : ℝ :=
  ⟪sweEntropyPotential g h_j v_j - sweEntropyPotential g h_i v_i, c_ij⟫ +
    1 / 2 *
      (((sweEntropyVar g h_i 0 v_i).1 - (sweEntropyVar g h_j 0 v_j).1) * ⟪hv_j + hv_i, c_ij⟫ +
        ⟪(sweEntropyVar g h_i 0 v_i).2 - (sweEntropyVar g h_j 0 v_j).2,
          sweMomFlux g h_j hv_j c_ij + sweMomFlux g h_i hv_i c_ij⟫) +
    g * ⟪((h_i + h_j) / 2) • ((1 / 2 : ℝ) • (v_i + v_j)) - (1 / 2 : ℝ) • (hv_i + hv_j), c_ij⟫ *
      (α_b * (b_j - b_i))

@[grind =]
theorem tadmorEntropyQ_of_alpha_apply (g α_b h_i h_j b_i b_j : ℝ)
    (hv_i hv_j v_i v_j c_ij : Euc[d]) :
    tadmorEntropyQ_of_alpha g α_b h_i h_j b_i b_j hv_i hv_j v_i v_j c_ij =
      ⟪sweEntropyPotential g h_j v_j - sweEntropyPotential g h_i v_i, c_ij⟫ +
        1 / 2 *
          (((sweEntropyVar g h_i 0 v_i).1 - (sweEntropyVar g h_j 0 v_j).1) * ⟪hv_j + hv_i, c_ij⟫ +
            ⟪(sweEntropyVar g h_i 0 v_i).2 - (sweEntropyVar g h_j 0 v_j).2,
              sweMomFlux g h_j hv_j c_ij + sweMomFlux g h_i hv_i c_ij⟫) +
        g * ⟪((h_i + h_j) / 2) • ((1 / 2 : ℝ) • (v_i + v_j)) - (1 / 2 : ℝ) • (hv_i + hv_j),
          c_ij⟫ * (α_b * (b_j - b_i)) := by
  unfold tadmorEntropyQ_of_alpha; rfl

/-- Generalized Tadmor bound $Q_{ij}$ evaluated with $\alpha_{ij}^b$ (`bathymetryLimiter`). -/
def tadmorEntropyQ (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) : ℝ :=
  tadmorEntropyQ_of_alpha g (bathymetryLimiter d_coeff c h b hv i j) (h i) (h j) (b i) (b j)
    (hv i) (hv j) (v i) (v j) (c i j)

@[grind =]
theorem tadmorEntropyQ_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) :
    tadmorEntropyQ g d_coeff c h b hv v i j =
      tadmorEntropyQ_of_alpha g (bathymetryLimiter d_coeff c h b hv i j) (h i) (h j) (b i) (b j)
        (hv i) (hv j) (v i) (v j) (c i j) := by
  unfold tadmorEntropyQ; rfl

/-- Exact algebraic reduction (`L542–549`):
$P_{ij} = -g(h_j - h_i + \alpha_b (b_j - b_i))^2 - \frac{h_i + h_j}{2}|\mathbf{v}_i -
\mathbf{v}_j|^2$ whenever $(h\mathbf{v})_k = h_k \mathbf{v}_k$. -/
theorem tadmorEntropyP_of_alpha_eq {g α_b h_i h_j b_i b_j : ℝ} {hv_i hv_j v_i v_j : Euc[d]}
    (hhvi : hv_i = h_i • v_i) (hhvj : hv_j = h_j • v_j) :
    tadmorEntropyP_of_alpha g α_b h_i h_j b_i b_j hv_i hv_j v_i v_j =
      -g * (h_j - h_i + α_b * (b_j - b_i)) ^ 2 - (h_i + h_j) / 2 * ‖v_i - v_j‖ ^ 2 := by
  rw [tadmorEntropyP_of_alpha_apply, hhvj, hhvi]
  simp only [inner_add_right, inner_sub_right, inner_sub_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_sub_sq_real]
  simp only [real_inner_comm v_j v_i]
  ring

/-- Symmetry of $P_{ij}$ in $i$ and $j$ for fixed $\alpha_b$. -/
theorem tadmorEntropyP_of_alpha_symm (g α_b h_i h_j b_i b_j : ℝ) {hv_i hv_j v_i v_j : Euc[d]}
    (hhvi : hv_i = h_i • v_i) (hhvj : hv_j = h_j • v_j) :
    tadmorEntropyP_of_alpha g α_b h_i h_j b_i b_j hv_i hv_j v_i v_j =
      tadmorEntropyP_of_alpha g α_b h_j h_i b_j b_i hv_j hv_i v_j v_i := by
  rw [tadmorEntropyP_of_alpha_eq hhvi hhvj, tadmorEntropyP_of_alpha_eq hhvj hhvi, norm_sub_rev]
  ring

/-- Nonpositivity $P_{ij} \le 0$ for $g \ge 0$ and $h_i, h_j \ge 0$. -/
theorem tadmorEntropyP_of_alpha_nonpos {g : ℝ} (hg : 0 ≤ g) (α_b : ℝ) {h_i h_j : ℝ}
    (hhi : 0 ≤ h_i) (hhj : 0 ≤ h_j) (b_i b_j : ℝ) {hv_i hv_j v_i v_j : Euc[d]}
    (hhvi : hv_i = h_i • v_i) (hhvj : hv_j = h_j • v_j) :
    tadmorEntropyP_of_alpha g α_b h_i h_j b_i b_j hv_i hv_j v_i v_j ≤ 0 := by
  rw [tadmorEntropyP_of_alpha_eq hhvi hhvj]
  have h1 : 0 ≤ g * (h_j - h_i + α_b * (b_j - b_i)) ^ 2 := mul_nonneg hg (sq_nonneg _)
  have h2 : 0 ≤ (h_i + h_j) / 2 * ‖v_i - v_j‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Vanishing of $Q_{ij}$ whenever both nodes are dry ($h_i = h_j = 0$) or have equal
velocities ($\mathbf{v}_i = \mathbf{v}_j$). -/
theorem tadmorEntropyQ_of_alpha_eq_zero_of_eq (g α_b : ℝ) {h_i h_j : ℝ} (b_i b_j : ℝ)
    {hv_i hv_j v_i v_j : Euc[d]} (hhvi : hv_i = h_i • v_i) (hhvj : hv_j = h_j • v_j)
    (c_ij : Euc[d]) (heq : (h_i = 0 ∧ h_j = 0) ∨ v_i = v_j) :
    tadmorEntropyQ_of_alpha g α_b h_i h_j b_i b_j hv_i hv_j v_i v_j c_ij = 0 := by
  rcases heq with ⟨hi0, hj0⟩ | hv_eq
  · subst hi0; subst hj0
    simp [tadmorEntropyQ_of_alpha_apply, sweEntropyPotential_apply, hhvi, hhvj]
  · subst hv_eq; rw [tadmorEntropyQ_of_alpha_apply, hhvi, hhvj]
    have hdiff_v : ((h_i + h_j) / 2) • ((1 / 2 : ℝ) • (v_i + v_i)) -
        (1 / 2 : ℝ) • (h_i • v_i + h_j • v_i) = 0 := by module
    rw [hdiff_v, inner_zero_left]
    simp only [sweEntropyPotential_apply, sweEntropyVar_apply, sweMomFlux_apply, sub_self,
      inner_zero_left, mul_zero, zero_mul, add_zero]
    rw [← sub_smul, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    ring

/-- **Remark `rem:tadmor` (`L560`)**: when $\alpha_b = 0$, the generalized Tadmor stability
condition reduces verbatim to Tadmor's conservation-law entropy
stability condition with $b \equiv 0$. -/
theorem rem_tadmor_flat_alpha_zero (g d_ij h_i h_j b_i b_j : ℝ)
    (hv_i hv_j v_i v_j c_ij : Euc[d]) :
    (d_ij / 2) * tadmorEntropyP_of_alpha g 0 h_i h_j b_i b_j hv_i hv_j v_i v_j ≤
        tadmorEntropyQ_of_alpha g 0 h_i h_j b_i b_j hv_i hv_j v_i v_j c_ij ↔
      (d_ij / 2) *
          (((sweEntropyVar g h_i 0 v_i).1 - (sweEntropyVar g h_j 0 v_j).1) * (h_j - h_i) +
            ⟪(sweEntropyVar g h_i 0 v_i).2 - (sweEntropyVar g h_j 0 v_j).2, hv_j - hv_i⟫) ≤
        ⟪sweEntropyPotential g h_j v_j - sweEntropyPotential g h_i v_i, c_ij⟫ +
          1 / 2 *
            (((sweEntropyVar g h_i 0 v_i).1 - (sweEntropyVar g h_j 0 v_j).1) *
                ((sweFlux g (h_j, hv_j) c_ij).1 + (sweFlux g (h_i, hv_i) c_ij).1) +
              ⟪(sweEntropyVar g h_i 0 v_i).2 - (sweEntropyVar g h_j 0 v_j).2,
                (sweFlux g (h_j, hv_j) c_ij).2 + (sweFlux g (h_i, hv_i) c_ij).2⟫) := by
  simp only [tadmorEntropyP_of_alpha_apply, tadmorEntropyQ_of_alpha_apply, zero_mul, add_zero,
    sweEntropyVar_apply, sweFlux_apply, sweMassFlux_apply, zero_div, zero_smul, mul_zero,
    inner_add_left]
  rw [show g * (h_i - h_j) - (‖v_i‖ ^ 2 - ‖v_j‖ ^ 2) / 2 =
    g * h_i - 1 / 2 * ‖v_i‖ ^ 2 - (g * h_j - 1 / 2 * ‖v_j‖ ^ 2) by ring]

private lemma alfHeightBarState_nonneg_of_rusanov_le {g : ℝ} (hg : 0 ≤ g)
    {d_coeff : ι → ι → ℝ} {c : ι → ι → Euc[d]} {h : ι → ℝ} {hv v : ι → Euc[d]} {i j : ι}
    (hhi : 0 ≤ h i) (hhj : 0 ≤ h j) (hhvi : hv i = h i • v i) (hhvj : hv j = h j • v j)
    (hrus : rusanovCoeff g c h v i j ≤ d_coeff i j) :
    0 ≤ alfHeightBarState d_coeff c h hv i j := by
  by_cases hd : 0 < d_coeff i j
  · exact alfHeightBarState_nonneg_of_rusanov hg hhi hhj hhvi hhvj hrus (Or.inr hd)
  · have hd0 : d_coeff i j = 0 :=
      le_antisymm (not_lt.mp hd) ((rusanovCoeff_nonneg g c h v i j).trans hrus)
    rw [alfHeightBarState_apply, hd0, mul_zero, div_zero, sub_zero]
    linarith

private lemma min_tadmorEntropyQ_le_of_mem_Icc {g α_b h_i h_j b_i b_j : ℝ}
    {hv_i hv_j v_i v_j c_ij : Euc[d]} (hα : α_b ∈ Set.Icc 0 1) :
    min (tadmorEntropyQ_of_alpha g 0 h_i h_j b_i b_j hv_i hv_j v_i v_j c_ij)
        (tadmorEntropyQ_of_alpha g 1 h_i h_j b_i b_j hv_i hv_j v_i v_j c_ij) ≤
      tadmorEntropyQ_of_alpha g α_b h_i h_j b_i b_j hv_i hv_j v_i v_j c_ij := by
  set Q0 := tadmorEntropyQ_of_alpha g 0 h_i h_j b_i b_j hv_i hv_j v_i v_j c_ij
  set Q1 := tadmorEntropyQ_of_alpha g 1 h_i h_j b_i b_j hv_i hv_j v_i v_j c_ij
  have haff : tadmorEntropyQ_of_alpha g α_b h_i h_j b_i b_j hv_i hv_j v_i v_j c_ij =
      (1 - α_b) * Q0 + α_b * Q1 := by simp only [Q0, Q1, tadmorEntropyQ_of_alpha_apply]; ring
  rw [haff]
  nlinarith [min_le_left Q0 Q1, min_le_right Q0 Q1, hα.1, hα.2]

/-- **Lemma `lem:dij-suf` (`L532–534`)**: for $g \ge 0$, $h_k \ge 0$, and
$(h\mathbf{v})_k = h_k \mathbf{v}_k$, there exist symmetric coefficients $d_{ij} = d_{ji} \ge
d_{ij}^{\mathrm{Rus}} \ge 0$ satisfying the generalized Tadmor entropy stability condition
`\eqref{eq-mod-tadmor}` for all pairs $(i, j)$. -/
theorem exists_rusanov_tadmor_coeff {g : ℝ} (hg : 0 ≤ g) (c : ι → ι → Euc[d])
    {h : ι → ℝ} (b : ι → ℝ) {hv v : ι → Euc[d]}
    (hh : ∀ k, 0 ≤ h k) (hhv : ∀ k, hv k = h k • v k) :
    ∃ d_coeff : ι → ι → ℝ,
      (∀ i j, d_coeff i j = d_coeff j i) ∧
      (∀ i j, rusanovCoeff g c h v i j ≤ d_coeff i j) ∧
      (∀ i j, 0 ≤ d_coeff i j) ∧
      (∀ i j, (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j ≤
        tadmorEntropyQ g d_coeff c h b hv v i j) := by
  let A : ι → ι → ℝ := fun i j ↦ (h i + h j) / 2 * ‖v i - v j‖ ^ 2
  let Q01 : ι → ι → ℝ := fun i j ↦
    min (tadmorEntropyQ_of_alpha g 0 (h i) (h j) (b i) (b j) (hv i) (hv j) (v i) (v j) (c i j))
        (tadmorEntropyQ_of_alpha g 1 (h i) (h j) (b i) (b j) (hv i) (hv j) (v i) (v j) (c i j))
  let M : ι → ι → ℝ := fun i j ↦ min 0 (min (Q01 i j) (Q01 j i))
  let d_coeff : ι → ι → ℝ := fun i j ↦
    if A i j = 0 then rusanovCoeff g c h v i j
    else max (rusanovCoeff g c h v i j) (2 * (-M i j) / A i j)
  have hA_symm : ∀ i j, A i j = A j i := fun i j ↦ by simp only [A, add_comm, norm_sub_rev]
  have hM_symm : ∀ i j, M i j = M j i := fun i j ↦ by simp only [M, min_comm (Q01 i j) (Q01 j i)]
  have hd_symm : ∀ i j, d_coeff i j = d_coeff j i := fun i j ↦ by
    simp only [d_coeff, hA_symm i j, hM_symm i j, rusanovCoeff_symm g c h v i j]
  have hd_rus : ∀ i j, rusanovCoeff g c h v i j ≤ d_coeff i j := fun i j ↦ by
    dsimp only [d_coeff]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  have hd_nn : ∀ i j, 0 ≤ d_coeff i j := fun i j ↦
    (rusanovCoeff_nonneg g c h v i j).trans (hd_rus i j)
  refine ⟨d_coeff, hd_symm, hd_rus, hd_nn, fun i j ↦ ?_⟩
  by_cases hA0 : A i j = 0
  · have hcase : (h i = 0 ∧ h j = 0) ∨ v i = v j := by
      rcases mul_eq_zero.mp hA0 with hhsum | hnorm
      · exact Or.inl ⟨by linarith [hh i, hh j], by linarith [hh i, hh j]⟩
      · exact Or.inr (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))
    rw [tadmorEntropyQ_apply, tadmorEntropyQ_of_alpha_eq_zero_of_eq g _ (b i) (b j) (hhv i)
      (hhv j) (c i j) hcase, tadmorEntropyP_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hd_nn i j])
      (tadmorEntropyP_of_alpha_nonpos hg _ (hh i) (hh j) (b i) (b j) (hhv i) (hhv j))
  · have hA_pos : 0 < A i j :=
      lt_of_le_of_ne (mul_nonneg (by linarith [hh i, hh j]) (sq_nonneg _)) (Ne.symm hA0)
    have hα : bathymetryLimiter d_coeff c h b hv i j ∈ Set.Icc 0 1 :=
      bathymetryLimiter_mem_Icc
        (alfHeightBarState_nonneg_of_rusanov_le hg (hh i) (hh j) (hhv i) (hhv j) (hd_rus i j))
        (alfHeightBarState_nonneg_of_rusanov_le hg (hh j) (hh i) (hhv j) (hhv i) (hd_rus j i))
    have hMQ : M i j ≤ tadmorEntropyQ g d_coeff c h b hv v i j := by
      rw [tadmorEntropyQ_apply]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans
        (min_tadmorEntropyQ_le_of_mem_Icc hα))
    have hd_ge : 2 * (-M i j) / A i j ≤ d_coeff i j := by
      dsimp only [d_coeff]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA0]; exact le_max_right _ _
    have hmul : -M i j ≤ (d_coeff i j / 2) * A i j := (div_le_iff₀ hA_pos).mp <| by
      rw [show (-M i j) / A i j = (2 * (-M i j) / A i j) / 2 by ring]; linarith
    have hP_le : tadmorEntropyP g d_coeff c h b hv v i j ≤ -A i j := by
      rw [tadmorEntropyP_apply, tadmorEntropyP_of_alpha_eq (hhv i) (hhv j)]
      have hg_sq : 0 ≤ g * (h j - h i +
          bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) ^ 2 := mul_nonneg hg (sq_nonneg _)
      dsimp only [A]; linarith
    have h1 : (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j ≤
        (d_coeff i j / 2) * (-A i j) := mul_le_mul_of_nonneg_left hP_le (by linarith [hd_nn i j])
    linarith

end TadmorCondition

/-! ### 3. Edge Decomposition and Local Semi-Discrete Entropy Inequality -/

section LocalEntropyInequality

variable {ι : Type*} {d : ℕ}

/-- Low-order diffusive edge flux $g_{ij}$ (`L570–573`). -/
def lowOrderEdgeFlux (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) : ℝ × Euc[d] :=
  (d_coeff i j * (h j - h i + bathymetryLimiter d_coeff c h b hv i j * (b j - b i)),
   d_coeff i j • (hv j - hv i +
     ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) • (v i + v j)))

@[grind =]
theorem lowOrderEdgeFlux_apply (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) :
    lowOrderEdgeFlux d_coeff c h b hv v i j =
      (d_coeff i j * (h j - h i + bathymetryLimiter d_coeff c h b hv i j * (b j - b i)),
       d_coeff i j • (hv j - hv i +
         ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) • (v i + v j))) := by
  unfold lowOrderEdgeFlux; rfl

/-- Skew-symmetry $g_{ij} = -g_{ji}$ whenever $d_{ij} = d_{ji}$ (`L578`). -/
theorem lowOrderEdgeFlux_skew {d_coeff : ι → ι → ℝ} (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) {i j : ι} (hd : d_coeff i j = d_coeff j i) :
    lowOrderEdgeFlux d_coeff c h b hv v i j = -lowOrderEdgeFlux d_coeff c h b hv v j i := by
  simp only [lowOrderEdgeFlux_apply, bathymetryLimiter_symm d_coeff c h b hv i j, hd]
  refine Prod.ext ?_ ?_
  · change d_coeff j i * (h j - h i + bathymetryLimiter d_coeff c h b hv j i * (b j - b i)) =
      -(d_coeff j i * (h i - h j + bathymetryLimiter d_coeff c h b hv j i * (b i - b j)))
    ring
  · change d_coeff j i • (hv j - hv i +
        ((bathymetryLimiter d_coeff c h b hv j i * (b j - b i)) / 2) • (v i + v j)) =
      -(d_coeff j i • (hv i - hv j +
        ((bathymetryLimiter d_coeff c h b hv j i * (b i - b j)) / 2) • (v j + v i)))
    have hcoeff : -((bathymetryLimiter d_coeff c h b hv j i * (b i - b j)) / 2) =
        (bathymetryLimiter d_coeff c h b hv j i * (b j - b i)) / 2 := by ring
    rw [add_comm (v j) (v i), ← smul_neg, neg_add, neg_sub, ← neg_smul, hcoeff]

/-- Low-order bathymetry edge source $s_{ij}$ (`L574–576`). -/
def lowOrderEdgeSource (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) : ℝ × Euc[d] :=
  (0, -(g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) • c i j)

@[grind =]
theorem lowOrderEdgeSource_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) (i j : ι) :
    lowOrderEdgeSource g d_coeff c h b hv i j =
      (0, -(g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) •
        c i j) := by
  unfold lowOrderEdgeSource; rfl

/-- Symmetry $s_{ij} = s_{ji}$ whenever $\mathbf{c}_{ij} = -\mathbf{c}_{ji}$ (`L578`). -/
theorem lowOrderEdgeSource_symm (g : ℝ) (d_coeff : ι → ι → ℝ) {c : ι → ι → Euc[d]}
    (h b : ι → ℝ) (hv : ι → Euc[d]) {i j : ι} (hc : c i j = -c j i) :
    lowOrderEdgeSource g d_coeff c h b hv i j = lowOrderEdgeSource g d_coeff c h b hv j i := by
  simp only [lowOrderEdgeSource_apply, bathymetryLimiter_symm d_coeff c h b hv i j, hc]
  rw [smul_neg, ← neg_smul, neg_neg, add_comm (h i) (h j), ← neg_sub (b j) (b i), mul_neg,
    neg_neg]

/-- Numerical entropy flux $G_{ij}$ (`L583`). -/
def lowOrderEntropyFlux (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) : ℝ :=
  let vi := sweEntropyVar g (h i) (b i) (v i)
  let vj := sweEntropyVar g (h j) (b j) (v j)
  let gij := lowOrderEdgeFlux d_coeff c h b hv v i j
  let sij := lowOrderEdgeSource g d_coeff c h b hv i j
  let fi := sweFlux g (h i, hv i) (c i j)
  let fj := sweFlux g (h j, hv j) (c i j)
  1 / 2 * ((vi.1 + vj.1) * gij.1 + ⟪vi.2 + vj.2, gij.2⟫) +
    1 / 2 * ((vi.1 - vj.1) * ((fi.1 - fj.1) + sij.1) + ⟪vi.2 - vj.2, (fi.2 - fj.2) + sij.2⟫)

@[grind =]
theorem lowOrderEntropyFlux_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (i j : ι) :
    lowOrderEntropyFlux g d_coeff c h b hv v i j =
      1 / 2 *
          (((sweEntropyVar g (h i) (b i) (v i)).1 + (sweEntropyVar g (h j) (b j) (v j)).1) *
              (lowOrderEdgeFlux d_coeff c h b hv v i j).1 +
            ⟪(sweEntropyVar g (h i) (b i) (v i)).2 + (sweEntropyVar g (h j) (b j) (v j)).2,
              (lowOrderEdgeFlux d_coeff c h b hv v i j).2⟫) +
        1 / 2 *
          (((sweEntropyVar g (h i) (b i) (v i)).1 - (sweEntropyVar g (h j) (b j) (v j)).1) *
              (((sweFlux g (h i, hv i) (c i j)).1 - (sweFlux g (h j, hv j) (c i j)).1) +
                (lowOrderEdgeSource g d_coeff c h b hv i j).1) +
            ⟪(sweEntropyVar g (h i) (b i) (v i)).2 - (sweEntropyVar g (h j) (b j) (v j)).2,
              ((sweFlux g (h i, hv i) (c i j)).2 - (sweFlux g (h j, hv j) (c i j)).2) +
                (lowOrderEdgeSource g d_coeff c h b hv i j).2⟫) := by
  unfold lowOrderEntropyFlux; rfl

/-- Skew-symmetry $G_{ij} = -G_{ji}$ when $d_{ij} = d_{ji}$ and $\mathbf{c}_{ij} =
-\mathbf{c}_{ji}$. -/
theorem lowOrderEntropyFlux_skew (g : ℝ) {d_coeff : ι → ι → ℝ} {c : ι → ι → Euc[d]}
    (h b : ι → ℝ) (hv v : ι → Euc[d]) {i j : ι}
    (hd : d_coeff i j = d_coeff j i) (hc : c i j = -c j i) :
    lowOrderEntropyFlux g d_coeff c h b hv v i j =
      -lowOrderEntropyFlux g d_coeff c h b hv v j i := by
  have hg_skew := lowOrderEdgeFlux_skew c h b hv v hd
  have hs_symm := lowOrderEdgeSource_symm g d_coeff h b hv hc
  have hf_i : sweFlux g (h i, hv i) (c i j) = -sweFlux g (h i, hv i) (c j i) := by
    rw [hc, map_neg]
  have hf_j : sweFlux g (h j, hv j) (c i j) = -sweFlux g (h j, hv j) (c j i) := by
    rw [hc, map_neg]
  rw [lowOrderEntropyFlux_apply, lowOrderEntropyFlux_apply, hg_skew, hs_symm, hf_i, hf_j]
  simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_right]
  rw [add_comm (sweEntropyVar g (h i) (b i) (v i)).1,
    add_comm (sweEntropyVar g (h i) (b i) (v i)).2,
    ← neg_sub (sweEntropyVar g (h j) (b j) (v j)).1,
    ← neg_sub (sweEntropyVar g (h j) (b j) (v j)).2,
    show -(sweFlux g (h i, hv i) (c j i)).1 - -(sweFlux g (h j, hv j) (c j i)).1 =
      (sweFlux g (h j, hv j) (c j i)).1 - (sweFlux g (h i, hv i) (c j i)).1 by ring,
    show -(sweFlux g (h i, hv i) (c j i)).2 - -(sweFlux g (h j, hv j) (c j i)).2 =
      (sweFlux g (h j, hv j) (c j i)).2 - (sweFlux g (h i, hv i) (c j i)).2 by module,
    inner_neg_left]
  ring

/-- Vanishing of $G_{ij}$ when nodal states and bathymetry coincide at $i$ and $j$. -/
theorem lowOrderEntropyFlux_eq_zero_of_eq (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) {i j : ι}
    (hh : h i = h j) (hv_eq : v i = v j) (hb : b i = b j) (hhv : hv i = hv j) :
    lowOrderEntropyFlux g d_coeff c h b hv v i j = 0 := by
  rw [lowOrderEntropyFlux_apply, lowOrderEdgeFlux_apply, lowOrderEdgeSource_apply,
    hh, hv_eq, hb, hhv]
  simp only [sub_self, zero_div, mul_zero, neg_zero, add_zero, zero_smul, smul_zero,
    inner_zero_right]

/-- Cancellation of numerical entropy fluxes $G_{ij} + G_{ji} = 0$ when $d_{ij} = d_{ji}$ and
the nodal conserved/primitive states coincide ($h_i = h_j$, $\mathbf{v}_i = \mathbf{v}_j$,
$(h\mathbf{v})_i = (h\mathbf{v})_j$), without requiring $b_i = b_j$. -/
theorem lowOrderEntropyFlux_add_eq_zero_of_eq (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) {i j : ι}
    (hd : d_coeff i j = d_coeff j i) (hh : h i = h j) (hv_eq : v i = v j) (hhv : hv i = hv j) :
    lowOrderEntropyFlux g d_coeff c h b hv v i j +
      lowOrderEntropyFlux g d_coeff c h b hv v j i = 0 := by
  have hg_skew := lowOrderEdgeFlux_skew c h b hv v hd
  have hflux_diff_ij : sweFlux g (h i, hv i) (c i j) - sweFlux g (h j, hv j) (c i j) = 0 := by
    rw [hh, hhv, sub_self]
  have hflux_diff_ji : sweFlux g (h j, hv j) (c j i) - sweFlux g (h i, hv i) (c j i) = 0 := by
    rw [hh, hhv, sub_self]
  have h1_ij : (sweFlux g (h i, hv i) (c i j)).1 - (sweFlux g (h j, hv j) (c i j)).1 = 0 := by
    rw [← Prod.fst_sub, hflux_diff_ij, Prod.fst_zero]
  have h1_ji : (sweFlux g (h j, hv j) (c j i)).1 - (sweFlux g (h i, hv i) (c j i)).1 = 0 := by
    rw [← Prod.fst_sub, hflux_diff_ji, Prod.fst_zero]
  rw [lowOrderEntropyFlux_apply, lowOrderEntropyFlux_apply, hg_skew, Prod.fst_neg, Prod.snd_neg,
    inner_neg_right, h1_ij, h1_ji, lowOrderEdgeSource_apply, lowOrderEdgeSource_apply,
    show (sweEntropyVar g (h i) (b i) (v i)).2 - (sweEntropyVar g (h j) (b j) (v j)).2 = 0 by
      simp [sweEntropyVar_apply, hv_eq],
    show (sweEntropyVar g (h j) (b j) (v j)).2 - (sweEntropyVar g (h i) (b i) (v i)).2 = 0 by
      simp [sweEntropyVar_apply, hv_eq]]
  simp only [mul_zero, inner_zero_left, add_zero]
  rw [add_comm (sweEntropyVar g (h i) (b i) (v i)).1,
    add_comm (sweEntropyVar g (h i) (b i) (v i)).2]
  ring

/-- Bathymetry-limiting consistency error $W_{ij}$ (`L585`). -/
def lowOrderEntropyConsistencyErr (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) (i j : ι) : ℝ :=
  g / 2 * (1 - bathymetryLimiter d_coeff c h b hv i j) * (b i - b j) *
    (d_coeff i j * (h j - h i + bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) -
      ⟪hv i + hv j, c i j⟫)

@[grind =]
theorem lowOrderEntropyConsistencyErr_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) (i j : ι) :
    lowOrderEntropyConsistencyErr g d_coeff c h b hv i j =
      g / 2 * (1 - bathymetryLimiter d_coeff c h b hv i j) * (b i - b j) *
        (d_coeff i j * (h j - h i + bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) -
          ⟪hv i + hv j, c i j⟫) := by
  unfold lowOrderEntropyConsistencyErr; rfl

/-- When $\alpha_{ij}^b = 1$, the consistency error $W_{ij}$ vanishes identically (`L670`). -/
theorem lowOrderEntropyConsistencyErr_eq_zero_of_alpha_one (g : ℝ) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) {i j : ι}
    (hα : bathymetryLimiter d_coeff c h b hv i j = 1) :
    lowOrderEntropyConsistencyErr g d_coeff c h b hv i j = 0 := by
  rw [lowOrderEntropyConsistencyErr_apply, hα]; simp only [sub_self, mul_zero, zero_mul]

private lemma local_entropy_edge_identity (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) {i j : ι}
    (hhvi : hv i = h i • v i) (hhvj : hv j = h j • v j) :
    (sweEntropyVar g (h i) (b i) (v i)).1 *
        (d_coeff i j * (h j - h i + bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) -
          ⟪hv j - hv i, c i j⟫) +
      ⟪(sweEntropyVar g (h i) (b i) (v i)).2,
        d_coeff i j • (hv j - hv i +
          ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) • (v i + v j)) -
        (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j)) -
        (g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) • c i j⟫ =
      lowOrderEntropyFlux g d_coeff c h b hv v i j +
        lowOrderEntropyConsistencyErr g d_coeff c h b hv i j -
        ⟪sweEntropyFlux g (h j) (v j) (b j) - sweEntropyFlux g (h i) (v i) (b i), c i j⟫ +
        ((d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j -
          tadmorEntropyQ g d_coeff c h b hv v i j) := by
  have hflux_i : ⟪sweEntropyFlux g (h i) (v i) (b i), c i j⟫ =
      (sweEntropyVar g (h i) (b i) (v i)).1 * ⟪hv i, c i j⟫ +
        ⟪(sweEntropyVar g (h i) (b i) (v i)).2, sweMomFlux g (h i) (hv i) (c i j)⟫ -
        ⟪sweEntropyPotential g (h i) (v i), c i j⟫ := by
    linarith [sweEntropyVar_inner_sweFlux (g := g) hhvi (b i) (c i j)]
  have hflux_j : ⟪sweEntropyFlux g (h j) (v j) (b j), c i j⟫ =
      (sweEntropyVar g (h j) (b j) (v j)).1 * ⟪hv j, c i j⟫ +
        ⟪(sweEntropyVar g (h j) (b j) (v j)).2, sweMomFlux g (h j) (hv j) (c i j)⟫ -
        ⟪sweEntropyPotential g (h j) (v j), c i j⟫ := by
    linarith [sweEntropyVar_inner_sweFlux (g := g) hhvj (b j) (c i j)]
  simp only [inner_sub_left]; rw [hflux_i, hflux_j]
  simp only [lowOrderEntropyFlux_apply, lowOrderEntropyConsistencyErr_apply,
    lowOrderEdgeFlux_apply, lowOrderEdgeSource_apply, tadmorEntropyP_apply,
    tadmorEntropyP_of_alpha_apply, tadmorEntropyQ_apply, tadmorEntropyQ_of_alpha_apply,
    sweFlux_apply, sweMassFlux_apply, sweEntropyVar_apply, inner_sub_left, inner_add_left,
    inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Theorem `thm:swe` (`\label{eq-swe-entropy-ineq}`, `L579–592`)**: local semi-discrete
entropy inequality for the low-order scheme
under the generalized Tadmor condition `\eqref{eq-mod-tadmor}`. -/
theorem local_semidiscrete_entropy_ineq [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (m : ι → ℝ) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i : ι) (hdot : ℝ) (hvdot : Euc[d])
    (hhv : ∀ k, hv k = h k • v k)
    (hm_mass : m i * hdot = lowOrderMassRhs stencil d_coeff c h b hv i)
    (hm_mom : m i • hvdot = lowOrderMomRhs g stencil d_coeff c h b hv v i)
    (htad : ∀ j ∈ (stencil i).erase i,
      (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j ≤
        tadmorEntropyQ g d_coeff c h b hv v i j) :
    m i * ((sweEntropyVar g (h i) (b i) (v i)).1 * hdot +
        ⟪(sweEntropyVar g (h i) (b i) (v i)).2, hvdot⟫) ≤
      ∑ j ∈ (stencil i).erase i,
        (lowOrderEntropyFlux g d_coeff c h b hv v i j +
          lowOrderEntropyConsistencyErr g d_coeff c h b hv i j -
          ⟪sweEntropyFlux g (h j) (v j) (b j) - sweEntropyFlux g (h i) (v i) (b i), c i j⟫) := by
  have hlhs : m i * ((sweEntropyVar g (h i) (b i) (v i)).1 * hdot +
        ⟪(sweEntropyVar g (h i) (b i) (v i)).2, hvdot⟫) =
      (sweEntropyVar g (h i) (b i) (v i)).1 * (m i * hdot) +
        ⟪(sweEntropyVar g (h i) (b i) (v i)).2, m i • hvdot⟫ := by
    rw [mul_add, real_inner_smul_right]; ring
  rw [hlhs, hm_mass, hm_mom, lowOrderMassRhs_apply, lowOrderMomRhs_apply,
    Finset.mul_sum, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [local_entropy_edge_identity g d_coeff c h b hv v (hhv i) (hhv j)]
  linarith [htad j hj]

/-- Time-derivative form of Theorem `thm:swe` for differentiable
nodal trajectories $h_k(t), \mathbf{v}_k(t)$. -/
theorem local_semidiscrete_entropy_deriv_ineq [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (m : ι → ℝ)
    (h : ℝ → ι → ℝ) (v : ℝ → ι → Euc[d]) (b : ι → ℝ) (i : ι) (t : ℝ)
    (hh_diff : DifferentiableAt ℝ (fun τ ↦ h τ i) t)
    (hv_diff : DifferentiableAt ℝ (fun τ ↦ v τ i) t)
    (hm_mass : m i * deriv (fun τ ↦ h τ i) t =
      lowOrderMassRhs stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) i)
    (hm_mom : m i • deriv (fun τ ↦ h τ i • v τ i) t =
      lowOrderMomRhs g stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i)
    (htad : ∀ j ∈ (stencil i).erase i,
      (d_coeff i j / 2) *
          tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j ≤
        tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j) :
    DifferentiableAt ℝ (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t ∧
      m i * deriv (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t ≤
        ∑ j ∈ (stencil i).erase i,
          (lowOrderEntropyFlux g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j +
            lowOrderEntropyConsistencyErr g d_coeff c (h t) b (fun k ↦ h t k • v t k) i j -
            ⟪sweEntropyFlux g (h t j) (v t j) (b j) -
              sweEntropyFlux g (h t i) (v t i) (b i), c i j⟫) := by
  have hchain := sweEntropy_chain_rule (g := g) (b := b i) hh_diff.hasDerivAt hv_diff.hasDerivAt
  have hsmul_deriv : deriv (fun τ ↦ h τ i • v τ i) t =
      deriv (fun τ ↦ h τ i) t • v t i + h t i • deriv (fun τ ↦ v τ i) t := by
    rw [(hh_diff.hasDerivAt.fun_smul hv_diff.hasDerivAt).deriv, add_comm]
  refine ⟨hchain.differentiableAt, ?_⟩
  rw [hchain.deriv, ← hsmul_deriv]
  exact local_semidiscrete_entropy_ineq g stencil d_coeff c m (h t) b
    (fun k ↦ h t k • v t k) (v t) i (deriv (fun τ ↦ h τ i) t)
    (deriv (fun τ ↦ h τ i • v τ i) t) (fun _ ↦ rfl) hm_mass hm_mom htad

end LocalEntropyInequality

/-! ### 4. Global Semi-Discrete Entropy Inequality -/

section GlobalEntropyInequality

variable {ι : Type*} {d : ℕ}

/-- **Corollary `cor:entropy-swe` (abstract global inequality, `L654–665`)**: summing
`local_semidiscrete_entropy_deriv_ineq` over `S` under $\alpha_{ij}^b = 1$, boundary/skew
flux balance $\mathbf{c}_{ij} = -\mathbf{c}_{ji} \lor u_i = u_j$, discrete divergence-free
weights $\sum_{j \in \mathcal{N}_i} \mathbf{c}_{ij} = 0$, and the Gauss–Green identity
yields $\sum_{i \in S} m_i \frac{\mathrm{d}\eta_i}{\mathrm{d}t} + \mathrm{boundaryTerm} \le 0$.
-/
theorem global_semidiscrete_entropy_ineq [DecidableEq ι] (g : ℝ) (S : Finset ι)
    (stencil : ι → Finset ι)
    (hstencil_sub : ∀ i ∈ S, stencil i ⊆ S)
    (hstencil_symm : ∀ i ∈ S, ∀ j ∈ S, j ∈ stencil i ↔ i ∈ stencil j)
    (d_coeff : ι → ι → ℝ) (hd_symm : ∀ i ∈ S, ∀ j ∈ S, d_coeff i j = d_coeff j i)
    (c : ι → ι → Euc[d]) (m : ι → ℝ)
    (h : ℝ → ι → ℝ) (v : ℝ → ι → Euc[d]) (b : ι → ℝ) (t : ℝ)
    (hh_diff : ∀ i ∈ S, DifferentiableAt ℝ (fun τ ↦ h τ i) t)
    (hv_diff : ∀ i ∈ S, DifferentiableAt ℝ (fun τ ↦ v τ i) t)
    (hm_mass : ∀ i ∈ S, m i * deriv (fun τ ↦ h τ i) t =
      lowOrderMassRhs stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) i)
    (hm_mom : ∀ i ∈ S, m i • deriv (fun τ ↦ h τ i • v τ i) t =
      lowOrderMomRhs g stencil d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i)
    (htad : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff i j / 2) *
          tadmorEntropyP g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j ≤
        tadmorEntropyQ g d_coeff c (h t) b (fun k ↦ h t k • v t k) (v t) i j)
    (hα_one : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      bathymetryLimiter d_coeff c (h t) b (fun k ↦ h t k • v t k) i j = 1)
    (hbc : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      c i j = -c j i ∨ (h t i = h t j ∧ v t i = v t j))
    (hc_sum : ∀ i ∈ S, ∑ j ∈ stencil i, c i j = 0)
    (boundaryTerm : ℝ)
    (hGG : ∑ i ∈ S, ∑ j ∈ stencil i, ⟪sweEntropyFlux g (h t j) (v t j) (b j), c i j⟫ =
      boundaryTerm) :
    ∑ i ∈ S, m i * deriv (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t +
        boundaryTerm ≤ 0 := by
  let hv_t : ι → Euc[d] := fun k ↦ h t k • v t k
  let G : ι → ι → ℝ := fun i j ↦ lowOrderEntropyFlux g d_coeff c (h t) b hv_t (v t) i j
  let q : ι → Euc[d] := fun k ↦ sweEntropyFlux g (h t k) (v t k) (b k)
  have hloc : ∀ i ∈ S, m i * deriv (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t ≤
      ∑ j ∈ (stencil i).erase i, (G i j - ⟪q j - q i, c i j⟫) := fun i hi ↦ by
    have hineq := (local_semidiscrete_entropy_deriv_ineq g stencil d_coeff c m h v b i t
      (hh_diff i hi) (hv_diff i hi) (hm_mass i hi) (hm_mom i hi) (htad i hi)).2
    exact hineq.trans_eq (Finset.sum_congr rfl fun j hj ↦ by
      rw [lowOrderEntropyConsistencyErr_eq_zero_of_alpha_one g d_coeff c (h t) b hv_t
        (hα_one i hi j hj), add_zero])
  have hsum_loc : ∑ i ∈ S, m i * deriv (fun τ ↦ sweEntropy g (h τ i) (h τ i • v τ i) (b i)) t ≤
      (∑ i ∈ S, ∑ j ∈ (stencil i).erase i, G i j) -
        ∑ i ∈ S, ∑ j ∈ (stencil i).erase i, ⟪q j - q i, c i j⟫ := by
    have h1 := Finset.sum_le_sum hloc
    simp_rw [Finset.sum_sub_distrib] at h1; exact h1
  have hG_zero : ∑ i ∈ S, ∑ j ∈ (stencil i).erase i, G i j = 0 := by
    let F : ι → ι → ℝ := fun i j ↦ if j ∈ (stencil i).erase i then G i j else 0
    have hrewrite : ∑ i ∈ S, ∑ j ∈ (stencil i).erase i, G i j = ∑ i ∈ S, ∑ j ∈ S, F i j := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext j
        exact ⟨fun hj ↦ Finset.mem_filter.mpr
          ⟨hstencil_sub i hi (Finset.mem_of_mem_erase hj), hj⟩,
          fun hj ↦ (Finset.mem_filter.mp hj).2⟩) fun _ _ ↦ rfl
    have hpair : ∀ i ∈ S, ∀ j ∈ S, F i j + F j i = 0 := fun i hi j hj ↦ by
      have heqv : j ∈ (stencil i).erase i ↔ i ∈ (stencil j).erase j := by
        simp only [Finset.mem_erase, ne_comm, hstencil_symm i hi j hj]
      by_cases hij : j ∈ (stencil i).erase i
      · have hji : i ∈ (stencil j).erase j := heqv.mp hij
        dsimp only [F, G]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, ite_eq_left_iff.mpr fun h ↦ absurd hji h]
        rcases hbc i hi j hij with hc_skew | ⟨hh_eq, hv_eq⟩
        · rw [lowOrderEntropyFlux_skew g (h t) b hv_t (v t) (hd_symm i hi j hj) hc_skew,
            neg_add_cancel]
        · exact lowOrderEntropyFlux_add_eq_zero_of_eq g d_coeff c (h t) b hv_t (v t)
            (hd_symm i hi j hj) hh_eq hv_eq (by simp [hv_t, hh_eq, hv_eq])
      · have hji : i ∉ (stencil j).erase j := fun hmem ↦ hij (heqv.mpr hmem)
        dsimp only [F]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_right_iff.mpr fun h ↦ absurd h hji, add_zero]
    have h2 : (∑ i ∈ S, ∑ j ∈ S, F i j) + ∑ i ∈ S, ∑ j ∈ S, F i j = 0 := by
      nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j hj ↦ hpair i hi j hj
    rw [hrewrite]; linarith
  have hflux_eq : ∑ i ∈ S, ∑ j ∈ (stencil i).erase i, ⟪q j - q i, c i j⟫ = boundaryTerm := by
    rw [← hGG]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have herase : ∑ j ∈ (stencil i).erase i, ⟪q j - q i, c i j⟫ =
        ∑ j ∈ stencil i, ⟪q j - q i, c i j⟫ := by
      by_cases hii : i ∈ stencil i
      · rw [← Finset.add_sum_erase (stencil i) (fun j ↦ ⟪q j - q i, c i j⟫) hii]; simp
      · rw [Finset.erase_eq_of_notMem hii]
    rw [herase]
    simp_rw [inner_sub_left, Finset.sum_sub_distrib, ← inner_sum, hc_sum i hi, inner_zero_right,
      sub_zero]
    rfl
  linarith

end GlobalEntropyInequality

/-! ### 5. Concrete `ConformingMesh` $P_1$ Nodal Instantiation -/

section ConcreteP1Entropy

open FiniteElement

variable {d : ℕ}

private lemma const_one_mem_polyFunSubmodule (d : ℕ) :
    (fun _ : Euc[d] ↦ (1 : ℝ)) ∈ Module.polyFunSubmodule Euc[d] 1 := by
  let e := (Module.finBasis ℝ Euc[d]).equivFun
  refine (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr ⟨1, ?_, fun _ ↦ by simp⟩
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]
  exact Nat.zero_le 1

private lemma conformingFE_sum_apply {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ qConst : ℝ} {hmesh : IsConformingMesh Ω mesh σ qConst}
    {V : Submodule ℝ (Euc[d] → ℝ)} {ι : Type*} (s : Finset ι)
    (f : ι → ConformingFE hmesh V) (x : Euc[d]) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a + ∑ i ∈ s, f i) x = _
    rw [← ih]
    rfl

/-- Canonical nodal stencil on a simplicial mesh `mesh`: vertices `R` sharing at least one
simplex `T ∈ mesh` with `P`. -/
def p1NodalStencil (mesh : Finset MeshSimplex[d]) (P : Euc[d]) : Finset Euc[d] :=
  @Finset.filter _
    (fun R ↦ ∃ T ∈ mesh, P ∈ Set.range T.points ∧ R ∈ Set.range T.points)
    (Classical.decPred _) (meshVertices mesh)

@[grind =]
theorem mem_p1NodalStencil_iff {mesh : Finset MeshSimplex[d]} {P R : Euc[d]} :
    R ∈ p1NodalStencil mesh P ↔
      R ∈ meshVertices mesh ∧ ∃ T ∈ mesh, P ∈ Set.range T.points ∧ R ∈ Set.range T.points := by
  classical
  unfold p1NodalStencil
  simp only [Finset.mem_filter]

theorem p1NodalStencil_subset (mesh : Finset MeshSimplex[d]) (P : Euc[d]) :
    p1NodalStencil mesh P ⊆ meshVertices mesh := fun _ hR ↦
  (mem_p1NodalStencil_iff.mp hR).1

theorem p1NodalStencil_symm (mesh : Finset MeshSimplex[d]) {P R : Euc[d]}
    (hP : P ∈ meshVertices mesh) (hR : R ∈ meshVertices mesh) :
    R ∈ p1NodalStencil mesh P ↔ P ∈ p1NodalStencil mesh R := by
  simp only [mem_p1NodalStencil_iff, hR, hP, true_and]
  exact exists_congr fun T ↦ and_congr_right fun _ ↦ and_comm

/-- Piecewise-constant outward unit normal vector field supported on the open boundary facets of
`mesh`. -/
def boundaryOutwardNormal (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d])
    (x : Euc[d]) : Euc[d] :=
  ∑ p ∈ boundaryMeshFacets Ω mesh,
    (openSimplexFace p.1 p.2).indicator (fun _ ↦ simplexOutwardNormal p.1 p.2) x

@[grind =]
theorem boundaryOutwardNormal_apply (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d])
    (x : Euc[d]) :
    boundaryOutwardNormal Ω mesh x =
      ∑ p ∈ boundaryMeshFacets Ω mesh,
        (openSimplexFace p.1 p.2).indicator (fun _ ↦ simplexOutwardNormal p.1 p.2) x := by
  unfold boundaryOutwardNormal; rfl

private lemma measurableSet_openSimplexFace (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    MeasurableSet (openSimplexFace T i) := by
  have heq : openSimplexFace T i =
      {x | barycentricCoord T i x = 0} ∩
        ⋂ j : {j : Fin (d + 1) // j ≠ i}, {x | 0 < barycentricCoord T j.1 x} := by
    ext x; simp [openSimplexFace_def]
  rw [heq]
  exact (isClosed_eq (barycentricCoord T i).continuous_of_finiteDimensional
    continuous_const).measurableSet.inter (MeasurableSet.iInter fun j ↦
      (isOpen_lt continuous_const
        (barycentricCoord T j.1).continuous_of_finiteDimensional).measurableSet)

theorem measurable_boundaryOutwardNormal (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) :
    Measurable (boundaryOutwardNormal Ω mesh) := by
  have heq : boundaryOutwardNormal Ω mesh = fun x ↦
      ∑ p ∈ boundaryMeshFacets Ω mesh,
        (openSimplexFace p.1 p.2).indicator (fun _ ↦ simplexOutwardNormal p.1 p.2) x :=
    funext (boundaryOutwardNormal_apply Ω mesh)
  rw [heq]
  exact Finset.measurable_sum _ fun p _ ↦
    measurable_const.indicator (measurableSet_openSimplexFace p.1 p.2)

private def p1OneSub (Ω : Set Euc[d]) (mesh : Finset MeshSimplex[d]) :
    lagrangeSimplexSubmodule Ω mesh 1 :=
  ⟨fun _ ↦ 1, continuousOn_const, fun _ _ ↦ ⟨fun _ ↦ 1, const_one_mem_polyFunSubmodule d,
    fun _ _ ↦ rfl⟩⟩

private lemma p1OneFE_eq_sum_p1NodalHat {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst)
    (htri : IsTriangulationSimplicialComplex Ω mesh) :
    toConformingScalarFE hmesh (p1OneSub Ω mesh) =
      ∑ P ∈ meshVertices mesh, p1NodalHat hmesh htri P := by
  refine (eq_sum_p1NodalHat hmesh htri _).trans (Finset.sum_congr rfl fun P hP ↦ ?_)
  have hval : toConformingScalarFE hmesh (p1OneSub Ω mesh) P = 1 :=
    toConformingScalarFE_apply_of_mem_closure hmesh (p1OneSub Ω mesh)
      (meshVertices_subset_closure hmesh hP)
  rw [hval, one_smul]

/-- Partition of unity for the $P_1$ nodal hat functions on `closure Ω`. -/
theorem sum_p1NodalHat_eq_one {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ qConst) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {x : Euc[d]} (hx : x ∈ closure Ω) :
    ∑ P ∈ meshVertices mesh, p1NodalHat hmesh htri P x = 1 := by
  rw [← conformingFE_sum_apply, ← p1OneFE_eq_sum_p1NodalHat hmesh htri]
  exact toConformingScalarFE_apply_of_mem_closure hmesh (p1OneSub Ω mesh) hx

/-- Nonnegativity of every $P_1$ nodal hat function everywhere on `ℝ^d`. -/
theorem p1NodalHat_nonneg {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ qConst) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (P x : Euc[d]) : 0 ≤ p1NodalHat hmesh htri P x := by
  by_cases hx : x ∈ closure Ω
  · obtain ⟨T, hT, hxT⟩ := Set.mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
    rw [p1NodalHat_apply, nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT P x hxT]
    split_ifs with hP
    · exact (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hxT hP.choose
    · exact le_rfl
  · rw [(p1NodalHat hmesh htri P).apply_eq_zero_of_notMem_closure hx]

/-- Differentiation under the integral sign for nodal $P_1$ finite element functions:
$\frac{\mathrm{d}}{\mathrm{d}t}\int_\Omega \sum_{P} \eta_P(t)\,\varphi_P(x)\,\mathrm{d}x =
\sum_P m_P \frac{\mathrm{d}\eta_P}{\mathrm{d}t}$. -/
theorem p1Nodal_deriv_integral_eq {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ qConst) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (η : ℝ → Euc[d] → ℝ) (t : ℝ)
    (hη_diff : ∀ P ∈ meshVertices mesh, DifferentiableAt ℝ (fun τ ↦ η τ P) t) :
    deriv (fun τ ↦ ∫ x in Ω, ∑ P ∈ meshVertices mesh, η τ P * p1NodalHat hmesh htri P x) t =
      ∑ P ∈ meshVertices mesh,
        (∫ x in Ω, p1NodalHat hmesh htri P x) * deriv (fun τ ↦ η τ P) t := by
  have _ : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  have hint_φ : ∀ P ∈ meshVertices mesh,
      IntegrableOn (p1NodalHat hmesh htri P : Euc[d] → ℝ) Ω volume := fun P _ ↦
    (memLp_lagrange_value hmesh (ConformingFE.toSubmoduleLM (p1NodalHat hmesh htri P))).integrable
      one_le_two
  have hint_fun : (fun τ ↦ ∫ x in Ω, ∑ P ∈ meshVertices mesh, η τ P * p1NodalHat hmesh htri P x) =
      fun τ ↦ ∑ P ∈ meshVertices mesh, (∫ x in Ω, p1NodalHat hmesh htri P x) * η τ P := by
    funext τ
    rw [integral_finsetSum (meshVertices mesh) fun P hP ↦ (hint_φ P hP).const_mul (η τ P)]
    exact Finset.sum_congr rfl fun P _ ↦ by rw [integral_const_mul, mul_comm]
  rw [hint_fun]
  exact (HasDerivAt.fun_sum fun P hP ↦
    (hη_diff P hP).hasDerivAt.const_mul (∫ x in Ω, p1NodalHat hmesh htri P x)).deriv

variable [NeZero d]

private lemma scalarFE_grad_ae_piecewiseGrad {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst) {k : ℕ}
    (u : ConformingScalarFE hmesh k) :
    u.grad =ᵐ[volume.restrict Ω] piecewiseGrad (ConformingFE.toSubmoduleLM u) :=
  (gradient_scalarFEToW1p_ae hmesh u).symm.trans
    (gradient_lagrangeToW1p_ae hmesh (ConformingFE.toSubmoduleLM u))

private lemma frontier_hausdorff_lt_top {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst) :
    μHE[d - 1] (frontier Ω) < ⊤ := by
  have hcov : frontier Ω = ⋃ p ∈ boundaryMeshFacets Ω mesh, simplexFace p.1 p.2 := by
    ext x; rw [hmesh.frontier_eq]
    simp only [Set.mem_iUnion, Prod.exists, mem_boundaryMeshFacets_iff]
    exact ⟨fun ⟨T, hT, i, hsub, hx⟩ ↦ ⟨T, i, ⟨hT, hsub⟩, hx⟩,
      fun ⟨T, i, ⟨hT, hsub⟩, hx⟩ ↦ ⟨T, hT, i, hsub, hx⟩⟩
  rw [hcov]
  exact lt_of_le_of_lt (measure_biUnion_finset_le _ _)
    (ENNReal.sum_lt_top.mpr fun p _ ↦ euclideanHausdorffMeasure_simplexFace_lt_top p.1 p.2)

private lemma integrableOn_frontier_inner_normal {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst)
    {F : Euc[d] → Euc[d]} (hF : ContinuousOn F (closure Ω)) :
    IntegrableOn (fun x ↦ ⟪F x, boundaryOutwardNormal Ω mesh x⟫) (frontier Ω) μHE[d - 1] := by
  have _ : IsFiniteMeasure ((μHE[d - 1]).restrict (frontier Ω)) :=
    ⟨by simp [frontier_hausdorff_lt_top hmesh]⟩
  have hfr_comp : IsCompact (frontier Ω) :=
    hmesh.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hF_fr : ContinuousOn F (frontier Ω) := hF.mono frontier_subset_closure
  obtain ⟨M, hM⟩ := hfr_comp.exists_bound_of_continuousOn hF_fr
  have hmeas_F : AEStronglyMeasurable F ((μHE[d - 1]).restrict (frontier Ω)) :=
    hF_fr.aestronglyMeasurable isClosed_frontier.measurableSet
  refine (memLp_top_of_bound
    (hmeas_F.inner (measurable_boundaryOutwardNormal Ω mesh).aestronglyMeasurable)
    (max M 0 * (boundaryMeshFacets Ω mesh).card)
    ((ae_restrict_iff' isClosed_frontier.measurableSet).mpr (.of_forall fun x hx ↦ ?_))
    ).integrable le_top
  have hnorm_n : ‖boundaryOutwardNormal Ω mesh x‖ ≤ (boundaryMeshFacets Ω mesh).card := by
    rw [boundaryOutwardNormal_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ boundaryMeshFacets Ω mesh,
        ‖(openSimplexFace p.1 p.2).indicator (fun _ ↦ simplexOutwardNormal p.1 p.2) x‖ ≤ 1 :=
      fun p _ ↦ by
        by_cases ho : x ∈ openSimplexFace p.1 p.2
        · rw [Set.indicator_of_mem ho, norm_simplexOutwardNormal]
        · rw [Set.indicator_of_notMem ho, norm_zero]; exact zero_le_one
    exact (Finset.sum_le_sum hterm).trans (by simp)
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul ((hM x hx).trans (le_max_left M 0)) hnorm_n (norm_nonneg _) (le_max_right M 0))

/-- On every boundary facet `p ∈ boundaryMeshFacets Ω mesh`, `boundaryOutwardNormal Ω mesh`
agrees `μHE[d - 1]`-a.e. with `simplexOutwardNormal p.1 p.2`. -/
theorem boundaryOutwardNormal_ae_eq_on_simplexFace {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst)
    {p₀ : MeshSimplex[d] × Fin (d + 1)} (hp₀ : p₀ ∈ boundaryMeshFacets Ω mesh) :
    boundaryOutwardNormal Ω mesh =ᵐ[(μHE[d - 1]).restrict (simplexFace p₀.1 p₀.2)]
      fun _ ↦ simplexOutwardNormal p₀.1 p₀.2 := by
  classical
  have hdiff_null : (μHE[d - 1]).restrict (simplexFace p₀.1 p₀.2)
      (simplexFace p₀.1 p₀.2 \ openSimplexFace p₀.1 p₀.2) = 0 := by
    rw [Measure.restrict_apply₀ ((measurableSet_simplexFace p₀.1 p₀.2).diff
      (measurableSet_openSimplexFace p₀.1 p₀.2)).nullMeasurableSet]
    exact measure_mono_null Set.inter_subset_left
      (euclideanHausdorffMeasure_simplexFace_diff_openSimplexFace_eq_zero p₀.1 p₀.2)
  have hinter_null : ∀ p ∈ (boundaryMeshFacets Ω mesh).erase p₀,
      (μHE[d - 1]).restrict (simplexFace p₀.1 p₀.2)
        (simplexFace p₀.1 p₀.2 ∩ simplexFace p.1 p.2) = 0 := fun p hp ↦ by
    rw [Measure.restrict_apply₀ ((measurableSet_simplexFace p₀.1 p₀.2).inter
      (measurableSet_simplexFace p.1 p.2)).nullMeasurableSet]
    exact measure_mono_null Set.inter_subset_left (hmesh.aeDisjoint_boundaryMeshFacets hp₀
      (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp).symm)
  have hbad_null : (μHE[d - 1]).restrict (simplexFace p₀.1 p₀.2)
      ((simplexFace p₀.1 p₀.2 \ openSimplexFace p₀.1 p₀.2) ∪
        ⋃ p ∈ (boundaryMeshFacets Ω mesh).erase p₀,
          (simplexFace p₀.1 p₀.2 ∩ simplexFace p.1 p.2)) = 0 :=
    measure_union_null hdiff_null
      ((measure_biUnion_null_iff ((boundaryMeshFacets Ω mesh).erase p₀).countable_toSet).mpr
        hinter_null)
  filter_upwards [ae_restrict_mem (measurableSet_simplexFace p₀.1 p₀.2),
    compl_mem_ae_iff.mpr hbad_null] with x hx_face hx_good
  have hx_open : x ∈ openSimplexFace p₀.1 p₀.2 := by
    by_contra hnot; exact hx_good (Set.mem_union_left _ ⟨hx_face, hnot⟩)
  rw [boundaryOutwardNormal_apply, Finset.sum_eq_single p₀]
  · exact Set.indicator_of_mem hx_open _
  · intro p hp hne
    have hnot_open : x ∉ openSimplexFace p.1 p.2 := fun ho ↦ hx_good <| Set.mem_union_right _ <|
      Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, hp⟩) ⟨hx_face,
        ⟨(mem_closedInterior_iff_barycentricCoord_nonneg p.1 x).mpr
          fun j ↦ if hj : j = p.2 then hj ▸ ho.1.ge else (ho.2 j hj).le, ho.1⟩⟩
    exact Set.indicator_of_notMem hnot_open _
  · intro hn; exact (hn hp₀).elim

/-- The piecewise gradients of all $P_1$ nodal hat functions sum to `0` a.e. on `Ω`. -/
theorem sum_p1NodalHat_grad_ae_zero {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ qConst) (htri : IsTriangulationSimplicialComplex Ω mesh) :
    (fun x ↦ ∑ P ∈ meshVertices mesh, (p1NodalHat hmesh htri P).grad x) =ᵐ[volume.restrict Ω]
      fun _ ↦ 0 := by
  let oneFE : ConformingScalarFE hmesh 1 := toConformingScalarFE hmesh (p1OneSub Ω mesh)
  have hsum_grad : ∀ x : Euc[d],
      ∑ P ∈ meshVertices mesh, (p1NodalHat hmesh htri P).grad x = oneFE.grad x := fun x ↦ by
    dsimp only [oneFE]
    rw [← ConformingFE.gradLM_apply, p1OneFE_eq_sum_p1NodalHat hmesh htri, map_sum,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun P _ ↦ ConformingFE.gradLM_apply _ x
  have hone_ae : oneFE.grad =ᵐ[volume.restrict Ω] fun _ ↦ 0 := by
    refine (scalarFE_grad_ae_piecewiseGrad hmesh oneFE).trans ?_
    rw [Measure.restrict_congr_set hmesh.ae_eq_closure, ← hmesh.iUnion_closedInterior]
    refine (ae_restrict_iff' (Finset.measurableSet_biUnion mesh fun T _ ↦
      (isClosed_closedInterior T).measurableSet)).mpr ?_
    have hcell : ∀ T ∈ mesh, ∀ᵐ x ∂volume, x ∈ T.closedInterior →
        piecewiseGrad (ConformingFE.toSubmoduleLM oneFE) x = 0 := fun T hT ↦ by
      have hae_T := hmesh.piecewiseGrad_ae_eq_on_closedInterior hT
        (ConformingFE.toSubmoduleLM oneFE)
      have hrep : localPolyRep hT (ConformingFE.toSubmoduleLM oneFE) =
          ⟨fun _ ↦ 1, const_one_mem_polyFunSubmodule d⟩ :=
        localPolyRep_eq_of_eqOn hT fun x hx ↦ toConformingScalarFE_apply_of_mem_closure hmesh
          (p1OneSub Ω mesh) (hmesh.closedInterior_subset_closure hT hx)
      rw [hrep] at hae_T
      change piecewiseGrad (ConformingFE.toSubmoduleLM oneFE) =ᵐ[volume.restrict T.closedInterior]
        gradient (fun _ : Euc[d] ↦ (1 : ℝ)) at hae_T
      rw [gradient_fun_const' (1 : ℝ)] at hae_T
      exact (ae_restrict_iff' (isClosed_closedInterior T).measurableSet).mp hae_T
    filter_upwards [(ae_ball_iff mesh.countable_toSet).mpr hcell] with x hx hmem
    obtain ⟨T, hT, hxT⟩ := Set.mem_iUnion₂.mp hmem
    exact hx T hT hxT
  filter_upwards [hone_ae] with x hx
  rw [hsum_grad x, hx]

/-- Strict positivity of the lumped nodal mass $m_P = \int_\Omega \varphi_P\,\mathrm{d}x$ for
every vertex $P \in \mathrm{meshVertices}(\mathrm{mesh})$. -/
theorem p1NodalHat_integral_pos {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ qConst) (htri : IsTriangulationSimplicialComplex Ω mesh)
    {P : Euc[d]} (hP : P ∈ meshVertices mesh) :
    0 < ∫ x in Ω, p1NodalHat hmesh htri P x := by
  have _ : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  obtain ⟨T, hT, i₀, rfl⟩ := mem_meshVertices_iff.mp hP
  let φ := p1NodalHat hmesh htri (T.points i₀)
  have hint_φ : IntegrableOn (φ : Euc[d] → ℝ) Ω volume :=
    (memLp_lagrange_value hmesh (ConformingFE.toSubmoduleLM φ)).integrable one_le_two
  let x₀ := simplexBarycenter T
  have hx₀_int : x₀ ∈ interior T.closedInterior := by
    rw [interior_closedInterior_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff]
    intro i
    have hbc : 0 < barycentricCoord T i x₀ := by
      simpa [x₀, barycentricCoord_apply_simplexBarycenter] using
        (by positivity : (0 : ℝ) < ((d : ℝ) + 1)⁻¹)
    rw [barycentricCoord_apply_eq_norm_mul_sub] at hbc
    linarith [mul_pos_iff_of_pos_left (norm_pos_iff.mpr (affineGrad_barycentricCoord_ne_zero T i))
      |>.mp hbc]
  let ε : ℝ := ((d : ℝ) + 1)⁻¹ / 2
  have hε_pos : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁, hball_int⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀_int)
  have hnhds_val : ∀ᶠ x in nhds x₀, ε ≤ barycentricCoord T i₀ x := by
    have hlt : ε < barycentricCoord T i₀ x₀ := by
      rw [show barycentricCoord T i₀ x₀ = ((d : ℝ) + 1)⁻¹ by simp [x₀]]
      dsimp only [ε]; linarith [show (0 : ℝ) < ((d : ℝ) + 1)⁻¹ by positivity]
    exact ((barycentricCoord T i₀).continuous_of_finiteDimensional.continuousAt.eventually
      (Ioi_mem_nhds hlt)).mono fun _ h ↦ h.le
  obtain ⟨δ₂, hδ₂, hball_val⟩ := Metric.mem_nhds_iff.mp hnhds_val
  let B := Metric.ball x₀ (min δ₁ δ₂)
  have hB_sub_T : B ⊆ interior T.closedInterior :=
    (Metric.ball_subset_ball (min_le_left δ₁ δ₂)).trans hball_int
  have hB_sub_Ω : B ⊆ Ω := hB_sub_T.trans (hmesh.interior_subset hT)
  have hB_val : ∀ x ∈ B, ε ≤ φ x := fun x hxB ↦ by
    have hPr : T.points i₀ ∈ Set.range T.points := ⟨i₀, rfl⟩
    dsimp only [φ]
    rw [p1NodalHat_apply, nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT _ x
      (interior_subset (hB_sub_T hxB)), dite_eq_left_of_eq_true (eq_true hPr),
      T.independent.injective hPr.choose_spec]
    exact hball_val (Metric.ball_subset_ball (min_le_right δ₁ δ₂) hxB)
  have hB_fin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (lt_min hδ₁ hδ₂)).ne' hB_fin.ne
  have hmono_B : ε * volume.real B ≤ ∫ x in B, φ x :=
    (by rw [setIntegral_const, smul_eq_mul, mul_comm] : ε * volume.real B = ∫ _ in B, ε).trans_le
      (setIntegral_mono_on (integrableOn_const hB_fin.ne) (hint_φ.mono_set hB_sub_Ω)
        Metric.isOpen_ball.measurableSet hB_val)
  have hmono_Ω : ∫ x in B, φ x ≤ ∫ x in Ω, φ x := setIntegral_mono_set hint_φ
    (.of_forall fun x ↦ p1NodalHat_nonneg hmesh htri _ x) (.of_forall fun _ hx ↦ hB_sub_Ω hx)
  exact lt_of_lt_of_le (mul_pos hε_pos hB_pos) (hmono_B.trans hmono_Ω)

private lemma integrableOn_p1NodalHat_smul_grad {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst)
    (htri : IsTriangulationSimplicialComplex Ω mesh) (P R : Euc[d]) :
    IntegrableOn (fun x ↦ p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
      Ω volume := by
  have _ : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  let φP := p1NodalHat hmesh htri P
  let φR := p1NodalHat hmesh htri R
  have hgrad_int : IntegrableOn φR.grad Ω volume :=
    ((memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM φR)).integrable
      one_le_two).congr (scalarFE_grad_ae_piecewiseGrad hmesh φR).symm
  obtain ⟨M, hM⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn φP.continuousOn_closure
  have hmeas_P : AEStronglyMeasurable (φP : Euc[d] → ℝ) (volume.restrict Ω) :=
    (φP.continuousOn_closure.mono subset_closure).aestronglyMeasurable hmesh.isOpen.measurableSet
  refine (hgrad_int.norm.const_mul M).mono' (hmeas_P.smul hgrad_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hmesh.isOpen.measurableSet] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM x (subset_closure hx)) (norm_nonneg _)

/-- Discrete divergence-free property of the $P_1$ nodal gradient matrix:
$\sum_{R \in \mathrm{meshVertices}(\mathrm{mesh})} \mathbf{c}_{PR} = 0$. -/
theorem p1Nodal_c_sum_eq_zero {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ qConst) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (P : Euc[d]) :
    ∑ R ∈ meshVertices mesh,
      ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x = 0 := by
  rw [← integral_finsetSum (meshVertices mesh) fun R _ ↦
    integrableOn_p1NodalHat_smul_grad hmesh htri P R]
  have hae_zero : (fun x ↦ ∑ R ∈ meshVertices mesh,
        p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x) =ᵐ[volume.restrict Ω]
      fun _ ↦ 0 := by
    filter_upwards [sum_p1NodalHat_grad_ae_zero hmesh htri] with x hx
    simp_rw [← Finset.smul_sum]; rw [hx, smul_zero]
  rw [integral_congr_ae hae_zero, integral_zero]

/-- Vanishing of $\mathbf{c}_{PR}$ outside `p1NodalStencil mesh P`. -/
theorem p1Nodal_c_eq_zero_of_notMem_p1NodalStencil {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst)
    (htri : IsTriangulationSimplicialComplex Ω mesh) {P R : Euc[d]}
    (hR : R ∈ meshVertices mesh) (hnot : R ∉ p1NodalStencil mesh P) :
    ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x = 0 := by
  rw [hmesh.setIntegral_eq_sum_closedInterior (integrableOn_p1NodalHat_smul_grad hmesh htri P R)]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  by_cases hPT : P ∈ Set.range T.points
  · have hRT : R ∉ Set.range T.points :=
      fun h ↦ hnot (mem_p1NodalStencil_iff.mpr ⟨hR, T, hT, hPT, h⟩)
    have hgrad_ae : (p1NodalHat hmesh htri R).grad =ᵐ[volume.restrict T.closedInterior]
        fun _ ↦ 0 := by
      have h1 := scalarFE_grad_ae_piecewiseGrad hmesh (p1NodalHat hmesh htri R)
      rw [Measure.restrict_congr_set hmesh.ae_eq_closure] at h1
      have h1' : (p1NodalHat hmesh htri R).grad =ᵐ[volume.restrict T.closedInterior]
          piecewiseGrad (ConformingFE.toSubmoduleLM (p1NodalHat hmesh htri R)) :=
        ae_mono (Measure.restrict_mono (hmesh.closedInterior_subset_closure hT) le_rfl) h1
      have h2 := hmesh.piecewiseGrad_ae_eq_on_closedInterior hT
        (ConformingFE.toSubmoduleLM (p1NodalHat hmesh htri R))
      have hrep : localPolyRep hT (ConformingFE.toSubmoduleLM (p1NodalHat hmesh htri R)) = 0 :=
        localPolyRep_eq_of_eqOn hT fun x hx ↦ by
          change p1NodalHat hmesh htri R x = (0 : Euc[d] → ℝ) x
          rw [p1NodalHat_apply, nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT R x hx,
            dite_eq_right_of_eq_false (eq_false hRT)]; rfl
      rw [hrep] at h2
      change piecewiseGrad (ConformingFE.toSubmoduleLM (p1NodalHat hmesh htri R))
        =ᵐ[volume.restrict T.closedInterior] gradient (fun _ : Euc[d] ↦ (0 : ℝ)) at h2
      rw [gradient_fun_const' (0 : ℝ)] at h2
      exact h1'.trans h2
    have hae_T : (fun x ↦ p1NodalHat hmesh htri P x •
        (p1NodalHat hmesh htri R).grad x) =ᵐ[volume.restrict T.closedInterior] fun _ ↦ 0 := by
      filter_upwards [hgrad_ae] with x hx; rw [hx, smul_zero]
    rw [integral_congr_ae hae_T, integral_zero]
  · have hzero : Set.EqOn (fun x ↦ p1NodalHat hmesh htri P x •
        (p1NodalHat hmesh htri R).grad x) (fun _ ↦ 0) T.closedInterior := fun x hx ↦ by
      have hP0 : p1NodalHat hmesh htri P x = 0 := by
        rw [p1NodalHat_apply, nodalP1Basis_simplicialComplexOfMesh_eq_on_simplex htri hT P x hx,
          dite_eq_right_of_eq_false (eq_false hPT)]
      simp [hP0]
    rw [setIntegral_congr_fun (isClosed_closedInterior T).measurableSet hzero, integral_zero]

/-- **Conforming Finite Element Gauss–Green Identity**: for any scalar finite element
`u : ConformingScalarFE hmesh k` and constant vector `w : Euc[d]`,
$\int_\Omega \mathbf{w} \cdot \nabla_h u\,\mathrm{d}x =
\sum_{(T,i) \in \mathrm{boundaryMeshFacets}} \int_{F_{T,i}} (u \mathbf{w}) \cdot
\mathbf{n}_{T,i}\,\mathrm{d}s =
\int_{\partial\Omega} (u \mathbf{w}) \cdot \mathbf{n}\,\mathrm{d}s$. -/
theorem conformingScalarFE_gaussGreen_const {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ qConst : ℝ} (hmesh : IsConformingMesh Ω mesh σ qConst) {k : ℕ}
    (u : ConformingScalarFE hmesh k) (w : Euc[d]) :
    ∫ x in Ω, ⟪w, u.grad x⟫ =
        ∑ p ∈ boundaryMeshFacets Ω mesh,
          ∫ x in simplexFace p.1 p.2, ⟪u x • w, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1] ∧
      ∫ x in Ω, ⟪w, u.grad x⟫ =
        ∫ x in frontier Ω, ⟪u x • w, boundaryOutwardNormal Ω mesh x⟫ ∂μHE[d - 1] := by
  have _ : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  have hint_piece : IntegrableOn (fun x ↦ ⟪w, piecewiseGrad (ConformingFE.toSubmoduleLM u) x⟫)
      Ω volume :=
    ((memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM u)).integrable one_le_two).const_inner
      w
  have hrewrite_Ω : ∫ x in Ω, ⟪w, u.grad x⟫ =
      ∫ x in Ω, ⟪w, piecewiseGrad (ConformingFE.toSubmoduleLM u) x⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [scalarFE_grad_ae_piecewiseGrad hmesh u] with x hx; rw [hx]
  have hcell : ∀ T ∈ mesh,
      ∫ x in T.closedInterior, ⟪w, piecewiseGrad (ConformingFE.toSubmoduleLM u) x⟫ =
        ∑ i : Fin (d + 1), ∫ x in simplexFace T i,
          ⟪u x • w, simplexOutwardNormal T i⟫ ∂μHE[d - 1] := fun T hT ↦ by
    let p : Euc[d] → ℝ := localPolyRep hT (ConformingFE.toSubmoduleLM u)
    have hp_c1 : ContDiff ℝ 1 p := (analyticOnNhd_of_mem_polyFunSubmodule
      (localPolyRep hT (ConformingFE.toSubmoduleLM u)).2).contDiff.of_le le_top
    have hae_T : (fun x ↦ ⟪w, piecewiseGrad (ConformingFE.toSubmoduleLM u) x⟫)
        =ᵐ[volume.restrict T.closedInterior] fun x ↦ fderiv ℝ p x w := by
      filter_upwards [hmesh.piecewiseGrad_ae_eq_on_closedInterior hT
        (ConformingFE.toSubmoduleLM u)] with x hx; rw [hx, real_inner_comm, inner_gradient_left]
    rw [integral_congr_ae hae_T, setIntegral_simplex_closedInterior_fderiv_apply T hp_c1 w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_simplexFace T i) fun x hx ↦ ?_
    dsimp only [p]
    rw [real_inner_smul_left, ← eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM u) hx.1]
    exact mul_comm _ _
  have hF_cont : ContinuousOn (fun x ↦ u x • w) (closure Ω) :=
    u.continuousOn_closure.smul continuousOn_const
  have hfacet_sum : ∫ x in Ω, ⟪w, u.grad x⟫ =
      ∑ p ∈ boundaryMeshFacets Ω mesh,
        ∫ x in simplexFace p.1 p.2, ⟪u x • w, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1] := by
    rw [hrewrite_Ω, hmesh.setIntegral_eq_sum_closedInterior hint_piece,
      Finset.sum_congr rfl hcell, sum_mesh_facets_eq_boundary_add_interior Ω mesh (fun p ↦
        ∫ x in simplexFace p.1 p.2, ⟪u x • w, simplexOutwardNormal p.1 p.2⟫ ∂μHE[d - 1]),
      hmesh.sum_interiorMeshFacets_inner_normal_eq_zero hF_cont, add_zero]
  refine ⟨hfacet_sum, ?_⟩
  rw [hfacet_sum, hmesh.setIntegral_frontier_eq_sum_boundaryMeshFacets
    (integrableOn_frontier_inner_normal hmesh hF_cont)]
  refine Finset.sum_congr rfl fun p hp ↦ integral_congr_ae ?_
  filter_upwards [boundaryOutwardNormal_ae_eq_on_simplexFace hmesh hp] with x hx; rw [hx]

/-- **Corollary `cor:entropy-swe` (concrete $P_1$ conforming mesh instantiation, `L654–665`)**:
on any conforming simplicial mesh `IsConformingMesh Ω mesh σ qConst` equipped with
`IsTriangulationSimplicialComplex Ω mesh`, with nodal mass
$m_P = \int_\Omega \varphi_P\,\mathrm{d}x > 0$ and nodal gradient matrix
$\mathbf{c}_{PR} = \int_\Omega \varphi_P \nabla_h \varphi_R\,\mathrm{d}x$, the global
semi-discrete entropy inequality
$\frac{\mathrm{d}}{\mathrm{d}t}\int_\Omega \sum_P \eta_P(t)\varphi_P(x)\,\mathrm{d}x +
\int_{\partial\Omega} (\sum_P \vec{q}_P \varphi_P) \cdot \mathbf{n}\,\mathrm{d}s \le 0$
holds. -/
theorem p1Nodal_global_semidiscrete_entropy_ineq {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ qConst : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ qConst) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (g : ℝ) (stencil : Euc[d] → Finset Euc[d])
    (hstencil_sub : ∀ P ∈ meshVertices mesh, stencil P ⊆ meshVertices mesh)
    (hstencil_symm : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh,
      R ∈ stencil P ↔ P ∈ stencil R)
    (hc_zero : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh, R ∉ stencil P →
      ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x = 0)
    (d_coeff : Euc[d] → Euc[d] → ℝ)
    (hd_symm : ∀ P ∈ meshVertices mesh, ∀ R ∈ meshVertices mesh, d_coeff P R = d_coeff R P)
    (h : ℝ → Euc[d] → ℝ) (v : ℝ → Euc[d] → Euc[d]) (b : Euc[d] → ℝ) (t : ℝ)
    (hh_diff : ∀ P ∈ meshVertices mesh, DifferentiableAt ℝ (fun τ ↦ h τ P) t)
    (hv_diff : ∀ P ∈ meshVertices mesh, DifferentiableAt ℝ (fun τ ↦ v τ P) t)
    (hm_mass : ∀ P ∈ meshVertices mesh,
      (∫ x in Ω, p1NodalHat hmesh htri P x) * deriv (fun τ ↦ h τ P) t =
        lowOrderMassRhs stencil d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) P)
    (hm_mom : ∀ P ∈ meshVertices mesh,
      (∫ x in Ω, p1NodalHat hmesh htri P x) • deriv (fun τ ↦ h τ P • v τ P) t =
        lowOrderMomRhs g stencil d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) (v t) P)
    (htad : ∀ P ∈ meshVertices mesh, ∀ R ∈ (stencil P).erase P,
      (d_coeff P R / 2) * tadmorEntropyP g d_coeff
          (fun P R ↦ ∫ x in Ω, p1NodalHat hmesh htri P x • (p1NodalHat hmesh htri R).grad x)
          (h t) b (fun k ↦ h t k • v t k) (v t) P R ≤
        tadmorEntropyQ g d_coeff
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
  let φ : Euc[d] → ConformingScalarFE hmesh 1 := fun P ↦ p1NodalHat hmesh htri P
  let m : Euc[d] → ℝ := fun P ↦ ∫ x in Ω, φ P x
  let c : Euc[d] → Euc[d] → Euc[d] := fun P R ↦ ∫ x in Ω, φ P x • (φ R).grad x
  let η : ℝ → Euc[d] → ℝ := fun τ P ↦ sweEntropy g (h τ P) (h τ P • v τ P) (b P)
  let q : Euc[d] → Euc[d] := fun P ↦ sweEntropyFlux g (h t P) (v t P) (b P)
  have hc_sum : ∀ P ∈ meshVertices mesh, ∑ R ∈ stencil P, c P R = 0 := fun P hP ↦ by
    rw [Finset.sum_subset (hstencil_sub P hP) fun R hRm hRn ↦ hc_zero P hP R hRm hRn]
    exact p1Nodal_c_sum_eq_zero hmesh htri P
  let bTerm : ℝ := ∫ x in frontier Ω,
    ⟪∑ P ∈ meshVertices mesh, φ P x • q P, boundaryOutwardNormal Ω mesh x⟫ ∂μHE[d - 1]
  have hGG : ∑ P ∈ meshVertices mesh, ∑ R ∈ stencil P, ⟪q R, c P R⟫ = bTerm := by
    have hstep1 : ∑ P ∈ meshVertices mesh, ∑ R ∈ stencil P, ⟪q R, c P R⟫ =
        ∑ P ∈ meshVertices mesh, ∑ R ∈ meshVertices mesh, ⟪q R, c P R⟫ :=
      Finset.sum_congr rfl fun P hP ↦ Finset.sum_subset (hstencil_sub P hP) fun R hRm hRn ↦ by
        dsimp only [c, φ]; rw [hc_zero P hP R hRm hRn, inner_zero_right]
    rw [hstep1, Finset.sum_comm]
    have hterm_R : ∀ R ∈ meshVertices mesh, ∑ P ∈ meshVertices mesh, ⟪q R, c P R⟫ =
        ∫ x in frontier Ω, ⟪φ R x • q R, boundaryOutwardNormal Ω mesh x⟫ ∂μHE[d - 1] :=
      fun R _ ↦ by
        have hsum_P : ∑ P ∈ meshVertices mesh, c P R = ∫ x in Ω, (φ R).grad x := by
          rw [← integral_finsetSum (meshVertices mesh) fun P _ ↦
            integrableOn_p1NodalHat_smul_grad hmesh htri P R]
          refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x hx ↦ ?_
          rw [← Finset.sum_smul, sum_p1NodalHat_eq_one hmesh htri (subset_closure hx), one_smul]
        have hgrad_int : IntegrableOn (φ R).grad Ω volume :=
          ((memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (φ R))).integrable
            one_le_two).congr (scalarFE_grad_ae_piecewiseGrad hmesh (φ R)).symm
        have hcomm : ⟪q R, ∫ x in Ω, (φ R).grad x⟫ = ∫ x in Ω, ⟪q R, (φ R).grad x⟫ := by
          simpa [innerSL_apply_apply] using ((innerSL ℝ (q R)).integral_comp_comm hgrad_int).symm
        rw [← inner_sum, hsum_P, hcomm]
        exact (conformingScalarFE_gaussGreen_const hmesh (φ R) (q R)).2
    have hfr_cont : ∀ R ∈ meshVertices mesh,
        ContinuousOn (fun x ↦ φ R x • q R) (closure Ω) := fun R _ ↦
      (φ R).continuousOn_closure.smul continuousOn_const
    rw [Finset.sum_congr rfl hterm_R, ← integral_finsetSum (meshVertices mesh) fun R hR ↦
      integrableOn_frontier_inner_normal hmesh (hfr_cont R hR)]
    exact setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ by rw [← sum_inner]
  have hη_diff : ∀ P ∈ meshVertices mesh, DifferentiableAt ℝ (fun τ ↦ η τ P) t := fun P hP ↦
    (sweEntropy_chain_rule (hh_diff P hP).hasDerivAt (hv_diff P hP).hasDerivAt).differentiableAt
  rw [p1Nodal_deriv_integral_eq hmesh htri η t hη_diff]
  exact global_semidiscrete_entropy_ineq g (meshVertices mesh) stencil hstencil_sub
    hstencil_symm d_coeff hd_symm c m h v b t hh_diff hv_diff hm_mass hm_mom htad hα_one hbc
    hc_sum bTerm hGG

end ConcreteP1Entropy

end Papers.arxiv_2207_07261

end
