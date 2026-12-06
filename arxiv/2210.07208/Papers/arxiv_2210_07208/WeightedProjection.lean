module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jannatul Ferdous Ema, Jing-Mei
   Qiu, "A Local Macroscopic Conservative (LoMaC) low rank tensor method with the discontinuous
   Galerkin method for the Vlasov dynamics", arXiv:2210.07208 (v1),
   https://arxiv.org/abs/2210.07208v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07208.NodalDG

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Discrete Weighted Inner Products and Conservative Macroscopic Projection

Formalization of Section 3.2 (items 1–2) of Guo, Ema, and Qiu (`arXiv:2210.07208v1`) under
standard Lean axioms:
- Discrete quadrature weights `\omega_x, \omega_v` (`\eqref{eq: weight}`) and the three discrete
  inner products `\langle \cdot, \cdot \rangle_v` (`\eqref{eq: inner}`),
  `\langle \cdot, \cdot \rangle_{w_M}` (`\eqref{eq: inner_prod_d}`), and phase-space weighted
  inner product (`\eqref{eq: inner_xv}`).
- Discrete macroscopic observables `(\rho, J, \kappa)` and their low-rank tensor evaluation
  (`\eqref{eq:rho_j_kappa}`).
- General Gram–Schmidt orthogonal projection `P_{\mathcal{N}}` onto
  `\mathcal{N} = \mathrm{span}\{1_v, v, v^2\}` (`\eqref{eq: proj}`) and conservative decomposition
  `f = f_1 + f_2` (`\eqref{eq: f_decom_d}`) preserving discrete mass, momentum, and kinetic
  energy on arbitrary Cartesian DG meshes with at least three velocity nodes.
- Equivalence with the explicit rank-three formula (`\eqref{eq:f1}`) on reflection-symmetric
  velocity meshes, together with a compiling counterexample on a symmetric domain `[-10, 10]`
  with `w_M(v) = \exp(-v^2 / 2)` (`erratum_eq_f1_asymmetric_grid_counterexample`) showing
  `\eqref{eq:f1}` fails to conserve mass and momentum on non-uniform asymmetric grids.
-/

public section
open scoped Polynomial
namespace Papers.arxiv_2210_07208

open Polynomial (C X eval natDegree natDegree_add_le natDegree_C_mul_le natDegree_C
  natDegree_X_le natDegree_pow_le coeff_C coeff_X coeff_add coeff_mul)

section GridAndWeights
variable {k : ℕ} (PM : PhaseMesh1D1V k)

/-- Global spatial nodal coordinate `x_{i, ig}` (`\eqref{eq: x_grid}`). -/
noncomputable def xGridVec (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  PM.xMesh.physNode k p.1 p.2
theorem xGridVec_def : xGridVec PM = fun p ↦ PM.xMesh.physNode k p.1 p.2 := by rfl
@[simp, grind =] theorem xGridVec_apply (p : Fin PM.xMesh.numCells × Fin (k + 1)) :
    xGridVec PM p = PM.xMesh.physNode k p.1 p.2 := by rfl

/-- Global velocity nodal coordinate `v_{j, jg}` (`\eqref{eq: v_grid}`). -/
noncomputable def vGridVec (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ :=
  PM.vMesh.physNode k q.1 q.2
theorem vGridVec_def : vGridVec PM = fun q ↦ PM.vMesh.physNode k q.1 q.2 := by rfl
@[simp, grind =] theorem vGridVec_apply (q : Fin PM.vMesh.numCells × Fin (k + 1)) :
    vGridVec PM q = PM.vMesh.physNode k q.1 q.2 := by rfl

/-- Constant velocity grid vector `1_v`. -/
def oneVVec (_q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ := 1
theorem oneVVec_def : oneVVec PM = fun _ ↦ 1 := by rfl
@[simp, grind =] theorem oneVVec_apply (q : Fin PM.vMesh.numCells × Fin (k + 1)) :
    oneVVec PM q = 1 := by rfl

/-- Element-wise square velocity grid vector `v^2`. -/
noncomputable def vGridSqVec (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ :=
  (vGridVec PM q) ^ 2
theorem vGridSqVec_def : vGridSqVec PM = fun q ↦ (vGridVec PM q) ^ 2 := by rfl
@[simp, grind =] theorem vGridSqVec_apply (q : Fin PM.vMesh.numCells × Fin (k + 1)) :
    vGridSqVec PM q = (vGridVec PM q) ^ 2 := by rfl

/-- Spatial quadrature weight vector `\omega_{x, i, ig} = h_{x, i} \omega_{ig}`
(`\eqref{eq: weight}`). -/
noncomputable def omegaX (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  PM.xMesh.physWeight k p.1 p.2
theorem omegaX_def : omegaX PM = fun p ↦ PM.xMesh.physWeight k p.1 p.2 := by rfl
@[simp, grind =] theorem omegaX_apply (p : Fin PM.xMesh.numCells × Fin (k + 1)) :
    omegaX PM p = PM.xMesh.physWeight k p.1 p.2 := by rfl

/-- Velocity quadrature weight vector `\omega_{v, j, jg} = h_{v, j} \omega_{jg}`
(`\eqref{eq: weight}`). -/
noncomputable def omegaV (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ :=
  PM.vMesh.physWeight k q.1 q.2
theorem omegaV_def : omegaV PM = fun q ↦ PM.vMesh.physWeight k q.1 q.2 := by rfl
@[simp, grind =] theorem omegaV_apply (q : Fin PM.vMesh.numCells × Fin (k + 1)) :
    omegaV PM q = PM.vMesh.physWeight k q.1 q.2 := by rfl

theorem omegaX_pos (p : Fin PM.xMesh.numCells × Fin (k + 1)) : 0 < omegaX PM p :=
  PM.xMesh.physWeight_pos k p.1 p.2

theorem omegaV_pos (q : Fin PM.vMesh.numCells × Fin (k + 1)) : 0 < omegaV PM q :=
  PM.vMesh.physWeight_pos k q.1 q.2

/-- Maxwellian weight function `w_M(v) = \exp(-v^2 / 2)` evaluated on `v_{grid}`. -/
noncomputable def stdMaxwellianWeightVec (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ :=
  Real.exp (-(vGridVec PM q) ^ 2 / 2)
theorem stdMaxwellianWeightVec_def :
    stdMaxwellianWeightVec PM = fun q ↦ Real.exp (-(vGridVec PM q) ^ 2 / 2) := by rfl
@[simp, grind =] theorem stdMaxwellianWeightVec_apply (q : Fin PM.vMesh.numCells × Fin (k + 1)) :
    stdMaxwellianWeightVec PM q = Real.exp (-(vGridVec PM q) ^ 2 / 2) := by rfl

theorem stdMaxwellianWeightVec_pos (q : Fin PM.vMesh.numCells × Fin (k + 1)) :
    0 < stdMaxwellianWeightVec PM q := Real.exp_pos _

/-- Unweighted discrete velocity inner product `\langle f, g \rangle_v` (`\eqref{eq: inner}`). -/
noncomputable def vInner (f g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) : ℝ :=
  ∑ q, f q * g q * omegaV PM q
theorem vInner_def : vInner PM = fun f g ↦ ∑ q, f q * g q * omegaV PM q := by rfl
@[simp, grind =] theorem vInner_apply (f g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vInner PM f g = ∑ q, f q * g q * omegaV PM q := by rfl

/-- Weighted discrete velocity inner product `\langle f, g \rangle_{w_M}`
(`\eqref{eq: inner_prod_d}`). -/
noncomputable def vWeightedInner (wM f g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) : ℝ :=
  ∑ q, f q * g q * wM q * omegaV PM q
theorem vWeightedInner_def :
    vWeightedInner PM = fun wM f g ↦ ∑ q, f q * g q * wM q * omegaV PM q := by rfl
@[simp, grind =] theorem vWeightedInner_apply
    (wM f g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM f g = ∑ q, f q * g q * wM q * omegaV PM q := by rfl

/-- Squared norm `\|f\|_{w_M}^2 = \langle f, f \rangle_{w_M}` (`\eqref{eq: inner_prod_d}`). -/
noncomputable def vWeightedNormSq (wM f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) : ℝ :=
  vWeightedInner PM wM f f
theorem vWeightedNormSq_def :
    vWeightedNormSq PM = fun wM f ↦ vWeightedInner PM wM f f := by rfl
@[simp, grind =] theorem vWeightedNormSq_apply
    (wM f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedNormSq PM wM f = ∑ q, f q * f q * wM q * omegaV PM q := by rfl

/-- Weighted norm `\|f\|_{w_M} = \sqrt{\langle f, f \rangle_{w_M}}` (`\eqref{eq: inner_prod_d}`).
-/
noncomputable def vWeightedNorm (wM f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) : ℝ :=
  Real.sqrt (vWeightedNormSq PM wM f)
theorem vWeightedNorm_def :
    vWeightedNorm PM = fun wM f ↦ Real.sqrt (vWeightedNormSq PM wM f) := by rfl
@[simp, grind =] theorem vWeightedNorm_apply (wM f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedNorm PM wM f = Real.sqrt (vWeightedNormSq PM wM f) := by rfl

/-- Phase-space weighted inner product `\langle F, G \rangle` (`\eqref{eq: inner_xv}`). -/
noncomputable def xvWeightedInner (wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)
    (F G : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) : ℝ :=
  ∑ p, ∑ q, F p q * G p q * omegaX PM p * omegaV PM q * wM q
theorem xvWeightedInner_def : xvWeightedInner PM =
    fun wM F G ↦ ∑ p, ∑ q, F p q * G p q * omegaX PM p * omegaV PM q * wM q := by rfl
@[simp, grind =] theorem xvWeightedInner_apply (wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)
    (F G : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    xvWeightedInner PM wM F G =
      ∑ p, ∑ q, F p q * G p q * omegaX PM p * omegaV PM q * wM q := by rfl

theorem vWeightedInner_comm (wM f g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM f g = vWeightedInner PM wM g f :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

theorem vWeightedInner_add_left (wM f₁ f₂ g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM (fun q ↦ f₁ q + f₂ q) g =
      vWeightedInner PM wM f₁ g + vWeightedInner PM wM f₂ g := by
  simp only [vWeightedInner_apply, add_mul, Finset.sum_add_distrib]

theorem vWeightedInner_sub_left (wM f₁ f₂ g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM (fun q ↦ f₁ q - f₂ q) g =
      vWeightedInner PM wM f₁ g - vWeightedInner PM wM f₂ g := by
  simp only [vWeightedInner_apply, sub_mul, Finset.sum_sub_distrib]

theorem vWeightedInner_smul_left (wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) (c : ℝ)
    (f g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM (fun q ↦ c * f q) g = c * vWeightedInner PM wM f g := by
  simp only [vWeightedInner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem vWeightedInner_add_right (wM f g₁ g₂ : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM f (fun q ↦ g₁ q + g₂ q) =
      vWeightedInner PM wM f g₁ + vWeightedInner PM wM f g₂ := by
  rw [vWeightedInner_comm, vWeightedInner_add_left, vWeightedInner_comm PM wM g₁,
    vWeightedInner_comm PM wM g₂]

theorem vWeightedInner_sub_right (wM f g₁ g₂ : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM f (fun q ↦ g₁ q - g₂ q) =
      vWeightedInner PM wM f g₁ - vWeightedInner PM wM f g₂ := by
  rw [vWeightedInner_comm, vWeightedInner_sub_left, vWeightedInner_comm PM wM g₁,
    vWeightedInner_comm PM wM g₂]

theorem vWeightedInner_smul_right (wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) (c : ℝ)
    (f g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM f (fun q ↦ c * g q) = c * vWeightedInner PM wM f g := by
  rw [vWeightedInner_comm, vWeightedInner_smul_left, vWeightedInner_comm]

theorem vWeightedNormSq_nonneg {wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ}
    (hwM : ∀ q, 0 < wM q) (f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    0 ≤ vWeightedNormSq PM wM f :=
  Finset.sum_nonneg fun q _ ↦
    mul_nonneg (mul_nonneg (mul_self_nonneg (f q)) (hwM q).le) (omegaV_pos PM q).le

theorem vWeightedNormSq_eq_zero_iff {wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ}
    (hwM : ∀ q, 0 < wM q) (f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedNormSq PM wM f = 0 ↔ f = 0 := by
  rw [vWeightedNormSq_apply, Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
    mul_nonneg (mul_nonneg (mul_self_nonneg (f q)) (hwM q).le) (omegaV_pos PM q).le]
  refine ⟨fun h ↦ funext fun q ↦ ?_, fun h ↦ by simp [h]⟩
  have hq := h q (Finset.mem_univ q)
  have hpos : 0 < wM q * omegaV PM q := mul_pos (hwM q) (omegaV_pos PM q)
  have hsq : f q * f q = 0 := by
    nlinarith [mul_self_nonneg (f q)]
  exact mul_self_eq_zero.mp hsq

theorem vWeightedNormSq_pos_of_ne_zero {wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ}
    (hwM : ∀ q, 0 < wM q) {f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ} (hf : f ≠ 0) :
    0 < vWeightedNormSq PM wM f :=
  lt_of_le_of_ne' (vWeightedNormSq_nonneg PM hwM f)
    (mt (vWeightedNormSq_eq_zero_iff PM hwM f).mp hf)

theorem vWeightedNorm_sq {wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ}
    (hwM : ∀ q, 0 < wM q) (f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedNorm PM wM f ^ 2 = vWeightedNormSq PM wM f := by
  rw [vWeightedNorm_apply, Real.sq_sqrt (vWeightedNormSq_nonneg PM hwM f)]

/-- Rank-one outer product `(u \otimes v)_{p, q} = u_p v_q`. -/
def outerProd (u : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (v : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  Matrix.of fun p q ↦ u p * v q
theorem outerProd_def (u v) : outerProd PM u v = Matrix.of fun p q ↦ u p * v q := by rfl
@[simp, grind =] theorem outerProd_apply (u v p q) : outerProd PM u v p q = u p * v q := by rfl

/-- Discrete charge density `\rho` (`\eqref{eq:rho_j_kappa}`). -/
noncomputable def discreteRho
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  vInner PM (fun q ↦ F p q) (oneVVec PM)
theorem discreteRho_def (F) :
    discreteRho PM F = fun p ↦ vInner PM (fun q ↦ F p q) (oneVVec PM) := by rfl
@[simp, grind =] theorem discreteRho_apply (F p) :
    discreteRho PM F p = ∑ q, F p q * omegaV PM q := by
  simp [discreteRho, vInner_apply, oneVVec_apply]

/-- Discrete current density `J` (`\eqref{eq:rho_j_kappa}`). -/
noncomputable def discreteJ
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  vInner PM (fun q ↦ F p q) (vGridVec PM)
theorem discreteJ_def (F) :
    discreteJ PM F = fun p ↦ vInner PM (fun q ↦ F p q) (vGridVec PM) := by rfl
@[simp, grind =] theorem discreteJ_apply (F p) :
    discreteJ PM F p = ∑ q, F p q * vGridVec PM q * omegaV PM q := by
  simp [discreteJ, vInner_apply]

/-- Discrete kinetic energy density `\kappa` (`\eqref{eq:rho_j_kappa}`). -/
noncomputable def discreteKappa
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  (1 / 2 : ℝ) * vInner PM (fun q ↦ F p q) (vGridSqVec PM)
theorem discreteKappa_def (F) :
    discreteKappa PM F = fun p ↦ (1 / 2 : ℝ) * vInner PM (fun q ↦ F p q) (vGridSqVec PM) := by
  rfl
@[simp, grind =] theorem discreteKappa_apply (F p) :
    discreteKappa PM F p = (1 / 2 : ℝ) * ∑ q, F p q * (vGridVec PM q) ^ 2 * omegaV PM q := by
  simp [discreteKappa, vInner_apply, vGridSqVec_apply]

/-- Discrete total energy density `e = \kappa + \frac{1}{2} E^2`. -/
noncomputable def discreteTotalEnergy
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (E : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  discreteKappa PM F p + (1 / 2 : ℝ) * (E p) ^ 2
theorem discreteTotalEnergy_def (F E) :
    discreteTotalEnergy PM F E = fun p ↦ discreteKappa PM F p + (1 / 2 : ℝ) * (E p) ^ 2 := by rfl
@[simp, grind =] theorem discreteTotalEnergy_apply (F E p) :
    discreteTotalEnergy PM F E p = discreteKappa PM F p + (1 / 2 : ℝ) * (E p) ^ 2 := by rfl

/-- Low-rank moment evaluation (`\eqref{eq:rho_j_kappa}`). -/
theorem discreteMoments_lowRank {r : ℕ} (C : Fin r → ℝ)
    (U1 : Fin r → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2 : Fin r → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) :
    let F := ∑ l : Fin r, C l • outerProd PM (U1 l) (U2 l)
    discreteRho PM F p = ∑ l : Fin r, C l * vInner PM (U2 l) (oneVVec PM) * U1 l p ∧
    discreteJ PM F p = ∑ l : Fin r, C l * vInner PM (U2 l) (vGridVec PM) * U1 l p ∧
    discreteKappa PM F p =
      ∑ l : Fin r, C l * ((1 / 2 : ℝ) * vInner PM (U2 l) (vGridSqVec PM)) * U1 l p := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [discreteRho_apply, Matrix.sum_apply, Matrix.smul_apply, outerProd_apply,
      smul_eq_mul, Finset.sum_mul, vInner_apply, oneVVec_apply, mul_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  · simp only [discreteJ_apply, Matrix.sum_apply, Matrix.smul_apply, outerProd_apply,
      smul_eq_mul, Finset.sum_mul, vInner_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  · simp only [discreteKappa_apply, Matrix.sum_apply, Matrix.smul_apply, outerProd_apply,
      smul_eq_mul, Finset.sum_mul, vInner_apply, vGridSqVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

end GridAndWeights

section GramSchmidtProjection
variable {k : ℕ} (PM : PhaseMesh1D1V k) (wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)

/-- First Gram–Schmidt basis vector `\phi_1 = 1_v` of `\mathcal{N}`. -/
def gsPhi1 : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ := oneVVec PM
theorem gsPhi1_def : gsPhi1 PM = oneVVec PM := by rfl
@[simp, grind =] theorem gsPhi1_apply (q) : gsPhi1 PM q = 1 := by rfl

/-- Gram–Schmidt coefficient `c_{21} = \langle v, \phi_1 \rangle_{w_M} / \|\phi_1\|_{w_M}^2`. -/
noncomputable def gsCoeff21 : ℝ :=
  vWeightedInner PM wM (vGridVec PM) (gsPhi1 PM) / vWeightedNormSq PM wM (gsPhi1 PM)

/-- Second Gram–Schmidt basis vector `\phi_2 = v - c_{21} \phi_1` of `\mathcal{N}`. -/
noncomputable def gsPhi2 (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ :=
  vGridVec PM q - gsCoeff21 PM wM * gsPhi1 PM q
theorem gsPhi2_def : gsPhi2 PM wM = fun q ↦ vGridVec PM q - gsCoeff21 PM wM * gsPhi1 PM q := by rfl
@[simp, grind =] theorem gsPhi2_apply (q) :
    gsPhi2 PM wM q = vGridVec PM q - gsCoeff21 PM wM * gsPhi1 PM q := by rfl

/-- Gram–Schmidt coefficient `c_{31} = \langle v^2, \phi_1 \rangle_{w_M} / \|\phi_1\|_{w_M}^2`. -/
noncomputable def gsCoeff31 : ℝ :=
  vWeightedInner PM wM (vGridSqVec PM) (gsPhi1 PM) / vWeightedNormSq PM wM (gsPhi1 PM)

/-- Gram–Schmidt coefficient `c_{32} = \langle v^2, \phi_2 \rangle_{w_M} / \|\phi_2\|_{w_M}^2`. -/
noncomputable def gsCoeff32 : ℝ :=
  if vWeightedNormSq PM wM (gsPhi2 PM wM) = 0 then 0 else
    vWeightedInner PM wM (vGridSqVec PM) (gsPhi2 PM wM) / vWeightedNormSq PM wM (gsPhi2 PM wM)

/-- Third Gram–Schmidt basis vector `\phi_3 = v^2 - c_{31} \phi_1 - c_{32} \phi_2`. -/
noncomputable def gsPhi3 (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ :=
  vGridSqVec PM q - gsCoeff31 PM wM * gsPhi1 PM q - gsCoeff32 PM wM * gsPhi2 PM wM q
theorem gsPhi3_def : gsPhi3 PM wM =
    fun q ↦ vGridSqVec PM q - gsCoeff31 PM wM * gsPhi1 PM q - gsCoeff32 PM wM * gsPhi2 PM wM q := by
  rfl
@[simp, grind =] theorem gsPhi3_apply (q) :
    gsPhi3 PM wM q =
      vGridSqVec PM q - gsCoeff31 PM wM * gsPhi1 PM q - gsCoeff32 PM wM * gsPhi2 PM wM q := by rfl

theorem gsPhi1_ne_zero : gsPhi1 PM ≠ 0 := by
  intro h
  have := congrFun h (⟨0, PM.vMesh.numCells_pos⟩, 0)
  simp at this

theorem gsPhi1_normSq_pos (hwM : ∀ q, 0 < wM q) :
    0 < vWeightedNormSq PM wM (gsPhi1 PM) :=
  vWeightedNormSq_pos_of_ne_zero PM hwM (gsPhi1_ne_zero PM)

theorem gsPhi2_ortho_gsPhi1 (hwM : ∀ q, 0 < wM q) :
    vWeightedInner PM wM (gsPhi2 PM wM) (gsPhi1 PM) = 0 := by
  have hn1 := (gsPhi1_normSq_pos PM wM hwM).ne'
  rw [gsPhi2_def, vWeightedInner_sub_left, vWeightedInner_smul_left, gsCoeff21]
  change vWeightedInner PM wM (vGridVec PM) (gsPhi1 PM) -
    vWeightedInner PM wM (vGridVec PM) (gsPhi1 PM) / vWeightedNormSq PM wM (gsPhi1 PM) *
      vWeightedNormSq PM wM (gsPhi1 PM) = 0
  field_simp [hn1]; ring

theorem gsPhi3_ortho_gsPhi1 (hwM : ∀ q, 0 < wM q) :
    vWeightedInner PM wM (gsPhi3 PM wM) (gsPhi1 PM) = 0 := by
  have hn1 := (gsPhi1_normSq_pos PM wM hwM).ne'
  rw [gsPhi3_def, vWeightedInner_sub_left, vWeightedInner_sub_left, vWeightedInner_smul_left,
    vWeightedInner_smul_left, gsPhi2_ortho_gsPhi1 PM wM hwM, mul_zero, sub_zero, gsCoeff31]
  change vWeightedInner PM wM (vGridSqVec PM) (gsPhi1 PM) -
    vWeightedInner PM wM (vGridSqVec PM) (gsPhi1 PM) / vWeightedNormSq PM wM (gsPhi1 PM) *
      vWeightedNormSq PM wM (gsPhi1 PM) = 0
  field_simp [hn1]; ring

theorem gsPhi3_ortho_gsPhi2 (hwM : ∀ q, 0 < wM q) :
    vWeightedInner PM wM (gsPhi3 PM wM) (gsPhi2 PM wM) = 0 := by
  rw [gsPhi3_def, vWeightedInner_sub_left, vWeightedInner_sub_left, vWeightedInner_smul_left,
    vWeightedInner_smul_left, vWeightedInner_comm PM wM (gsPhi1 PM),
    gsPhi2_ortho_gsPhi1 PM wM hwM, mul_zero, sub_zero, gsCoeff32]
  by_cases hn2 : vWeightedNormSq PM wM (gsPhi2 PM wM) = 0
  · have h2 := (vWeightedNormSq_eq_zero_iff PM hwM (gsPhi2 PM wM)).mp hn2
    simp [h2, vWeightedInner_apply]
  · simp only [hn2, ↓reduceIte]
    change vWeightedInner PM wM (vGridSqVec PM) (gsPhi2 PM wM) -
      vWeightedInner PM wM (vGridSqVec PM) (gsPhi2 PM wM) /
        vWeightedNormSq PM wM (gsPhi2 PM wM) *
        vWeightedNormSq PM wM (gsPhi2 PM wM) = 0
    field_simp [hn2]; ring

/-- Linear independence of `{1_v, v, v^2}` whenever the velocity mesh has at least 3 nodes. -/
theorem linearIndependent_one_v_vSq (h3 : 3 ≤ PM.vMesh.numCells * (k + 1))
    {a₀ a₁ a₂ : ℝ} (h : ∀ q, a₀ * oneVVec PM q + a₁ * vGridVec PM q + a₂ * vGridSqVec PM q = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  let P : ℝ[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2
  have hP0 : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega)))))
        ((natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans (by simp))))
    have hsub : Finset.univ.image (vGridVec PM) ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      have hq := h q
      simp only [oneVVec_apply, vGridSqVec_apply] at hq
      simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_pow]
      linarith
    have hcard : PM.vMesh.numCells * (k + 1) ≤ 2 := by
      calc PM.vMesh.numCells * (k + 1) =
            Fintype.card (Fin PM.vMesh.numCells × Fin (k + 1)) := by simp
        _ = (Finset.univ.image (vGridVec PM)).card :=
            (Finset.card_image_of_injective _ (PM.vMesh.injective_physNode k)).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ 2 := hdeg
    omega
  have ha0 : a₀ = 0 := by
    simpa [P] using congrArg (fun Q : ℝ[X] ↦ Q.coeff 0) hP0
  have ha1 : a₁ = 0 := by
    simpa [P] using congrArg (fun Q : ℝ[X] ↦ Q.coeff 1) hP0
  have ha2 : a₂ = 0 := by
    simpa [P, pow_two] using congrArg (fun Q : ℝ[X] ↦ Q.coeff 2) hP0
  exact ⟨ha0, ha1, ha2⟩

theorem gsPhi2_normSq_pos (hwM : ∀ q, 0 < wM q) (h3 : 3 ≤ PM.vMesh.numCells * (k + 1)) :
    0 < vWeightedNormSq PM wM (gsPhi2 PM wM) := by
  refine vWeightedNormSq_pos_of_ne_zero PM hwM fun h0 ↦ ?_
  have ⟨_, ha1, _⟩ := linearIndependent_one_v_vSq PM h3 (a₀ := -gsCoeff21 PM wM) (a₁ := 1) (a₂ := 0)
    fun q ↦ by
      have hq := congrFun h0 q
      simp only [gsPhi2_apply, gsPhi1_apply, oneVVec_apply, Pi.zero_apply] at hq ⊢
      linarith
  norm_num at ha1

theorem gsPhi3_normSq_pos (hwM : ∀ q, 0 < wM q) (h3 : 3 ≤ PM.vMesh.numCells * (k + 1)) :
    0 < vWeightedNormSq PM wM (gsPhi3 PM wM) := by
  refine vWeightedNormSq_pos_of_ne_zero PM hwM fun h0 ↦ ?_
  have ⟨_, _, ha2⟩ := linearIndependent_one_v_vSq PM h3
    (a₀ := -gsCoeff31 PM wM + gsCoeff32 PM wM * gsCoeff21 PM wM)
    (a₁ := -gsCoeff32 PM wM) (a₂ := 1) fun q ↦ by
      have hq := congrFun h0 q
      simp only [gsPhi3_apply, gsPhi2_apply, gsPhi1_apply, oneVVec_apply, Pi.zero_apply] at hq ⊢
      linarith
  norm_num at ha2

/-- Weighted orthogonal projection `P_{\mathcal{N}}` onto
`\mathcal{N} = \mathrm{span}\{1_v, v, v^2\}` (`\eqref{eq: proj}`). -/
noncomputable def projN (f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)
    (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ :=
  (vWeightedInner PM wM f (gsPhi1 PM) / vWeightedNormSq PM wM (gsPhi1 PM)) * gsPhi1 PM q +
  (vWeightedInner PM wM f (gsPhi2 PM wM) / vWeightedNormSq PM wM (gsPhi2 PM wM)) *
    gsPhi2 PM wM q +
  (vWeightedInner PM wM f (gsPhi3 PM wM) / vWeightedNormSq PM wM (gsPhi3 PM wM)) *
    gsPhi3 PM wM q
theorem projN_def (f) : projN PM wM f = fun q ↦
    (vWeightedInner PM wM f (gsPhi1 PM) / vWeightedNormSq PM wM (gsPhi1 PM)) * gsPhi1 PM q +
    (vWeightedInner PM wM f (gsPhi2 PM wM) / vWeightedNormSq PM wM (gsPhi2 PM wM)) *
      gsPhi2 PM wM q +
    (vWeightedInner PM wM f (gsPhi3 PM wM) / vWeightedNormSq PM wM (gsPhi3 PM wM)) *
      gsPhi3 PM wM q := by rfl
@[simp, grind =] theorem projN_apply (f q) : projN PM wM f q =
    (vWeightedInner PM wM f (gsPhi1 PM) / vWeightedNormSq PM wM (gsPhi1 PM)) * gsPhi1 PM q +
    (vWeightedInner PM wM f (gsPhi2 PM wM) / vWeightedNormSq PM wM (gsPhi2 PM wM)) *
      gsPhi2 PM wM q +
    (vWeightedInner PM wM f (gsPhi3 PM wM) / vWeightedNormSq PM wM (gsPhi3 PM wM)) *
      gsPhi3 PM wM q := by rfl

theorem vWeightedInner_projN_gsPhi1 (hwM : ∀ q, 0 < wM q)
    (f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM (projN PM wM f) (gsPhi1 PM) = vWeightedInner PM wM f (gsPhi1 PM) := by
  have hn1 := (gsPhi1_normSq_pos PM wM hwM).ne'
  rw [projN_def, vWeightedInner_add_left, vWeightedInner_add_left, vWeightedInner_smul_left,
    vWeightedInner_smul_left, vWeightedInner_smul_left, gsPhi2_ortho_gsPhi1 PM wM hwM,
    gsPhi3_ortho_gsPhi1 PM wM hwM, mul_zero, mul_zero, add_zero, add_zero]
  change vWeightedInner PM wM f (gsPhi1 PM) / vWeightedNormSq PM wM (gsPhi1 PM) *
    vWeightedNormSq PM wM (gsPhi1 PM) = _
  field_simp [hn1]

theorem vWeightedInner_projN_gsPhi2 (hwM : ∀ q, 0 < wM q) (h3 : 3 ≤ PM.vMesh.numCells * (k + 1))
    (f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM (projN PM wM f) (gsPhi2 PM wM) =
      vWeightedInner PM wM f (gsPhi2 PM wM) := by
  have hn2 := (gsPhi2_normSq_pos PM wM hwM h3).ne'
  rw [projN_def, vWeightedInner_add_left, vWeightedInner_add_left, vWeightedInner_smul_left,
    vWeightedInner_smul_left, vWeightedInner_smul_left, vWeightedInner_comm PM wM (gsPhi1 PM),
    gsPhi2_ortho_gsPhi1 PM wM hwM, gsPhi3_ortho_gsPhi2 PM wM hwM, mul_zero, mul_zero, zero_add,
    add_zero]
  change vWeightedInner PM wM f (gsPhi2 PM wM) / vWeightedNormSq PM wM (gsPhi2 PM wM) *
    vWeightedNormSq PM wM (gsPhi2 PM wM) = _
  field_simp [hn2]

theorem vWeightedInner_projN_gsPhi3 (hwM : ∀ q, 0 < wM q) (h3 : 3 ≤ PM.vMesh.numCells * (k + 1))
    (f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM (projN PM wM f) (gsPhi3 PM wM) =
      vWeightedInner PM wM f (gsPhi3 PM wM) := by
  have hn3 := (gsPhi3_normSq_pos PM wM hwM h3).ne'
  rw [projN_def, vWeightedInner_add_left, vWeightedInner_add_left, vWeightedInner_smul_left,
    vWeightedInner_smul_left, vWeightedInner_smul_left, vWeightedInner_comm PM wM (gsPhi1 PM),
    gsPhi3_ortho_gsPhi1 PM wM hwM, vWeightedInner_comm PM wM (gsPhi2 PM wM),
    gsPhi3_ortho_gsPhi2 PM wM hwM, mul_zero, mul_zero, zero_add, zero_add]
  change vWeightedInner PM wM f (gsPhi3 PM wM) / vWeightedNormSq PM wM (gsPhi3 PM wM) *
    vWeightedNormSq PM wM (gsPhi3 PM wM) = _
  field_simp [hn3]

/-- Discrete Galerkin orthogonality (`\eqref{eq: proj}`):
`\langle P_{\mathcal{N}}(f), g \rangle_{w_M} = \langle f, g \rangle_{w_M}` for all
`g \in \mathrm{span}\{1_v, v, v^2\}`. -/
theorem vWeightedInner_projN_eq_of_mem_span (hwM : ∀ q, 0 < wM q)
    (h3 : 3 ≤ PM.vMesh.numCells * (k + 1))
    (f : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) (c₁ c₂ c₃ : ℝ) :
    let g := fun q ↦ c₁ * oneVVec PM q + c₂ * vGridVec PM q + c₃ * vGridSqVec PM q
    vWeightedInner PM wM (projN PM wM f) g = vWeightedInner PM wM f g := by
  dsimp only
  have h1 : oneVVec PM = gsPhi1 PM := by rfl
  have h2 : vGridVec PM = fun q ↦ gsPhi2 PM wM q + gsCoeff21 PM wM * gsPhi1 PM q :=
    funext fun q ↦ by simp [gsPhi2_apply]
  have h3v : vGridSqVec PM = fun q ↦ gsPhi3 PM wM q + gsCoeff32 PM wM * gsPhi2 PM wM q +
      gsCoeff31 PM wM * gsPhi1 PM q :=
    funext fun q ↦ by simp only [gsPhi3_apply]; ring
  have hg_eq : (fun q ↦ c₁ * oneVVec PM q + c₂ * vGridVec PM q + c₃ * vGridSqVec PM q) =
      fun q ↦ (c₁ + c₂ * gsCoeff21 PM wM + c₃ * gsCoeff31 PM wM) * gsPhi1 PM q +
        (c₂ + c₃ * gsCoeff32 PM wM) * gsPhi2 PM wM q + c₃ * gsPhi3 PM wM q := by
    ext q; rw [h1, h2, h3v]; ring
  rw [hg_eq]
  simp only [vWeightedInner_add_right, vWeightedInner_smul_right,
    vWeightedInner_projN_gsPhi1 PM wM hwM f, vWeightedInner_projN_gsPhi2 PM wM hwM h3 f,
    vWeightedInner_projN_gsPhi3 PM wM hwM h3 f]

end GramSchmidtProjection

section ConservativeDecomposition
variable {k : ℕ} (PM : PhaseMesh1D1V k) (wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)

/-- Weight-rescaled distribution `\tilde{f} = w_M^{-1} \star f` (`\eqref{eq: rescale}`). -/
noncomputable def rescaleByWeightInv
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  Matrix.of fun p q ↦ (wM q)⁻¹ * F p q
theorem rescaleByWeightInv_def (F) :
    rescaleByWeightInv PM wM F = Matrix.of fun p q ↦ (wM q)⁻¹ * F p q := by rfl
@[simp, grind =] theorem rescaleByWeightInv_apply (F p q) :
    rescaleByWeightInv PM wM F p q = (wM q)⁻¹ * F p q := by rfl

/-- Weight-rescaled low-rank representation (`\eqref{eq: rescale}`). -/
theorem rescaleByWeightInv_lowRank {r : ℕ} (C : Fin r → ℝ)
    (U1 : Fin r → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2 : Fin r → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    rescaleByWeightInv PM wM (∑ l : Fin r, C l • outerProd PM (U1 l) (U2 l)) =
      ∑ l : Fin r, C l • outerProd PM (U1 l) (fun q ↦ (wM q)⁻¹ * U2 l q) := by
  ext p q
  simp only [rescaleByWeightInv_apply, Matrix.sum_apply, Matrix.smul_apply, outerProd_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- General macroscopic conservative projection `f_1 = w_M \star P_{\mathcal{N}}(\tilde{f})`
(`\eqref{eq: f_decom_d}`). -/
noncomputable def lomacProjGeneral
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  Matrix.of fun p q ↦ wM q * projN PM wM (fun q' ↦ rescaleByWeightInv PM wM F p q') q
theorem lomacProjGeneral_def (F) : lomacProjGeneral PM wM F =
    Matrix.of fun p q ↦ wM q * projN PM wM (fun q' ↦ rescaleByWeightInv PM wM F p q') q := by rfl
@[simp, grind =] theorem lomacProjGeneral_apply (F p q) :
    lomacProjGeneral PM wM F p q =
      wM q * projN PM wM (fun q' ↦ rescaleByWeightInv PM wM F p q') q := by rfl

/-- Microscopic remainder `f_2 = f - f_1` (`\eqref{eq: f_decom_d}`). -/
noncomputable def lomacRemainderGeneral
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  F - lomacProjGeneral PM wM F
theorem lomacRemainderGeneral_def (F) :
    lomacRemainderGeneral PM wM F = F - lomacProjGeneral PM wM F := by rfl
@[simp, grind =] theorem lomacRemainderGeneral_apply (F p q) :
    lomacRemainderGeneral PM wM F p q = F p q - lomacProjGeneral PM wM F p q := by rfl

theorem lomacProjGeneral_add_remainder
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    lomacProjGeneral PM wM F + lomacRemainderGeneral PM wM F = F :=
  add_sub_cancel _ _

/-- General rank-three macroscopic reconstruction from `(\rho, J, \kappa)` using the weighted
Gram–Schmidt basis `\{\phi_1, \phi_2, \phi_3\}`. -/
noncomputable def lomacMacroReconGeneral
    (ρ J κ : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  outerProd PM (fun p ↦ ρ p / vWeightedNormSq PM wM (gsPhi1 PM))
      (fun q ↦ wM q * gsPhi1 PM q) +
    outerProd PM (fun p ↦ (J p - gsCoeff21 PM wM * ρ p) / vWeightedNormSq PM wM (gsPhi2 PM wM))
      (fun q ↦ wM q * gsPhi2 PM wM q) +
    outerProd PM (fun p ↦
        (2 * κ p - gsCoeff31 PM wM * ρ p - gsCoeff32 PM wM * (J p - gsCoeff21 PM wM * ρ p)) /
          vWeightedNormSq PM wM (gsPhi3 PM wM))
      (fun q ↦ wM q * gsPhi3 PM wM q)

private theorem vWeightedInner_rescale_eq_vInner {hwM : ∀ q, 0 < wM q}
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1))
    (g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    vWeightedInner PM wM (fun q ↦ rescaleByWeightInv PM wM F p q) g =
      vInner PM (fun q ↦ F p q) g := by
  simp only [vWeightedInner_apply, rescaleByWeightInv_apply, vInner_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by
    have hne := (hwM q).ne'
    calc (wM q)⁻¹ * F p q * g q * wM q * omegaV PM q
        = ((wM q)⁻¹ * wM q) * (F p q * g q * omegaV PM q) := by ring
      _ = F p q * g q * omegaV PM q := by rw [inv_mul_cancel₀ hne, one_mul]

/-- The orthogonal projection `f_1 = w_M \star P_{\mathcal{N}}(\tilde{f})` coincides identically
with `lomacMacroReconGeneral` evaluated at `(\rho(F), J(F), \kappa(F))`. -/
theorem lomacProjGeneral_eq_lomacMacroReconGeneral (hwM : ∀ q, 0 < wM q)
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    lomacProjGeneral PM wM F =
      lomacMacroReconGeneral PM wM (discreteRho PM F) (discreteJ PM F) (discreteKappa PM F) := by
  ext p q
  have h1 : vWeightedInner PM wM (fun q' ↦ rescaleByWeightInv PM wM F p q') (gsPhi1 PM) =
      discreteRho PM F p :=
    vWeightedInner_rescale_eq_vInner PM wM (hwM := hwM) F p (oneVVec PM)
  have h2 : vWeightedInner PM wM (fun q' ↦ rescaleByWeightInv PM wM F p q') (gsPhi2 PM wM) =
      discreteJ PM F p - gsCoeff21 PM wM * discreteRho PM F p := by
    rw [gsPhi2_def, vWeightedInner_sub_right, vWeightedInner_smul_right,
      vWeightedInner_rescale_eq_vInner PM wM (hwM := hwM) F p (vGridVec PM), h1]
    rfl
  have h3 : vWeightedInner PM wM (fun q' ↦ rescaleByWeightInv PM wM F p q') (gsPhi3 PM wM) =
      2 * discreteKappa PM F p - gsCoeff31 PM wM * discreteRho PM F p -
        gsCoeff32 PM wM * (discreteJ PM F p - gsCoeff21 PM wM * discreteRho PM F p) := by
    rw [gsPhi3_def, vWeightedInner_sub_right, vWeightedInner_sub_right, vWeightedInner_smul_right,
      vWeightedInner_smul_right,
      vWeightedInner_rescale_eq_vInner PM wM (hwM := hwM) F p (vGridSqVec PM), h1, h2]
    have hk : vInner PM (fun q' ↦ F p q') (vGridSqVec PM) = 2 * discreteKappa PM F p := by
      rw [discreteKappa_def]; ring
    rw [hk]
  simp only [lomacProjGeneral_apply, projN_apply, h1, h2, h3, lomacMacroReconGeneral,
    Matrix.add_apply, outerProd_apply]
  ring

/-- Exact discrete mass, momentum, and kinetic energy preservation for
`lomacMacroReconGeneral` on arbitrary Cartesian DG meshes with `3 ≤ N_v (k + 1)`. -/
theorem discreteMoments_lomacMacroReconGeneral (hwM : ∀ q, 0 < wM q)
    (h3 : 3 ≤ PM.vMesh.numCells * (k + 1))
    (ρ J κ : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ) :
    discreteRho PM (lomacMacroReconGeneral PM wM ρ J κ) = ρ ∧
    discreteJ PM (lomacMacroReconGeneral PM wM ρ J κ) = J ∧
    discreteKappa PM (lomacMacroReconGeneral PM wM ρ J κ) = κ := by
  let coeff1 := fun p ↦ ρ p / vWeightedNormSq PM wM (gsPhi1 PM)
  let coeff2 := fun p ↦ (J p - gsCoeff21 PM wM * ρ p) / vWeightedNormSq PM wM (gsPhi2 PM wM)
  let coeff3 := fun p ↦
    (2 * κ p - gsCoeff31 PM wM * ρ p - gsCoeff32 PM wM * (J p - gsCoeff21 PM wM * ρ p)) /
      vWeightedNormSq PM wM (gsPhi3 PM wM)
  have hrow (p : Fin PM.xMesh.numCells × Fin (k + 1))
      (g : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
      vInner PM (fun q ↦ lomacMacroReconGeneral PM wM ρ J κ p q) g =
        coeff1 p * vWeightedInner PM wM (gsPhi1 PM) g +
        coeff2 p * vWeightedInner PM wM (gsPhi2 PM wM) g +
        coeff3 p * vWeightedInner PM wM (gsPhi3 PM wM) g := by
    simp only [vInner_apply, lomacMacroReconGeneral, Matrix.add_apply, outerProd_apply,
      vWeightedInner_apply, Finset.mul_sum, coeff1, coeff2, coeff3]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hn1 := (gsPhi1_normSq_pos PM wM hwM).ne'
  have hn2 := (gsPhi2_normSq_pos PM wM hwM h3).ne'
  have hn3 := (gsPhi3_normSq_pos PM wM hwM h3).ne'
  have ho12 := gsPhi2_ortho_gsPhi1 PM wM hwM
  have ho21 : vWeightedInner PM wM (gsPhi1 PM) (gsPhi2 PM wM) = 0 := by
    rw [vWeightedInner_comm, ho12]
  have ho31 := gsPhi3_ortho_gsPhi1 PM wM hwM
  have ho13 : vWeightedInner PM wM (gsPhi1 PM) (gsPhi3 PM wM) = 0 := by
    rw [vWeightedInner_comm, ho31]
  have ho32 := gsPhi3_ortho_gsPhi2 PM wM hwM
  have ho23 : vWeightedInner PM wM (gsPhi2 PM wM) (gsPhi3 PM wM) = 0 := by
    rw [vWeightedInner_comm, ho32]
  have hrho_p (p) : discreteRho PM (lomacMacroReconGeneral PM wM ρ J κ) p = ρ p := by
    rw [discreteRho_def]; dsimp only
    change vInner PM (fun q ↦ lomacMacroReconGeneral PM wM ρ J κ p q) (gsPhi1 PM) = ρ p
    rw [hrow p (gsPhi1 PM), ho12, ho31]
    simp only [coeff1, mul_zero, add_zero]
    change ρ p / vWeightedNormSq PM wM (gsPhi1 PM) * vWeightedNormSq PM wM (gsPhi1 PM) = ρ p
    field_simp [hn1]
  have hJ_p (p) : discreteJ PM (lomacMacroReconGeneral PM wM ρ J κ) p = J p := by
    have hv : vGridVec PM = fun q ↦ gsPhi2 PM wM q + gsCoeff21 PM wM * gsPhi1 PM q :=
      funext fun q ↦ by simp [gsPhi2_apply]
    rw [discreteJ_def]; dsimp only
    rw [hrow p (vGridVec PM), hv]
    simp only [vWeightedInner_add_right, vWeightedInner_smul_right, ho12, ho21, ho31, ho32,
      mul_zero, add_zero, zero_add]
    change coeff1 p * (gsCoeff21 PM wM * vWeightedNormSq PM wM (gsPhi1 PM)) +
      coeff2 p * vWeightedNormSq PM wM (gsPhi2 PM wM) = J p
    dsimp only [coeff1, coeff2]
    field_simp [hn1, hn2]; ring
  have hK_p (p) : discreteKappa PM (lomacMacroReconGeneral PM wM ρ J κ) p = κ p := by
    have hv2 : vGridSqVec PM = fun q ↦ gsPhi3 PM wM q + gsCoeff32 PM wM * gsPhi2 PM wM q +
        gsCoeff31 PM wM * gsPhi1 PM q :=
      funext fun q ↦ by simp only [gsPhi3_apply]; ring
    rw [discreteKappa_def]; dsimp only
    rw [hrow p (vGridSqVec PM), hv2]
    simp only [vWeightedInner_add_right, vWeightedInner_smul_right, ho12, ho13, ho21, ho23,
      ho31, ho32, mul_zero, add_zero, zero_add]
    change (1 / 2 : ℝ) * (coeff1 p * (gsCoeff31 PM wM * vWeightedNormSq PM wM (gsPhi1 PM)) +
      coeff2 p * (gsCoeff32 PM wM * vWeightedNormSq PM wM (gsPhi2 PM wM)) +
      coeff3 p * vWeightedNormSq PM wM (gsPhi3 PM wM)) = κ p
    dsimp only [coeff1, coeff2, coeff3]
    field_simp [hn1, hn2, hn3]; ring
  exact ⟨funext hrho_p, funext hJ_p, funext hK_p⟩

/-- The conservative projection `f_1` preserves discrete mass, momentum, and kinetic energy of `F`,
and the remainder `f_2 = F - f_1` has identically zero discrete mass, momentum, and kinetic
energy. -/
theorem discreteMoments_lomacProjGeneral_and_remainder (hwM : ∀ q, 0 < wM q)
    (h3 : 3 ≤ PM.vMesh.numCells * (k + 1))
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    discreteRho PM (lomacProjGeneral PM wM F) = discreteRho PM F ∧
    discreteJ PM (lomacProjGeneral PM wM F) = discreteJ PM F ∧
    discreteKappa PM (lomacProjGeneral PM wM F) = discreteKappa PM F ∧
    discreteRho PM (lomacRemainderGeneral PM wM F) = 0 ∧
    discreteJ PM (lomacRemainderGeneral PM wM F) = 0 ∧
    discreteKappa PM (lomacRemainderGeneral PM wM F) = 0 := by
  rw [lomacProjGeneral_eq_lomacMacroReconGeneral PM wM hwM F]
  obtain ⟨hρ, hJ, hκ⟩ := discreteMoments_lomacMacroReconGeneral PM wM hwM h3
    (discreteRho PM F) (discreteJ PM F) (discreteKappa PM F)
  refine ⟨hρ, hJ, hκ, ?_, ?_, ?_⟩
  · ext p; simp only [discreteRho_apply, lomacRemainderGeneral_apply, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [lomacProjGeneral_eq_lomacMacroReconGeneral PM wM hwM F]
    have := congrFun hρ p; simp only [discreteRho_apply] at this; linarith
  · ext p; simp only [discreteJ_apply, lomacRemainderGeneral_apply, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [lomacProjGeneral_eq_lomacMacroReconGeneral PM wM hwM F]
    have := congrFun hJ p; simp only [discreteJ_apply] at this; linarith
  · ext p; simp only [discreteKappa_apply, lomacRemainderGeneral_apply, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [lomacProjGeneral_eq_lomacMacroReconGeneral PM wM hwM F]
    have := congrFun hκ p; simp only [discreteKappa_apply] at this; linarith

end ConservativeDecomposition

section SymmetricFormulaAndErratum
variable {k : ℕ} (PM : PhaseMesh1D1V k) (wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)

/-- Orthogonalization constant `c = \langle 1_v, v^2 \rangle_{w_M} / \|1_v\|_{w_M}^2` in
`\eqref{eq:f1}`. -/
noncomputable def symmOrthConst : ℝ :=
  vWeightedInner PM wM (oneVVec PM) (vGridSqVec PM) / vWeightedNormSq PM wM (oneVVec PM)

/-- Literal rank-three reconstruction formula (`\eqref{eq:f1}`). -/
noncomputable def lomacMacroReconSymm
    (ρ J κ : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  let c := symmOrthConst PM wM
  outerProd PM (fun p ↦ ρ p / vWeightedNormSq PM wM (oneVVec PM))
      (fun q ↦ wM q * oneVVec PM q) +
    outerProd PM (fun p ↦ J p / vWeightedNormSq PM wM (vGridVec PM))
      (fun q ↦ wM q * vGridVec PM q) +
    outerProd PM (fun p ↦ (2 * κ p - c * ρ p) /
        vWeightedNormSq PM wM (fun q' ↦ vGridSqVec PM q' - c * oneVVec PM q'))
      (fun q ↦ wM q * (vGridSqVec PM q - c * oneVVec PM q))

/-- On any velocity grid and weight with vanishing odd moments `\langle v, 1_v \rangle_{w_M} = 0`
and `\langle v^2, v \rangle_{w_M} = 0` (in particular, any reflection-symmetric velocity grid and
even weight), the explicit rank-three formula (`\eqref{eq:f1}`) agrees identically with
`lomacMacroReconGeneral` and preserves discrete mass, momentum, and kinetic energy. -/
theorem lomacMacroReconSymm_eq_general_of_zero_odd_moments
    (h1 : vWeightedInner PM wM (vGridVec PM) (oneVVec PM) = 0)
    (h3 : vWeightedInner PM wM (vGridSqVec PM) (vGridVec PM) = 0)
    (ρ J κ : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ) :
    lomacMacroReconSymm PM wM ρ J κ = lomacMacroReconGeneral PM wM ρ J κ := by
  have hc21 : gsCoeff21 PM wM = 0 := by rw [gsCoeff21, gsPhi1_def, h1, zero_div]
  have hphi2 : gsPhi2 PM wM = vGridVec PM := by ext q; simp [gsPhi2_apply, hc21]
  have hc32 : gsCoeff32 PM wM = 0 := by
    simp only [gsCoeff32, hphi2, h3, zero_div, ite_self]
  have hc31 : gsCoeff31 PM wM = symmOrthConst PM wM := by
    rw [gsCoeff31, symmOrthConst, gsPhi1_def, vWeightedInner_comm]
  have hphi3 : gsPhi3 PM wM = fun q ↦ vGridSqVec PM q - symmOrthConst PM wM * oneVVec PM q := by
    ext q; simp [gsPhi3_apply, hc31, hc32]
  simp only [lomacMacroReconSymm, lomacMacroReconGeneral, gsPhi1_def, hc21, hc31, hc32,
    hphi2, hphi3, zero_mul, sub_zero]

/-- Reflection symmetry of velocity grid and weight guarantees vanishing odd weighted moments. -/
theorem zero_odd_moments_of_reflection_symm
    (hv_rev : ∀ j : Fin PM.vMesh.numCells, ∀ jg : Fin (k + 1),
      vGridVec PM (j.rev, jg.rev) = -vGridVec PM (j, jg))
    (hw_rev : ∀ j : Fin PM.vMesh.numCells, ∀ jg : Fin (k + 1),
      wM (j.rev, jg.rev) = wM (j, jg))
    (hω_rev : ∀ j : Fin PM.vMesh.numCells, ∀ jg : Fin (k + 1),
      omegaV PM (j.rev, jg.rev) = omegaV PM (j, jg)) :
    vWeightedInner PM wM (vGridVec PM) (oneVVec PM) = 0 ∧
    vWeightedInner PM wM (vGridSqVec PM) (vGridVec PM) = 0 := by
  let revPair : (Fin PM.vMesh.numCells × Fin (k + 1)) ≃
      (Fin PM.vMesh.numCells × Fin (k + 1)) :=
    Equiv.prodCongr Fin.revPerm Fin.revPerm
  refine ⟨?_, ?_⟩
  · have hsum : vWeightedInner PM wM (vGridVec PM) (oneVVec PM) =
        -vWeightedInner PM wM (vGridVec PM) (oneVVec PM) := by
      calc vWeightedInner PM wM (vGridVec PM) (oneVVec PM)
          = ∑ q, vGridVec PM (revPair q) * oneVVec PM (revPair q) *
              wM (revPair q) * omegaV PM (revPair q) :=
            (Equiv.sum_comp revPair _).symm
        _ = -vWeightedInner PM wM (vGridVec PM) (oneVVec PM) := by
            simp only [vWeightedInner_apply]; rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rcases p with ⟨j, jg⟩
            have hrev : revPair (j, jg) = (j.rev, jg.rev) := rfl
            rw [hrev, hv_rev, hw_rev, hω_rev]
            simp only [oneVVec_apply]; ring
    linarith
  · have hsum : vWeightedInner PM wM (vGridSqVec PM) (vGridVec PM) =
        -vWeightedInner PM wM (vGridSqVec PM) (vGridVec PM) := by
      calc vWeightedInner PM wM (vGridSqVec PM) (vGridVec PM)
          = ∑ q, vGridSqVec PM (revPair q) * vGridVec PM (revPair q) *
              wM (revPair q) * omegaV PM (revPair q) :=
            (Equiv.sum_comp revPair _).symm
        _ = -vWeightedInner PM wM (vGridSqVec PM) (vGridVec PM) := by
            simp only [vWeightedInner_apply]; rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rcases p with ⟨j, jg⟩
            have hrev : revPair (j, jg) = (j.rev, jg.rev) := rfl
            rw [hrev, vGridSqVec_apply, vGridSqVec_apply, hv_rev, hw_rev, hω_rev]; ring
    linarith

/-- Even on a symmetric velocity domain `[-v_{\max}, v_{\max}] = [-10, 10]` with the standard
Maxwellian weight `w_M(v) = \exp(-v^2 / 2)` (`k = 0`, `N_v = 3`), a non-uniform asymmetric
partition `[-10, 0, 2, 10]` causes the literal symmetric formula (`\eqref{eq:f1}`) to violate both
discrete mass and discrete momentum conservation, whereas `lomacMacroReconGeneral` preserves
`(\rho, J, \kappa)` identically. -/
theorem erratum_eq_f1_asymmetric_grid_counterexample :
    let xM : GridPartition1D := ⟨1, one_pos, ![0, 1], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num⟩
    let vM : GridPartition1D := ⟨3, by omega, ![-10, 0, 2, 10], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num⟩
    let PM : PhaseMesh1D1V 0 := ⟨xM, vM⟩
    let wM := stdMaxwellianWeightVec PM
    let ρ : Fin PM.xMesh.numCells × Fin 1 → ℝ := fun _ ↦ 1
    let J : Fin PM.xMesh.numCells × Fin 1 → ℝ := fun _ ↦ 1
    let κ : Fin PM.xMesh.numCells × Fin 1 → ℝ := fun _ ↦ symmOrthConst PM wM / 2
    vM.iface 0 = -10 ∧ vM.iface (Fin.last 3) = 10 ∧
    (∀ q, 0 < wM q) ∧
    discreteRho PM (lomacMacroReconSymm PM wM ρ J κ) (0, 0) > ρ (0, 0) ∧
    discreteJ PM (lomacMacroReconSymm PM wM ρ J κ) (0, 0) > J (0, 0) ∧
    discreteRho PM (lomacMacroReconGeneral PM wM ρ J κ) (0, 0) = ρ (0, 0) ∧
    discreteJ PM (lomacMacroReconGeneral PM wM ρ J κ) (0, 0) = J (0, 0) ∧
    discreteKappa PM (lomacMacroReconGeneral PM wM ρ J κ) (0, 0) = κ (0, 0) := by
  intro xM vM PM wM ρ J κ
  have hwM : ∀ q, 0 < wM q := stdMaxwellianWeightVec_pos PM
  have hgen := discreteMoments_lomacMacroReconGeneral PM wM hwM (by simp [PM, vM]) ρ J κ
  have hv0 : vGridVec PM (0, 0) = -5 := by
    simp [PM, vM, vGridVec_apply, GridPartition1D.physNode_apply, GridPartition1D.cellCenter_apply,
      GridPartition1D.cellWidth_apply, refGLNodes_apply,
      Quadrature.gaussLegendreUnitNodes_zero_zero]; norm_num
  have hv1 : vGridVec PM (1, 0) = 1 := by
    simp [PM, vM, vGridVec_apply, GridPartition1D.physNode_apply, GridPartition1D.cellCenter_apply,
      GridPartition1D.cellWidth_apply, refGLNodes_apply,
      Quadrature.gaussLegendreUnitNodes_zero_zero]
  have hv2 : vGridVec PM (2, 0) = 6 := by
    simp [PM, vM, vGridVec_apply, GridPartition1D.physNode_apply, GridPartition1D.cellCenter_apply,
      GridPartition1D.cellWidth_apply, refGLNodes_apply,
      Quadrature.gaussLegendreUnitNodes_zero_zero]; norm_num
  have hω0 : omegaV PM (0, 0) = 10 := by
    simp [PM, vM, omegaV_apply, GridPartition1D.physWeight_apply, GridPartition1D.cellWidth_apply,
      refGLWeights_apply]
  have hω1 : omegaV PM (1, 0) = 2 := by
    simp [PM, vM, omegaV_apply, GridPartition1D.physWeight_apply, GridPartition1D.cellWidth_apply,
      refGLWeights_apply]
  have hω2 : omegaV PM (2, 0) = 8 := by
    simp [PM, vM, omegaV_apply, GridPartition1D.physWeight_apply, GridPartition1D.cellWidth_apply,
      refGLWeights_apply]; norm_num
  have hsum_v (f : Fin PM.vMesh.numCells × Fin 1 → ℝ) :
      ∑ q, f q = f (0, 0) + f (1, 0) + f (2, 0) := by
    rw [Fintype.sum_prod_type]
    change ∑ j : Fin 3, ∑ jg : Fin 1, f (j, jg) = _
    simp [Fin.sum_univ_three]
  have hodd_pos : 0 < vWeightedInner PM wM (oneVVec PM) (vGridVec PM) := by
    have hexp_half : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hinv : (2 : ℝ)⁻¹ < (Real.exp (1 / 2 : ℝ))⁻¹ :=
        inv_strictAnti₀ (Real.exp_pos _) hlt2
      rw [← Real.exp_neg] at hinv
      simpa [show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
        show (-1 / 2 : ℝ) = -(2 : ℝ)⁻¹ by norm_num] using hinv
    have hexp_25 : Real.exp (-25 / 2 : ℝ) < (1 / 4096 : ℝ) := by
      have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h12 : (4096 : ℝ) < Real.exp (12 : ℝ) := by
        have hp : (2 : ℝ) ^ 12 < (Real.exp 1) ^ 12 := pow_lt_pow_left₀ h1 (by norm_num) (by omega)
        have he : (Real.exp 1) ^ 12 = Real.exp ((12 : ℕ) * 1) := (Real.exp_nat_mul 1 12).symm
        norm_num at hp he ⊢; linarith
      have h25 : (4096 : ℝ) < Real.exp (25 / 2 : ℝ) :=
        lt_of_lt_of_le h12 (Real.exp_le_exp.mpr (by norm_num))
      have hinv : (Real.exp (25 / 2 : ℝ))⁻¹ < (4096 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) h25
      rw [← Real.exp_neg] at hinv
      simpa [show -(25 / 2 : ℝ) = -25 / 2 by norm_num] using hinv
    have hw0 : wM (0, 0) = Real.exp (-25 / 2 : ℝ) := by
      rw [show wM (0, 0) = stdMaxwellianWeightVec PM (0, 0) from rfl,
        stdMaxwellianWeightVec_apply, hv0]
      norm_num
    have hw1 : wM (1, 0) = Real.exp (-1 / 2 : ℝ) := by
      rw [show wM (1, 0) = stdMaxwellianWeightVec PM (1, 0) from rfl,
        stdMaxwellianWeightVec_apply, hv1]
      norm_num
    have hw2 : 0 < wM (2, 0) := hwM (2, 0)
    rw [vWeightedInner_apply, hsum_v]
    simp only [oneVVec_apply, hv0, hv1, hv2, hω0, hω1, hω2, hw0, one_mul]
    rw [hw1]
    nlinarith
  have hn1 : 0 < vWeightedNormSq PM wM (oneVVec PM) := by
    refine vWeightedNormSq_pos_of_ne_zero PM hwM fun h0 ↦ ?_
    have := congrFun h0 (0, 0)
    simp [oneVVec_apply] at this
  have hnv : 0 < vWeightedNormSq PM wM (vGridVec PM) := by
    refine vWeightedNormSq_pos_of_ne_zero PM hwM fun h0 ↦ ?_
    have := congrFun h0 (1, 0)
    simp only [Pi.zero_apply] at this
    rw [hv1] at this
    norm_num at this
  have hrho_symm : discreteRho PM (lomacMacroReconSymm PM wM ρ J κ) (0, 0) =
      1 + vWeightedInner PM wM (oneVVec PM) (vGridVec PM) /
        vWeightedNormSq PM wM (vGridVec PM) := by
    have hsplit : discreteRho PM (lomacMacroReconSymm PM wM ρ J κ) (0, 0) =
        ∑ q, ((1 / vWeightedNormSq PM wM (oneVVec PM)) * (wM q * oneVVec PM q) * omegaV PM q) +
        ∑ q, ((1 / vWeightedNormSq PM wM (vGridVec PM)) * (wM q * vGridVec PM q) *
          omegaV PM q) := by
      simp only [discreteRho_apply, lomacMacroReconSymm, Matrix.add_apply, outerProd_apply, ρ, J, κ]
      simp only [show 2 * (symmOrthConst PM wM / 2) - symmOrthConst PM wM * 1 = 0 by ring,
        zero_div, zero_mul, add_zero, add_mul, Finset.sum_add_distrib]
    have hterm1 : ∑ q, ((1 / vWeightedNormSq PM wM (oneVVec PM)) * (wM q * oneVVec PM q) *
        omegaV PM q) = 1 := by
      have hs : ∑ q, (1 / vWeightedNormSq PM wM (oneVVec PM)) * (wM q * oneVVec PM q) *
          omegaV PM q = (1 / vWeightedNormSq PM wM (oneVVec PM)) *
          vWeightedNormSq PM wM (oneVVec PM) := by
        rw [vWeightedNormSq_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by simp [oneVVec_apply]; ring
      rw [hs, one_div, inv_mul_cancel₀ hn1.ne']
    have hterm2 : ∑ q, ((1 / vWeightedNormSq PM wM (vGridVec PM)) * (wM q * vGridVec PM q) *
        omegaV PM q) =
        vWeightedInner PM wM (oneVVec PM) (vGridVec PM) / vWeightedNormSq PM wM (vGridVec PM) := by
      rw [vWeightedInner_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [oneVVec_apply]; ring
    rw [hsplit, hterm1, hterm2]
  have hJ_symm : discreteJ PM (lomacMacroReconSymm PM wM ρ J κ) (0, 0) =
      vWeightedInner PM wM (oneVVec PM) (vGridVec PM) / vWeightedNormSq PM wM (oneVVec PM) + 1 := by
    have hsplit : discreteJ PM (lomacMacroReconSymm PM wM ρ J κ) (0, 0) =
        ∑ q, ((1 / vWeightedNormSq PM wM (oneVVec PM)) * (wM q * oneVVec PM q) *
          vGridVec PM q * omegaV PM q) +
        ∑ q, ((1 / vWeightedNormSq PM wM (vGridVec PM)) * (wM q * vGridVec PM q) *
          vGridVec PM q * omegaV PM q) := by
      simp only [discreteJ_apply, lomacMacroReconSymm, Matrix.add_apply, outerProd_apply, ρ, J, κ]
      simp only [show 2 * (symmOrthConst PM wM / 2) - symmOrthConst PM wM * 1 = 0 by ring,
        zero_div, zero_mul, add_zero, add_mul, Finset.sum_add_distrib]
    have hterm1 : ∑ q, ((1 / vWeightedNormSq PM wM (oneVVec PM)) * (wM q * oneVVec PM q) *
        vGridVec PM q * omegaV PM q) =
        vWeightedInner PM wM (oneVVec PM) (vGridVec PM) / vWeightedNormSq PM wM (oneVVec PM) := by
      rw [vWeightedInner_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    have hterm2 : ∑ q, ((1 / vWeightedNormSq PM wM (vGridVec PM)) * (wM q * vGridVec PM q) *
        vGridVec PM q * omegaV PM q) = 1 := by
      have hs : ∑ q, (1 / vWeightedNormSq PM wM (vGridVec PM)) * (wM q * vGridVec PM q) *
          vGridVec PM q * omegaV PM q = (1 / vWeightedNormSq PM wM (vGridVec PM)) *
          vWeightedNormSq PM wM (vGridVec PM) := by
        rw [vWeightedNormSq_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hs, one_div, inv_mul_cancel₀ hnv.ne']
    rw [hsplit, hterm1, hterm2]
  have hrho_gt : discreteRho PM (lomacMacroReconSymm PM wM ρ J κ) (0, 0) > ρ (0, 0) := by
    rw [hrho_symm]; change 1 + _ > 1
    linarith [div_pos hodd_pos hnv]
  have hJ_gt : discreteJ PM (lomacMacroReconSymm PM wM ρ J κ) (0, 0) > J (0, 0) := by
    rw [hJ_symm]; change _ + 1 > 1
    linarith [div_pos hodd_pos hn1]
  refine ⟨by simp [vM], by simp [vM], hwM, hrho_gt, hJ_gt,
    congrFun hgen.1 (0, 0), congrFun hgen.2.1 (0, 0), congrFun hgen.2.2 (0, 0)⟩

end SymmetricFormulaAndErratum

section GridOrderAndLowRankProj

/-- Lexicographic monotonicity of global physical Gauss–Legendre nodal coordinates
(`\eqref{eq: x_grid}` and `\eqref{eq: v_grid}`): `physNode` strictly increases along cell index
first and local Gauss–Legendre node index second. -/
theorem GridPartition1D.lex_physNode_strictMono (M : GridPartition1D) (k : ℕ) :
    StrictMono (fun p : Lex (Fin M.numCells × Fin (k + 1)) ↦
      M.physNode k (ofLex p).1 (ofLex p).2) := by
  intro p₁ p₂ hp
  rw [Prod.Lex.lt_iff] at hp
  rcases hp with hc | ⟨heq, hg⟩
  · exact (M.physNode_mem_Ioo k (ofLex p₁).1 (ofLex p₁).2).2.trans_le
      ((M.iface_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hc)).trans_lt
        (M.physNode_mem_Ioo k (ofLex p₂).1 (ofLex p₂).2).1).le
  · dsimp only
    rw [heq]
    exact M.strictMono_physNode_cell k (ofLex p₂).1 hg

/-- Conservative macroscopic projection `f_1 = w_M \star P_{\mathcal{N}}(\tilde{f})` evaluated on a
low-rank decomposition `F = \sum_l C_l U_{1, l} \otimes U_{2, l}` computes directly from the
low-rank moments without forming the full 2D matrix (`\eqref{eq: f_decom_d}`). -/
theorem lomacProjGeneral_lowRank {k r : ℕ} (PM : PhaseMesh1D1V k)
    (wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) (hwM : ∀ q, 0 < wM q)
    (C : Fin r → ℝ) (U1 : Fin r → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2 : Fin r → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    lomacProjGeneral PM wM (∑ l : Fin r, C l • outerProd PM (U1 l) (U2 l)) =
      lomacMacroReconGeneral PM wM
        (fun p ↦ ∑ l : Fin r, C l * vInner PM (U2 l) (oneVVec PM) * U1 l p)
        (fun p ↦ ∑ l : Fin r, C l * vInner PM (U2 l) (vGridVec PM) * U1 l p)
        (fun p ↦ ∑ l : Fin r, C l * ((1 / 2 : ℝ) * vInner PM (U2 l) (vGridSqVec PM)) * U1 l p) := by
  let F := ∑ l : Fin r, C l • outerProd PM (U1 l) (U2 l)
  rw [lomacProjGeneral_eq_lomacMacroReconGeneral PM wM hwM F]
  have hρ : discreteRho PM F =
      fun p ↦ ∑ l : Fin r, C l * vInner PM (U2 l) (oneVVec PM) * U1 l p :=
    funext fun p ↦ (discreteMoments_lowRank PM C U1 U2 p).1
  have hJ : discreteJ PM F =
      fun p ↦ ∑ l : Fin r, C l * vInner PM (U2 l) (vGridVec PM) * U1 l p :=
    funext fun p ↦ (discreteMoments_lowRank PM C U1 U2 p).2.1
  have hκ : discreteKappa PM F =
      fun p ↦ ∑ l : Fin r, C l * ((1 / 2 : ℝ) * vInner PM (U2 l) (vGridSqVec PM)) * U1 l p :=
    funext fun p ↦ (discreteMoments_lowRank PM C U1 U2 p).2.2
  rw [hρ, hJ, hκ]

end GridOrderAndLowRankProj
end Papers.arxiv_2210_07208
