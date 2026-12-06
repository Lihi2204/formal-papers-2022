module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "Dynamic modeling of the motions of variable-shape wave energy converters", arXiv:2210.17297,
   https://arxiv.org/abs/2210.17297, DOI: https://doi.org/10.1016/j.rser.2022.113070. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17297.Kinematics
import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Spherical Shell Kinetic, Membrane Strain, and Gravitational Potential Energies

Formalizes the spherical-shell surface mass integral, kinetic energy, and Rayleigh–Ritz elastic
mass matrix (Section 2.3), and axisymmetric membrane strains, elastic stiffness matrix, and
gravitational potential energy (Section 2.4) of Mohamed A. Shabara and Ossama Abdelkhalik, *Dynamic
modeling of the motions of variable-shape wave energy converters*, `arXiv:2210.17297v1`, under
standard Lean axioms.

## Main declarations

* `shellMass`, `shellSurfaceIntegral`, `shellSurfaceIntegral_const_one`: thin spherical shell mass
  and surface mass integration operator.
* `translationalMassMatrix`, `totalKineticEnergy`, `translationalKineticEnergy`,
  `shellKineticEnergyIntegral`, `elasticMassMatrix`: kinetic-energy quadratic forms, constrained
  cross-term (`totalKineticEnergy_constrained_eq`, `integral_legendreMode_vertical_sin`),
  zero-thickness decoupling (`totalKineticEnergy_sphericalDeformationBasis_zero_thickness`), and
  positive definiteness (`elasticMassMatrix_sphericalDeformationBasis_posDef`).
* `meridionalStrain`, `circumferentialStrain`, `zetaPhiPhi`, `zetaThetaTheta`,
  `gravitationalPotentialEnergy`, `shellStrainEnergyIntegral`, `totalPotentialEnergy`,
  `elasticStiffnessMatrix`, `elasticStiffnessMatrixPrinted`: membrane strains, removable pole
  identity (`legendrePolarDeriv_mul_cot_of_mem_Ioo`), stiffness quadratic forms, Rayleigh quotient
  (`elasticStiffnessMatrix_div_elasticMassMatrix_breathing`), and positive definiteness
  (`elasticStiffnessMatrix_sphericalDeformationBasis_posDef`).

## Source correspondence

* `Main_File.tex` (`arXiv:2210.17297v1`): Section 2.3
  (`\label{eq:32_3}`, lines 371–386) and Section 2.4
  (`\label{eq:15.1}`–`\label{eq:29}`, lines 388–422).

## Formalization Notes

In Section 2.4 (`arXiv:2210.17297v1`, line 412 vs. `\label{eq:19}`, lines 405–407), lines 405–406
write $\nu(\zeta_{\phi\phi}^T\zeta_{\theta\theta} + \zeta_{\theta\theta}^T\zeta_{\phi\phi})$
matching `\eqref{eq:18}`, whereas line 412 prints
$\nu(\zeta_{\phi\phi}^T\zeta_{\phi\phi} + \zeta_{\theta\theta}^T\zeta_{\theta\theta})$, disagreeing
for $E, h > 0$ and $\nu \in (-1, 1) \setminus \{0\}$
(`elasticStiffnessMatrixPrinted_ne_elasticStiffnessMatrix_spherical`).
-/

public section
noncomputable section
open intervalIntegral Set Real
open MeasureTheory (volume Measure IntegrableOn setIntegral_congr_fun Ioo_ae_eq_Ioc)
open scoped Real Matrix
namespace Papers.arxiv_2210_17297

private lemma int_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum s hf
private lemma cont_linComb {N : ℕ} {g : Fin N → ℝ → ℝ} (hg : ∀ k, ContinuousOn (g k) (Icc 0 π))
    (c : Fin N → ℝ) : ContinuousOn (fun φ ↦ ∑ k, g k φ * c k) (Icc 0 π) :=
  (continuousOn_finsetSum Finset.univ fun k _ ↦
    (hg k).mul (continuousOn_const (c := c k))).congr fun _ _ ↦ by simp
private lemma quadForm_swap {N : ℕ} (c : ℝ) (F : Fin N → Fin N → ℝ → ℝ)
    (hint : ∀ j k, IntervalIntegrable (F j k) volume 0 π) (x : Fin N → ℝ) :
    c * (∫ φ in (0 : ℝ)..π, ∑ j : Fin N, ∑ k : Fin N, x j * x k * F j k φ) =
      x ⬝ᵥ (Matrix.of (fun j k ↦ c * ∫ φ in (0 : ℝ)..π, F j k φ) *ᵥ x) := by
  rw [integral_finsetSum fun j _ ↦ int_sum Finset.univ fun k _ ↦ (hint j k).const_mul _,
    Finset.mul_sum]; simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum fun k _ ↦ (hint j k).const_mul _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring
private lemma int_sin_pi : ∫ φ in (0 : ℝ)..π, sin φ = 2 := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun φ ↦ -cos φ) (fun φ _ ↦ (hasDerivAt_cos φ).neg
    |>.congr_deriv (neg_neg _)) (continuous_sin.intervalIntegrable _ _)]; simp; norm_num
private lemma int_two_pi_trig (a b c : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * π), ((a + b * cos θ) + c * sin θ)) = 2 * π * a := by
  have hc : Continuous fun θ ↦ (a + b * cos θ) + c * sin θ := (continuous_const.add
    (continuous_const.mul continuous_cos)).add (continuous_const.mul continuous_sin)
  rw [integral_eq_sub_of_hasDerivAt (f := fun θ ↦ a * θ + b * sin θ - c * cos θ)
    (fun θ _ ↦ (((((hasDerivAt_id θ).const_mul a).add ((hasDerivAt_sin θ).const_mul b)).sub
      ((hasDerivAt_cos θ).const_mul c)).congr_deriv (by ring))) (hc.intervalIntegrable _ _)]
  simp; ring

/-! ### Spherical Shell Surface Mass Integral -/
/-- Total mass $m = 4\pi \rho h r^2$ of a thin spherical shell. -/
def shellMass (ρ h r : ℝ) : ℝ := 4 * π * ρ * h * r ^ 2
lemma shellMass_def (ρ h r : ℝ) : shellMass ρ h r = 4 * π * ρ * h * r ^ 2 := by rfl
/-- Positivity of `shellMass ρ h r` for positive density, thickness, and radius. -/
theorem shellMass_pos {ρ h r : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hr : 0 < r) : 0 < shellMass ρ h r :=
  by rw [shellMass_def]; positivity
/-- Surface mass integral over $(\phi, \theta) \in [0, \pi] \times [0, 2\pi]$ on a thin shell. -/
def shellSurfaceIntegral (ρ h r : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..π, ∫ θ in (0 : ℝ)..(2 * π), f φ θ * (ρ * h * r ^ 2 * sin φ)
lemma shellSurfaceIntegral_def (ρ h r : ℝ) (f : ℝ → ℝ → ℝ) : shellSurfaceIntegral ρ h r f =
    ∫ φ in (0 : ℝ)..π, ∫ θ in (0 : ℝ)..(2 * π), f φ θ * (ρ * h * r ^ 2 * sin φ) := by rfl
/-- Reduction of `shellSurfaceIntegral` for an azimuth-independent integrand $g(\phi)$. -/
theorem shellSurfaceIntegral_azimuthIndep (ρ h r : ℝ) (g : ℝ → ℝ) :
    shellSurfaceIntegral ρ h r (fun φ _ ↦ g φ) =
      2 * π * ρ * h * r ^ 2 * ∫ φ in (0 : ℝ)..π, g φ * sin φ := by
  rw [shellSurfaceIntegral_def]; simp_rw [integral_const, sub_zero, smul_eq_mul,
    show ∀ φ, 2 * π * (g φ * (ρ * h * r ^ 2 * sin φ)) = (2 * π * ρ * h * r ^ 2) * (g φ * sin φ)
      by intro φ; ring, integral_const_mul]
/-- Integrating `1` against the spherical shell surface mass element yields `shellMass ρ h r`. -/
theorem shellSurfaceIntegral_const_one (ρ h r : ℝ) :
    shellSurfaceIntegral ρ h r (fun _ _ ↦ 1) = shellMass ρ h r := by
  rw [shellSurfaceIntegral_azimuthIndep, shellMass_def]; simp only [one_mul, int_sin_pi]; ring

/-! ### Section 2.3: Kinetic Energy and Elastic Mass Matrix -/
/-- Isotropic $3 \times 3$ translational mass matrix $\boldsymbol{m} = m \boldsymbol{1}$. -/
def translationalMassMatrix (m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := m • 1
lemma translationalMassMatrix_def (m : ℝ) : translationalMassMatrix m = m • 1 := by rfl
@[simp, grind =] theorem translationalMassMatrix_mulVec (m : ℝ) (v : Fin 3 → ℝ) :
    translationalMassMatrix m *ᵥ v = m • v := by
  rw [translationalMassMatrix_def, Matrix.smul_mulVec, Matrix.one_mulVec]
/-- Symmetry of `translationalMassMatrix m`. -/
theorem translationalMassMatrix_isSymm (m : ℝ) : (translationalMassMatrix m).IsSymm := by
  rw [translationalMassMatrix_def]; exact Matrix.isSymm_one.smul m
/-- Positive definiteness of `translationalMassMatrix m` for `0 < m`. -/
theorem translationalMassMatrix_posDef {m : ℝ} (hm : 0 < m) : (translationalMassMatrix m).PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨translationalMassMatrix_isSymm m, fun x hx ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [star_trivial, translationalMassMatrix_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hm (lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)))⟩
/-- Total surface kinetic energy $\mathcal{T}$ of a thin spherical shell. -/
def totalKineticEnergy (ρ h r : ℝ) (dr_dma : ℝ → ℝ → Fin 3 → ℝ) : ℝ :=
  (1 / 2) * shellSurfaceIntegral ρ h r (fun φ θ ↦ dr_dma φ θ ⬝ᵥ dr_dma φ θ)
lemma totalKineticEnergy_def (ρ h r : ℝ) (dr_dma : ℝ → ℝ → Fin 3 → ℝ) : totalKineticEnergy ρ h r
    dr_dma = (1 / 2) * shellSurfaceIntegral ρ h r (fun φ θ ↦ dr_dma φ θ ⬝ᵥ dr_dma φ θ) := by rfl
/-- Translational kinetic energy $\mathcal{T}_x$. -/
def translationalKineticEnergy (m : ℝ) (dr_sa : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * (dr_sa ⬝ᵥ (translationalMassMatrix m *ᵥ dr_sa))
lemma translationalKineticEnergy_def (m : ℝ) (dr_sa : Fin 3 → ℝ) : translationalKineticEnergy m
    dr_sa = (1 / 2) * (dr_sa ⬝ᵥ (translationalMassMatrix m *ᵥ dr_sa)) := by rfl
/-- Scalar dot-product form of `translationalKineticEnergy`. -/
theorem translationalKineticEnergy_eq (m : ℝ) (dr_sa : Fin 3 → ℝ) :
    translationalKineticEnergy m dr_sa = (1 / 2) * m * (dr_sa ⬝ᵥ dr_sa) := by
  rw [translationalKineticEnergy_def, translationalMassMatrix_mulVec, dotProduct_smul,
    smul_eq_mul]; ring
/-- Elastic shell kinetic energy integral $\mathcal{T}_s$. -/
def shellKineticEnergyIntegral (ρ h r : ℝ) (dr_dmc : ℝ → Fin 3 → ℝ) : ℝ :=
  (1 / 2) * shellSurfaceIntegral ρ h r (fun φ _ ↦ dr_dmc φ ⬝ᵥ dr_dmc φ)
lemma shellKineticEnergyIntegral_def (ρ h r : ℝ) (dr_dmc : ℝ → Fin 3 → ℝ) :
    shellKineticEnergyIntegral ρ h r dr_dmc =
      (1 / 2) * shellSurfaceIntegral ρ h r (fun φ _ ↦ dr_dmc φ ⬝ᵥ dr_dmc φ) := by rfl
/-- Rayleigh–Ritz elastic mass matrix $\boldsymbol{M}_{ee} \in \mathbb{R}^{N \times N}$. -/
def elasticMassMatrix {N : ℕ} (ρ h r : ℝ) (B : ModalBasis N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ 2 * π * ρ * h * ∫ φ in (0 : ℝ)..π,
    (B.psiPhi j φ * B.psiPhi k φ + B.psiR j φ * B.psiR k φ) * (r ^ 2 * sin φ)
lemma elasticMassMatrix_def {N : ℕ} (ρ h r : ℝ) (B : ModalBasis N) :
    elasticMassMatrix ρ h r B = Matrix.of fun j k ↦ 2 * π * ρ * h * ∫ φ in (0 : ℝ)..π,
      (B.psiPhi j φ * B.psiPhi k φ + B.psiR j φ * B.psiR k φ) * (r ^ 2 * sin φ) := by rfl
@[simp, grind =] theorem elasticMassMatrix_apply {N : ℕ} (ρ h r : ℝ) (B : ModalBasis N)
    (j k : Fin N) : elasticMassMatrix ρ h r B j k = 2 * π * ρ * h * ∫ φ in (0 : ℝ)..π,
      (B.psiPhi j φ * B.psiPhi k φ + B.psiR j φ * B.psiR k φ) * (r ^ 2 * sin φ) := by rfl
/-- Orthogonality of `frameTransformSE φ θ` preserves Euclidean dot products. -/
theorem frameTransformSE_mulVec_dotProduct_self (φ θ : ℝ) (v : Fin 3 → ℝ) :
    (frameTransformSE φ θ *ᵥ v) ⬝ᵥ (frameTransformSE φ θ *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, frameTransformSE_transpose_mul_self,
    Matrix.vecMul_one]
/-- Quadratic-form identity for `shellKineticEnergyIntegral` on continuous modal shape functions. -/
theorem shellKineticEnergyIntegral_eq_quadForm {N : ℕ} (ρ h r : ℝ) (B : ModalBasis N)
    (hPhi : ∀ k, ContinuousOn (B.psiPhi k) (Icc 0 π)) (hR : ∀ k, ContinuousOn (B.psiR k) (Icc 0 π))
    (dη : Fin N → ℝ) : shellKineticEnergyIntegral ρ h r (shellDeformationVec B dη) =
      (1 / 2) * (dη ⬝ᵥ (elasticMassMatrix ρ h r B *ᵥ dη)) := by
  have hint (j k : Fin N) : IntervalIntegrable (fun φ ↦
      (B.psiPhi j φ * B.psiPhi k φ + B.psiR j φ * B.psiR k φ) * (r ^ 2 * sin φ)) volume 0 π :=
    ContinuousOn.intervalIntegrable_of_Icc pi_nonneg ((((hPhi j).mul (hPhi k)).add
      ((hR j).mul (hR k))).mul (continuousOn_const.mul continuous_sin.continuousOn))
  rw [shellKineticEnergyIntegral_def, shellSurfaceIntegral_azimuthIndep, elasticMassMatrix_def,
    ← quadForm_swap (2 * π * ρ * h) _ hint dη, mul_assoc (2 * π * ρ * h) (r ^ 2),
    ← integral_const_mul (r ^ 2)]; congr 2; refine integral_congr fun φ _ ↦ ?_
  simp only [dotProduct, Fin.sum_univ_three, shellDeformationVec_zero, shellDeformationVec_one,
    shellDeformationVec_two, mul_zero, add_zero, meridionalDisp_def, radialDisp_def,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Exact kinetic-energy decomposition for a rotation-constrained spherical shell. -/
theorem totalKineticEnergy_constrained_eq {N : ℕ} (ρ h r : ℝ) (B : ModalBasis N)
    (hPhi : ∀ k, ContinuousOn (B.psiPhi k) (Icc 0 π)) (hR : ∀ k, ContinuousOn (B.psiR k) (Icc 0 π))
    (dr_sa : Fin 3 → ℝ) (dη : Fin N → ℝ) : totalKineticEnergy ρ h r
      (fun φ θ ↦ dr_sa + frameTransformSE φ θ *ᵥ shellDeformationVec B dη φ) =
      translationalKineticEnergy (shellMass ρ h r) dr_sa +
        shellKineticEnergyIntegral ρ h r (shellDeformationVec B dη) + 2 * π * ρ * h * r ^ 2 *
          dr_sa 2 * ∫ φ in (0 : ℝ)..π, (verticalModalRow B φ ⬝ᵥ dη) * sin φ := by
  let w := shellDeformationVec B dη
  have hinner (φ : ℝ) : (∫ θ in (0 : ℝ)..(2 * π), ((dr_sa + frameTransformSE φ θ *ᵥ w φ) ⬝ᵥ
      (dr_sa + frameTransformSE φ θ *ᵥ w φ)) * (ρ * h * r ^ 2 * sin φ)) = 2 * π * ρ * h * r ^ 2 *
        (((dr_sa ⬝ᵥ dr_sa) * sin φ + (w φ ⬝ᵥ w φ) * sin φ) +
          2 * dr_sa 2 * ((verticalModalRow B φ ⬝ᵥ dη) * sin φ)) := by
    let s := ρ * h * r ^ 2 * sin φ
    let q := 2 * (cos φ * meridionalDisp B dη φ + sin φ * radialDisp B dη φ) * s
    rw [integral_congr fun θ _ ↦ show ((dr_sa + frameTransformSE φ θ *ᵥ w φ) ⬝ᵥ
        (dr_sa + frameTransformSE φ θ *ᵥ w φ)) * s = ((((dr_sa ⬝ᵥ dr_sa) + (w φ ⬝ᵥ w φ) +
          2 * dr_sa 2 * (verticalModalRow B φ ⬝ᵥ dη)) * s + q * dr_sa 0 * cos θ) +
          q * dr_sa 1 * sin θ) by
      rw [show (dr_sa + frameTransformSE φ θ *ᵥ w φ) ⬝ᵥ (dr_sa + frameTransformSE φ θ *ᵥ w φ) =
          (dr_sa ⬝ᵥ dr_sa) + 2 * (dr_sa ⬝ᵥ (frameTransformSE φ θ *ᵥ w φ)) + (w φ ⬝ᵥ w φ) by
        rw [← frameTransformSE_mulVec_dotProduct_self φ θ (w φ)]
        simp only [dotProduct_add, dotProduct_comm]; ring,
        ← frameTransformSE_mulVec_shellDeformationVec_two B dη φ θ]
      simp only [w, q, frameTransformSE_def, frameTransformES_def, rotY_def, rotZ_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, shellDeformationVec_zero, shellDeformationVec_one,
        shellDeformationVec_two]; ring, int_two_pi_trig]; dsimp only [s]; ring
  have hi_sa : IntervalIntegrable (fun φ ↦ (dr_sa ⬝ᵥ dr_sa) * sin φ) volume 0 π :=
    (continuous_const.mul continuous_sin).intervalIntegrable _ _
  have hi_w : IntervalIntegrable (fun φ ↦ (w φ ⬝ᵥ w φ) * sin φ) volume 0 π :=
    ContinuousOn.intervalIntegrable_of_Icc pi_nonneg (((((cont_linComb hPhi dη).mul
      (cont_linComb hPhi dη)).add ((cont_linComb hR dη).mul (cont_linComb hR dη))).mul
      continuous_sin.continuousOn).congr fun φ _ ↦ by
        simp [w, meridionalDisp_def, radialDisp_def, dotProduct, Fin.sum_univ_three])
  have hi_v : IntervalIntegrable (fun φ ↦ 2 * dr_sa 2 * ((verticalModalRow B φ ⬝ᵥ dη) * sin φ))
      volume 0 π := (ContinuousOn.intervalIntegrable_of_Icc pi_nonneg ((cont_linComb (fun k ↦
        (continuous_sin.neg.continuousOn.mul (hPhi k)).add
          (continuous_cos.continuousOn.mul (hR k))) dη).mul
        continuous_sin.continuousOn)).const_mul _
  rw [totalKineticEnergy_def, shellSurfaceIntegral_def, integral_congr fun φ _ ↦ hinner φ,
    integral_const_mul, integral_add (hi_sa.add hi_w) hi_v, integral_add hi_sa hi_w,
    integral_const_mul, integral_const_mul, int_sin_pi, translationalKineticEnergy_eq,
    shellMass_def, shellKineticEnergyIntegral_def, shellSurfaceIntegral_azimuthIndep]; ring
private lemma cont_poly (p : Polynomial ℝ) : Continuous fun x ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt
private lemma cont_leg (n : ℕ) : Continuous (legendrePolar n) := (cont_poly _).comp continuous_cos
private lemma cont_legDeriv (n : ℕ) : Continuous (legendrePolarDeriv n) := by
  rw [funext (legendrePolarDeriv_eq n)]
  exact continuous_sin.neg.mul ((cont_poly _).comp continuous_cos)
private lemma int_cos_sin {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ φ in (0 : ℝ)..π, g (cos φ) * sin φ = ∫ x in (-1 : ℝ)..1, g x := by
  have hsub := integral_comp_mul_deriv (a := (0 : ℝ)) (b := π) (f := cos) (f' := fun φ ↦ -sin φ)
    (g := g) (fun φ _ ↦ hasDerivAt_cos φ) continuous_sin.neg.continuousOn hg
  rw [cos_zero, cos_pi, integral_symm (-1 : ℝ) 1, show (∫ φ in (0 : ℝ)..π, (g ∘ cos) φ * -sin φ) =
    -(∫ φ in (0 : ℝ)..π, g (cos φ) * sin φ) by
      simp_rw [Function.comp_apply, mul_neg, integral_neg]] at hsub; linarith
/-- Polar orthogonality integral for `legendrePolar`. -/
theorem integral_legendrePolar_mul (m n : ℕ) :
    ∫ φ in (0 : ℝ)..π, legendrePolar m φ * legendrePolar n φ * sin φ =
      if m = n then 2 / (2 * (m : ℝ) + 1) else 0 := by
  simpa only [legendrePolar_def, Polynomial.integral_legendre_mul_legendre] using
    int_cos_sin (g := fun x ↦ (Polynomial.legendre m).eval x * (Polynomial.legendre n).eval x)
      ((cont_poly _).mul (cont_poly _))
/-- Closed-form vertical modal momentum integral for a degree-`n` polar Legendre mode. -/
theorem integral_legendreMode_vertical_sin (n : ℕ) (γ : ℝ) :
    ∫ φ in (0 : ℝ)..π, (-sin φ * legendrePolarDeriv n φ + cos φ * (γ * legendrePolar n φ)) *
      sin φ = if n = 1 then (2 / 3) * (γ + 2) else 0 := by
  let g : ℝ → ℝ := fun φ ↦ -sin φ ^ 2 * legendrePolar n φ
  let g' : ℝ → ℝ := fun φ ↦
    -2 * sin φ * cos φ * legendrePolar n φ - sin φ ^ 2 * legendrePolarDeriv n φ
  have hg_d (φ : ℝ) : HasDerivAt g (g' φ) φ :=
    ((((hasDerivAt_pow 2 (sin φ)).comp φ (hasDerivAt_sin φ)).neg).mul
      (legendrePolarDeriv_eq n φ ▸ hasDerivAt_legendrePolar n φ)).congr_deriv (by
        simp only [g', Function.comp_apply, Pi.neg_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
          pow_one]; ring)
  have hg_c : Continuous g' := (((continuous_const.mul continuous_sin).mul continuous_cos).mul
    (cont_leg n)).sub ((continuous_sin.pow 2).mul (cont_legDeriv n))
  have hftc := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := π) (fun φ _ ↦ hg_d φ)
    (hg_c.intervalIntegrable 0 π)
  rw [show g π = 0 by simp [g], show g 0 = 0 by simp [g], sub_self] at hftc
  simp_rw [show ∀ φ, (-sin φ * legendrePolarDeriv n φ + cos φ * (γ * legendrePolar n φ)) * sin φ =
      g' φ + (γ + 2) * (legendrePolar 1 φ * legendrePolar n φ * sin φ) by
    intro φ; rw [legendrePolar_one]; dsimp [g']; ring]
  have hi2 : IntervalIntegrable (fun φ ↦ (γ + 2) * (legendrePolar 1 φ * legendrePolar n φ *
      sin φ)) volume 0 π :=
    ((((cont_leg 1).mul (cont_leg n)).mul continuous_sin).intervalIntegrable 0 π).const_mul _
  rw [integral_add (hg_c.intervalIntegrable 0 π) hi2, hftc, zero_add, integral_const_mul,
    integral_legendrePolar_mul 1 n]
  by_cases hn : n = 1; · subst hn; simp; ring
  · simp [hn, Ne.symm hn]
/-- For `n ≠ 1` and arbitrary radial ratio `γ`, the vertical modal momentum integral vanishes. -/
theorem integral_legendreMode_vertical_sin_of_ne_one {n : ℕ} (hn : n ≠ 1) (γ : ℝ) :
    ∫ φ in (0 : ℝ)..π, (-sin φ * legendrePolarDeriv n φ + cos φ * (γ * legendrePolar n φ)) *
      sin φ = 0 := by rw [integral_legendreMode_vertical_sin]; simp [hn]
/-- On the zero-thickness $n = 1$ upper branch (`-1 < ν < 1`), vertical modal momentum vanishes. -/
theorem integral_legendreMode_vertical_sin_one_zero_thickness {ν : ℝ} (hν_gt : -1 < ν)
    (hν_lt : ν < 1) (r_s : ℝ) : ∫ φ in (0 : ℝ)..π, (-sin φ * legendrePolarDeriv 1 φ +
      cos φ * (radialModeRatio ν (shellOmegaSqUpper 1 ν 0 r_s) * legendrePolar 1 φ)) * sin φ = 0 :=
  by rw [shellOmegaSqUpper_one_zero_thickness hν_gt hν_lt r_s,
      radialModeRatio_membrane_one hν_gt hν_lt, integral_legendreMode_vertical_sin]; norm_num
/-- Unconditional kinetic-energy decoupling on `sphericalDeformationBasis ν 0 r` (`-1 < ν < 1`). -/
theorem totalKineticEnergy_sphericalDeformationBasis_zero_thickness {ν : ℝ} (hν_gt : -1 < ν)
    (hν_lt : ν < 1) (ρ h r : ℝ) (dr_sa dη : Fin 3 → ℝ) :
    totalKineticEnergy ρ h r (fun φ θ ↦ dr_sa + frameTransformSE φ θ *ᵥ
        shellDeformationVec (sphericalDeformationBasis ν 0 r) dη φ) =
      translationalKineticEnergy (shellMass ρ h r) dr_sa +
        (1 / 2) * (dη ⬝ᵥ (elasticMassMatrix ρ h r (sphericalDeformationBasis ν 0 r) *ᵥ dη)) := by
  let B := sphericalDeformationBasis ν 0 r
  have hPhi (k : Fin 3) : ContinuousOn (B.psiPhi k) (Icc 0 π) := by
    fin_cases k <;> simp only [B, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    exacts [continuousOn_const, (cont_legDeriv 1).continuousOn, (cont_legDeriv 2).continuousOn]
  have hR (k : Fin 3) : ContinuousOn (B.psiR k) (Icc 0 π) := by
    fin_cases k <;> simp only [B, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    exacts [continuousOn_const, continuousOn_const.mul (cont_leg 1).continuousOn,
      continuousOn_const.mul (cont_leg 2).continuousOn]
  have hmode (k : Fin 3) : ∫ φ in (0 : ℝ)..π, verticalModalRow B φ k * sin φ = 0 := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simpa [B] using integral_legendreMode_vertical_sin_of_ne_one (n := 0) (by decide) 1
    · simpa [B] using integral_legendreMode_vertical_sin_one_zero_thickness hν_gt hν_lt r
    · simpa [B] using integral_legendreMode_vertical_sin_of_ne_one (n := 2) (by decide) _
  have hi (k : Fin 3) : IntervalIntegrable (fun φ ↦ dη k * (verticalModalRow B φ k * sin φ))
      volume 0 π := (ContinuousOn.intervalIntegrable_of_Icc pi_nonneg
        (((continuous_sin.neg.continuousOn.mul (hPhi k)).add
          (continuous_cos.continuousOn.mul (hR k))).mul continuous_sin.continuousOn)).const_mul _
  rw [totalKineticEnergy_constrained_eq ρ h r B hPhi hR,
    shellKineticEnergyIntegral_eq_quadForm ρ h r B hPhi hR,
    show (∫ φ in (0 : ℝ)..π, (verticalModalRow B φ ⬝ᵥ dη) * sin φ) = 0 by
      rw [show (fun φ ↦ (verticalModalRow B φ ⬝ᵥ dη) * sin φ) = fun φ ↦
          ∑ k : Fin 3, dη k * (verticalModalRow B φ k * sin φ) by
        ext φ; simp only [dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, integral_finsetSum fun k _ ↦ hi k]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hmode k, mul_zero],
    mul_zero, add_zero]
/-- Symmetry of the Rayleigh–Ritz elastic mass matrix `elasticMassMatrix ρ h r B`. -/
theorem elasticMassMatrix_isSymm {N : ℕ} (ρ h r : ℝ) (B : ModalBasis N) :
    (elasticMassMatrix ρ h r B).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, elasticMassMatrix_apply]
  exact congrArg _ (integral_congr fun φ _ ↦ by ring)
/-- Positive semidefiniteness of `elasticMassMatrix` for `0 ≤ ρ * h` and continuous modes. -/
theorem elasticMassMatrix_posSemidef {N : ℕ} {ρ h : ℝ} (hρh : 0 ≤ ρ * h) (r : ℝ)
    (B : ModalBasis N) (hPhi : ∀ k, ContinuousOn (B.psiPhi k) (Icc 0 π))
    (hR : ∀ k, ContinuousOn (B.psiR k) (Icc 0 π)) : (elasticMassMatrix ρ h r B).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨elasticMassMatrix_isSymm ρ h r B, fun x ↦ ?_⟩
  rw [star_trivial]; have hquad := shellKineticEnergyIntegral_eq_quadForm ρ h r B hPhi hR x
  have hsurf : 0 ≤ shellKineticEnergyIntegral ρ h r (shellDeformationVec B x) := by
    rw [shellKineticEnergyIntegral_def, shellSurfaceIntegral_azimuthIndep]
    have hint : 0 ≤ ∫ φ in (0 : ℝ)..π,
        (shellDeformationVec B x φ ⬝ᵥ shellDeformationVec B x φ) * sin φ :=
      integral_nonneg pi_nonneg fun φ hφ ↦ mul_nonneg (by
        simp only [dotProduct, Fin.sum_univ_three, shellDeformationVec_zero,
          shellDeformationVec_one, shellDeformationVec_two, mul_zero, add_zero]
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (sin_nonneg_of_mem_Icc hφ)
    have hc : 0 ≤ (1 / 2) * (2 * π * (ρ * h) * r ^ 2) := by positivity
    nlinarith
  linarith
private abbrev S3 := sphericalDeformationBasis
private abbrev S4 := sphericalFourModeBasis
private abbrev rRatio (n : ℕ) (ν h_s r_s : ℝ) : ℝ :=
  radialModeRatio ν (shellOmegaSqUpper n ν h_s r_s)
private def evalQ (c : ℝ × ℝ × ℝ) (x : ℝ) : ℝ := c.1 + c.2.1 * x + c.2.2 * x ^ 2
private def qInt (a b : ℝ × ℝ × ℝ) : ℝ := 2 * (a.1 * b.1) +
  (2 / 3) * (a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1) + (2 / 5) * (a.2.2 * b.2.2)
private lemma int_polar_poly4 {F : ℝ → ℝ} (c₀ c₁ c₂ c₃ c₄ : ℝ) (heq : ∀ φ ∈ Ioo 0 π,
    F φ = (c₀ + c₁ * cos φ + c₂ * cos φ ^ 2 + c₃ * cos φ ^ 3 + c₄ * cos φ ^ 4) * sin φ) :
    IntervalIntegrable F volume 0 π ∧
      (∫ φ in (0 : ℝ)..π, F φ) = 2 * c₀ + (2 / 3) * c₂ + (2 / 5) * c₄ := by
  let g : ℝ → ℝ := fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4
  let P : ℝ → ℝ := fun x ↦
    c₀ * x + (c₁ / 2) * x ^ 2 + (c₂ / 3) * x ^ 3 + (c₃ / 4) * x ^ 4 + (c₄ / 5) * x ^ 5
  have hg : Continuous g := ((((continuous_const.add (continuous_const.mul continuous_id)).add
    (continuous_const.mul (continuous_id.pow 2))).add (continuous_const.mul
    (continuous_id.pow 3))).add (continuous_const.mul (continuous_id.pow 4)))
  have hP (x : ℝ) : HasDerivAt P (g x) x := by
    have hp (n : ℕ) (a : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y ^ n) (a * (n * x ^ (n - 1))) x :=
      (hasDerivAt_pow n x).const_mul a
    exact (((((hasDerivAt_id x).const_mul c₀).add (hp 2 (c₁ / 2))).add (hp 3 (c₂ / 3))).add
      (hp 4 (c₃ / 4))).add (hp 5 (c₄ / 5)) |>.congr_deriv (by dsimp [g]; norm_num; ring)
  have hFi : IntegrableOn F (Ioc 0 π) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le pi_nonneg).mp (((hg.comp
      continuous_cos).mul continuous_sin).intervalIntegrable 0 π)).mono_set
      Ioo_subset_Ioc_self).congr_fun (fun φ hφ ↦ (heq φ hφ).symm) measurableSet_Ioo
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le pi_nonneg).mpr hFi, ?_⟩
  rw [show (∫ φ in (0 : ℝ)..π, F φ) = ∫ φ in (0 : ℝ)..π, g (cos φ) * sin φ by
    rw [integral_of_le pi_nonneg, integral_of_le pi_nonneg,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo heq, int_cos_sin hg,
    integral_eq_sub_of_hasDerivAt (fun x _ ↦ hP x) (hg.intervalIntegrable _ _)]; dsimp [P]; ring
private def mDiag (ν h_s r_s : ℝ) : Fin 3 → ℝ
  | 0 => 2 | 1 => (2 / 3) * (2 + rRatio 1 ν h_s r_s ^ 2)
  | 2 => (2 / 5) * (6 + rRatio 2 ν h_s r_s ^ 2)
private lemma mass_deform_eq (ρ h r ν h_s r_s : ℝ) (j k : Fin 3) :
    elasticMassMatrix ρ h r (S3 ν h_s r_s) j k =
      if j = k then 2 * π * ρ * h * r ^ 2 * mDiag ν h_s r_s j else 0 := by
  let fP : Fin 3 → ℝ × ℝ := ![((0 : ℝ), 0), (-1, 0), (0, -3)]
  let fR : Fin 3 → ℝ × ℝ × ℝ := ![(1, 0, 0), (0, rRatio 1 ν h_s r_s, 0),
    (-rRatio 2 ν h_s r_s / 2, 0, 3 * rRatio 2 ν h_s r_s / 2)]
  let p : ℝ × ℝ × ℝ := ((fP j).1 * (fP k).1, (fP j).1 * (fP k).2 + (fP j).2 * (fP k).1,
    (fP j).2 * (fP k).2); let rj := fR j; let rk := fR k
  have hP (i : Fin 3) (φ : ℝ) : (S3 ν h_s r_s).psiPhi i φ = ((fP i).1 + (fP i).2 * cos φ) * sin φ :=
    by fin_cases i <;> simp [fP, legendrePolarDeriv_two]; ring
  have hR (i : Fin 3) (φ : ℝ) : (S3 ν h_s r_s).psiR i φ = evalQ (fR i) (cos φ) := by
    fin_cases i <;> simp [fR, evalQ, legendrePolar_two]; ring
  have hint := (int_polar_poly4 (F := fun φ ↦ ((S3 ν h_s r_s).psiPhi j φ *
      (S3 ν h_s r_s).psiPhi k φ + (S3 ν h_s r_s).psiR j φ * (S3 ν h_s r_s).psiR k φ) * sin φ)
    (p.1 + rj.1 * rk.1) (p.2.1 + rj.1 * rk.2.1 + rj.2.1 * rk.1)
    (p.2.2 - p.1 + rj.1 * rk.2.2 + rj.2.1 * rk.2.1 + rj.2.2 * rk.1)
    (-p.2.1 + rj.2.1 * rk.2.2 + rj.2.2 * rk.2.1) (-p.2.2 + rj.2.2 * rk.2.2) fun φ _ ↦ by
      rw [hP j φ, hP k φ, hR j φ, hR k φ]; dsimp only [p, rj, rk, evalQ]
      linear_combination sin φ * ((fP j).1 + (fP j).2 * cos φ) *
        ((fP k).1 + (fP k).2 * cos φ) * sin_sq_add_cos_sq φ).2
  rw [elasticMassMatrix_apply, show (∫ φ in (0 : ℝ)..π, ((S3 ν h_s r_s).psiPhi j φ *
      (S3 ν h_s r_s).psiPhi k φ + (S3 ν h_s r_s).psiR j φ * (S3 ν h_s r_s).psiR k φ) *
      (r ^ 2 * sin φ)) = r ^ 2 * ∫ φ in (0 : ℝ)..π, ((S3 ν h_s r_s).psiPhi j φ *
        (S3 ν h_s r_s).psiPhi k φ + (S3 ν h_s r_s).psiR j φ * (S3 ν h_s r_s).psiR k φ) * sin φ by
    rw [← integral_const_mul]; exact integral_congr fun φ _ ↦ by ring, hint]
  fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mDiag,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, p, rj, rk, fP, fR, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
/-- Breathing-mode `(0, 0)` entry of `elasticMassMatrix` on `sphericalDeformationBasis`. -/
theorem elasticMassMatrix_sphericalDeformationBasis_zero_zero (ρ h r ν h_s r_s : ℝ) :
    elasticMassMatrix ρ h r (sphericalDeformationBasis ν h_s r_s) 0 0 = shellMass ρ h r := by
  rw [mass_deform_eq, shellMass_def]; simp [mDiag]; ring
/-- Mode-`1` diagonal entry of `elasticMassMatrix` on `sphericalDeformationBasis`. -/
theorem elasticMassMatrix_sphericalDeformationBasis_one_one (ρ h r ν h_s r_s : ℝ) :
    elasticMassMatrix ρ h r (sphericalDeformationBasis ν h_s r_s) 1 1 = (4 / 3) * π * ρ * h *
      r ^ 2 * (2 + radialModeRatio ν (shellOmegaSqUpper 1 ν h_s r_s) ^ 2) := by
  rw [mass_deform_eq]; simp [mDiag]; ring
/-- Mode-`2` diagonal entry of `elasticMassMatrix` on `sphericalDeformationBasis`. -/
theorem elasticMassMatrix_sphericalDeformationBasis_two_two (ρ h r ν h_s r_s : ℝ) :
    elasticMassMatrix ρ h r (sphericalDeformationBasis ν h_s r_s) 2 2 = (4 / 5) * π * ρ * h *
      r ^ 2 * (6 + radialModeRatio ν (shellOmegaSqUpper 2 ν h_s r_s) ^ 2) := by
  rw [mass_deform_eq]; simp [mDiag]; ring
/-- Every off-diagonal entry of `elasticMassMatrix` on `sphericalDeformationBasis` vanishes. -/
theorem elasticMassMatrix_sphericalDeformationBasis_eq_zero_of_ne (ρ h r ν h_s r_s : ℝ)
    {j k : Fin 3} (hjk : j ≠ k) :
    elasticMassMatrix ρ h r (sphericalDeformationBasis ν h_s r_s) j k = 0 := by
  rw [mass_deform_eq]; simp [hjk]
private lemma posDef_of_diag {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hsym : M.IsSymm)
    (hoff : ∀ j k : Fin N, j ≠ k → M j k = 0) (hd : ∀ i : Fin N, 0 < M i i) : M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [star_trivial, show x ⬝ᵥ (M *ᵥ x) = ∑ j : Fin N, M j j * (x j * x j) by
    simp only [dotProduct, Matrix.mulVec]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hoff j k hkj.symm, zero_mul])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; ring]
  exact lt_of_lt_of_le (mul_pos (hd i) (mul_self_pos.mpr hi))
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hd j).le (mul_self_nonneg _)) (Finset.mem_univ i))
/-- Strict positive definiteness of `elasticMassMatrix` on `sphericalDeformationBasis`. -/
theorem elasticMassMatrix_sphericalDeformationBasis_posDef {ρ h r : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (hr : 0 < r) (ν h_s r_s : ℝ) :
    (elasticMassMatrix ρ h r (sphericalDeformationBasis ν h_s r_s)).PosDef := by
  refine posDef_of_diag (elasticMassMatrix_isSymm _ _ _ _)
    (fun _ _ ↦ elasticMassMatrix_sphericalDeformationBasis_eq_zero_of_ne ρ h r ν h_s r_s) fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [elasticMassMatrix_sphericalDeformationBasis_zero_zero]; exact shellMass_pos hρ hh hr
  · rw [elasticMassMatrix_sphericalDeformationBasis_one_one]
    exact mul_pos (by positivity) (by nlinarith [sq_nonneg (rRatio 1 ν h_s r_s)])
  · rw [elasticMassMatrix_sphericalDeformationBasis_two_two]
    exact mul_pos (by positivity) (by nlinarith [sq_nonneg (rRatio 2 ν h_s r_s)])

/-! ### Section 2.4: Membrane Strains, Elastic Stiffness Matrix, and Gravitational Energy -/
/-- Axisymmetric meridional membrane strain $\frac{1}{r}(\partial_\phi u + v)$. -/
def meridionalStrain (r : ℝ) (u v : ℝ → ℝ) (φ : ℝ) : ℝ := (deriv u φ + v φ) / r
lemma meridionalStrain_def (r : ℝ) (u v : ℝ → ℝ) (φ : ℝ) :
    meridionalStrain r u v φ = (deriv u φ + v φ) / r := by rfl
/-- Axisymmetric circumferential membrane strain $\frac{1}{r}(u\cot\phi + v)$. -/
def circumferentialStrain (r : ℝ) (u v : ℝ → ℝ) (φ : ℝ) : ℝ := (u φ * cot φ + v φ) / r
lemma circumferentialStrain_def (r : ℝ) (u v : ℝ → ℝ) (φ : ℝ) :
    circumferentialStrain r u v φ = (u φ * cot φ + v φ) / r := by rfl
/-- Meridional modal strain vector $\zeta_{\phi\phi}(\phi)$. -/
def zetaPhiPhi {N : ℕ} (B : ModalBasis N) (φ : ℝ) : Fin N → ℝ :=
  fun k ↦ deriv (B.psiPhi k) φ + B.psiR k φ
lemma zetaPhiPhi_def {N : ℕ} (B : ModalBasis N) (φ : ℝ) :
    zetaPhiPhi B φ = fun k ↦ deriv (B.psiPhi k) φ + B.psiR k φ := by rfl
@[simp, grind =] theorem zetaPhiPhi_apply {N : ℕ} (B : ModalBasis N) (φ : ℝ) (k : Fin N) :
    zetaPhiPhi B φ k = deriv (B.psiPhi k) φ + B.psiR k φ := by rfl
/-- Circumferential modal strain vector $\zeta_{\theta\theta}(\phi)$. -/
def zetaThetaTheta {N : ℕ} (B : ModalBasis N) (φ : ℝ) : Fin N → ℝ :=
  fun k ↦ B.psiPhi k φ * cot φ + B.psiR k φ
lemma zetaThetaTheta_def {N : ℕ} (B : ModalBasis N) (φ : ℝ) :
    zetaThetaTheta B φ = fun k ↦ B.psiPhi k φ * cot φ + B.psiR k φ := by rfl
@[simp, grind =] theorem zetaThetaTheta_apply {N : ℕ} (B : ModalBasis N) (φ : ℝ) (k : Fin N) :
    zetaThetaTheta B φ k = B.psiPhi k φ * cot φ + B.psiR k φ := by rfl
/-- Rayleigh–Ritz modal factorization of `meridionalStrain`. -/
theorem meridionalStrain_modal {N : ℕ} (r : ℝ) (B : ModalBasis N) (η : Fin N → ℝ) {φ : ℝ}
    (hdiff : ∀ k, DifferentiableAt ℝ (B.psiPhi k) φ) :
    meridionalStrain r (meridionalDisp B η) (radialDisp B η) φ = (zetaPhiPhi B φ ⬝ᵥ η) / r := by
  have hd : HasDerivAt (meridionalDisp B η) (∑ k, deriv (B.psiPhi k) φ * η k) φ :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (hdiff k).hasDerivAt.mul_const (η k)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ψ ↦ meridionalDisp_def B η ψ)
  rw [meridionalStrain_def, hd.deriv, radialDisp_def, dotProduct, ← Finset.sum_add_distrib]
  exact congrArg (· / r) (Finset.sum_congr rfl fun k _ ↦ by simp only [zetaPhiPhi_apply, add_mul])
/-- Rayleigh–Ritz modal factorization of `circumferentialStrain`. -/
theorem circumferentialStrain_modal {N : ℕ} (r : ℝ) (B : ModalBasis N) (η : Fin N → ℝ) (φ : ℝ) :
    circumferentialStrain r (meridionalDisp B η) (radialDisp B η) φ =
      (zetaThetaTheta B φ ⬝ᵥ η) / r := by
  rw [circumferentialStrain_def, meridionalDisp_def, radialDisp_def, dotProduct, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact congrArg (· / r) (Finset.sum_congr rfl fun k _ ↦ by simp only [zetaThetaTheta_apply]; ring)
/-- Removable pole-singularity identity on $\phi \in (0, \pi)$ for `legendrePolarDeriv`. -/
theorem legendrePolarDeriv_mul_cot_of_mem_Ioo (n : ℕ) {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    legendrePolarDeriv n φ * cot φ =
      -cos φ * (Polynomial.derivative (Polynomial.legendre n)).eval (cos φ) := by
  rw [legendrePolarDeriv_eq, cot_eq_cos_div_sin]; field_simp [(sin_pos_of_mem_Ioo hφ).ne']
/-- Gravitational potential energy $\mathcal{G}$ of the spherical shell buoy. -/
def gravitationalPotentialEnergy (m g : ℝ) (r_sa : Fin 3 → ℝ) : ℝ :=
  m * g * (inertialVertical ⬝ᵥ r_sa)
lemma gravitationalPotentialEnergy_def (m g : ℝ) (r_sa : Fin 3 → ℝ) :
    gravitationalPotentialEnergy m g r_sa = m * g * (inertialVertical ⬝ᵥ r_sa) := by rfl
/-- Surface mass integral of $-\vec{\boldsymbol{g}} \cdot \vec{\boldsymbol{r}}_{sa}$ equals
`gravitationalPotentialEnergy`. -/
theorem shellSurfaceIntegral_gravity (ρ h r g : ℝ) (r_sa : Fin 3 → ℝ) :
    shellSurfaceIntegral ρ h r (fun _ _ ↦ -((-g • inertialVertical) ⬝ᵥ r_sa)) =
      gravitationalPotentialEnergy (shellMass ρ h r) g r_sa := by
  simp_rw [show -((-g • inertialVertical) ⬝ᵥ r_sa) = g * (inertialVertical ⬝ᵥ r_sa) by
    rw [smul_dotProduct, smul_eq_mul]; ring]
  rw [shellSurfaceIntegral_azimuthIndep, gravitationalPotentialEnergy_def, shellMass_def,
    integral_const_mul, int_sin_pi]; ring
/-- Axisymmetric shell membrane strain energy integral $\mathcal{U}_s$. -/
def shellStrainEnergyIntegral (E h ν r : ℝ) (ε_φ ε_θ : ℝ → ℝ) : ℝ :=
  (1 / 2) * (E * h / (1 - ν ^ 2)) * ∫ φ in (0 : ℝ)..π, ∫ _θ in (0 : ℝ)..(2 * π),
    (ε_φ φ ^ 2 + ε_θ φ ^ 2 + 2 * ν * ε_φ φ * ε_θ φ) * (r ^ 2 * sin φ)
lemma shellStrainEnergyIntegral_def (E h ν r : ℝ) (ε_φ ε_θ : ℝ → ℝ) :
    shellStrainEnergyIntegral E h ν r ε_φ ε_θ = (1 / 2) * (E * h / (1 - ν ^ 2)) *
      ∫ φ in (0 : ℝ)..π, ∫ _θ in (0 : ℝ)..(2 * π),
        (ε_φ φ ^ 2 + ε_θ φ ^ 2 + 2 * ν * ε_φ φ * ε_θ φ) * (r ^ 2 * sin φ) := by rfl
/-- Total shell potential energy $\Pi = \mathcal{U}_s + \mathcal{G}$. -/
def totalPotentialEnergy (E h ν r m g : ℝ) (ε_φ ε_θ : ℝ → ℝ) (r_sa : Fin 3 → ℝ) : ℝ :=
  shellStrainEnergyIntegral E h ν r ε_φ ε_θ + gravitationalPotentialEnergy m g r_sa
lemma totalPotentialEnergy_def (E h ν r m g : ℝ) (ε_φ ε_θ : ℝ → ℝ) (r_sa : Fin 3 → ℝ) :
    totalPotentialEnergy E h ν r m g ε_φ ε_θ r_sa =
      shellStrainEnergyIntegral E h ν r ε_φ ε_θ + gravitationalPotentialEnergy m g r_sa := by rfl
/-- Rayleigh–Ritz elastic stiffness matrix $\boldsymbol{K}_{ee} \in \mathbb{R}^{N \times N}$. -/
def elasticStiffnessMatrix {N : ℕ} (E h ν : ℝ) (B : ModalBasis N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ (2 * π * E * h / (1 - ν ^ 2)) * ∫ φ in (0 : ℝ)..π,
    (zetaPhiPhi B φ j * zetaPhiPhi B φ k + zetaThetaTheta B φ j * zetaThetaTheta B φ k +
      ν * (zetaPhiPhi B φ j * zetaThetaTheta B φ k + zetaThetaTheta B φ j * zetaPhiPhi B φ k)) *
      sin φ
lemma elasticStiffnessMatrix_def {N : ℕ} (E h ν : ℝ) (B : ModalBasis N) :
    elasticStiffnessMatrix E h ν B = Matrix.of fun j k ↦ (2 * π * E * h / (1 - ν ^ 2)) *
      ∫ φ in (0 : ℝ)..π, (zetaPhiPhi B φ j * zetaPhiPhi B φ k +
        zetaThetaTheta B φ j * zetaThetaTheta B φ k + ν *
          (zetaPhiPhi B φ j * zetaThetaTheta B φ k + zetaThetaTheta B φ j * zetaPhiPhi B φ k)) *
        sin φ := by rfl
@[simp, grind =] theorem elasticStiffnessMatrix_apply {N : ℕ} (E h ν : ℝ) (B : ModalBasis N)
    (j k : Fin N) : elasticStiffnessMatrix E h ν B j k = (2 * π * E * h / (1 - ν ^ 2)) *
      ∫ φ in (0 : ℝ)..π, (zetaPhiPhi B φ j * zetaPhiPhi B φ k +
        zetaThetaTheta B φ j * zetaThetaTheta B φ k + ν *
          (zetaPhiPhi B φ j * zetaThetaTheta B φ k + zetaThetaTheta B φ j * zetaPhiPhi B φ k)) *
        sin φ := by rfl
/-- Printed summary formula for $\boldsymbol{K}_{ee}$ repeating the diagonal products. -/
def elasticStiffnessMatrixPrinted {N : ℕ} (E h ν : ℝ) (B : ModalBasis N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ (2 * π * E * h / (1 - ν ^ 2)) * ∫ φ in (0 : ℝ)..π,
    (zetaPhiPhi B φ j * zetaPhiPhi B φ k + zetaThetaTheta B φ j * zetaThetaTheta B φ k +
      ν * (zetaPhiPhi B φ j * zetaPhiPhi B φ k + zetaThetaTheta B φ j * zetaThetaTheta B φ k)) *
      sin φ
lemma elasticStiffnessMatrixPrinted_def {N : ℕ} (E h ν : ℝ) (B : ModalBasis N) :
    elasticStiffnessMatrixPrinted E h ν B = Matrix.of fun j k ↦ (2 * π * E * h / (1 - ν ^ 2)) *
      ∫ φ in (0 : ℝ)..π, (zetaPhiPhi B φ j * zetaPhiPhi B φ k +
        zetaThetaTheta B φ j * zetaThetaTheta B φ k + ν * (zetaPhiPhi B φ j * zetaPhiPhi B φ k +
          zetaThetaTheta B φ j * zetaThetaTheta B φ k)) * sin φ := by rfl
@[simp, grind =] theorem elasticStiffnessMatrixPrinted_apply {N : ℕ} (E h ν : ℝ)
    (B : ModalBasis N) (j k : Fin N) :
    elasticStiffnessMatrixPrinted E h ν B j k = (2 * π * E * h / (1 - ν ^ 2)) *
      ∫ φ in (0 : ℝ)..π, (zetaPhiPhi B φ j * zetaPhiPhi B φ k +
        zetaThetaTheta B φ j * zetaThetaTheta B φ k + ν * (zetaPhiPhi B φ j * zetaPhiPhi B φ k +
          zetaThetaTheta B φ j * zetaThetaTheta B φ k)) * sin φ := by rfl
private abbrev sBilin (ν a₁ a₂ b₁ b₂ : ℝ) : ℝ := a₁ * b₁ + a₂ * b₂ + ν * (a₁ * b₂ + a₂ * b₁)
private abbrev sIntegrand {N : ℕ} (ν : ℝ) (B : ModalBasis N) (j k : Fin N) (φ : ℝ) : ℝ :=
  sBilin ν (zetaPhiPhi B φ j) (zetaThetaTheta B φ j) (zetaPhiPhi B φ k) (zetaThetaTheta B φ k) *
    sin φ
private lemma sum_sIntegrand {N : ℕ} (ν : ℝ) (B : ModalBasis N) (x : Fin N → ℝ) (φ : ℝ) :
    ∑ j : Fin N, ∑ k : Fin N, x j * x k * sIntegrand ν B j k φ =
      (((1 + ν) / 2) * (zetaPhiPhi B φ ⬝ᵥ x + zetaThetaTheta B φ ⬝ᵥ x) ^ 2 +
        ((1 - ν) / 2) * (zetaPhiPhi B φ ⬝ᵥ x - zetaThetaTheta B φ ⬝ᵥ x) ^ 2) * sin φ := by
  simp only [dotProduct, sq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Symmetry of `elasticStiffnessMatrix E h ν B`. -/
theorem elasticStiffnessMatrix_isSymm {N : ℕ} (E h ν : ℝ) (B : ModalBasis N) :
    (elasticStiffnessMatrix E h ν B).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, elasticStiffnessMatrix_apply]
  exact congrArg _ (integral_congr fun φ _ ↦ by ring)
/-- Quadratic-form factorization of `shellStrainEnergyIntegral` for `r ≠ 0`. -/
theorem shellStrainEnergyIntegral_eq_quadForm {N : ℕ} (E h ν : ℝ) {r : ℝ} (hr : r ≠ 0)
    (B : ModalBasis N) (hdiff : ∀ k φ, DifferentiableAt ℝ (B.psiPhi k) φ)
    (hint : ∀ j k, IntervalIntegrable (fun φ ↦ (zetaPhiPhi B φ j * zetaPhiPhi B φ k +
      zetaThetaTheta B φ j * zetaThetaTheta B φ k + ν * (zetaPhiPhi B φ j * zetaThetaTheta B φ k +
        zetaThetaTheta B φ j * zetaPhiPhi B φ k)) * sin φ) volume 0 π) (η : Fin N → ℝ) :
    shellStrainEnergyIntegral E h ν r (meridionalStrain r (meridionalDisp B η) (radialDisp B η))
      (circumferentialStrain r (meridionalDisp B η) (radialDisp B η)) =
        (1 / 2) * (η ⬝ᵥ (elasticStiffnessMatrix E h ν B *ᵥ η)) := by
  rw [shellStrainEnergyIntegral_def, elasticStiffnessMatrix_def,
    ← quadForm_swap (2 * π * E * h / (1 - ν ^ 2)) _ hint η]
  have hinner (φ : ℝ) : (∫ _θ in (0 : ℝ)..(2 * π),
      (meridionalStrain r (meridionalDisp B η) (radialDisp B η) φ ^ 2 +
        circumferentialStrain r (meridionalDisp B η) (radialDisp B η) φ ^ 2 +
        2 * ν * meridionalStrain r (meridionalDisp B η) (radialDisp B η) φ *
          circumferentialStrain r (meridionalDisp B η) (radialDisp B η) φ) * (r ^ 2 * sin φ)) =
      2 * π * ∑ j : Fin N, ∑ k : Fin N, η j * η k * sIntegrand ν B j k φ := by
    rw [integral_const, sub_zero, smul_eq_mul, meridionalStrain_modal r B η (fun k ↦ hdiff k φ),
      circumferentialStrain_modal, sum_sIntegrand]
    congr 1; field_simp [hr, pow_ne_zero 2 hr]; ring
  simp_rw [hinner, integral_const_mul]; ring
/-- Positive semidefiniteness of `elasticStiffnessMatrix` (`0 ≤ E`, `0 ≤ h`, `-1 < ν < 1`). -/
theorem elasticStiffnessMatrix_posSemidef {N : ℕ} {E h ν : ℝ} (hE : 0 ≤ E) (hh : 0 ≤ h)
    (hν_gt : -1 < ν) (hν_lt : ν < 1) (B : ModalBasis N)
    (hint : ∀ j k, IntervalIntegrable (fun φ ↦ (zetaPhiPhi B φ j * zetaPhiPhi B φ k +
      zetaThetaTheta B φ j * zetaThetaTheta B φ k + ν * (zetaPhiPhi B φ j * zetaThetaTheta B φ k +
        zetaThetaTheta B φ j * zetaPhiPhi B φ k)) * sin φ) volume 0 π) :
    (elasticStiffnessMatrix E h ν B).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨elasticStiffnessMatrix_isSymm E h ν B, fun x ↦ ?_⟩
  rw [star_trivial, elasticStiffnessMatrix_def,
    ← quadForm_swap (2 * π * E * h / (1 - ν ^ 2)) _ hint x]; simp_rw [sum_sIntegrand]
  have h1p : 0 < 1 + ν := by linarith
  have h1m : 0 < 1 - ν := by linarith
  have h1v2 : 0 < 1 - ν ^ 2 := by nlinarith
  exact mul_nonneg (by positivity) (integral_nonneg pi_nonneg fun φ hφ ↦
    mul_nonneg (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))) (sin_nonneg_of_mem_Icc hφ))
private lemma diff_legDeriv (n : ℕ) (φ : ℝ) : DifferentiableAt ℝ (legendrePolarDeriv n) φ := by
  rw [funext (legendrePolarDeriv_eq n)]; exact differentiableAt_sin.neg.mul
    (((Polynomial.derivative (Polynomial.legendre n)).hasDerivAt (cos φ)).differentiableAt.comp
      φ differentiableAt_cos)
private def cPhi4 (ν h_s r_s : ℝ) : Fin 4 → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0) | 1 => (0, 0, 0) | 2 => (0, rRatio 1 ν h_s r_s - 1, 0)
  | 3 => (3 - rRatio 2 ν h_s r_s / 2, 0, 3 * rRatio 2 ν h_s r_s / 2 - 6)
private def cTheta4 (ν h_s r_s : ℝ) : Fin 4 → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0) | 1 => (0, 0, 0) | 2 => (0, rRatio 1 ν h_s r_s - 1, 0)
  | 3 => (-rRatio 2 ν h_s r_s / 2, 0, 3 * rRatio 2 ν h_s r_s / 2 - 3)
private lemma zeta_S4_Ioo (ν h_s r_s : ℝ) (k : Fin 4) {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    zetaPhiPhi (S4 ν h_s r_s) φ k = evalQ (cPhi4 ν h_s r_s k) (cos φ) ∧
      zetaThetaTheta (S4 ν h_s r_s) φ k = evalQ (cTheta4 ν h_s r_s k) (cos φ) := by
  have hsin : sin φ ≠ 0 := (sin_pos_of_mem_Ioo hφ).ne'
  have hd1 : deriv (legendrePolarDeriv 1) φ = -cos φ := by
    rw [funext legendrePolarDeriv_one]; exact (hasDerivAt_sin φ).neg.deriv
  have hd2 : deriv (legendrePolarDeriv 2) φ = 3 * sin φ ^ 2 - 3 * cos φ ^ 2 := by
    rw [funext legendrePolarDeriv_two]
    exact ((((hasDerivAt_sin φ).const_mul (-3)).mul (hasDerivAt_cos φ)).congr_deriv (by ring)).deriv
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact ⟨by simp [cPhi4, evalQ, zetaPhiPhi_apply, show (S4 ν h_s r_s).psiPhi 0 = fun _ ↦ 0 by
      ext; rfl], by simp [cTheta4, evalQ, zetaThetaTheta_apply]⟩
  · refine ⟨by simp [cPhi4, evalQ, zetaPhiPhi_apply, hd1,
      show (S4 ν h_s r_s).psiPhi 1 = legendrePolarDeriv 1 by ext; rfl], ?_⟩
    simp only [S4, zetaThetaTheta_apply, sphericalFourModeBasis_psiPhi_one, legendrePolarDeriv_one,
      sphericalFourModeBasis_psiR_one, legendrePolar_one, cot_eq_cos_div_sin, cTheta4, evalQ]
    field_simp [hsin]; ring
  · refine ⟨by simp [cPhi4, rRatio, evalQ, zetaPhiPhi_apply, hd1,
      show (S4 ν h_s r_s).psiPhi 2 = legendrePolarDeriv 1 by ext; rfl]; ring, ?_⟩
    simp only [S4, rRatio, zetaThetaTheta_apply, sphericalFourModeBasis_psiPhi_two,
      sphericalFourModeBasis_psiR_two, legendrePolarDeriv_one, legendrePolar_one,
      cot_eq_cos_div_sin, cTheta4, evalQ]; field_simp [hsin]; ring
  · refine ⟨by
      simp only [S4, rRatio, cPhi4, evalQ, zetaPhiPhi_apply, sphericalFourModeBasis_psiR_three,
        show (sphericalFourModeBasis ν h_s r_s).psiPhi 3 = legendrePolarDeriv 2 by ext; rfl,
        hd2, legendrePolar_two]; linear_combination 3 * sin_sq_add_cos_sq φ, ?_⟩
    simp only [S4, rRatio, zetaThetaTheta_apply, sphericalFourModeBasis_psiPhi_three,
      sphericalFourModeBasis_psiR_three, legendrePolarDeriv_two, legendrePolar_two,
      cot_eq_cos_div_sin, cTheta4, evalQ]; field_simp [hsin]; ring
private def dIdx : Fin 3 → Fin 4 | 0 => 0 | 1 => 2 | 2 => 3
private lemma dPsi_eq (ν h_s r_s : ℝ) (k : Fin 3) :
    (S3 ν h_s r_s).psiPhi k = (S4 ν h_s r_s).psiPhi (dIdx k) ∧
      (S3 ν h_s r_s).psiR k = (S4 ν h_s r_s).psiR (dIdx k) := by fin_cases k <;> exact ⟨rfl, rfl⟩
private def sQuadInt (ν : ℝ) (p t q s : ℝ × ℝ × ℝ) : ℝ :=
  qInt p q + qInt t s + ν * (qInt p s + qInt t q)
private lemma strain_S4_eq (ν_e ν h_s r_s : ℝ) (j k : Fin 4) :
    IntervalIntegrable (sIntegrand ν_e (S4 ν h_s r_s) j k) volume 0 π ∧
      (∫ φ in (0 : ℝ)..π, sIntegrand ν_e (S4 ν h_s r_s) j k φ) =
        sQuadInt ν_e (cPhi4 ν h_s r_s j) (cTheta4 ν h_s r_s j)
          (cPhi4 ν h_s r_s k) (cTheta4 ν h_s r_s k) := by
  let p := cPhi4 ν h_s r_s j; let t := cTheta4 ν h_s r_s j
  let q := cPhi4 ν h_s r_s k; let s := cTheta4 ν h_s r_s k
  have h := int_polar_poly4 (F := sIntegrand ν_e (S4 ν h_s r_s) j k) (sBilin ν_e p.1 t.1 q.1 s.1)
    (sBilin ν_e p.1 t.1 q.2.1 s.2.1 + sBilin ν_e p.2.1 t.2.1 q.1 s.1)
    (sBilin ν_e p.1 t.1 q.2.2 s.2.2 + sBilin ν_e p.2.1 t.2.1 q.2.1 s.2.1 +
      sBilin ν_e p.2.2 t.2.2 q.1 s.1)
    (sBilin ν_e p.2.1 t.2.1 q.2.2 s.2.2 + sBilin ν_e p.2.2 t.2.2 q.2.1 s.2.1)
    (sBilin ν_e p.2.2 t.2.2 q.2.2 s.2.2) fun φ hφ ↦ by
      dsimp only [sIntegrand, p, t, q, s]
      rw [(zeta_S4_Ioo ν h_s r_s j hφ).1, (zeta_S4_Ioo ν h_s r_s j hφ).2,
        (zeta_S4_Ioo ν h_s r_s k hφ).1, (zeta_S4_Ioo ν h_s r_s k hφ).2]
      dsimp only [evalQ, sBilin]; ring
  exact ⟨h.1, h.2.trans (by dsimp only [sQuadInt, qInt, sBilin]; ring)⟩
private lemma sIntegrand_S3_eq (ν_e ν h_s r_s : ℝ) (j k : Fin 3) :
    sIntegrand ν_e (S3 ν h_s r_s) j k = sIntegrand ν_e (S4 ν h_s r_s) (dIdx j) (dIdx k) := by
  ext φ; simp only [sIntegrand, zetaPhiPhi_apply, zetaThetaTheta_apply,
    (dPsi_eq ν h_s r_s j).1, (dPsi_eq ν h_s r_s j).2,
    (dPsi_eq ν h_s r_s k).1, (dPsi_eq ν h_s r_s k).2]
private lemma diff_S4 (ν_s h_s r_s : ℝ) (k : Fin 4) (φ : ℝ) :
    DifferentiableAt ℝ ((S4 ν_s h_s r_s).psiPhi k) φ := by
  fin_cases k; exacts [differentiableAt_const 0, diff_legDeriv 1 φ, diff_legDeriv 1 φ,
    diff_legDeriv 2 φ]
private def kDiag (ν ν_s h_s r_s : ℝ) : Fin 3 → ℝ
  | 0 => 4 * (1 + ν) | 1 => (4 / 3) * (1 + ν) * (rRatio 1 ν_s h_s r_s - 1) ^ 2
  | 2 => (4 / 5) * (1 + ν) * (rRatio 2 ν_s h_s r_s - 3) ^ 2 + (24 / 5) * (1 - ν)
private lemma stiff_S3_eq (E h ν ν_s h_s r_s : ℝ) (j k : Fin 3) :
    elasticStiffnessMatrix E h ν (S3 ν_s h_s r_s) j k =
      if j = k then (2 * π * E * h / (1 - ν ^ 2)) * kDiag ν ν_s h_s r_s j else 0 := by
  rw [elasticStiffnessMatrix_apply]
  change _ * (∫ φ in (0 : ℝ)..π, sIntegrand ν (S3 ν_s h_s r_s) j k φ) = _
  rw [sIntegrand_S3_eq, (strain_S4_eq ν ν_s h_s r_s _ _).2]
  fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, kDiag,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, sQuadInt, qInt, dIdx, cPhi4, cTheta4] <;> ring
/-- Quadratic-form identity for `shellStrainEnergyIntegral` on `sphericalFourModeBasis`. -/
theorem shellStrainEnergyIntegral_eq_quadForm_sphericalFourModeBasis
    (E h ν : ℝ) {r : ℝ} (hr : r ≠ 0) (ν_s h_s r_s : ℝ) (η : Fin 4 → ℝ) :
    shellStrainEnergyIntegral E h ν r
      (meridionalStrain r (meridionalDisp (sphericalFourModeBasis ν_s h_s r_s) η)
        (radialDisp (sphericalFourModeBasis ν_s h_s r_s) η))
      (circumferentialStrain r (meridionalDisp (sphericalFourModeBasis ν_s h_s r_s) η)
        (radialDisp (sphericalFourModeBasis ν_s h_s r_s) η)) =
      (1 / 2) * (η ⬝ᵥ (elasticStiffnessMatrix E h ν (sphericalFourModeBasis ν_s h_s r_s) *ᵥ η)) :=
  shellStrainEnergyIntegral_eq_quadForm E h ν hr _ (diff_S4 ν_s h_s r_s)
    (fun j k ↦ (strain_S4_eq ν ν_s h_s r_s j k).1) η
/-- Quadratic-form identity for `shellStrainEnergyIntegral` on `sphericalDeformationBasis`. -/
theorem shellStrainEnergyIntegral_eq_quadForm_sphericalDeformationBasis
    (E h ν : ℝ) {r : ℝ} (hr : r ≠ 0) (ν_s h_s r_s : ℝ) (η : Fin 3 → ℝ) :
    shellStrainEnergyIntegral E h ν r
      (meridionalStrain r (meridionalDisp (sphericalDeformationBasis ν_s h_s r_s) η)
        (radialDisp (sphericalDeformationBasis ν_s h_s r_s) η))
      (circumferentialStrain r (meridionalDisp (sphericalDeformationBasis ν_s h_s r_s) η)
        (radialDisp (sphericalDeformationBasis ν_s h_s r_s) η)) = (1 / 2) *
      (η ⬝ᵥ (elasticStiffnessMatrix E h ν (sphericalDeformationBasis ν_s h_s r_s) *ᵥ η)) :=
  shellStrainEnergyIntegral_eq_quadForm E h ν hr _
    (fun k φ ↦ by rw [(dPsi_eq ν_s h_s r_s k).1]; exact diff_S4 ν_s h_s r_s _ φ)
    (fun j k ↦ by change IntervalIntegrable (sIntegrand ν (S3 ν_s h_s r_s) j k) _ _ _
                  rw [sIntegrand_S3_eq]; exact (strain_S4_eq ν ν_s h_s r_s _ _).1) η
/-- Positive semidefiniteness of `elasticStiffnessMatrix` on `sphericalFourModeBasis`. -/
theorem elasticStiffnessMatrix_sphericalFourModeBasis_posSemidef {E h ν : ℝ} (hE : 0 ≤ E)
    (hh : 0 ≤ h) (hν_gt : -1 < ν) (hν_lt : ν < 1) (ν_s h_s r_s : ℝ) :
    (elasticStiffnessMatrix E h ν (sphericalFourModeBasis ν_s h_s r_s)).PosSemidef :=
  elasticStiffnessMatrix_posSemidef hE hh hν_gt hν_lt _
    fun j k ↦ (strain_S4_eq ν ν_s h_s r_s j k).1
/-- Positive semidefiniteness of `elasticStiffnessMatrix` on `sphericalDeformationBasis`. -/
theorem elasticStiffnessMatrix_sphericalDeformationBasis_posSemidef {E h ν : ℝ} (hE : 0 ≤ E)
    (hh : 0 ≤ h) (hν_gt : -1 < ν) (hν_lt : ν < 1) (ν_s h_s r_s : ℝ) :
    (elasticStiffnessMatrix E h ν (sphericalDeformationBasis ν_s h_s r_s)).PosSemidef :=
  elasticStiffnessMatrix_posSemidef hE hh hν_gt hν_lt _ fun j k ↦ by
    change IntervalIntegrable (sIntegrand ν (S3 ν_s h_s r_s) j k) _ _ _
    rw [sIntegrand_S3_eq]; exact (strain_S4_eq ν ν_s h_s r_s _ _).1
/-- The rigid-body translation mode `![0, A, 0, 0]` has identically zero elastic stiffness. -/
theorem elasticStiffnessMatrix_sphericalFourModeBasis_mulVec_rigid (E h ν ν_s h_s r_s A : ℝ) :
    elasticStiffnessMatrix E h ν (sphericalFourModeBasis ν_s h_s r_s) *ᵥ ![0, A, 0, 0] = 0 := by
  ext j; rw [show (elasticStiffnessMatrix E h ν (S4 ν_s h_s r_s) *ᵥ ![0, A, 0, 0]) j =
      elasticStiffnessMatrix E h ν (S4 ν_s h_s r_s) j 1 * A by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four], Pi.zero_apply,
    elasticStiffnessMatrix_apply, (strain_S4_eq ν ν_s h_s r_s j 1).2]
  dsimp only [sQuadInt, qInt, cPhi4, cTheta4]; ring
/-- Exact breathing-mode `(0, 0)` entry $\boldsymbol{K}_{ee,00} = \frac{8\pi E h}{1-\nu}$. -/
theorem elasticStiffnessMatrix_sphericalDeformationBasis_zero_zero (E h : ℝ) {ν : ℝ}
    (hν_gt : -1 < ν) (hν_lt : ν < 1) (h_s r_s : ℝ) :
    elasticStiffnessMatrix E h ν (sphericalDeformationBasis ν h_s r_s) 0 0 =
      8 * π * E * h / (1 - ν) := by
  rw [stiff_S3_eq, show 1 - ν ^ 2 = (1 - ν) * (1 + ν) by ring]; simp [kDiag]
  have h1m : 1 - ν ≠ 0 := by linarith
  have h1p : 1 + ν ≠ 0 := by linarith
  field_simp [h1m, h1p]; ring
/-- Breathing-mode Rayleigh quotient identity matching `shellNatFreqSq`. -/
theorem elasticStiffnessMatrix_div_elasticMassMatrix_breathing (E : ℝ) {ρ h r ν : ℝ} (hρ : 0 < ρ)
    (hh : 0 < h) (hr : 0 < r) (hν_gt : -1 < ν) (hν_lt : ν < 1) (h_s r_s : ℝ) :
    elasticStiffnessMatrix E h ν (sphericalDeformationBasis ν h_s r_s) 0 0 /
        elasticMassMatrix ρ h r (sphericalDeformationBasis ν h_s r_s) 0 0 =
      shellNatFreqSq E r ρ (shellOmegaSqUpper 0 ν 0 r) := by
  rw [elasticStiffnessMatrix_sphericalDeformationBasis_zero_zero E h hν_gt hν_lt,
    elasticMassMatrix_sphericalDeformationBasis_zero_zero, shellMass_def, shellNatFreqSq_def,
    shellOmegaSqUpper_zero_zero_thickness hν_gt hν_lt r]
  have h1m : 1 - ν ≠ 0 := by linarith
  field_simp [h1m, pi_ne_zero, hρ.ne', hh.ne', hr.ne']; ring
/-- Off-diagonal entries of `elasticStiffnessMatrix` on `sphericalDeformationBasis` vanish. -/
theorem elasticStiffnessMatrix_sphericalDeformationBasis_eq_zero_of_ne (E h ν ν_s h_s r_s : ℝ)
    {j k : Fin 3} (hjk : j ≠ k) :
    elasticStiffnessMatrix E h ν (sphericalDeformationBasis ν_s h_s r_s) j k = 0 := by
  rw [stiff_S3_eq]; simp [hjk]
/-- Strict positive definiteness of `elasticStiffnessMatrix` on `sphericalDeformationBasis`. -/
theorem elasticStiffnessMatrix_sphericalDeformationBasis_posDef {E h ν h_s r_s : ℝ} (hE : 0 < E)
    (hh : 0 < h) (hν_gt : -1 < ν) (hν_lt : ν < 1) (hh_s : 0 ≤ h_s) (hr_s : 0 < r_s) :
    (elasticStiffnessMatrix E h ν (sphericalDeformationBasis ν h_s r_s)).PosDef := by
  have h1p : 0 < 1 + ν := by linarith
  have h1m : 0 < 1 - ν := by linarith
  have h1v2 : 0 < 1 - ν ^ 2 := by nlinarith
  refine posDef_of_diag (elasticStiffnessMatrix_isSymm _ _ _ _)
    (fun _ _ ↦ elasticStiffnessMatrix_sphericalDeformationBasis_eq_zero_of_ne E h ν ν h_s r_s)
    fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [elasticStiffnessMatrix_sphericalDeformationBasis_zero_zero E h hν_gt hν_lt]; positivity
  · have hΩ : 0 < shellOmegaSqUpper 1 ν h_s r_s := shellOmegaSqUpper_pos 1 hν_gt hν_lt hh_s hr_s
    have hγ : rRatio 1 ν h_s r_s - 1 ≠ 0 := by
      rw [sub_ne_zero, rRatio, radialModeRatio_def]
      by_cases hd : 1 - shellOmegaSqUpper 1 ν h_s r_s = 0; · rw [hd, div_zero]; norm_num
      · intro heq; rw [div_eq_one_iff_eq hd] at heq; nlinarith
    have hsq : 0 < (rRatio 1 ν h_s r_s - 1) ^ 2 := sq_pos_of_ne_zero hγ
    rw [stiff_S3_eq]; simp only [Fin.isValue, ↓reduceIte, kDiag]; positivity
  · rw [stiff_S3_eq]; simp only [Fin.isValue, ↓reduceIte, kDiag]
    have ht : 0 ≤ (4 / 5) * (1 + ν) * (rRatio 2 ν h_s r_s - 3) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    exact mul_pos (by positivity) (by linarith)
/-- Witness for the Poisson-term discrepancy in `elasticStiffnessMatrixPrinted` on `(2, 2)`. -/
theorem elasticStiffnessMatrixPrinted_ne_elasticStiffnessMatrix_spherical {E h ν : ℝ} (hE : 0 < E)
    (hh : 0 < h) (hν_gt : -1 < ν) (hν_lt : ν < 1) (hν_ne : ν ≠ 0) (h_s r_s : ℝ) :
    elasticStiffnessMatrixPrinted E h ν (sphericalDeformationBasis ν h_s r_s) ≠
      elasticStiffnessMatrix E h ν (sphericalDeformationBasis ν h_s r_s) := by
  intro heq; let B := S3 ν h_s r_s
  have h1v2 : 0 < 1 - ν ^ 2 := by nlinarith
  have hpref : 2 * π * E * h / (1 - ν ^ 2) ≠ 0 := by positivity
  have hp_eq : elasticStiffnessMatrixPrinted E h ν B 2 2 =
      ((1 + ν) / (1 - ν ^ 2)) * elasticStiffnessMatrix E h 0 B 2 2 := by
    let I := ∫ φ in (0 : ℝ)..π, sIntegrand 0 B 2 2 φ
    rw [elasticStiffnessMatrixPrinted_apply, elasticStiffnessMatrix_apply,
      show (1 : ℝ) - 0 ^ 2 = 1 by norm_num, div_one]
    change _ = ((1 + ν) / (1 - ν ^ 2)) * ((2 * π * E * h) * I)
    rw [show ((1 + ν) / (1 - ν ^ 2)) * ((2 * π * E * h) * I) =
        (2 * π * E * h / (1 - ν ^ 2)) * ((1 + ν) * I) by ring, ← integral_const_mul (1 + ν)]
    exact congrArg _ (integral_congr fun φ _ ↦ by dsimp only [sIntegrand, sBilin]; ring)
  have h22 : elasticStiffnessMatrixPrinted E h ν B 2 2 - elasticStiffnessMatrix E h ν B 2 2 = 0 :=
    by rw [heq, sub_self]
  rw [hp_eq, stiff_S3_eq, stiff_S3_eq] at h22; simp only [Fin.isValue, ↓reduceIte, kDiag] at h22
  rw [show ((1 + ν) / (1 - ν ^ 2)) * ((2 * π * E * h / (1 - 0 ^ 2)) *
        ((4 / 5) * (1 + 0) * (rRatio 2 ν h_s r_s - 3) ^ 2 + (24 / 5) * (1 - 0))) -
      (2 * π * E * h / (1 - ν ^ 2)) * ((4 / 5) * (1 + ν) * (rRatio 2 ν h_s r_s - 3) ^ 2 +
        (24 / 5) * (1 - ν)) = (2 * π * E * h / (1 - ν ^ 2)) * ((48 / 5) * ν) by
    norm_num; ring] at h22
  exact mul_ne_zero hpref (mul_ne_zero (by norm_num) hν_ne) h22

end Papers.arxiv_2210_17297
