module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2202_08643.PeriodicDiracEnvelope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2202_08643.CoordCalculus
import Papers.arxiv_2202_08643.GyrotropicElasticity

/-!
# $C_N$ Rotational Symmetry Selection Rules and Chiral Dirac Cone

Formalization of the $C_N$ rotational symmetry selection rules and $C_3$ chiral Dirac cone in
Section VIII.C (`Periodic media`) of S. A. R. Horsley, *Tutorial: Topology, waves, and the
refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* `rot2D`, `rot2D_det_eq_one`, `rot2D_transpose_mul_self`, `rot2D_mul_transpose_self`,
  `rot2D_measurePreserving`, `setIntegral_equiv_eq`, `setIntegral_rot2D_eq`: planar rotations and
  measure-preserving change of variables.
* `rot2D_mass_offDiag_eq_zero`, `rot2D_eps_offDiag_eq_zero`, `rot2D_alpha_diag_eq_zero`: $C_N$
  rotational selection rules for $m$ and $\alpha_j$.
* `rot2D_grad_chainRule`, `rot2D_grad_chainRule_transpose_counterexample`: coordinate-rotation
  gradient chain rule ($R$ vs. $R^T$).
* `periodicDirac_canonical_reduction`: canonical 2D Dirac equation and zero-index decoupling.
* `rot2D_offDiag_eigenvector`, `rot2D_transpose_eigenvector_iff`, `rot2D_chiral_dirac_cone`,
  `rot2D_offDiag_eigenvector_erratum`: chiral $C_3$ Dirac cone and $e^{4\pi i/3}$ erratum check.
* `rot2D_offDiag_vanishes_of_ge_four`, `rot2D_offDiag_vanishes_for_four_six`: vanishing of the
  Dirac velocity for $N \ge 4$ ($N = 4, 6$).

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VIII.C (`\subsection{Periodic media}`, lines 1146--1197):
, ,
, , ,
, and lines 1185--1197.

## Formalization Notes

In lines 1155 and 1185--1188, the coordinate-rotation gradient chain rule is written with $R^T$
instead of $R$: for $g(y) = \phi(R y)$, $(\nabla \phi)(R x') = R \nabla' g(x')$, not
$R^T \nabla' g(x')$ (`rot2D_grad_chainRule`, `rot2D_grad_chainRule_transpose_counterexample`).
Consequently, the source's literal eigenvalue equation $R^T e = e^{4\pi i/N} e$ at $N = 3$ selects
$(1, -i)^T$ rather than $(1, i)^T$ (`rot2D_offDiag_eigenvector_erratum`), whereas the true chain
rule yields $R^T e = e^{-2 i \theta} e = e^{2\pi i/3} e$, selecting $(1, i)^T$
(`rot2D_chiral_dirac_cone`).
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Filter Matrix MeasureTheory Topology
open scoped ContDiff Matrix

/-! ### 2. $C_N$ Rotational Symmetry Selection Rules and Chiral Dirac Cone -/

/-- Planar counter-clockwise rotation matrix
$R(\theta) = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$.
-/
noncomputable def rot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

lemma rot2D_def (θ : ℝ) :
    rot2D θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl

@[simp, grind =]
lemma rot2D_apply_zero_zero (θ : ℝ) : rot2D θ 0 0 = Real.cos θ := by rfl
@[simp, grind =]
lemma rot2D_apply_zero_one (θ : ℝ) : rot2D θ 0 1 = -Real.sin θ := by rfl
@[simp, grind =]
lemma rot2D_apply_one_zero (θ : ℝ) : rot2D θ 1 0 = Real.sin θ := by rfl
@[simp, grind =]
lemma rot2D_apply_one_one (θ : ℝ) : rot2D θ 1 1 = Real.cos θ := by rfl

/-- Unit determinant $\det R(\theta) = 1$. -/
theorem rot2D_det_eq_one (θ : ℝ) : (rot2D θ).det = 1 := by
  rw [rot2D_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ
      = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by ring
    _ = 1 := Real.cos_sq_add_sin_sq θ

/-- Left orthogonality $R(\theta)^T R(\theta) = I$. -/
theorem rot2D_transpose_mul_self (θ : ℝ) : (rot2D θ)ᵀ * rot2D θ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp [← sq, Real.cos_sq_add_sin_sq]
  · simp; ring
  · simp; ring
  · simp [← sq, Real.sin_sq_add_cos_sq]

/-- Right orthogonality $R(\theta) R(\theta)^T = I$. -/
theorem rot2D_mul_transpose_self (θ : ℝ) : rot2D θ * (rot2D θ)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · simp [← sq, Real.cos_sq_add_sin_sq]
  · simp; ring
  · simp; ring
  · simp [← sq, Real.sin_sq_add_cos_sq]

private noncomputable def rot2DCLE (θ : ℝ) : Vec2R ≃L[ℝ] Vec2R :=
  { (rot2D θ).mulVecLin with
    invFun := (rot2D θ)ᵀ.mulVecLin
    left_inv := fun x ↦ by
      change (rot2D θ)ᵀ *ᵥ (rot2D θ *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, rot2D_transpose_mul_self, Matrix.one_mulVec]
    right_inv := fun x ↦ by
      change rot2D θ *ᵥ ((rot2D θ)ᵀ *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, rot2D_mul_transpose_self, Matrix.one_mulVec]
    continuous_toFun := LinearMap.continuous_of_finiteDimensional _
    continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }

private lemma abs_det_measurePreserving (L : Vec2R ≃L[ℝ] Vec2R)
    (hdet : |LinearMap.det (L : Vec2R →ₗ[ℝ] Vec2R)| = 1) :
    MeasurePreserving (L : Vec2R → Vec2R) volume volume := by
  have hdet0 : LinearMap.det (L : Vec2R →ₗ[ℝ] Vec2R) ≠ 0 := by
    intro h; simp [h] at hdet
  have hmap : Measure.map (L : Vec2R → Vec2R) volume = volume := by
    change Measure.map (L : Vec2R →ₗ[ℝ] Vec2R) volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet0, abs_inv, hdet, inv_one,
      ENNReal.ofReal_one, one_smul]
  exact ⟨L.continuous.measurable, hmap⟩

/-- Change of variables under a unit-determinant continuous linear equivalence
$L : \mathbb{R}^2 \simeq_L \mathbb{R}^2$ preserving $\Omega$. -/
theorem setIntegral_equiv_eq {Ω : Set Vec2R} (L : Vec2R ≃L[ℝ] Vec2R)
    (hdet : |LinearMap.det (L : Vec2R →ₗ[ℝ] Vec2R)| = 1) (hΩ : (L : Vec2R → Vec2R) '' Ω = Ω)
    (f : Vec2R → ℂ) :
    ∫ x in Ω, f x = ∫ x in Ω, f (L x) := by
  let e : Vec2R ≃ᵐ Vec2R := L.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := abs_det_measurePreserving L hdet
  have him : ∫ y in e '' Ω, f y = ∫ x in Ω, f (e x) :=
    he.setIntegral_image_emb e.measurableEmbedding f Ω
  change ∫ y in (L : Vec2R → Vec2R) '' Ω, f y = ∫ x in Ω, f (L x) at him
  rwa [hΩ] at him

/-- Lebesgue measure preservation of planar rotation $x \mapsto R(\theta) x$ on $\mathbb{R}^2$. -/
theorem rot2D_measurePreserving (θ : ℝ) :
    MeasurePreserving (fun x : Vec2R ↦ rot2D θ *ᵥ x) volume volume := by
  refine abs_det_measurePreserving (rot2DCLE θ) ?_
  have hlin : (rot2DCLE θ : Vec2R →ₗ[ℝ] Vec2R) = Matrix.toLin' (rot2D θ) := rfl
  rw [hlin, LinearMap.det_toLin', rot2D_det_eq_one, abs_one]

/-- Change of variables under planar rotation over an $R(\theta)$-invariant domain $\Omega$. -/
theorem setIntegral_rot2D_eq (θ : ℝ) {Ω : Set Vec2R}
    (hΩ : (fun x : Vec2R ↦ rot2D θ *ᵥ x) '' Ω = Ω) (f : Vec2R → ℂ) :
    ∫ x in Ω, f x = ∫ x in Ω, f (rot2D θ *ᵥ x) := by
  refine setIntegral_equiv_eq (rot2DCLE θ) ?_ hΩ f
  have hlin : (rot2DCLE θ : Vec2R →ₗ[ℝ] Vec2R) = Matrix.toLin' (rot2D θ) := rfl
  rw [hlin, LinearMap.det_toLin', rot2D_det_eq_one, abs_one]

private lemma cexp_two_pi_div_ne_one {N k : ℕ} (hk0 : k ≠ 0) (hkN : k < N) :
    Complex.exp (2 * Real.pi * Complex.I * k / N) ≠ 1 := by
  have hN0 : N ≠ 0 := by omega
  rw [ne_eq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN0]
  intro hdvd
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
  omega

private lemma cexp_neg_two_pi_div_ne_one {N k : ℕ} (hk0 : k ≠ 0) (hkN : k < N) :
    Complex.exp (-(2 * Real.pi * Complex.I * k / N)) ≠ 1 := by
  rw [Complex.exp_neg, ne_eq, inv_eq_one]
  exact cexp_two_pi_div_ne_one hk0 hkN

/-- Off-diagonal vanishing of the periodic Dirac mass matrix under $C_N$ rotational symmetry
for $N > 2$ (`eq:matrix_transformation`). -/
theorem rot2D_mass_offDiag_eq_zero {N : ℕ} (hN : 2 < N)
    {δε : Vec2R → ℂ} {φ : Fin 2 → Vec2R → ℂ} {Ω : Set Vec2R}
    (hΩ : (fun x : Vec2R ↦ rot2D (2 * Real.pi / N) *ᵥ x) '' Ω = Ω)
    (hδε : ∀ x : Vec2R, δε (rot2D (2 * Real.pi / N) *ᵥ x) = δε x)
    (hφ0 : ∀ x : Vec2R,
      φ 0 (rot2D (2 * Real.pi / N) *ᵥ x) = Complex.exp (Complex.I * (2 * Real.pi / N : ℝ)) * φ 0 x)
    (hφ1 : ∀ x : Vec2R,
      φ 1 (rot2D (2 * Real.pi / N) *ᵥ x) =
        Complex.exp (-Complex.I * (2 * Real.pi / N : ℝ)) * φ 1 x) :
    periodicDiracMass δε φ Ω 0 1 = 0 ∧ periodicDiracMass δε φ Ω 1 0 = 0 := by
  set θ : ℝ := 2 * Real.pi / N
  have hpos : Complex.exp (2 * Real.pi * Complex.I * (2 : ℕ) / N) ≠ 1 :=
    cexp_two_pi_div_ne_one (by decide) hN
  have hneg : Complex.exp (-(2 * Real.pi * Complex.I * (2 : ℕ) / N)) ≠ 1 :=
    cexp_neg_two_pi_div_ne_one (by decide) hN
  have hzero : ∀ (I z : ℂ), z ≠ 1 → I = z * I → I = 0 := fun I z hz hI ↦ by
    have hfac : (1 - z) * I = 0 := by linear_combination hI
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz.symm)
  have hI01 : ∫ x in Ω, starRingEnd ℂ (φ 0 x) * δε x * φ 1 x =
      Complex.exp (-(2 * Real.pi * Complex.I * (2 : ℕ) / N)) *
        ∫ x in Ω, starRingEnd ℂ (φ 0 x) * δε x * φ 1 x := by
    calc ∫ x in Ω, starRingEnd ℂ (φ 0 x) * δε x * φ 1 x
        = ∫ x in Ω, starRingEnd ℂ (φ 0 (rot2D θ *ᵥ x)) * δε (rot2D θ *ᵥ x) *
            φ 1 (rot2D θ *ᵥ x) := setIntegral_rot2D_eq θ hΩ _
      _ = ∫ x in Ω, Complex.exp (-(2 * Real.pi * Complex.I * (2 : ℕ) / N)) *
            (starRingEnd ℂ (φ 0 x) * δε x * φ 1 x) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [hφ0 x, hδε x, hφ1 x, map_mul, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
          have hexp : Complex.exp (-Complex.I * (θ : ℂ)) *
              Complex.exp (-Complex.I * (θ : ℂ)) =
              Complex.exp (-(2 * Real.pi * Complex.I * (2 : ℕ) / N)) := by
            rw [← Complex.exp_add]; congr 1; simp only [θ]; push_cast; ring
          linear_combination (starRingEnd ℂ (φ 0 x) * δε x * φ 1 x) * hexp
      _ = _ := integral_const_mul _ _
  have hI10 : ∫ x in Ω, starRingEnd ℂ (φ 1 x) * δε x * φ 0 x =
      Complex.exp (2 * Real.pi * Complex.I * (2 : ℕ) / N) *
        ∫ x in Ω, starRingEnd ℂ (φ 1 x) * δε x * φ 0 x := by
    calc ∫ x in Ω, starRingEnd ℂ (φ 1 x) * δε x * φ 0 x
        = ∫ x in Ω, starRingEnd ℂ (φ 1 (rot2D θ *ᵥ x)) * δε (rot2D θ *ᵥ x) *
            φ 0 (rot2D θ *ᵥ x) := setIntegral_rot2D_eq θ hΩ _
      _ = ∫ x in Ω, Complex.exp (2 * Real.pi * Complex.I * (2 : ℕ) / N) *
            (starRingEnd ℂ (φ 1 x) * δε x * φ 0 x) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [hφ1 x, hδε x, hφ0 x, map_mul, ← Complex.exp_conj]
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
          have hexp : Complex.exp (Complex.I * (θ : ℂ)) *
              Complex.exp (Complex.I * (θ : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * (2 : ℕ) / N) := by
            rw [← Complex.exp_add]; congr 1; simp only [θ]; push_cast; ring
          linear_combination (starRingEnd ℂ (φ 1 x) * δε x * φ 0 x) * hexp
      _ = _ := integral_const_mul _ _
  refine ⟨?_, ?_⟩ <;> simp only [periodicDiracMass_apply]
  · rw [hzero _ _ hneg hI01, mul_zero]
  · rw [hzero _ _ hpos hI10, mul_zero]

/-- Automatic $\varepsilon$-orthogonality $\int_\Omega \phi_0^\star \varepsilon \phi_1 = 0$
for $C_N$-equivariant modes ($N > 2$) when $\varepsilon$ is $C_N$-invariant (footnote at line 1146).
-/
theorem rot2D_eps_offDiag_eq_zero {N : ℕ} (hN : 2 < N)
    {ε : Vec2R → ℂ} {φ : Fin 2 → Vec2R → ℂ} {Ω : Set Vec2R}
    (hΩ : (fun x : Vec2R ↦ rot2D (2 * Real.pi / N) *ᵥ x) '' Ω = Ω)
    (hε : ∀ x : Vec2R, ε (rot2D (2 * Real.pi / N) *ᵥ x) = ε x)
    (hφ0 : ∀ x : Vec2R,
      φ 0 (rot2D (2 * Real.pi / N) *ᵥ x) = Complex.exp (Complex.I * (2 * Real.pi / N : ℝ)) * φ 0 x)
    (hφ1 : ∀ x : Vec2R,
      φ 1 (rot2D (2 * Real.pi / N) *ᵥ x) =
        Complex.exp (-Complex.I * (2 * Real.pi / N : ℝ)) * φ 1 x) :
    ∫ x in Ω, starRingEnd ℂ (φ 0 x) * ε x * φ 1 x = 0 := by
  have hm := (rot2D_mass_offDiag_eq_zero hN hΩ hε hφ0 hφ1).1
  rw [periodicDiracMass_apply] at hm
  exact (mul_eq_zero.mp hm).resolve_left (by norm_num)

/-- Exact coordinate-rotation gradient chain rule: for $g(y) = \phi(R(\theta) y)$,
$\nabla \phi(R(\theta) x) = R(\theta) \nabla g(x)$ (explicitly using $R$, not $R^T$). -/
theorem rot2D_grad_chainRule (θ : ℝ) {φ : Vec2R → ℂ} {x : Vec2R}
    (hφ : DifferentiableAt ℝ φ (rot2D θ *ᵥ x)) :
    let g : Vec2R → ℂ := fun y ↦ φ (rot2D θ *ᵥ y)
    ![coordDeriv 0 φ (rot2D θ *ᵥ x), coordDeriv 1 φ (rot2D θ *ᵥ x)] =
      Matrix.map (rot2D θ) Complex.ofReal *ᵥ ![coordDeriv 0 g x, coordDeriv 1 g x] := by
  intro g
  have hcomp : HasFDerivAt g ((fderiv ℝ φ (rot2D θ *ᵥ x)).comp (rot2DCLE θ : Vec2R →L[ℝ] Vec2R))
      x := hφ.hasFDerivAt.comp x (rot2DCLE θ).hasFDerivAt
  have hb0 : (rot2DCLE θ : Vec2R →L[ℝ] Vec2R) (stdBasis 0) =
      Real.cos θ • stdBasis 0 + Real.sin θ • stdBasis 1 := by
    ext i; fin_cases i <;>
      simp [rot2DCLE, Matrix.mulVec, dotProduct, stdBasis_apply]
  have hb1 : (rot2DCLE θ : Vec2R →L[ℝ] Vec2R) (stdBasis 1) =
      (-Real.sin θ) • stdBasis 0 + Real.cos θ • stdBasis 1 := by
    ext i; fin_cases i <;>
      simp [rot2DCLE, Matrix.mulVec, dotProduct, stdBasis_apply]
  have hg0 : coordDeriv 0 g x =
      (Real.cos θ : ℂ) * coordDeriv 0 φ (rot2D θ *ᵥ x) +
        (Real.sin θ : ℂ) * coordDeriv 1 φ (rot2D θ *ᵥ x) := by
    rw [coordDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, hb0, map_add, map_smul,
      map_smul, ← coordDeriv_apply, ← coordDeriv_apply, Complex.real_smul, Complex.real_smul]
  have hg1 : coordDeriv 1 g x =
      -(Real.sin θ : ℂ) * coordDeriv 0 φ (rot2D θ *ᵥ x) +
        (Real.cos θ : ℂ) * coordDeriv 1 φ (rot2D θ *ᵥ x) := by
    rw [coordDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, hb1, map_add, map_smul,
      map_smul, ← coordDeriv_apply, ← coordDeriv_apply, Complex.real_smul, Complex.real_smul]
    push_cast; ring
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      rot2D_apply_zero_zero, rot2D_apply_zero_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_neg, hg0, hg1]
    calc coordDeriv 0 φ (rot2D θ *ᵥ x)
        = ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * coordDeriv 0 φ (rot2D θ *ᵥ x) := by
          rw [hcs, one_mul]
      _ = _ := by ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      rot2D_apply_one_zero, rot2D_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      hg0, hg1]
    calc coordDeriv 1 φ (rot2D θ *ᵥ x)
        = ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * coordDeriv 1 φ (rot2D θ *ᵥ x) := by
          rw [hcs, one_mul]
      _ = _ := by ring

/-- Counterexample showing that replacing $R$ by $R^T$ in the gradient chain rule (lines 1155 and
1185--1188) is false at $\theta = \pi/2$ for $\phi(x, y) = x$. -/
theorem rot2D_grad_chainRule_transpose_counterexample :
    let θ : ℝ := Real.pi / 2
    let φ : Vec2R → ℂ := fun y ↦ (y 0 : ℂ)
    let g : Vec2R → ℂ := fun y ↦ φ (rot2D θ *ᵥ y)
    ![coordDeriv 0 φ (rot2D θ *ᵥ 0), coordDeriv 1 φ (rot2D θ *ᵥ 0)] =
        Matrix.map (rot2D θ) Complex.ofReal *ᵥ ![coordDeriv 0 g 0, coordDeriv 1 g 0] ∧
      ![coordDeriv 0 φ (rot2D θ *ᵥ 0), coordDeriv 1 φ (rot2D θ *ᵥ 0)] ≠
        (Matrix.map (rot2D θ) Complex.ofReal)ᵀ *ᵥ ![coordDeriv 0 g 0, coordDeriv 1 g 0] := by
  intro θ φ g
  have hφ : Differentiable ℝ φ :=
    Complex.ofRealCLM.differentiable.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiable
  have h0 : coordDeriv 0 φ (rot2D θ *ᵥ 0) = 1 := by
    have hp := coordDeriv_comp_proj 0 (0 : Fin 2) (rot2D θ *ᵥ 0)
      (g := Complex.ofReal) (Complex.ofRealCLM.hasDerivAt)
    simpa [φ] using hp
  have h1 : coordDeriv 1 φ (rot2D θ *ᵥ 0) = 0 := by
    have hp := coordDeriv_comp_proj 1 (0 : Fin 2) (rot2D θ *ᵥ 0)
      (g := Complex.ofReal) (Complex.ofRealCLM.hasDerivAt)
    simpa [φ] using hp
  have hg_eq : g = fun y : Vec2R ↦ -(y 1 : ℂ) := by
    ext y
    simp only [g, φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rot2D_apply_zero_zero,
      rot2D_apply_zero_one, θ, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast; ring
  have hg0 : coordDeriv 0 g 0 = 0 := by
    rw [hg_eq, coordDeriv_neg]
    have hp := coordDeriv_comp_proj 0 (1 : Fin 2) (0 : Vec2R)
      (g := Complex.ofReal) (Complex.ofRealCLM.hasDerivAt)
    simpa using hp
  have hg1 : coordDeriv 1 g 0 = -1 := by
    rw [hg_eq, coordDeriv_neg]
    have hp := coordDeriv_comp_proj 1 (1 : Fin 2) (0 : Vec2R)
      (g := Complex.ofReal) (Complex.ofRealCLM.hasDerivAt)
    simpa using hp
  refine ⟨rot2D_grad_chainRule θ (hφ _), fun h ↦ ?_⟩
  have hc := congrFun h 0
  simp only [h0, hg0, hg1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.map_apply, rot2D_apply_zero_zero, rot2D_apply_one_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, θ, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
    Complex.ofReal_one] at hc
  norm_num at hc

private lemma rot2D_mul_grad_phase_integral {θ : ℝ} {φp φq : Vec2R → ℂ} {Ω : Set Vec2R}
    {cp cq : ℂ} (hΩ : (fun x : Vec2R ↦ rot2D θ *ᵥ x) '' Ω = Ω)
    (hφq_diff : ∀ x : Vec2R, DifferentiableAt ℝ φq x)
    (hφp : ∀ x : Vec2R, φp (rot2D θ *ᵥ x) = cp * φp x)
    (hφq : ∀ x : Vec2R, φq (rot2D θ *ᵥ x) = cq * φq x)
    (hint : ∀ j : Fin 2, IntegrableOn (fun x ↦ starRingEnd ℂ (φp x) * coordDeriv j φq x) Ω) :
    let I : Vec2C := ![∫ x in Ω, starRingEnd ℂ (φp x) * coordDeriv 0 φq x,
      ∫ x in Ω, starRingEnd ℂ (φp x) * coordDeriv 1 φq x]
    (Matrix.map (rot2D θ) Complex.ofReal)ᵀ *ᵥ I = (starRingEnd ℂ cp * cq) • I := by
  intro I
  have hg_eq : (fun y : Vec2R ↦ φq (rot2D θ *ᵥ y)) = fun y ↦ cq * φq y := funext hφq
  have hg_deriv : ∀ x j, coordDeriv j (fun y ↦ φq (rot2D θ *ᵥ y)) x = cq * coordDeriv j φq x := by
    intro x j; rw [hg_eq, coordDeriv_const_mul j cq (hφq_diff x)]
  have hchain : ∀ x : Vec2R,
      coordDeriv 0 φq (rot2D θ *ᵥ x) =
        cq * ((Real.cos θ : ℂ) * coordDeriv 0 φq x - (Real.sin θ : ℂ) * coordDeriv 1 φq x) ∧
      coordDeriv 1 φq (rot2D θ *ᵥ x) =
        cq * ((Real.sin θ : ℂ) * coordDeriv 0 φq x + (Real.cos θ : ℂ) * coordDeriv 1 φq x) := by
    intro x
    have hc := rot2D_grad_chainRule θ (hφq_diff (rot2D θ *ᵥ x))
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      rot2D_apply_zero_zero, rot2D_apply_zero_one, rot2D_apply_one_zero, rot2D_apply_one_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg, hg_deriv] at h0 h1
    exact ⟨by rw [h0]; ring, by rw [h1]; ring⟩
  have hI0 : I 0 = (starRingEnd ℂ cp * cq) *
      ((Real.cos θ : ℂ) * I 0 - (Real.sin θ : ℂ) * I 1) := by
    change ∫ x in Ω, starRingEnd ℂ (φp x) * coordDeriv 0 φq x = _
    rw [setIntegral_rot2D_eq θ hΩ]
    have hcongr : ∫ x in Ω, starRingEnd ℂ (φp (rot2D θ *ᵥ x)) * coordDeriv 0 φq (rot2D θ *ᵥ x) =
        ∫ x in Ω, ((starRingEnd ℂ cp * cq * (Real.cos θ : ℂ)) *
            (starRingEnd ℂ (φp x) * coordDeriv 0 φq x) -
          (starRingEnd ℂ cp * cq * (Real.sin θ : ℂ)) *
            (starRingEnd ℂ (φp x) * coordDeriv 1 φq x)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hφp x, map_mul, (hchain x).1]; ring
    rw [hcongr, integral_sub ((hint 0).const_mul _) ((hint 1).const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [I, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hI1 : I 1 = (starRingEnd ℂ cp * cq) *
      ((Real.sin θ : ℂ) * I 0 + (Real.cos θ : ℂ) * I 1) := by
    change ∫ x in Ω, starRingEnd ℂ (φp x) * coordDeriv 1 φq x = _
    rw [setIntegral_rot2D_eq θ hΩ]
    have hcongr : ∫ x in Ω, starRingEnd ℂ (φp (rot2D θ *ᵥ x)) * coordDeriv 1 φq (rot2D θ *ᵥ x) =
        ∫ x in Ω, ((starRingEnd ℂ cp * cq * (Real.sin θ : ℂ)) *
            (starRingEnd ℂ (φp x) * coordDeriv 0 φq x) +
          (starRingEnd ℂ cp * cq * (Real.cos θ : ℂ)) *
            (starRingEnd ℂ (φp x) * coordDeriv 1 φq x)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hφp x, map_mul, (hchain x).2]; ring
    rw [hcongr, integral_add ((hint 0).const_mul _) ((hint 1).const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [I, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.map_apply, rot2D_apply_zero_zero, rot2D_apply_one_zero, Pi.smul_apply, smul_eq_mul]
    linear_combination (Real.cos θ : ℂ) * hI0 + (Real.sin θ : ℂ) * hI1 +
      (starRingEnd ℂ cp * cq) * I 0 * hcs
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.map_apply, rot2D_apply_zero_one, rot2D_apply_one_one, Complex.ofReal_neg,
      Pi.smul_apply, smul_eq_mul]
    linear_combination -(Real.sin θ : ℂ) * hI0 + (Real.cos θ : ℂ) * hI1 +
      (starRingEnd ℂ cp * cq) * I 1 * hcs

/-- Diagonal vanishing of `periodicDiracAlpha` under $C_N$ rotational symmetry for $N \ge 2$
(`eq:alpha_matrix_symmetry`). -/
theorem rot2D_alpha_diag_eq_zero {N : ℕ} (hN : 1 < N) (k₀ : ℂ)
    {φ : Fin 2 → Vec2R → ℂ} {Ω : Set Vec2R}
    (hΩ : (fun x : Vec2R ↦ rot2D (2 * Real.pi / N) *ᵥ x) '' Ω = Ω)
    (hφ_diff : ∀ p : Fin 2, ∀ x : Vec2R, DifferentiableAt ℝ (φ p) x)
    (hφ0 : ∀ x : Vec2R,
      φ 0 (rot2D (2 * Real.pi / N) *ᵥ x) = Complex.exp (Complex.I * (2 * Real.pi / N : ℝ)) * φ 0 x)
    (hφ1 : ∀ x : Vec2R,
      φ 1 (rot2D (2 * Real.pi / N) *ᵥ x) =
        Complex.exp (-Complex.I * (2 * Real.pi / N : ℝ)) * φ 1 x)
    (hint : ∀ p j : Fin 2,
      IntegrableOn (fun x ↦ starRingEnd ℂ (φ p x) * coordDeriv j (φ p) x) Ω) :
    (∀ j : Fin 2, periodicDiracAlpha k₀ φ Ω j 0 0 = 0) ∧
      (∀ j : Fin 2, periodicDiracAlpha k₀ φ Ω j 1 1 = 0) := by
  set θ : ℝ := 2 * Real.pi / N
  have hcos_ne : Real.cos θ ≠ 1 := by
    intro hcos
    have hsin0 : Real.sin θ = 0 := by
      have hs : Real.sin θ ^ 2 = 0 := by
        linear_combination Real.cos_sq_add_sin_sq θ - (Real.cos θ + 1) * hcos
      exact sq_eq_zero_iff.mp hs
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / N) = 1 := by
      have harg : (2 * ↑Real.pi * Complex.I * ((1 : ℕ) : ℂ) / N) = (θ : ℂ) * Complex.I := by
        simp [θ]; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin0]
      simp
    exact cexp_two_pi_div_ne_one (by decide) hN hexp
  have hdiag_aux : ∀ p : Fin 2, ∀ cp : ℂ, starRingEnd ℂ cp * cp = 1 →
      (∀ x : Vec2R, φ p (rot2D θ *ᵥ x) = cp * φ p x) →
      ∀ j : Fin 2, periodicDiracAlpha k₀ φ Ω j p p = 0 := by
    intro p cp hcp hφp j
    have heig := rot2D_mul_grad_phase_integral hΩ (hφ_diff p) hφp hφp (hint p)
    dsimp only at heig
    rw [hcp, one_smul] at heig
    set I0 := ∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv 0 (φ p) x
    set I1 := ∫ x in Ω, starRingEnd ℂ (φ p x) * coordDeriv 1 (φ p) x
    have h0 := congrFun heig 0
    have h1 := congrFun heig 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.map_apply, rot2D_apply_zero_zero, rot2D_apply_one_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.map_apply, rot2D_apply_zero_one, rot2D_apply_one_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_neg] at h1
    have hdet : ((Real.cos θ - 1 : ℝ) : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 ≠ 0 := by
      have hreal : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 2 * (1 - Real.cos θ) := by
        linear_combination Real.cos_sq_add_sin_sq θ
      have hne : 2 * (1 - Real.cos θ) ≠ 0 :=
        mul_ne_zero (by norm_num) (sub_ne_zero.mpr hcos_ne.symm)
      exact_mod_cast (hreal ▸ hne)
    have hI0_z : I0 = 0 := by
      have hmul : (((Real.cos θ - 1 : ℝ) : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * I0 = 0 := by
        simp only [Complex.ofReal_sub, Complex.ofReal_one]
        linear_combination (Real.cos θ - 1 : ℂ) * h0 - (Real.sin θ : ℂ) * h1
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    have hI1_z : I1 = 0 := by
      have hmul : (((Real.cos θ - 1 : ℝ) : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * I1 = 0 := by
        simp only [Complex.ofReal_sub, Complex.ofReal_one]
        linear_combination (Real.sin θ : ℂ) * h0 + (Real.cos θ - 1 : ℂ) * h1
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    fin_cases j
    · change periodicDiracAlpha k₀ φ Ω 0 p p = 0
      rw [periodicDiracAlpha_apply]; exact mul_eq_zero.mpr (Or.inr hI0_z)
    · change periodicDiracAlpha k₀ φ Ω 1 p p = 0
      rw [periodicDiracAlpha_apply]; exact mul_eq_zero.mpr (Or.inr hI1_z)
  have hunit0 : starRingEnd ℂ (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    convert Complex.exp_zero using 2; ring
  have hunit1 :
      starRingEnd ℂ (Complex.exp (-Complex.I * θ)) * Complex.exp (-Complex.I * θ) = 1 := by
    rw [← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    convert Complex.exp_zero using 2; ring
  exact ⟨hdiag_aux 0 _ hunit0 hφ0, hdiag_aux 1 _ hunit1 hφ1⟩

/-- Canonical two-dimensional Dirac reduction (`eq:exactly_the_dirac_equation`, `eq:dirac_mass`,
`eq:dirac_eigenvalue`) and zero-index decoupling (`eq:zero_index_periodic`) when off-diagonal
masses vanish, diagonal velocity matrices vanish, and $\alpha_j$ is Hermitian. -/
theorem periodicDirac_canonical_reduction {k₀ δk₀ : ℂ} {δε : Vec2R → ℂ}
    {φ : Fin 2 → Vec2R → ℂ} {Ω : Set Vec2R} {a : Fin 2 → ℂ} {da : Fin 2 → Fin 2 → ℂ}
    (hm01 : periodicDiracMass δε φ Ω 0 1 = 0)
    (hm10 : periodicDiracMass δε φ Ω 1 0 = 0)
    (ha00 : ∀ j : Fin 2, periodicDiracAlpha k₀ φ Ω j 0 0 = 0)
    (ha11 : ∀ j : Fin 2, periodicDiracAlpha k₀ φ Ω j 1 1 = 0)
    (hconj : ∀ j : Fin 2,
      periodicDiracAlpha k₀ φ Ω j 1 0 = starRingEnd ℂ (periodicDiracAlpha k₀ φ Ω j 0 1)) :
    let e : Fin 2 → ℂ := fun j ↦ periodicDiracAlpha k₀ φ Ω j 0 1
    let M00 : ℂ := ∫ x in Ω, starRingEnd ℂ (φ 0 x) * δε x * φ 0 x
    let M11 : ℂ := ∫ x in Ω, starRingEnd ℂ (φ 1 x) * δε x * φ 1 x
    let m : ℂ := (4⁻¹ : ℂ) * (M11 - M00)
    let lam : ℂ := δk₀ / k₀ + (4⁻¹ : ℂ) * (M00 + M11)
    ((-Complex.I) • ∑ j : Fin 2, periodicDiracAlpha k₀ φ Ω j *ᵥ (fun q ↦ da q j) +
        periodicDiracMass δε φ Ω *ᵥ a = (δk₀ / k₀) • a ↔
      ![-(e 0 * (Complex.I * da 1 0) + e 1 * (Complex.I * da 1 1)) + m * a 0,
        -(starRingEnd ℂ (e 0) * (Complex.I * da 0 0) +
          starRingEnd ℂ (e 1) * (Complex.I * da 0 1)) - m * a 1] = lam • a) ∧
    (m = lam →
      (-Complex.I) • ∑ j : Fin 2, periodicDiracAlpha k₀ φ Ω j *ᵥ (fun q ↦ da q j) +
        periodicDiracMass δε φ Ω *ᵥ a = (δk₀ / k₀) • a →
      e 0 * da 1 0 + e 1 * da 1 1 = 0) := by
  intro e M00 M11 m lam
  have hm00_eq : periodicDiracMass δε φ Ω 0 0 = -(2⁻¹ : ℂ) * M00 := by
    simp [periodicDiracMass_apply, M00]
  have hm11_eq : periodicDiracMass δε φ Ω 1 1 = -(2⁻¹ : ℂ) * M11 := by
    simp [periodicDiracMass_apply, M11]
  have hiff : (-Complex.I) • ∑ j : Fin 2, periodicDiracAlpha k₀ φ Ω j *ᵥ (fun q ↦ da q j) +
      periodicDiracMass δε φ Ω *ᵥ a = (δk₀ / k₀) • a ↔
      ![-(e 0 * (Complex.I * da 1 0) + e 1 * (Complex.I * da 1 1)) + m * a 0,
        -(starRingEnd ℂ (e 0) * (Complex.I * da 0 0) +
          starRingEnd ℂ (e 1) * (Complex.I * da 0 1)) - m * a 1] = lam • a := by
    have hcomp : ∀ (u v : Vec2C), u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := fun u v ↦
      ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
    rw [hcomp, hcomp]
    simp only [Pi.add_apply, Pi.smul_apply, Fin.sum_univ_two, Matrix.mulVec,
      dotProduct, smul_eq_mul, ha00, ha11, hconj, hm01, hm10, hm00_eq, hm11_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
    refine and_congr ?_ ?_ <;> constructor <;> intro h <;> linear_combination h
  refine ⟨hiff, fun hmlam heq ↦ ?_⟩
  have hrow0 := congrFun (hiff.mp heq) 0
  simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, hmlam] at hrow0
  have hI0 : -(Complex.I * (e 0 * da 1 0 + e 1 * da 1 1)) = 0 := by linear_combination hrow0
  exact (mul_eq_zero.mp (neg_eq_zero.mp hI0)).resolve_left Complex.I_ne_zero

/-- Symmetry eigenvector equation for the off-diagonal Dirac velocity vector
$e = -\frac{i}{k_0^2} \int_\Omega \phi_0^\star \nabla\phi_1\,d^2 x$ under $C_N$ rotation:
$R(\theta)^T e = e^{-2i\theta} e$. -/
theorem rot2D_offDiag_eigenvector (θ : ℝ) (k₀ : ℂ)
    {φ : Fin 2 → Vec2R → ℂ} {Ω : Set Vec2R}
    (hΩ : (fun x : Vec2R ↦ rot2D θ *ᵥ x) '' Ω = Ω)
    (hφ_diff : ∀ p : Fin 2, ∀ x : Vec2R, DifferentiableAt ℝ (φ p) x)
    (hφ0 : ∀ x : Vec2R, φ 0 (rot2D θ *ᵥ x) = Complex.exp (Complex.I * (θ : ℂ)) * φ 0 x)
    (hφ1 : ∀ x : Vec2R, φ 1 (rot2D θ *ᵥ x) = Complex.exp (-Complex.I * (θ : ℂ)) * φ 1 x)
    (hint : ∀ j : Fin 2, IntegrableOn (fun x ↦ starRingEnd ℂ (φ 0 x) * coordDeriv j (φ 1) x) Ω) :
    let e : Vec2C := ![periodicDiracAlpha k₀ φ Ω 0 0 1, periodicDiracAlpha k₀ φ Ω 1 0 1]
    (Matrix.map (rot2D θ) Complex.ofReal)ᵀ *ᵥ e = Complex.exp (-Complex.I * (2 * (θ : ℂ))) • e := by
  intro e
  have hI := rot2D_mul_grad_phase_integral hΩ (hφ_diff 1) hφ0 hφ1 hint
  have heig : starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) *
      Complex.exp (-Complex.I * (θ : ℂ)) = Complex.exp (-Complex.I * (2 * (θ : ℂ))) := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    congr 1; ring
  rw [heig] at hI
  set I : Vec2C := ![∫ x in Ω, starRingEnd ℂ (φ 0 x) * coordDeriv 0 (φ 1) x,
    ∫ x in Ω, starRingEnd ℂ (φ 0 x) * coordDeriv 1 (φ 1) x]
  have he_eq : e = (-Complex.I / k₀ ^ 2) • I := by
    ext j; fin_cases j <;> simp [e, I, periodicDiracAlpha_apply]
  rw [he_eq, Matrix.mulVec_smul, hI, smul_comm]

/-- Eigenvector characterization of $R(\theta)^T$ for $\sin\theta \neq 0$:
$R(\theta)^T v = e^{\pm i \theta} v \iff \exists c,\, v = c(1, \pm i)^T$. -/
theorem rot2D_transpose_eigenvector_iff {θ : ℝ} (hsin : Real.sin θ ≠ 0) (v : Vec2C) :
    ((Matrix.map (rot2D θ) Complex.ofReal)ᵀ *ᵥ v = Complex.exp (Complex.I * (θ : ℂ)) • v ↔
        ∃ c : ℂ, v = c • ![1, Complex.I]) ∧
      ((Matrix.map (rot2D θ) Complex.ofReal)ᵀ *ᵥ v = Complex.exp (-Complex.I * (θ : ℂ)) • v ↔
        ∃ c : ℂ, v = c • ![1, -Complex.I]) := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  constructor <;> constructor
  · intro hv
    have h0 := congrFun hv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.map_apply, rot2D_apply_zero_zero, rot2D_apply_one_zero, Pi.smul_apply, smul_eq_mul,
      hexp_pos] at h0
    have hs : (Real.sin θ : ℂ) * v 1 = (Real.sin θ : ℂ) * (Complex.I * v 0) := by
      linear_combination h0
    have hv1 : v 1 = Complex.I * v 0 := mul_left_cancel₀ hsinC hs
    exact ⟨v 0, by ext i; fin_cases i <;> simp [hv1, mul_comm]⟩
  · rintro ⟨c, rfl⟩
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.map_apply, rot2D_apply_zero_zero, rot2D_apply_one_zero, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hexp_pos]
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.map_apply, rot2D_apply_zero_one, rot2D_apply_one_one, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hexp_pos, Complex.ofReal_neg]
      ring_nf; rw [Complex.I_sq]; ring
  · intro hv
    have h0 := congrFun hv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.map_apply, rot2D_apply_zero_zero, rot2D_apply_one_zero, Pi.smul_apply, smul_eq_mul,
      hexp_neg] at h0
    have hs : (Real.sin θ : ℂ) * v 1 = (Real.sin θ : ℂ) * (-Complex.I * v 0) := by
      linear_combination h0
    have hv1 : v 1 = -Complex.I * v 0 := mul_left_cancel₀ hsinC hs
    exact ⟨v 0, by ext i; fin_cases i <;> simp [hv1, mul_comm]⟩
  · rintro ⟨c, rfl⟩
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.map_apply, rot2D_apply_zero_zero, rot2D_apply_one_zero, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hexp_neg]
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.map_apply, rot2D_apply_zero_one, rot2D_apply_one_one, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hexp_neg, Complex.ofReal_neg]
      ring_nf; rw [Complex.I_sq]; ring

/-- Chiral $C_3$ Dirac cone theorem (lines 1185--1188): for $N = 3$ ($\theta = 2\pi/3$),
$e^{-2 i \theta} = e^{i \theta}$ forces $e = c (1, i)^T$, so $e \cdot \nabla a_1 = 0 \iff
\mathrm{wirtingerDbar}\,a_1 = 0$ (holomorphic envelope in $z = x + i y$). -/
theorem rot2D_chiral_dirac_cone (k₀ : ℂ) {φ : Fin 2 → Vec2R → ℂ} {Ω : Set Vec2R}
    (hΩ : (fun x : Vec2R ↦ rot2D (2 * Real.pi / 3) *ᵥ x) '' Ω = Ω)
    (hφ_diff : ∀ p : Fin 2, ∀ x : Vec2R, DifferentiableAt ℝ (φ p) x)
    (hφ0 : ∀ x : Vec2R,
      φ 0 (rot2D (2 * Real.pi / 3) *ᵥ x) =
        Complex.exp (Complex.I * (2 * Real.pi / 3 : ℝ)) * φ 0 x)
    (hφ1 : ∀ x : Vec2R,
      φ 1 (rot2D (2 * Real.pi / 3) *ᵥ x) =
        Complex.exp (-Complex.I * (2 * Real.pi / 3 : ℝ)) * φ 1 x)
    (hint : ∀ j : Fin 2, IntegrableOn (fun x ↦ starRingEnd ℂ (φ 0 x) * coordDeriv j (φ 1) x) Ω) :
    let e : Vec2C := ![periodicDiracAlpha k₀ φ Ω 0 0 1, periodicDiracAlpha k₀ φ Ω 1 0 1]
    (∃ c : ℂ, e = c • ![1, Complex.I]) ∧
      (∀ (c : ℂ), c ≠ 0 → e = c • ![1, Complex.I] →
        ∀ {a₁ : Vec2R → ℂ} {x : Vec2R}, DifferentiableAt ℝ a₁ x →
          (e ⬝ᵥ ![coordDeriv 0 a₁ x, coordDeriv 1 a₁ x] = 0 ↔
            wirtingerDbar a₁ x = 0) ∧
          (e ⬝ᵥ ![coordDeriv 0 a₁ x, coordDeriv 1 a₁ x] = 0 ↔
            DifferentiableAt ℂ (fun z ↦ a₁ (planarComplexEquiv.symm z))
              (planarComplexEquiv x))) := by
  intro e
  set θ : ℝ := 2 * Real.pi / 3
  have heig := rot2D_offDiag_eigenvector θ k₀ hΩ hφ_diff hφ0 hφ1 hint
  have hexp : Complex.exp (-Complex.I * (2 * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
    have hd : (-Complex.I * (2 * (θ : ℂ))) =
        Complex.I * (θ : ℂ) + (-(2 * Real.pi * Complex.I)) := by
      simp [θ]; ring
    rw [hd, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  rw [hexp] at heig
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by simp [θ]; linarith [Real.pi_pos])).ne'
  refine ⟨((rot2D_transpose_eigenvector_iff hsin e).1.mp heig), fun c hc hec a₁ x ha₁ ↦ ?_⟩
  have hdot : e ⬝ᵥ ![coordDeriv 0 a₁ x, coordDeriv 1 a₁ x] = c * wirtingerDbar a₁ x := by
    rw [hec, smul_dotProduct, smul_eq_mul, wirtingerDbar_apply, dotProduct, Fin.sum_univ_two]
    simp
  have hw : e ⬝ᵥ ![coordDeriv 0 a₁ x, coordDeriv 1 a₁ x] = 0 ↔ wirtingerDbar a₁ x = 0 := by
    rw [hdot, mul_eq_zero, or_iff_right hc]
  exact ⟨hw, hw.trans (wirtingerDbar_eq_zero_iff_differentiableAt_complex ha₁)⟩

/-- Erratum verification for lines 1185--1188 at $N = 3$: the source's literal eigenvector
condition $R(2\pi/3)^T v = e^{4\pi i/3} v$ characterizes scalar multiples of $(1, -i)^T$
rather than $(1, i)^T$, and fails on $v = (1, i)^T$. -/
theorem rot2D_offDiag_eigenvector_erratum :
    let θ : ℝ := 2 * Real.pi / 3
    (∀ v : Vec2C,
      (Matrix.map (rot2D θ) Complex.ofReal)ᵀ *ᵥ v =
          Complex.exp (4 * Real.pi * Complex.I / 3) • v ↔
        ∃ c : ℂ, v = c • ![1, -Complex.I]) ∧
      (Matrix.map (rot2D θ) Complex.ofReal)ᵀ *ᵥ (![1, Complex.I] : Vec2C) ≠
        Complex.exp (4 * Real.pi * Complex.I / 3) • (![1, Complex.I] : Vec2C) := by
  intro θ
  have hexp : Complex.exp (4 * Real.pi * Complex.I / 3) = Complex.exp (-Complex.I * (θ : ℂ)) := by
    have hd : (4 * Real.pi * Complex.I / 3 : ℂ) =
        -Complex.I * (θ : ℂ) + (2 * Real.pi * Complex.I) := by
      simp [θ]; ring
    rw [hd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by simp [θ]; linarith [Real.pi_pos])).ne'
  have hiff : ∀ v : Vec2C,
      (Matrix.map (rot2D θ) Complex.ofReal)ᵀ *ᵥ v =
          Complex.exp (4 * Real.pi * Complex.I / 3) • v ↔
        ∃ c : ℂ, v = c • ![1, -Complex.I] := fun v ↦ by
    rw [hexp]; exact (rot2D_transpose_eigenvector_iff hsin v).2
  refine ⟨hiff, fun h ↦ ?_⟩
  rcases (hiff _).mp h with ⟨c, hc⟩
  have hc0 : (1 : ℂ) = c := by simpa using congrFun hc 0
  have hc1 : Complex.I = -Complex.I := by
    have h1 := congrFun hc 1
    simpa [← hc0] using h1
  have him := congrArg Complex.im hc1
  norm_num at him

/-- Vanishing of the off-diagonal Dirac velocity vector for any $C_N$-symmetric lattice with
$N \ge 4$, since $e^{-4\pi i/N} \notin \{e^{2\pi i/N}, e^{-2\pi i/N}\}$. -/
theorem rot2D_offDiag_vanishes_of_ge_four {N : ℕ} (hN : 4 ≤ N) (e : Vec2C)
    (he : (Matrix.map (rot2D (2 * Real.pi / N)) Complex.ofReal)ᵀ *ᵥ e =
      Complex.exp (-Complex.I * (2 * (2 * Real.pi / N : ℝ))) • e) : e = 0 := by
  set θ : ℝ := 2 * Real.pi / N
  set μ : ℂ := Complex.exp (-Complex.I * (2 * (θ : ℂ)))
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have ha : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hfac : (μ - (Real.cos θ : ℂ)) ^ 2 + (Real.sin θ : ℂ) ^ 2 =
      (μ - Complex.exp (Complex.I * (θ : ℂ))) * (μ - Complex.exp (-Complex.I * (θ : ℂ))) := by
    rw [h1, h2]
    ring_nf; rw [Complex.I_sq]; ring
  have hne_pos : μ ≠ Complex.exp (Complex.I * (θ : ℂ)) := by
    intro h
    have h1eq : Complex.exp (2 * Real.pi * Complex.I * (3 : ℕ) / N) = 1 := by
      have ha : (2 * ↑Real.pi * Complex.I * ((3 : ℕ) : ℂ) / ↑N) =
          Complex.I * (θ : ℂ) - (-Complex.I * (2 * (θ : ℂ))) := by
        simp [θ]; ring
      rw [ha, Complex.exp_sub, ← h, div_self (Complex.exp_ne_zero _)]
    exact cexp_two_pi_div_ne_one (by decide) (by omega : 3 < N) h1eq
  have hne_neg : μ ≠ Complex.exp (-Complex.I * (θ : ℂ)) := by
    intro h
    have h1eq : Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / N) = 1 := by
      have ha : (2 * ↑Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ↑N) =
          (-Complex.I * (θ : ℂ)) - (-Complex.I * (2 * (θ : ℂ))) := by
        simp [θ]; ring
      rw [ha, Complex.exp_sub, ← h, div_self (Complex.exp_ne_zero _)]
    exact cexp_two_pi_div_ne_one (by decide) (by omega : 1 < N) h1eq
  have hdet_ne : (μ - (Real.cos θ : ℂ)) ^ 2 + (Real.sin θ : ℂ) ^ 2 ≠ 0 := by
    rw [hfac]; exact mul_ne_zero (sub_ne_zero.mpr hne_pos) (sub_ne_zero.mpr hne_neg)
  have h0 := congrFun he 0
  have h1c := congrFun he 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.map_apply, rot2D_apply_zero_zero, rot2D_apply_one_zero, Pi.smul_apply, smul_eq_mul]
    at h0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.map_apply, rot2D_apply_zero_one, rot2D_apply_one_one, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_neg] at h1c
  have he0 : e 0 = 0 := by
    have hmul : ((μ - (Real.cos θ : ℂ)) ^ 2 + (Real.sin θ : ℂ) ^ 2) * e 0 = 0 := by
      linear_combination -(μ - (Real.cos θ : ℂ)) * h0 - (Real.sin θ : ℂ) * h1c
    exact (mul_eq_zero.mp hmul).resolve_left hdet_ne
  have he1 : e 1 = 0 := by
    have hmul : ((μ - (Real.cos θ : ℂ)) ^ 2 + (Real.sin θ : ℂ) ^ 2) * e 1 = 0 := by
      linear_combination (Real.sin θ : ℂ) * h0 - (μ - (Real.cos θ : ℂ)) * h1c
    exact (mul_eq_zero.mp hmul).resolve_left hdet_ne
  exact funext (Fin.forall_fin_two.mpr ⟨he0, he1⟩)

/-- Explicit vanishing of the off-diagonal Dirac velocity vector for $N = 4$ and $N = 6$
crystallographic symmetries. -/
theorem rot2D_offDiag_vanishes_for_four_six :
    (∀ e : Vec2C, (Matrix.map (rot2D (2 * Real.pi / (4 : ℕ))) Complex.ofReal)ᵀ *ᵥ e =
        Complex.exp (-Complex.I * (2 * (2 * Real.pi / (4 : ℕ) : ℝ))) • e → e = 0) ∧
      (∀ e : Vec2C, (Matrix.map (rot2D (2 * Real.pi / (6 : ℕ))) Complex.ofReal)ᵀ *ᵥ e =
        Complex.exp (-Complex.I * (2 * (2 * Real.pi / (6 : ℕ) : ℝ))) • e → e = 0) :=
  ⟨rot2D_offDiag_vanishes_of_ge_four (by decide), rot2D_offDiag_vanishes_of_ge_four (by decide)⟩

end Papers.arxiv_2202_08643
