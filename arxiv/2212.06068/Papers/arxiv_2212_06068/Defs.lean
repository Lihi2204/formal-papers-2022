module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borong Zhang, Leonardo Zepeda-Núñez, Qin
   Li, "Solving the Wide-band Inverse Scattering Problem via Equivariant Neural Networks",
   arXiv:2212.06068 (v3), https://arxiv.org/abs/2212.06068, DOI:
   https://doi.org/10.1016/j.cam.2024.116050. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Discrete Back-Scattering Kernels, Two-Form Equivalence, and Cyclic Equivariance

Formalization of the discrete grids, back-scattering kernel representations, Implementation I and
II equivalence, Hermitian four-channel real/imaginary decomposition, cyclic shift operators, and
Algorithm 3 uncompressed back-scattering layer from Sections 2.2, 2.3, and 3.1 of Borong Zhang,
Leonardo Zepeda-Núñez, and Qin Li, *Solving the wide-band inverse scattering problem via
equivariant neural networks* (`arXiv:2212.06068v3`,
`revision_clean.tex`).

## Main declarations

* `Papers.arxiv_2212_06068.uniformPolarRho`, `Papers.arxiv_2212_06068.uniformPolarTheta`,
  `Papers.arxiv_2212_06068.cellCenterCoord`
* `Papers.arxiv_2212_06068.implOne`, `Papers.arxiv_2212_06068.implTwo`,
  `Papers.arxiv_2212_06068.implOne_eq_implTwo_ring`,
  `Papers.arxiv_2212_06068.implOne_eq_implTwo`
* `Papers.arxiv_2212_06068.csCombine`, `Papers.arxiv_2212_06068.helmholtzC`,
  `Papers.arxiv_2212_06068.helmholtzS`, `Papers.arxiv_2212_06068.helmholtzKernel`,
  `Papers.arxiv_2212_06068.helmholtzKernel_eq_csCombine`,
  `Papers.arxiv_2212_06068.complexSplit`,
  `Papers.arxiv_2212_06068.isHermitian_complexSplit_iff`
* `Papers.arxiv_2212_06068.fourTermRealBackScatter`,
  `Papers.arxiv_2212_06068.re_implOne_eq_fourTerm`,
  `Papers.arxiv_2212_06068.im_implOne_eq_zero_of_isHermitian`,
  `Papers.arxiv_2212_06068.implOne_eq_fourTerm_of_isHermitian`
* `Papers.arxiv_2212_06068.cyclicShiftMat`, `Papers.arxiv_2212_06068.cyclicShiftRows`,
  `Papers.arxiv_2212_06068.sharedKernel_cyclicShift`,
  `Papers.arxiv_2212_06068.UncompressedBackScatterWeights`,
  `Papers.arxiv_2212_06068.UncompressedBackScatterWeights.eval`,
  `Papers.arxiv_2212_06068.UncompressedBackScatterWeights.eval_cyclicShift`,
  `Papers.arxiv_2212_06068.uncompressedBackScatter_paramCount`,
  `Papers.arxiv_2212_06068.uncompressedBackScatterFlops`

## Source correspondence (`revision_clean.tex`)

* `\label{eqn:theta}` (lines 309–311, 323–328): `uniformPolarRho`, `uniformPolarTheta`,
  `cellCenterCoord`.
* `\label{eqn:two_forms}` (lines 612–617): `implOne`, `implTwo`, `implOne_eq_implTwo_ring`,
  `implOne_eq_implTwo`.
* `\label{eqn:kernal}`, `\label{eqn:def_dis_d}` (lines 313–315, 377–379,
  608–610, 648–651): `csCombine`, `helmholtzC`, `helmholtzS`, `helmholtzKernel`,
  `helmholtzKernel_eq_csCombine`, `complexSplit`, `complexSplit_map_re_im`.
* `\label{eqn:CS}` (lines 663–666): `fourTermRealBackScatter`, `re_implOne_eq_fourTerm`,
  `im_implOne_eq_zero_of_isHermitian`, `implOne_eq_fourTerm_of_isHermitian`.
* `\label{eqn:data_shift}`, Algorithm 3 (lines 619–718): `cyclicShiftMat`, `cyclicShiftRows`,
  `sharedKernel_cyclicShift`, `UncompressedBackScatterWeights`,
  `UncompressedBackScatterWeights.eval_cyclicShift`, `uncompressedBackScatter_paramCount`,
  `uncompressedBackScatterFlops`.

## Formalization Notes

* Line 609 writes $\mathsf{K}^\omega \in \mathbb{R}^{n_{\mathrm{sc}} \times n_\rho}$ for complex
  entries $e^{-\mathrm{i}\omega\rho_n\cos(t_m)}$; `helmholtzKernel`, `implOne`, and `implTwo` take
  values over $\mathbb{C}$.
* Line 665 omits taking the real part in the four-term identity for general non-Hermitian complex
  data; `re_implOne_eq_fourTerm` holds unconditionally for all matrices while
  `im_implOne_eq_zero_of_isHermitian` and `implOne_eq_fourTerm_of_isHermitian` characterize exact
  complex equality under Hermitian symmetry.
* Line 705 annotates Algorithm 3's output with $\mathbb{C}^{n_\eta \times n_\rho}$ instead of
  Section 2.2's real polar grid $\mathbb{R}^{n_{\mathrm{sc}} \times n_\rho}$ ($n_\theta =
  n_{\mathrm{sc}}$); `UncompressedBackScatterWeights.eval` follows Section 2.2.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2212_06068

/-! ### 1. Discrete Polar and Cartesian Sampling Grids -/

section Grids

/-- Uniform radial polar grid $\rho_i = i / (2 n_\rho)$ on $[0, 1/2)$. -/
noncomputable def uniformPolarRho (n_rho : ℕ) (i : Fin n_rho) : ℝ :=
  (i.val : ℝ) / (2 * (n_rho : ℝ))

theorem uniformPolarRho_def (n_rho : ℕ) (i : Fin n_rho) :
    uniformPolarRho n_rho i = (i.val : ℝ) / (2 * (n_rho : ℝ)) := by rfl

@[simp] theorem uniformPolarRho_zero (n_rho : ℕ) [NeZero n_rho] :
    uniformPolarRho n_rho 0 = 0 := by
  simp [uniformPolarRho]

/-- Uniform angular grid $\theta_j = 2 \pi j / n_{\mathrm{sc}}$ on $[0, 2\pi)$. -/
noncomputable def uniformPolarTheta (n_sc : ℕ) (j : Fin n_sc) : ℝ :=
  2 * Real.pi * (j.val : ℝ) / (n_sc : ℝ)

theorem uniformPolarTheta_def (n_sc : ℕ) (j : Fin n_sc) :
    uniformPolarTheta n_sc j = 2 * Real.pi * (j.val : ℝ) / (n_sc : ℝ) := by rfl

@[simp] theorem uniformPolarTheta_zero (n_sc : ℕ) [NeZero n_sc] :
    uniformPolarTheta n_sc 0 = 0 := by
  simp [uniformPolarTheta]

/-- Cell-center coordinate on $[-0.5, 0.5]$ for an $n_\eta$-point Cartesian grid index. -/
noncomputable def cellCenterCoord {n_eta : ℕ} (a : Fin n_eta) : ℝ :=
  -1 / 2 + ((a.val : ℝ) + 1 / 2) / (n_eta : ℝ)

theorem cellCenterCoord_def {n_eta : ℕ} (a : Fin n_eta) :
    cellCenterCoord a = -1 / 2 + ((a.val : ℝ) + 1 / 2) / (n_eta : ℝ) := by rfl

end Grids

/-! ### 2. Implementation I and II Equivalence -/

section TwoForms

/-- General algebraic equivalence between Implementation I (Hadamard row-sum) and Implementation II
(diagonal of $K^{\mathrm{H}} \Lambda K$) over any semiring with `Star`. -/
theorem implOne_eq_implTwo_ring {ι κ R : Type*} [Fintype ι] [Semiring R] [Star R]
    (K : Matrix ι κ R) (Λ : Matrix ι ι R) :
    (fun _ ↦ (1 : R)) ᵥ* (K.map star ⊙ (Λ * K)) = (Kᴴ * Λ * K).diag := by
  ext j
  simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Matrix.hadamard_apply,
    Matrix.map_apply, Matrix.mul_apply, Matrix.diag_apply, Matrix.conjTranspose_apply,
    one_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Implementation I:
$\mathrm{ones}(1, n_{\mathrm{sc}}) \cdot (\overline{K} \odot (\Lambda K))$. -/
noncomputable def implOne {n_sc n_rho : ℕ} (K : Matrix (Fin n_sc) (Fin n_rho) ℂ)
    (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) : Fin n_rho → ℂ :=
  (fun _ ↦ (1 : ℂ)) ᵥ* (K.map star ⊙ (Λ * K))

theorem implOne_def {n_sc n_rho : ℕ} (K : Matrix (Fin n_sc) (Fin n_rho) ℂ)
    (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) :
    implOne K Λ = (fun _ ↦ (1 : ℂ)) ᵥ* (K.map star ⊙ (Λ * K)) := by rfl

@[simp, grind =] theorem implOne_apply {n_sc n_rho : ℕ} (K : Matrix (Fin n_sc) (Fin n_rho) ℂ)
    (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) (j : Fin n_rho) :
    implOne K Λ j = ∑ m : Fin n_sc, star (K m j) * ∑ p : Fin n_sc, Λ m p * K p j := by
  simp [implOne, Matrix.vecMul_apply, dotProduct, Matrix.mul_apply]

/-- Implementation II: $\mathrm{diag}(K^{\mathrm{H}} \Lambda K)$. -/
noncomputable def implTwo {n_sc n_rho : ℕ} (K : Matrix (Fin n_sc) (Fin n_rho) ℂ)
    (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) : Fin n_rho → ℂ := (Kᴴ * Λ * K).diag

theorem implTwo_def {n_sc n_rho : ℕ} (K : Matrix (Fin n_sc) (Fin n_rho) ℂ)
    (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) : implTwo K Λ = (Kᴴ * Λ * K).diag := by rfl

@[simp, grind =] theorem implTwo_apply {n_sc n_rho : ℕ} (K : Matrix (Fin n_sc) (Fin n_rho) ℂ)
    (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) (j : Fin n_rho) :
    implTwo K Λ j = ∑ p : Fin n_sc, (∑ m : Fin n_sc, star (K m j) * Λ m p) * K p j := by
  simp [implTwo, Matrix.mul_apply]

/-- Exact equivalence of Implementation I and Implementation II. -/
theorem implOne_eq_implTwo {n_sc n_rho : ℕ} (K : Matrix (Fin n_sc) (Fin n_rho) ℂ)
    (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) : implOne K Λ = implTwo K Λ :=
  implOne_eq_implTwo_ring K Λ

end TwoForms

/-! ### 3. Real/Imaginary Four-Channel Decomposition -/

section FourChannelDecomposition

/-- Combines real cosine and sine kernel matrices into $C - \mathrm{i} S$. -/
noncomputable def csCombine {n_sc n_rho : ℕ} (C S : Matrix (Fin n_sc) (Fin n_rho) ℝ) :
    Matrix (Fin n_sc) (Fin n_rho) ℂ := C.map Complex.ofReal - Complex.I • S.map Complex.ofReal

theorem csCombine_def {n_sc n_rho : ℕ} (C S : Matrix (Fin n_sc) (Fin n_rho) ℝ) :
    csCombine C S = C.map Complex.ofReal - Complex.I • S.map Complex.ofReal := by rfl

@[simp, grind =] theorem csCombine_apply {n_sc n_rho : ℕ}
    (C S : Matrix (Fin n_sc) (Fin n_rho) ℝ) (m : Fin n_sc) (j : Fin n_rho) :
    csCombine C S m j = (C m j : ℂ) - Complex.I * (S m j : ℂ) := by rfl

/-- Real cosine kernel $C^\omega_{m, n} = \cos(\rho_n \omega \cos t_m)$. -/
noncomputable def helmholtzC {n_sc n_rho : ℕ} (ω : ℝ) (ρ : Fin n_rho → ℝ)
    (t : Fin n_sc → ℝ) : Matrix (Fin n_sc) (Fin n_rho) ℝ :=
  Matrix.of fun m n ↦ Real.cos (ρ n * ω * Real.cos (t m))

theorem helmholtzC_def {n_sc n_rho : ℕ} (ω : ℝ) (ρ : Fin n_rho → ℝ) (t : Fin n_sc → ℝ) :
    helmholtzC ω ρ t = Matrix.of fun m n ↦ Real.cos (ρ n * ω * Real.cos (t m)) := by rfl

@[simp, grind =] theorem helmholtzC_apply {n_sc n_rho : ℕ} (ω : ℝ) (ρ : Fin n_rho → ℝ)
    (t : Fin n_sc → ℝ) (m : Fin n_sc) (n : Fin n_rho) :
    helmholtzC ω ρ t m n = Real.cos (ρ n * ω * Real.cos (t m)) := by rfl

/-- Real sine kernel $S^\omega_{m, n} = \sin(\rho_n \omega \cos t_m)$. -/
noncomputable def helmholtzS {n_sc n_rho : ℕ} (ω : ℝ) (ρ : Fin n_rho → ℝ)
    (t : Fin n_sc → ℝ) : Matrix (Fin n_sc) (Fin n_rho) ℝ :=
  Matrix.of fun m n ↦ Real.sin (ρ n * ω * Real.cos (t m))

theorem helmholtzS_def {n_sc n_rho : ℕ} (ω : ℝ) (ρ : Fin n_rho → ℝ) (t : Fin n_sc → ℝ) :
    helmholtzS ω ρ t = Matrix.of fun m n ↦ Real.sin (ρ n * ω * Real.cos (t m)) := by rfl

@[simp, grind =] theorem helmholtzS_apply {n_sc n_rho : ℕ} (ω : ℝ) (ρ : Fin n_rho → ℝ)
    (t : Fin n_sc → ℝ) (m : Fin n_sc) (n : Fin n_rho) :
    helmholtzS ω ρ t m n = Real.sin (ρ n * ω * Real.cos (t m)) := by rfl

/-- Complex oscillatory kernel $K^\omega_{m, n} = e^{-\mathrm{i} \omega \rho_n \cos t_m}$. -/
noncomputable def helmholtzKernel {n_sc n_rho : ℕ} (ω : ℝ) (ρ : Fin n_rho → ℝ)
    (t : Fin n_sc → ℝ) : Matrix (Fin n_sc) (Fin n_rho) ℂ :=
  Matrix.of fun m n ↦ Complex.exp (-(Complex.I * ((ρ n * ω * Real.cos (t m) : ℝ) : ℂ)))

theorem helmholtzKernel_def {n_sc n_rho : ℕ} (ω : ℝ) (ρ : Fin n_rho → ℝ) (t : Fin n_sc → ℝ) :
    helmholtzKernel ω ρ t = Matrix.of fun m n ↦
      Complex.exp (-(Complex.I * ((ρ n * ω * Real.cos (t m) : ℝ) : ℂ))) := by rfl

@[simp, grind =] theorem helmholtzKernel_apply {n_sc n_rho : ℕ} (ω : ℝ) (ρ : Fin n_rho → ℝ)
    (t : Fin n_sc → ℝ) (m : Fin n_sc) (n : Fin n_rho) :
    helmholtzKernel ω ρ t m n =
      Complex.exp (-(Complex.I * ((ρ n * ω * Real.cos (t m) : ℝ) : ℂ))) := by rfl

/-- Euler decomposition $K^\omega = C^\omega - \mathrm{i} S^\omega$. -/
theorem helmholtzKernel_eq_csCombine {n_sc n_rho : ℕ} (ω : ℝ) (ρ : Fin n_rho → ℝ)
    (t : Fin n_sc → ℝ) :
    helmholtzKernel ω ρ t = csCombine (helmholtzC ω ρ t) (helmholtzS ω ρ t) := by
  ext m n; simp only [helmholtzKernel_apply, csCombine_apply, helmholtzC_apply, helmholtzS_apply]
  have harg : -(Complex.I * ((ρ n * ω * Real.cos (t m) : ℝ) : ℂ)) =
      ((-(ρ n * ω * Real.cos (t m)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- Combines real and imaginary parts into $\Lambda_R + \mathrm{i} \Lambda_I$. -/
noncomputable def complexSplit {n_sc : ℕ} (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ) :
    Matrix (Fin n_sc) (Fin n_sc) ℂ := Λ_R.map Complex.ofReal + Complex.I • Λ_I.map Complex.ofReal

theorem complexSplit_def {n_sc : ℕ} (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ) :
    complexSplit Λ_R Λ_I = Λ_R.map Complex.ofReal + Complex.I • Λ_I.map Complex.ofReal := by rfl

@[simp, grind =] theorem complexSplit_apply {n_sc : ℕ}
    (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ) (m p : Fin n_sc) :
    complexSplit Λ_R Λ_I m p = (Λ_R m p : ℂ) + Complex.I * (Λ_I m p : ℂ) := by rfl

@[simp] theorem complexSplit_re {n_sc : ℕ} (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ) :
    (complexSplit Λ_R Λ_I).map Complex.re = Λ_R := by
  ext m p; simp [complexSplit_apply]

@[simp] theorem complexSplit_im {n_sc : ℕ} (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ) :
    (complexSplit Λ_R Λ_I).map Complex.im = Λ_I := by
  ext m p; simp [complexSplit_apply]

/-- Splitting a complex matrix into `Complex.re` and `Complex.im` recovers it via
`complexSplit`. -/
@[simp] theorem complexSplit_map_re_im {n_sc : ℕ} (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) :
    complexSplit (Λ.map Complex.re) (Λ.map Complex.im) = Λ := by
  ext m p; apply Complex.ext <;> simp

/-- Characterization of Hermitian split matrices: $\Lambda_R + \mathrm{i} \Lambda_I$ is Hermitian
if and only if $\Lambda_R^\top = \Lambda_R$ and $\Lambda_I^\top = -\Lambda_I$. -/
theorem isHermitian_complexSplit_iff {n_sc : ℕ} (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ) :
    (complexSplit Λ_R Λ_I).IsHermitian ↔ Λ_Rᵀ = Λ_R ∧ Λ_Iᵀ = -Λ_I := by
  rw [Matrix.IsHermitian.ext_iff]; constructor
  · intro h; refine ⟨Matrix.ext fun m p ↦ ?_, Matrix.ext fun m p ↦ ?_⟩
    · simpa using congrArg Complex.re (h m p)
    · have him := congrArg Complex.im (h m p)
      simp only [complexSplit_apply, Complex.star_def, Complex.add_im, Complex.conj_im,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_add] at him
      simpa [Matrix.transpose_apply] using neg_eq_iff_eq_neg.mp him
  · rintro ⟨hR, hI⟩ m p
    have hr := congrArg (fun M ↦ M m p) hR; have hi := congrArg (fun M ↦ M m p) hI
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hr hi
    apply Complex.ext <;> simp [hr, hi]

/-- Four-channel real back-scattering form with row weights $O_1, O_2, O_3, O_4$
(`\label{eqn:CS}` and Algorithm 3). -/
noncomputable def fourTermRealBackScatter {n_sc n_rho : ℕ} (O₁ O₂ O₃ O₄ : Fin n_sc → ℝ)
    (C S : Matrix (Fin n_sc) (Fin n_rho) ℝ) (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ) :
    Fin n_rho → ℝ :=
  O₁ ᵥ* (C ⊙ (Λ_R * C)) + O₂ ᵥ* (S ⊙ (Λ_R * S)) +
    O₃ ᵥ* (C ⊙ (Λ_I * S)) + O₄ ᵥ* (S ⊙ (Λ_I * C))

theorem fourTermRealBackScatter_def {n_sc n_rho : ℕ} (O₁ O₂ O₃ O₄ : Fin n_sc → ℝ)
    (C S : Matrix (Fin n_sc) (Fin n_rho) ℝ) (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ) :
    fourTermRealBackScatter O₁ O₂ O₃ O₄ C S Λ_R Λ_I =
      O₁ ᵥ* (C ⊙ (Λ_R * C)) + O₂ ᵥ* (S ⊙ (Λ_R * S)) +
        O₃ ᵥ* (C ⊙ (Λ_I * S)) + O₄ ᵥ* (S ⊙ (Λ_I * C)) := by rfl

@[simp, grind =] theorem fourTermRealBackScatter_apply {n_sc n_rho : ℕ}
    (O₁ O₂ O₃ O₄ : Fin n_sc → ℝ) (C S : Matrix (Fin n_sc) (Fin n_rho) ℝ)
    (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ) (j : Fin n_rho) :
    fourTermRealBackScatter O₁ O₂ O₃ O₄ C S Λ_R Λ_I j =
      (∑ m : Fin n_sc, O₁ m * (C m j * ∑ p : Fin n_sc, Λ_R m p * C p j)) +
      (∑ m : Fin n_sc, O₂ m * (S m j * ∑ p : Fin n_sc, Λ_R m p * S p j)) +
      (∑ m : Fin n_sc, O₃ m * (C m j * ∑ p : Fin n_sc, Λ_I m p * S p j)) +
      (∑ m : Fin n_sc, O₄ m * (S m j * ∑ p : Fin n_sc, Λ_I m p * C p j)) := by
  simp [fourTermRealBackScatter, Matrix.vecMul_apply, dotProduct, Matrix.mul_apply]

private lemma implOne_csCombine_re_summand (c₁ s₁ r₁ i₁ c₂ s₂ : ℝ) :
    ((star ((c₁ : ℂ) - Complex.I * (s₁ : ℂ))) *
      (((r₁ : ℂ) + Complex.I * (i₁ : ℂ)) * ((c₂ : ℂ) - Complex.I * (s₂ : ℂ)))).re =
      c₁ * (r₁ * c₂) + s₁ * (r₁ * s₂) + c₁ * (i₁ * s₂) + (-1) * (s₁ * (i₁ * c₂)) := by
  simp [Complex.mul_re, Complex.mul_im]; ring

private lemma implOne_csCombine_im_summand (c₁ s₁ r₁ i₁ c₂ s₂ : ℝ) :
    ((star ((c₁ : ℂ) - Complex.I * (s₁ : ℂ))) *
      (((r₁ : ℂ) + Complex.I * (i₁ : ℂ)) * ((c₂ : ℂ) - Complex.I * (s₂ : ℂ)))).im =
      (r₁ * (s₁ * c₂) - r₁ * (c₁ * s₂)) + (i₁ * (c₁ * c₂) + i₁ * (s₁ * s₂)) := by
  simp [Complex.mul_re, Complex.mul_im]; ring

/-- Real part of Implementation I under $K = C - \mathrm{i} S$ and
$\Lambda = \Lambda_R + \mathrm{i} \Lambda_I$. -/
theorem re_implOne_eq_fourTerm {n_sc n_rho : ℕ} (C S : Matrix (Fin n_sc) (Fin n_rho) ℝ)
    (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ) (j : Fin n_rho) :
    (implOne (csCombine C S) (complexSplit Λ_R Λ_I) j).re =
      fourTermRealBackScatter 1 1 1 (-1) C S Λ_R Λ_I j := by
  rw [implOne_apply, Complex.re_sum]; simp_rw [Finset.mul_sum, Complex.re_sum]
  have hterm : ∀ m p : Fin n_sc,
      (star (csCombine C S m j) * (complexSplit Λ_R Λ_I m p * csCombine C S p j)).re =
        C m j * (Λ_R m p * C p j) + S m j * (Λ_R m p * S p j) +
          C m j * (Λ_I m p * S p j) + (-1) * (S m j * (Λ_I m p * C p j)) := fun m p ↦
    implOne_csCombine_re_summand (C m j) (S m j) (Λ_R m p) (Λ_I m p) (C p j) (S p j)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [fourTermRealBackScatter_apply, Pi.one_apply, Pi.neg_apply, one_mul, Finset.mul_sum]

private lemma sum_transpose_swap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    ∑ m : Fin n, ∑ p : Fin n, A m p * (u m * v p) =
      ∑ m : Fin n, ∑ p : Fin n, Aᵀ m p * (v m * u p) := by
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ by
    rw [Matrix.transpose_apply]; ring

/-- Vanishing of the imaginary part of `implOne (csCombine C S) (complexSplit Λ_R Λ_I)`
whenever $\Lambda_R + \mathrm{i} \Lambda_I$ is Hermitian. -/
theorem im_implOne_eq_zero_of_isHermitian {n_sc n_rho : ℕ}
    (C S : Matrix (Fin n_sc) (Fin n_rho) ℝ) (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ)
    (hHerm : (complexSplit Λ_R Λ_I).IsHermitian) (j : Fin n_rho) :
    (implOne (csCombine C S) (complexSplit Λ_R Λ_I) j).im = 0 := by
  obtain ⟨hR, hI⟩ := (isHermitian_complexSplit_iff Λ_R Λ_I).mp hHerm
  rw [implOne_apply, Complex.im_sum]; simp_rw [Finset.mul_sum, Complex.im_sum]
  have hterm : ∀ m p : Fin n_sc,
      (star (csCombine C S m j) * (complexSplit Λ_R Λ_I m p * csCombine C S p j)).im =
        (Λ_R m p * (S m j * C p j) - Λ_R m p * (C m j * S p j)) +
          (Λ_I m p * (C m j * C p j) + Λ_I m p * (S m j * S p j)) := fun m p ↦
    implOne_csCombine_im_summand (C m j) (S m j) (Λ_R m p) (Λ_I m p) (C p j) (S p j)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 := sum_transpose_swap Λ_R (fun m ↦ S m j) (fun m ↦ C m j); rw [hR] at h1
  have h2 := sum_transpose_swap Λ_I (fun m ↦ C m j) (fun m ↦ C m j); rw [hI] at h2
  have h3 := sum_transpose_swap Λ_I (fun m ↦ S m j) (fun m ↦ S m j); rw [hI] at h3
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib] at h2 h3; linarith

/-- Imaginary part evaluation formula for general (not necessarily Hermitian) split data. -/
theorem im_implOne_csCombine {n_sc n_rho : ℕ} (C S : Matrix (Fin n_sc) (Fin n_rho) ℝ)
    (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ) (j : Fin n_rho) :
    (implOne (csCombine C S) (complexSplit Λ_R Λ_I) j).im =
      ∑ m : Fin n_sc, ∑ p : Fin n_sc,
        ((Λ_R m p * (S m j * C p j) - Λ_R m p * (C m j * S p j)) +
          (Λ_I m p * (C m j * C p j) + Λ_I m p * (S m j * S p j))) := by
  rw [implOne_apply, Complex.im_sum]; simp_rw [Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦
    implOne_csCombine_im_summand (C m j) (S m j) (Λ_R m p) (Λ_I m p) (C p j) (S p j)

/-- When $\Lambda_R + \mathrm{i} \Lambda_I$ is Hermitian, Implementation I equals the real
four-term back-scattering formula. -/
theorem implOne_eq_fourTerm_of_isHermitian {n_sc n_rho : ℕ}
    (C S : Matrix (Fin n_sc) (Fin n_rho) ℝ) (Λ_R Λ_I : Matrix (Fin n_sc) (Fin n_sc) ℝ)
    (hHerm : (complexSplit Λ_R Λ_I).IsHermitian) (j : Fin n_rho) :
    implOne (csCombine C S) (complexSplit Λ_R Λ_I) j =
      (fourTermRealBackScatter 1 1 1 (-1) C S Λ_R Λ_I j : ℂ) := by
  apply Complex.ext
  · rw [re_implOne_eq_fourTerm, Complex.ofReal_re]
  · rw [im_implOne_eq_zero_of_isHermitian C S Λ_R Λ_I hHerm j, Complex.ofReal_im]

end FourChannelDecomposition

/-! ### 4. Discrete Cyclic Shifts & Uncompressed Back-Scattering (Algorithm 3) -/

section CyclicShifts

/-- Joint cyclic shift of row and column indices by $k$. -/
def cyclicShiftMat {α : Type*} {n : ℕ} (k : Fin n) (Λ : Matrix (Fin n) (Fin n) α) :
    Matrix (Fin n) (Fin n) α := Matrix.of fun m p ↦ Λ (m + k) (p + k)

theorem cyclicShiftMat_def {α : Type*} {n : ℕ} (k : Fin n) (Λ : Matrix (Fin n) (Fin n) α) :
    cyclicShiftMat k Λ = Matrix.of fun m p ↦ Λ (m + k) (p + k) := by rfl

@[simp, grind =] theorem cyclicShiftMat_apply {α : Type*} {n : ℕ} (k : Fin n)
    (Λ : Matrix (Fin n) (Fin n) α) (m p : Fin n) :
    cyclicShiftMat k Λ m p = Λ (m + k) (p + k) := by rfl

@[simp] theorem cyclicShiftMat_zero {α : Type*} {n : ℕ} [NeZero n]
    (Λ : Matrix (Fin n) (Fin n) α) : cyclicShiftMat 0 Λ = Λ := by
  ext m p; simp

/-- Composition of two cyclic matrix shifts adds shift indices modulo $n$. -/
theorem cyclicShiftMat_add {α : Type*} {n : ℕ} (j k : Fin n) (Λ : Matrix (Fin n) (Fin n) α) :
    cyclicShiftMat j (cyclicShiftMat k Λ) = cyclicShiftMat (j + k) Λ := by
  ext m p; have : NeZero n := ⟨m.pos.ne'⟩; simp [add_assoc]

/-- Entrywise `Matrix.map` commutes with `cyclicShiftMat`. -/
theorem cyclicShiftMat_map {α β : Type*} {n : ℕ} (k : Fin n) (f : α → β)
    (Λ : Matrix (Fin n) (Fin n) α) :
    (cyclicShiftMat k Λ).map f = cyclicShiftMat k (Λ.map f) := by
  ext m p; rfl

/-- Joint cyclic shifting preserves Hermitian symmetry. -/
theorem isHermitian_cyclicShiftMat {α : Type*} {n : ℕ} [Star α] {k : Fin n}
    {Λ : Matrix (Fin n) (Fin n) α} (hΛ : Λ.IsHermitian) :
    (cyclicShiftMat k Λ).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]; intro m p
  simpa [cyclicShiftMat_apply] using hΛ.apply (m + k) (p + k)

/-- Cyclic row shift of an $n \times m$ matrix by $k$: `(cyclicShiftRows k A) j i = A (j + k) i`. -/
def cyclicShiftRows {α : Type*} {n m : ℕ} (k : Fin n) (A : Matrix (Fin n) (Fin m) α) :
    Matrix (Fin n) (Fin m) α := Matrix.of fun j i ↦ A (j + k) i

theorem cyclicShiftRows_def {α : Type*} {n m : ℕ} (k : Fin n) (A : Matrix (Fin n) (Fin m) α) :
    cyclicShiftRows k A = Matrix.of fun j i ↦ A (j + k) i := by rfl

@[simp, grind =] theorem cyclicShiftRows_apply {α : Type*} {n m : ℕ} (k : Fin n)
    (A : Matrix (Fin n) (Fin m) α) (j : Fin n) (i : Fin m) :
    cyclicShiftRows k A j i = A (j + k) i := by rfl

@[simp] theorem cyclicShiftRows_zero {α : Type*} {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin m) α) : cyclicShiftRows 0 A = A := by
  ext j i; simp

/-- Composition of two cyclic row shifts adds shift indices modulo $n$. -/
theorem cyclicShiftRows_add {α : Type*} {n m : ℕ} (j k : Fin n) (A : Matrix (Fin n) (Fin m) α) :
    cyclicShiftRows j (cyclicShiftRows k A) = cyclicShiftRows (j + k) A := by
  ext r c; have : NeZero n := ⟨r.pos.ne'⟩; simp [add_assoc]

/-- Shared-kernel equivariance: applying `rowOp` across shifted views `cyclicShiftMat j Λ`
commutes with rotating the input by `-k`. -/
theorem sharedKernel_cyclicShift {α β : Type*} {n_sc n_rho : ℕ}
    (rowOp : Matrix (Fin n_sc) (Fin n_sc) α → Fin n_rho → β)
    (k : Fin n_sc) (Λ : Matrix (Fin n_sc) (Fin n_sc) α) :
    Matrix.of (fun j ↦ rowOp (cyclicShiftMat j (cyclicShiftMat (-k) Λ))) =
      cyclicShiftRows (-k) (Matrix.of (fun j ↦ rowOp (cyclicShiftMat j Λ))) := by
  ext j i; simp [cyclicShiftMat_add]

/-- Trainable weights of the uncompressed back-scattering layer (Algorithm 3, lines 673–717). -/
@[ext] structure UncompressedBackScatterWeights (n_sc n_rho : ℕ) where
  /-- Row weight vector for $C \odot (\Lambda_R C)$. -/ O₁ : Fin n_sc → ℝ
  /-- Row weight vector for $S \odot (\Lambda_R S)$. -/ O₂ : Fin n_sc → ℝ
  /-- Row weight vector for $C \odot (\Lambda_I S)$. -/ O₃ : Fin n_sc → ℝ
  /-- Row weight vector for $S \odot (\Lambda_I C)$. -/ O₄ : Fin n_sc → ℝ
  /-- Shared real cosine-like kernel matrix. -/ C : Matrix (Fin n_sc) (Fin n_rho) ℝ
  /-- Shared real sine-like kernel matrix. -/ S : Matrix (Fin n_sc) (Fin n_rho) ℝ

namespace UncompressedBackScatterWeights

/-- Evaluates the uncompressed back-scattering layer (Algorithm 3) on complex far-field data. -/
noncomputable def eval {n_sc n_rho : ℕ} (w : UncompressedBackScatterWeights n_sc n_rho)
    (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) : Matrix (Fin n_sc) (Fin n_rho) ℝ :=
  Matrix.of fun j ↦ fourTermRealBackScatter w.O₁ w.O₂ w.O₃ w.O₄ w.C w.S
    (cyclicShiftMat j (Λ.map Complex.re)) (cyclicShiftMat j (Λ.map Complex.im))

theorem eval_def {n_sc n_rho : ℕ} (w : UncompressedBackScatterWeights n_sc n_rho)
    (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) :
    w.eval Λ = Matrix.of fun j ↦ fourTermRealBackScatter w.O₁ w.O₂ w.O₃ w.O₄ w.C w.S
      (cyclicShiftMat j (Λ.map Complex.re)) (cyclicShiftMat j (Λ.map Complex.im)) := by rfl

@[simp, grind =] theorem eval_apply {n_sc n_rho : ℕ}
    (w : UncompressedBackScatterWeights n_sc n_rho) (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ)
    (j : Fin n_sc) (i : Fin n_rho) :
    w.eval Λ j i = fourTermRealBackScatter w.O₁ w.O₂ w.O₃ w.O₄ w.C w.S
      (cyclicShiftMat j (Λ.map Complex.re)) (cyclicShiftMat j (Λ.map Complex.im)) i := by rfl

/-- Exact discrete rotational equivariance of Algorithm 3. -/
theorem eval_cyclicShift {n_sc n_rho : ℕ} (w : UncompressedBackScatterWeights n_sc n_rho)
    (k : Fin n_sc) (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) :
    w.eval (cyclicShiftMat (-k) Λ) = cyclicShiftRows (-k) (w.eval Λ) := by
  let rowOp : Matrix (Fin n_sc) (Fin n_sc) ℂ → Fin n_rho → ℝ := fun X ↦
    fourTermRealBackScatter w.O₁ w.O₂ w.O₃ w.O₄ w.C w.S (X.map Complex.re) (X.map Complex.im)
  have hrew : ∀ X : Matrix (Fin n_sc) (Fin n_sc) ℂ,
      w.eval X = Matrix.of (fun j ↦ rowOp (cyclicShiftMat j X)) := fun X ↦ by
    ext j i; simp [rowOp, cyclicShiftMat_map]
  rw [hrew (cyclicShiftMat (-k) Λ), hrew Λ]; exact sharedKernel_cyclicShift rowOp k Λ

/-- Canonical scalar parameter index type for `UncompressedBackScatterWeights`. -/
abbrev ParamIndex (n_sc n_rho : ℕ) : Type := (Fin 4 × Fin n_sc) ⊕ (Fin 2 × Fin n_sc × Fin n_rho)

/-- Equivalence identifying `UncompressedBackScatterWeights n_sc n_rho` with real functions on
`ParamIndex n_sc n_rho`. -/
def coordEquiv (n_sc n_rho : ℕ) :
    UncompressedBackScatterWeights n_sc n_rho ≃ (ParamIndex n_sc n_rho → ℝ) where
  toFun w idx := match idx with
    | .inl (0, m) => w.O₁ m | .inl (1, m) => w.O₂ m | .inl (2, m) => w.O₃ m
    | .inl (3, m) => w.O₄ m | .inr (0, m, i) => w.C m i | .inr (1, m, i) => w.S m i
  invFun f :=
    { O₁ := fun m ↦ f (.inl (0, m)), O₂ := fun m ↦ f (.inl (1, m))
      O₃ := fun m ↦ f (.inl (2, m)), O₄ := fun m ↦ f (.inl (3, m))
      C := Matrix.of fun m i ↦ f (.inr (0, m, i)), S := Matrix.of fun m i ↦ f (.inr (1, m, i)) }
  left_inv w := by ext m <;> rfl
  right_inv f := by
    funext idx; rcases idx with ⟨a, m⟩ | ⟨b, m, i⟩ <;> [fin_cases a; fin_cases b] <;> rfl

/-- Number of scalar trainable parameters in `UncompressedBackScatterWeights n_sc n_rho`. -/
def paramCount (n_sc n_rho : ℕ) : ℕ := Fintype.card (ParamIndex n_sc n_rho)

theorem paramCount_def (n_sc n_rho : ℕ) :
    paramCount n_sc n_rho = Fintype.card (ParamIndex n_sc n_rho) := by rfl

end UncompressedBackScatterWeights

/-- Exact scalar parameter count of `UncompressedBackScatterWeights n_sc n_rho`:
$2 n_{\mathrm{sc}} n_\rho + 4 n_{\mathrm{sc}}$. -/
theorem uncompressedBackScatter_paramCount (n_sc n_rho : ℕ) :
    UncompressedBackScatterWeights.paramCount n_sc n_rho = 2 * n_sc * n_rho + 4 * n_sc := by
  rw [UncompressedBackScatterWeights.paramCount_def]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Scalar floating-point operation count ($2$ ops per multiply-add) for one single-frequency
evaluation of Algorithm 3 across all $n_{\mathrm{sc}}$ shifts (`Section 3.1`, line 718):
$4 n_{\mathrm{sc}}$ four-channel evaluations, each performing one $n_{\mathrm{sc}} \times
n_{\mathrm{sc}}$ by $n_{\mathrm{sc}} \times n_\rho$ matrix product ($2 n_{\mathrm{sc}}^2 n_\rho$),
one Hadamard product ($n_{\mathrm{sc}} n_\rho$), and one $1 \times n_{\mathrm{sc}}$ row-vector
product ($2 n_{\mathrm{sc}} n_\rho$). -/
def uncompressedBackScatterFlops (n_sc n_rho : ℕ) : ℕ :=
  4 * n_sc * (2 * n_sc ^ 2 * n_rho + 3 * n_sc * n_rho) + 3 * n_sc * n_rho

theorem uncompressedBackScatterFlops_def (n_sc n_rho : ℕ) :
    uncompressedBackScatterFlops n_sc n_rho =
      4 * n_sc * (2 * n_sc ^ 2 * n_rho + 3 * n_sc * n_rho) + 3 * n_sc * n_rho := by rfl

end CyclicShifts

end Papers.arxiv_2212_06068
