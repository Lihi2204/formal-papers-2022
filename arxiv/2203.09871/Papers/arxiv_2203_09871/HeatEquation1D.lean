module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.HeatRegularity1D

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Constructive 1D Neumann Heat Equation as a Regular Linear System

Spectral realization of the 1D Neumann boundary-controlled, Dirichlet boundary-observed heat
equation on $\Omega = (a, b)$ (`a < b`) in Section 5 (`lines 763–771, 799–800`) of Paunonen and
Humaloja (2022) (`arXiv:2203.09871v2`):

- Orthonormal Neumann cosine eigenfunctions $\phi_k$ on $(a, b)$, boundary evaluations at
  $\{a, b\}$, homogeneous Neumann boundary conditions $\phi_k'(a) = \phi_k'(b) = 0$, and
  Sturm–Liouville eigenvalue identity $\phi_k'' = \lambda_k \phi_k$ with
  $\lambda_k = -(k\pi/(b-a))^2$.
- 1D Neumann heat $C_0$-semigroup `heatSemigroup1D` and self-adjoint Laplacian generator
  `heatGenerator1D` on $X = \ell^2(\mathbb{N}; \mathbb{C})$, and unconditional proof that
  $\lambda_0 = 0$ prevents exponential stability (`not_isExponentiallyStable_heatSemigroup1D`).
- 1D Sobolev embedding $D(A) \hookrightarrow \ell^1(\mathbb{N}; \mathbb{C})$, boundary Dirichlet
  $\Lambda$-extension `heatObsLambda1D`, adjoint boundary Neumann control operator
  `heatControlAdj1D`, and constructive instantiation of `RegularLinearSystem`
  (`heatRegularSystem1D`) and `PlantWithDisturbance` (`heatPlant1D`).

## Main declarations

- `neumannEigenfunction`, `neumannEigenvalue`, `neumannMultiplier`,
  `hasDerivAt_deriv_neumannEigenfunction`.
- `heatSemigroup1D`, `heatGenerator1D`, `not_isExponentiallyStable_heatSemigroup1D`.
- `summable_of_mem_heatGenerator1D_domain`, `neumannControlWeight`, `dirichletObsWeight`,
  `heatObsLambda1D`, `heatControlAdj1D`, `heatRegularSystem1D`, `heatPlant1D`.

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v2`):
- Section 5 (`lines 763–771, 799–800`): 1D Neumann boundary-controlled heat equation on
  $\Omega = (a, b)$, instability from $\lambda_0 = 0$, and spectral regular linear system
  realization on `HeatState1D = ℓ²(ℕ; ℂ)`. The explicit unitary Fourier–cosine equivalence
  `heatSpectralEquiv1D : HeatL2Space1D a b ≃ₗᵢ[ℂ] HeatState1D` and lifted physical
  $L^2(a, b; \mathbb{C})$ system/theorems (`heatPlant1DL2`,
  `heatObserverBasedController1D_L2_main`) live in `FourierCosine1D.lean` and
  `HeatEquation.lean`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. Orthonormal Neumann Cosine Eigenbasis on $(a, b)$ (`lines 799–800`) -/

/-- $k$-th orthonormal Neumann eigenfunction on $(a, b)$ (`a < b`):
$\phi_0(\xi) = (b - a)^{-1/2}$ and
$\phi_k(\xi) = \sqrt{2/(b - a)} \cos(k\pi(\xi - a)/(b - a))$ for $k \ge 1$. -/
@[expose] def neumannEigenfunction (a b : ℝ) (k : ℕ) (ξ : ℝ) : ℝ :=
  if k = 0 then (Real.sqrt (b - a))⁻¹
  else Real.sqrt (2 / (b - a)) * Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a))

theorem neumannEigenfunction_zero (a b ξ : ℝ) :
    neumannEigenfunction a b 0 ξ = (Real.sqrt (b - a))⁻¹ := by
  unfold neumannEigenfunction; rfl

theorem neumannEigenfunction_ne_zero (a b : ℝ) {k : ℕ} (hk : k ≠ 0) (ξ : ℝ) :
    neumannEigenfunction a b k ξ =
      Real.sqrt (2 / (b - a)) * Real.cos ((k : ℝ) * Real.pi * (ξ - a) / (b - a)) := by
  unfold neumannEigenfunction; simp [hk]

/-- $k$-th Neumann Laplacian eigenvalue $\lambda_k = -(k\pi/(b - a))^2$ on $(a, b)$. -/
def neumannEigenvalue (a b : ℝ) (k : ℕ) : ℝ := -((k : ℝ) * Real.pi / (b - a)) ^ 2

/-- Nonnegative multiplier $m_k = -\lambda_k = (k\pi/(b - a))^2 \in \mathbb{R}_{\ge 0}$. -/
def neumannMultiplier (a b : ℝ) (k : ℕ) : ℝ≥0 := ⟨((k : ℝ) * Real.pi / (b - a)) ^ 2, sq_nonneg _⟩

@[simp] theorem neumannMultiplier_coe (a b : ℝ) (k : ℕ) :
    (neumannMultiplier a b k : ℝ) = ((k : ℝ) * Real.pi / (b - a)) ^ 2 := by
  unfold neumannMultiplier; rfl

@[simp] theorem neumannMultiplier_zero (a b : ℝ) : neumannMultiplier a b 0 = 0 := by ext; simp

theorem pi_div_len_sq_pos {a b : ℝ} (hab : a < b) : 0 < (Real.pi / (b - a)) ^ 2 := by
  have hlen : 0 < b - a := sub_pos.mpr hab; have hpi : 0 < Real.pi := Real.pi_pos; positivity

theorem neumannMultiplier_ge_first {a b : ℝ} {k : ℕ} (hk : k ≠ 0) :
    (Real.pi / (b - a)) ^ 2 ≤ (neumannMultiplier a b k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  rw [neumannMultiplier_coe]
  calc (Real.pi / (b - a)) ^ 2 = 1 * (Real.pi / (b - a)) ^ 2 := (one_mul _).symm
    _ ≤ (k : ℝ) ^ 2 * (Real.pi / (b - a)) ^ 2 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
    _ = ((k : ℝ) * Real.pi / (b - a)) ^ 2 := by ring

/-- Left boundary value $\phi_k(a)$ at $\xi = a$. -/
theorem neumannEigenfunction_left (a b : ℝ) (k : ℕ) :
    neumannEigenfunction a b k a =
      if k = 0 then (Real.sqrt (b - a))⁻¹ else Real.sqrt (2 / (b - a)) := by
  unfold neumannEigenfunction; split_ifs with hk <;> simp

/-- Right boundary value $\phi_k(b)$ at $\xi = b$ (`hab : a < b`). -/
theorem neumannEigenfunction_right {a b : ℝ} (hab : a < b) (k : ℕ) :
    neumannEigenfunction a b k b =
      if k = 0 then (Real.sqrt (b - a))⁻¹ else Real.sqrt (2 / (b - a)) * (-1 : ℝ) ^ k := by
  unfold neumannEigenfunction; split_ifs with hk
  · rfl
  · rw [mul_div_cancel_right₀ _ (sub_pos.mpr hab).ne', Real.cos_nat_mul_pi]

theorem hasDerivAt_neumannArg (a b : ℝ) (k : ℕ) (ξ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (k : ℝ) * Real.pi * (x - a) / (b - a))
      ((k : ℝ) * Real.pi / (b - a)) ξ := by
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id ξ).sub_const a).const_mul ((k : ℝ) * Real.pi)).div_const (b - a)

/-- First derivative of $\phi_k$ on $\mathbb{R}$. -/
theorem hasDerivAt_neumannEigenfunction (a b : ℝ) (k : ℕ) (ξ : ℝ) :
    HasDerivAt (neumannEigenfunction a b k)
      (if k = 0 then 0
       else -Real.sqrt (2 / (b - a)) * ((k : ℝ) * Real.pi / (b - a)) *
         Real.sin ((k : ℝ) * Real.pi * (ξ - a) / (b - a))) ξ := by
  unfold neumannEigenfunction; split_ifs with hk
  · simpa using hasDerivAt_const ξ ((Real.sqrt (b - a))⁻¹)
  · convert ((hasDerivAt_neumannArg a b k ξ).cos).const_mul (Real.sqrt (2 / (b - a))) using 1; ring

/-- Homogeneous Neumann boundary condition $\phi_k'(a) = 0$ at $\xi = a$. -/
theorem deriv_neumannEigenfunction_left (a b : ℝ) (k : ℕ) :
    deriv (neumannEigenfunction a b k) a = 0 := by
  rw [(hasDerivAt_neumannEigenfunction a b k a).deriv]; split_ifs <;> simp

/-- Homogeneous Neumann boundary condition $\phi_k'(b) = 0$ at $\xi = b$ (`hab : a < b`). -/
theorem deriv_neumannEigenfunction_right {a b : ℝ} (hab : a < b) (k : ℕ) :
    deriv (neumannEigenfunction a b k) b = 0 := by
  rw [(hasDerivAt_neumannEigenfunction a b k b).deriv]; split_ifs with hk
  · rfl
  · rw [mul_div_cancel_right₀ _ (sub_pos.mpr hab).ne', Real.sin_nat_mul_pi, mul_zero]

/-- Second derivative Sturm–Liouville identity $\phi_k''(\xi) = \lambda_k \phi_k(\xi)$ on
$\mathbb{R}$. -/
theorem hasDerivAt_deriv_neumannEigenfunction (a b : ℝ) (k : ℕ) (ξ : ℝ) :
    HasDerivAt (deriv (neumannEigenfunction a b k))
      (neumannEigenvalue a b k * neumannEigenfunction a b k ξ) ξ := by
  have hderiv_eq : deriv (neumannEigenfunction a b k) = fun x ↦ if k = 0 then 0
      else -Real.sqrt (2 / (b - a)) * ((k : ℝ) * Real.pi / (b - a)) *
        Real.sin ((k : ℝ) * Real.pi * (x - a) / (b - a)) :=
    funext fun x ↦ (hasDerivAt_neumannEigenfunction a b k x).deriv
  rw [hderiv_eq]; unfold neumannEigenvalue neumannEigenfunction; split_ifs with hk
  · subst hk; simpa using hasDerivAt_const ξ (0 : ℝ)
  · convert ((hasDerivAt_neumannArg a b k ξ).sin).const_mul
      (-Real.sqrt (2 / (b - a)) * ((k : ℝ) * Real.pi / (b - a))) using 1; ring

/-! ### 2. 1D Neumann Heat Semigroup, Generator, and Instability at $\lambda_0 = 0$ -/

/-- The 1D Neumann heat $C_0$-semigroup $T(t)$ on $X = \ell^2(\mathbb{N}; \mathbb{C})$. -/
@[expose] def heatSemigroup1D (a b : ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup HeatState1D :=
  lpDiagSemigroup (neumannMultiplier a b)

/-- The 1D Neumann Laplacian generator $A = \partial_\xi^2$ on
$X = \ell^2(\mathbb{N}; \mathbb{C})$. -/
@[expose] def heatGenerator1D (a b : ℝ) : HeatState1D →ₗ.[ℂ] HeatState1D :=
  lpDiagGenerator (neumannMultiplier a b)

theorem heatSemigroup1D_isComplexLinear (a b : ℝ) : (heatSemigroup1D a b).IsComplexLinear :=
  lpDiagSemigroup_isComplexLinear (neumannMultiplier a b)

theorem heatSemigroup1D_complexGenerator_eq (a b : ℝ) :
    (heatSemigroup1D a b).complexGenerator (heatSemigroup1D_isComplexLinear a b) =
      heatGenerator1D a b :=
  lpDiagSemigroup_complexGenerator_eq (neumannMultiplier a b)

/-- $\lambda_0 = 0$ is an eigenvalue of $A$ with eigenvector $e_0$ (`line 771`). -/
theorem heatGenerator1D_apply_basis_zero (a b : ℝ) :
    heatGenerator1D a b
      ⟨heatBasis1D 0, heatBasis1D_mem_lpDiagGenerator_domain (neumannMultiplier a b) 0⟩ = 0 := by
  simp [heatGenerator1D]

/-- The uncontrolled 1D Neumann heat semigroup is NOT exponentially stable (`line 771`). -/
theorem not_isExponentiallyStable_heatSemigroup1D (a b : ℝ) :
    ¬ IsExponentiallyStable (heatSemigroup1D a b) := by
  intro hstab
  have h0_res : (0 : ℂ) ∈ LinearPMap.resolventSet (heatGenerator1D a b) := by
    rw [← heatSemigroup1D_complexGenerator_eq a b]
    simpa using hstab.imaginary_mem_resolventSet (heatSemigroup1D_isComplexLinear a b) 0
  exact heatBasis1D_ne_zero 0 (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul h0_res
    ⟨heatBasis1D 0, heatBasis1D_mem_lpDiagGenerator_domain (neumannMultiplier a b) 0⟩
    (by simp [heatGenerator1D_apply_basis_zero])))

theorem heatGenerator1D_mem_domain_iff (a b : ℝ) (x : HeatState1D) :
    x ∈ (heatGenerator1D a b).domain ↔
      Memℓp (fun k ↦ -(neumannMultiplier a b k : ℂ) * x k) 2 :=
  mem_lpDiagGenerator_domain_iff (neumannMultiplier a b) x

@[simp] theorem heatGenerator1D_apply (a b : ℝ) (x : (heatGenerator1D a b).domain) (k : ℕ) :
    heatGenerator1D a b x k = -(neumannMultiplier a b k : ℂ) * (x : HeatState1D) k :=
  lpDiagGenerator_apply (neumannMultiplier a b) x k

/-! ### 3. Boundary Neumann Control, Dirichlet Observation, and Regular Linear System -/

/-- 1D Sobolev embedding $D(A) \hookrightarrow \ell^1(\mathbb{N}; \mathbb{C})$: every sequence in
the Neumann Laplacian domain is absolutely summable, so boundary point evaluations at $\{a, b\}$
are well-defined. -/
theorem summable_of_mem_heatGenerator1D_domain {a b : ℝ} (hab : a < b) {x : HeatState1D}
    (hx : x ∈ (heatGenerator1D a b).domain) : Summable fun k : ℕ ↦ x k :=
  summable_of_mem_lpDiagGenerator_domain (pi_div_len_sq_pos hab)
    (fun k _ ↦ neumannMultiplier_sq_bound_aux k) hx
where
  neumannMultiplier_sq_bound_aux (k : ℕ) :
      (Real.pi / (b - a)) ^ 2 * ((k : ℝ) ^ 2) ≤ (neumannMultiplier a b k : ℝ) := by
    rw [neumannMultiplier_coe]; ring_nf; exact le_rfl

/-- Boundary Neumann control weight $\beta_k = b_a \phi_k(a) + b_b \phi_k(b)$ (`line 765`). -/
def neumannControlWeight (a b ba bb : ℝ) (k : ℕ) : ℝ :=
  ba * neumannEigenfunction a b k a + bb * neumannEigenfunction a b k b

theorem neumannControlWeight_def (a b ba bb : ℝ) (k : ℕ) :
    neumannControlWeight a b ba bb k =
      ba * neumannEigenfunction a b k a + bb * neumannEigenfunction a b k b := by
  unfold neumannControlWeight; rfl

/-- Boundary Dirichlet observation weight $\gamma_k = c_a \phi_k(a) + c_b \phi_k(b)$
(`line 766`). -/
def dirichletObsWeight (a b ca cb : ℝ) (k : ℕ) : ℝ :=
  ca * neumannEigenfunction a b k a + cb * neumannEigenfunction a b k b

theorem dirichletObsWeight_def (a b ca cb : ℝ) (k : ℕ) :
    dirichletObsWeight a b ca cb k =
      ca * neumannEigenfunction a b k a + cb * neumannEigenfunction a b k b := by
  unfold dirichletObsWeight; rfl

theorem neumannControlWeight_zero {a b : ℝ} (hab : a < b) (ba bb : ℝ) :
    neumannControlWeight a b ba bb 0 = (ba + bb) * (Real.sqrt (b - a))⁻¹ := by
  simp only [neumannControlWeight, neumannEigenfunction_left, neumannEigenfunction_right hab,
    ↓reduceIte]; ring

theorem dirichletObsWeight_zero {a b : ℝ} (hab : a < b) (ca cb : ℝ) :
    dirichletObsWeight a b ca cb 0 = (ca + cb) * (Real.sqrt (b - a))⁻¹ := by
  simp only [dirichletObsWeight, neumannEigenfunction_left, neumannEigenfunction_right hab,
    ↓reduceIte]; ring

theorem neumannControlWeight_zero_ne_zero {a b ba bb : ℝ} (hab : a < b) (hba : ba + bb ≠ 0) :
    neumannControlWeight a b ba bb 0 ≠ 0 := by
  rw [neumannControlWeight_zero hab]
  exact mul_ne_zero hba (inv_ne_zero (Real.sqrt_ne_zero'.mpr (sub_pos.mpr hab)))

theorem dirichletObsWeight_zero_ne_zero {a b ca cb : ℝ} (hab : a < b) (hca : ca + cb ≠ 0) :
    dirichletObsWeight a b ca cb 0 ≠ 0 := by
  rw [dirichletObsWeight_zero hab]
  exact mul_ne_zero hca (inv_ne_zero (Real.sqrt_ne_zero'.mpr (sub_pos.mpr hab)))

theorem abs_neumannControlWeight_le {a b : ℝ} (hab : a < b) (ba bb : ℝ) (k : ℕ) :
    |neumannControlWeight a b ba bb k| ≤
      (|ba| + |bb|) * max ((Real.sqrt (b - a))⁻¹) (Real.sqrt (2 / (b - a))) := by
  have h1 : |neumannEigenfunction a b k a| ≤
      max ((Real.sqrt (b - a))⁻¹) (Real.sqrt (2 / (b - a))) := by
    rw [neumannEigenfunction_left]; split_ifs
    · rw [abs_of_nonneg (by positivity)]; exact le_max_left _ _
    · rw [abs_of_nonneg (by positivity)]; exact le_max_right _ _
  have h2 : |neumannEigenfunction a b k b| ≤
      max ((Real.sqrt (b - a))⁻¹) (Real.sqrt (2 / (b - a))) := by
    rw [neumannEigenfunction_right hab]; split_ifs
    · rw [abs_of_nonneg (by positivity)]; exact le_max_left _ _
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (by positivity)]
      exact le_max_right _ _
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul]; nlinarith [abs_nonneg ba, abs_nonneg bb])

theorem abs_dirichletObsWeight_le {a b : ℝ} (hab : a < b) (ca cb : ℝ) (k : ℕ) :
    |dirichletObsWeight a b ca cb k| ≤
      (|ca| + |cb|) * max ((Real.sqrt (b - a))⁻¹) (Real.sqrt (2 / (b - a))) := by
  simpa [dirichletObsWeight, neumannControlWeight] using abs_neumannControlWeight_le hab ca cb k

theorem summable_dirichletObsWeight_mul {a b : ℝ} (hab : a < b) (ca cb : ℝ) {x : ℕ → ℂ}
    (hx : Summable x) : Summable fun k ↦ (dirichletObsWeight a b ca cb k : ℂ) * x k := by
  rw [← summable_norm_iff] at hx ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hx.mul_left ((|ca| + |cb|) * max ((Real.sqrt (b - a))⁻¹) (Real.sqrt (2 / (b - a)))))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_dirichletObsWeight_le hab ca cb k) (norm_nonneg _)

theorem summable_neumannControlWeight_mul {a b : ℝ} (hab : a < b) (ba bb : ℝ) {x : ℕ → ℂ}
    (hx : Summable x) : Summable fun k ↦ (neumannControlWeight a b ba bb k : ℂ) * x k := by
  simpa [neumannControlWeight, dirichletObsWeight] using
    summable_dirichletObsWeight_mul hab ba bb hx

theorem eventually_norm_inv_add_sq_le {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ)) (z : ℂ) :
    ∀ᶠ k : ℕ in atTop, ‖(z + (m k : ℂ))⁻¹‖ ≤ (2 / c0) * ((k : ℝ) ^ 2)⁻¹ := by
  have htend : Tendsto (fun k : ℕ ↦ c0 * ((k : ℝ) ^ 2)) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc0
  filter_upwards [htend.eventually_ge_atTop (2 * ‖z‖), eventually_ne_atTop 0] with k hzk hk0
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hmk : c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ) := hm k hk0
  have hlower : (c0 / 2) * ((k : ℝ) ^ 2) ≤ ‖z + (m k : ℂ)‖ := by
    have htri : ‖(m k : ℂ)‖ ≤ ‖z + (m k : ℂ)‖ + ‖z‖ := by
      calc ‖(m k : ℂ)‖ = ‖(z + (m k : ℂ)) + (-z)‖ := by ring_nf
        _ ≤ ‖z + (m k : ℂ)‖ + ‖-z‖ := norm_add_le _ _
        _ = ‖z + (m k : ℂ)‖ + ‖z‖ := by rw [norm_neg]
    have hmk_norm : ‖(m k : ℂ)‖ = (m k : ℝ) := by simp [Complex.norm_real, Real.norm_eq_abs]
    rw [hmk_norm] at htri; linarith
  rw [norm_inv]
  convert inv_anti₀ (by positivity : 0 < (c0 / 2) * ((k : ℝ) ^ 2)) hlower using 1
  field_simp [hc0.ne', hkpos.ne']

/-- Resolvent decay in $\ell^2(\mathbb{N}; \mathbb{C})$ for $m_k \ge c_0 k^2$. -/
theorem memℓp_inv_add_sq_bound {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ)) (z : ℂ) :
    Memℓp (fun k : ℕ ↦ (z + (m k : ℂ))⁻¹) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hp4 : Summable fun k : ℕ ↦ ((2 / c0) ^ 2) * ((k : ℝ) ^ (4 : ℝ))⁻¹ :=
    ((Real.summable_nat_rpow_inv (p := 4)).mpr (by norm_num)).mul_left _
  have hev : ∀ᶠ k : ℕ in atTop,
      ‖(z + (m k : ℂ))⁻¹‖ ^ (2 : ℝ≥0∞).toReal ≤ ((2 / c0) ^ 2) * ((k : ℝ) ^ (4 : ℝ))⁻¹ := by
    filter_upwards [eventually_norm_inv_add_sq_le hc0 hm z] with k hk
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hk 2
    have hpow4 : ((2 / c0) * ((k : ℝ) ^ 2)⁻¹) ^ 2 = ((2 / c0) ^ 2) * ((k : ℝ) ^ (4 : ℝ))⁻¹ := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).mpr hp4))

/-- Summability of `k ↦ (w k : ℂ) * (z + m k)⁻¹` for bounded `w` and `m_k ≥ c_0 k^2`. -/
theorem summable_weight_mul_inv_add_sq_bound {m : ℕ → ℝ≥0} {c0 : ℝ} (hc0 : 0 < c0)
    (hm : ∀ k : ℕ, k ≠ 0 → c0 * ((k : ℝ) ^ 2) ≤ (m k : ℝ))
    (z : ℂ) (w : ℕ → ℝ) {W : ℝ} (hW : ∀ k : ℕ, |w k| ≤ W) :
    Summable fun k : ℕ ↦ (w k : ℂ) * (z + (m k : ℂ))⁻¹ := by
  rw [← summable_norm_iff]
  have hW0 : 0 ≤ W := (abs_nonneg (w 0)).trans (hW 0)
  have hp2 : Summable fun k : ℕ ↦ (W * (2 / c0)) * ((k : ℝ) ^ (2 : ℝ))⁻¹ :=
    ((Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)).mul_left _
  have hev : ∀ᶠ k : ℕ in atTop,
      ‖(w k : ℂ) * (z + (m k : ℂ))⁻¹‖ ≤ (W * (2 / c0)) * ((k : ℝ) ^ (2 : ℝ))⁻¹ := by
    filter_upwards [eventually_norm_inv_add_sq_le hc0 hm z] with k hk
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_two]
    have hmul := mul_le_mul (hW k) hk (norm_nonneg _) hW0
    linarith [show W * ((2 / c0) * ((k : ℝ) ^ 2)⁻¹) = (W * (2 / c0)) * ((k : ℝ) ^ 2)⁻¹ by ring]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).mpr hp2))

theorem neumannMultiplier_sq_bound {a b : ℝ} (k : ℕ) :
    (Real.pi / (b - a)) ^ 2 * ((k : ℝ) ^ 2) ≤ (neumannMultiplier a b k : ℝ) := by
  rw [neumannMultiplier_coe]; ring_nf; exact le_rfl

theorem summable_ite_zero_weight_mul_neumann_inv {a b : ℝ} (hab : a < b)
    (z : ℂ) (w : ℕ → ℝ) {W : ℝ} (hW : ∀ k : ℕ, |w k| ≤ W) :
    Summable fun k : ℕ ↦
      if k = 0 then (0 : ℂ) else (w k : ℂ) * (z + (neumannMultiplier a b k : ℂ))⁻¹ := by
  let m1 : ℕ → ℝ≥0 := fun k ↦ if k = 0 then 1 else neumannMultiplier a b k
  have hm1 : ∀ k : ℕ, k ≠ 0 → (Real.pi / (b - a)) ^ 2 * ((k : ℝ) ^ 2) ≤ (m1 k : ℝ) := by
    intro k hk; simp only [m1, hk, ↓reduceIte]; exact neumannMultiplier_sq_bound k
  have hs := summable_weight_mul_inv_add_sq_bound (pi_div_len_sq_pos hab) hm1 z
    (fun k ↦ if k = 0 then 0 else w k) (W := max 0 W) (fun k ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]; exact (hW k).trans (le_max_right _ _))
  convert hs using 1; ext k; by_cases hk : k = 0 <;> simp [hk, m1]

/-- Boundary Dirichlet observation $\Lambda$-extension
$C_\Lambda : D(C_\Lambda) \subset X \to \mathbb{C}^1$ on
$D(C_\Lambda) = \{x \in \ell^2(\mathbb{N}; \mathbb{C}) \mid \text{Summable } x\}$. -/
@[expose] def heatObsLambda1D (a b : ℝ) (hab : a < b) (ca cb : ℝ) :
    HeatState1D →ₗ.[ℂ] EuclideanSpace ℂ (Fin 1) :=
  lpWeightObsLambda (dirichletObsWeight a b ca cb) (abs_dirichletObsWeight_le hab ca cb)

@[simp] theorem heatObsLambda1D_apply_zero (a b : ℝ) (hab : a < b) (ca cb : ℝ)
    (x : (heatObsLambda1D a b hab ca cb).domain) :
    heatObsLambda1D a b hab ca cb x 0 =
      ∑' k : ℕ, (dirichletObsWeight a b ca cb k : ℂ) * (x : HeatState1D) k :=
  lpWeightObsLambda_apply_zero _ _ x

/-- Every real $r \ge 1$ lies in the resolvent set of `lpDiagGenerator m`. -/
theorem mem_resolventSet_lpDiagGenerator_of_one_le (m : ℕ → ℝ≥0) {r : ℝ} (hr : 1 ≤ r) :
    (r : ℂ) ∈ LinearPMap.resolventSet (lpDiagGenerator m) := by
  let Rr := lpRealWeightCLM (fun k ↦ (r + (m k : ℝ))⁻¹) (fun k ↦ by
    have hm : (0 : ℝ) ≤ m k := NNReal.coe_nonneg (m k)
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ (by linarith))
  have hne (k : ℕ) : (r : ℂ) + m k ≠ 0 := by
    have hm : (0 : ℝ) ≤ m k := NNReal.coe_nonneg (m k)
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hmem (x : HeatState1D) : Rr x ∈ (lpDiagGenerator m).domain := by
    rw [mem_lpDiagGenerator_domain_iff]
    have h : (fun k ↦ -(m k : ℂ) * Rr x k) = ⇑(-(x - (r : ℂ) • Rr x)) := funext fun k ↦ by
      simp only [lp.coeFn_neg, Pi.neg_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, Rr, lpRealWeightCLM_apply, Complex.ofReal_inv,
        Complex.ofReal_add]
      field_simp [hne k]; ring
    exact h ▸ lp.memℓp _
  refine LinearPMap.IsResolventAt.mem_resolventSet (R := Rr) ⟨hmem, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    (ext k
     simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
       lpDiagGenerator_apply, Rr, lpRealWeightCLM_apply, Complex.ofReal_inv, Complex.ofReal_add]
     field_simp [hne k]; ring)

/-- Adjoint boundary Neumann control operator $B^* : D(A^*) \to \mathbb{C}^1$ (`line 765`). -/
def heatControlAdj1D (a b : ℝ) (hab : a < b) (ba bb : ℝ) :
    (heatGenerator1D a b).adjoint.domain →ₗ[ℂ] EuclideanSpace ℂ (Fin 1) where
  toFun phi :=
    (∑' k : ℕ, (neumannControlWeight a b ba bb k : ℂ) * (phi : HeatState1D) k) • scalarOne
  map_add' phi psi := by
    rw [← add_smul]; congr 1
    have hadj := lpDiagGenerator_adjoint_eq (neumannMultiplier a b)
    have hmem : ∀ u : (heatGenerator1D a b).adjoint.domain,
        (u : HeatState1D) ∈ (heatGenerator1D a b).domain := fun u ↦
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ (u : HeatState1D) ∈ T.domain) hadj).mp
        u.property
    have hphi := summable_neumannControlWeight_mul hab ba bb
      (summable_of_mem_heatGenerator1D_domain hab (hmem phi))
    have hpsi := summable_neumannControlWeight_mul hab ba bb
      (summable_of_mem_heatGenerator1D_domain hab (hmem psi))
    rw [← hphi.tsum_add hpsi]; exact tsum_congr fun k ↦ by simp [mul_add]
  map_smul' c phi := by
    simp only [RingHom.id_apply, smul_smul]; congr 1; rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by
      simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem heatControlAdj1D_apply_zero (a b : ℝ) (hab : a < b) (ba bb : ℝ)
    (phi : (heatGenerator1D a b).adjoint.domain) :
    heatControlAdj1D a b hab ba bb phi 0 =
      ∑' k : ℕ, (neumannControlWeight a b ba bb k : ℂ) * (phi : HeatState1D) k := by
  change ((∑' k : ℕ, (neumannControlWeight a b ba bb k : ℂ) * (phi : HeatState1D) k) •
    scalarOne) 0 = _
  simp [scalarOne_apply]

theorem neumann_resolvent_den_ne_zero {a b : ℝ} {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet (heatGenerator1D a b)) (k : ℕ) :
    lambda + (neumannMultiplier a b k : ℂ) ≠ 0 := by
  intro h0
  have heig : heatGenerator1D a b
      ⟨heatBasis1D k, heatBasis1D_mem_lpDiagGenerator_domain (neumannMultiplier a b) k⟩ =
      lambda • heatBasis1D k := by
    change lpDiagGenerator (neumannMultiplier a b)
      ⟨heatBasis1D k, heatBasis1D_mem_lpDiagGenerator_domain (neumannMultiplier a b) k⟩ = _
    rw [lpDiagGenerator_apply_heatBasis1D]; congr 1; linear_combination -h0
  exact heatBasis1D_ne_zero k (congrArg Subtype.val
    (LinearPMap.eq_zero_of_apply_eq_smul hlambda _ heig))

theorem neumann_resolvent_conj_den_ne_zero {a b : ℝ} {lambda : ℂ}
    (hlambda : lambda ∈ LinearPMap.resolventSet (heatGenerator1D a b)) (k : ℕ) :
    starRingEnd ℂ lambda + (neumannMultiplier a b k : ℂ) ≠ 0 := by
  intro h0; apply neumann_resolvent_den_ne_zero hlambda k
  simpa using congrArg (starRingEnd ℂ) h0

theorem heatGenerator1D_adjoint_apply (a b : ℝ)
    (phi : (heatGenerator1D a b).adjoint.domain) (k : ℕ) :
    (heatGenerator1D a b).adjoint phi k =
      -(neumannMultiplier a b k : ℂ) * (phi : HeatState1D) k := by
  have hadj := lpDiagGenerator_adjoint_eq (neumannMultiplier a b)
  have hmem : (phi : HeatState1D) ∈ (heatGenerator1D a b).domain :=
    (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ (phi : HeatState1D) ∈ T.domain) hadj).mp
      phi.property
  exact congrArg (fun z : HeatState1D ↦ z k)
    (linearPMap_apply_eq hadj phi ⟨(phi : HeatState1D), hmem⟩ rfl)

theorem heatWeakAdjoint_basis_coord {a b ba bb : ℝ} (hab : a < b)
    {lambda : ℂ} {u : EuclideanSpace ℂ (Fin 1)} {x_lam : HeatState1D}
    (hweak : ∀ phi : ((heatSemigroup1D a b).complexGenerator
      (heatSemigroup1D_isComplexLinear a b)).adjoint.domain,
      starRingEnd ℂ lambda * ⟪x_lam, (phi : HeatState1D)⟫_ℂ =
        ⟪x_lam, ((heatSemigroup1D a b).complexGenerator
          (heatSemigroup1D_isComplexLinear a b)).adjoint phi⟫_ℂ +
        ⟪u, (heatControlAdj1D a b hab ba bb).comp
          (LinearEquiv.ofEq
            ((heatSemigroup1D a b).complexGenerator
              (heatSemigroup1D_isComplexLinear a b)).adjoint.domain
            (heatGenerator1D a b).adjoint.domain
            (congrArg (fun T ↦ T.adjoint.domain)
              (heatSemigroup1D_complexGenerator_eq a b))).toLinearMap phi⟫_ℂ)
    (k : ℕ) :
    (lambda + (neumannMultiplier a b k : ℂ)) * x_lam k =
      (neumannControlWeight a b ba bb k : ℂ) * u 0 := by
  have hadjA := lpDiagGenerator_adjoint_eq (neumannMultiplier a b)
  have hmem0 : heatBasis1D k ∈ (heatGenerator1D a b).adjoint.domain :=
    (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ heatBasis1D k ∈ T.domain) hadjA.symm).mp
      (heatBasis1D_mem_lpDiagGenerator_domain (neumannMultiplier a b) k)
  let phi0 : (heatGenerator1D a b).adjoint.domain := ⟨heatBasis1D k, hmem0⟩
  have hmem : heatBasis1D k ∈ ((heatSemigroup1D a b).complexGenerator
      (heatSemigroup1D_isComplexLinear a b)).adjoint.domain :=
    (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ heatBasis1D k ∈ T.adjoint.domain)
      (heatSemigroup1D_complexGenerator_eq a b).symm).mp hmem0
  let phi : ((heatSemigroup1D a b).complexGenerator
      (heatSemigroup1D_isComplexLinear a b)).adjoint.domain := ⟨heatBasis1D k, hmem⟩
  have hw := hweak phi
  have hadjEq : ((heatSemigroup1D a b).complexGenerator
      (heatSemigroup1D_isComplexLinear a b)).adjoint = (heatGenerator1D a b).adjoint := by
    rw [heatSemigroup1D_complexGenerator_eq]
  have hadj : ((heatSemigroup1D a b).complexGenerator
      (heatSemigroup1D_isComplexLinear a b)).adjoint phi =
      -(neumannMultiplier a b k : ℂ) • heatBasis1D k := by
    rw [linearPMap_apply_eq hadjEq phi phi0 rfl]
    change (lpDiagGenerator (neumannMultiplier a b)).adjoint phi0 = _
    rw [linearPMap_apply_eq hadjA phi0
      ⟨heatBasis1D k, heatBasis1D_mem_lpDiagGenerator_domain _ k⟩ rfl]
    exact lpDiagGenerator_apply_heatBasis1D _ k
  simp only [hadj, inner_smul_right, inner_heatBasis1D_right, phi] at hw
  have hB : ⟪u, (heatControlAdj1D a b hab ba bb).comp
      (LinearEquiv.ofEq
        ((heatSemigroup1D a b).complexGenerator
          (heatSemigroup1D_isComplexLinear a b)).adjoint.domain
        (heatGenerator1D a b).adjoint.domain
        (congrArg (fun T ↦ T.adjoint.domain)
          (heatSemigroup1D_complexGenerator_eq a b))).toLinearMap ⟨heatBasis1D k, hmem⟩⟫_ℂ =
      star (u 0) * (neumannControlWeight a b ba bb k : ℂ) := by
    rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, heatControlAdj1D_apply_zero]
    rw [tsum_eq_single k (fun j hj ↦ by simp [hj])]
    simp [RCLike.inner_apply, mul_comm]
  rw [hB] at hw
  have hstar := congrArg star hw
  simp only [star_mul, star_add, star_neg, RCLike.star_def, Complex.conj_ofReal,
    Complex.conj_conj] at hstar
  linear_combination hstar

/-- Scalar admissible boundary channel for Neumann weight `(ba, bb)` and Dirichlet observation
weight `(ca, cb)` on `(a, b)`. -/
@[expose] def heatBoundaryChannel1D (a b : ℝ) (hab : a < b) (ba bb ca cb : ℝ) :
    AdmissibleControlOperator (heatSemigroup1D a b) (heatSemigroup1D_isComplexLinear a b)
      (heatObsLambda1D a b hab ca cb) (EuclideanSpace ℂ (Fin 1)) :=
  lpBoundaryChannel (neumannMultiplier a b) (pi_div_len_sq_pos hab)
    (fun k _ ↦ neumannMultiplier_sq_bound k)
    (dirichletObsWeight a b ca cb)
    (by have hlen := sub_pos.mpr hab; positivity)
    (abs_dirichletObsWeight_le hab ca cb)
    (neumannControlWeight a b ba bb)
    (by have hlen := sub_pos.mpr hab; positivity)
    (abs_neumannControlWeight_le hab ba bb)

@[simp]
theorem heatBoundaryChannel1D_feedthrough (a b : ℝ) (hab : a < b) (ba bb ca cb : ℝ) :
    (heatBoundaryChannel1D a b hab ba bb ca cb).feedthrough = 0 := rfl

/-! ### 4. Multi-Channel `AdmissibleControlOperator` Combinators (`piFin` and `sumElim`) -/

private theorem finset_sum_sq_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    by_cases hs0 : s'.card = 0
    · rw [Finset.card_eq_zero.mp hs0]
      simp
    · have hk_pos : (0 : ℝ) < (s'.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
      let S : ℝ := ∑ i ∈ s', f i
      let Q : ℝ := ∑ i ∈ s', (f i) ^ 2
      have hdiff : (s'.card : ℝ) * (((s'.card : ℝ) + 1) * (f a ^ 2 + Q) - (f a + S) ^ 2) =
          ((s'.card : ℝ) * f a - S) ^ 2 + ((s'.card : ℝ) + 1) * ((s'.card : ℝ) * Q - S ^ 2) := by
        ring
      have hnn : 0 ≤ (s'.card : ℝ) * (((s'.card : ℝ) + 1) * (f a ^ 2 + Q) - (f a + S) ^ 2) := by
        rw [hdiff]
        have h1 : 0 ≤ (s'.card : ℝ) * Q - S ^ 2 := sub_nonneg.mpr ih
        nlinarith [sq_nonneg ((s'.card : ℝ) * f a - S)]
      have hnn2 : 0 ≤ ((s'.card : ℝ) + 1) * (f a ^ 2 + Q) - (f a + S) ^ 2 :=
        (mul_nonneg_iff_of_pos_left hk_pos).mp hnn
      linarith

private theorem norm_fin_sum_sq_le {E : Type*} [NormedAddCommGroup E] {n : ℕ} (v : Fin n → E) :
    ‖∑ j : Fin n, v j‖ ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, ‖v j‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ v) 2
  have h2 := finset_sum_sq_le_card_mul Finset.univ (fun j : Fin n ↦ ‖v j‖)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  exact h1.trans h2

private theorem fin_integrableOn_sum {E : Type*} [NormedAddCommGroup E] {n : ℕ} {A : Set ℝ}
    {f : Fin n → ℝ → E} (hf : ∀ j : Fin n, IntegrableOn (f j) A volume) :
    IntegrableOn (fun s ↦ ∑ j : Fin n, f j s) A volume := by
  classical
  have h : ∀ S : Finset (Fin n), IntegrableOn (fun s ↦ ∑ j ∈ S, f j s) A volume := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S' ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private theorem fin_integral_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {A : Set ℝ} {f : Fin n → ℝ → E} (hf : ∀ j : Fin n, IntegrableOn (f j) A volume) :
    (∫ s in A, ∑ j : Fin n, f j s) = ∑ j : Fin n, ∫ s in A, f j s := by
  classical
  have h : ∀ S : Finset (Fin n),
      (∫ s in A, ∑ j ∈ S, f j s) = ∑ j ∈ S, ∫ s in A, f j s := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S' ha ih =>
      have hS' : IntegrableOn (fun s ↦ ∑ j ∈ S', f j s) A volume := by
        clear ih ha
        induction S' using Finset.induction_on with
        | empty => simp
        | insert b T hb ihT =>
          simp_rw [Finset.sum_insert hb]
          exact (hf b).add ihT
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a) hS', ih]
  exact h Finset.univ

private theorem memL2Loc_fin_sum {E : Type*} [NormedAddCommGroup E] {n : ℕ} {f : Fin n → ℝ → E}
    (hf : ∀ j : Fin n, MemL2Loc (f j)) : MemL2Loc (fun t ↦ ∑ j : Fin n, f j t) := by
  classical
  have h : ∀ S : Finset (Fin n), MemL2Loc (fun t ↦ ∑ j ∈ S, f j t) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      simpa using MemL2Loc.of_continuousOn (continuousOn_const : ContinuousOn (fun _ ↦ (0 : E)) _)
    | insert a S' ha ih =>
      have heq : (fun t ↦ ∑ j ∈ insert a S', f j t) = fun t ↦ f a t + ∑ j ∈ S', f j t :=
        funext fun t ↦ Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

/-- Coordinate projection $w \mapsto w_j \cdot 1$ from $\mathbb{C}^n$ to $\mathbb{C}^1$. -/
def euclideanCoordFin1CLM {n : ℕ} (j : Fin n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
  (EuclideanSpace.proj (𝕜 := ℂ) j).smulRight scalarOne

@[simp]
theorem euclideanCoordFin1CLM_apply_zero {n : ℕ} (j : Fin n) (w : EuclideanSpace ℂ (Fin n)) :
    euclideanCoordFin1CLM j w 0 = w j := by
  simp [euclideanCoordFin1CLM]

theorem norm_sq_euclideanCoordFin1CLM {n : ℕ} (j : Fin n) (w : EuclideanSpace ℂ (Fin n)) :
    ‖euclideanCoordFin1CLM j w‖ ^ 2 = ‖w j‖ ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.sq_sqrt (sq_nonneg _), euclideanCoordFin1CLM_apply_zero]

/-- Finite direct sum of `n` scalar `AdmissibleControlOperator` channels into a single channel with
input space `EuclideanSpace ℂ (Fin n)`. -/
def AdmissibleControlOperator.piFin {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {semigroup : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {isComplexLinear : semigroup.IsComplexLinear}
    {obsLambda : X →ₗ.[ℂ] Y} {n : ℕ}
    (ch : ∀ _ : Fin n,
      AdmissibleControlOperator semigroup isComplexLinear obsLambda (EuclideanSpace ℂ (Fin 1))) :
    AdmissibleControlOperator semigroup isComplexLinear obsLambda (EuclideanSpace ℂ (Fin n)) where
  controlAdj :=
    { toFun := fun phi ↦ WithLp.toLp 2 (fun j : Fin n ↦ (ch j).controlAdj phi 0)
      map_add' := fun phi psi ↦ by
        ext j
        simp only [map_add, PiLp.add_apply]
      map_smul' := fun c phi ↦ by
        ext j
        simp only [RingHom.id_apply, map_smul, PiLp.smul_apply] }
  feedthrough := ∑ j : Fin n, (ch j).feedthrough.comp (euclideanCoordFin1CLM j)
  inputMap := fun t w ↦ ∑ j : Fin n, (ch j).inputMap t (fun s ↦ euclideanCoordFin1CLM j (w s))
  inputMap_nonpos := fun {_} w ht ↦
    Finset.sum_eq_zero fun j _ ↦ (ch j).inputMap_nonpos _ ht
  inputMap_congr := fun {_ _ _} ht h ↦
    Finset.sum_congr rfl fun j _ ↦ (ch j).inputMap_congr ht (by
      filter_upwards [h] with s hs; rw [hs])
  inputMap_add := fun t {w1 w2} hw1 hw2 ↦ by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun s ↦ euclideanCoordFin1CLM j (w1 s + w2 s)) =
        fun s ↦ euclideanCoordFin1CLM j (w1 s) + euclideanCoordFin1CLM j (w2 s) :=
      funext fun s ↦ map_add _ _ _
    rw [heq]
    exact (ch j).inputMap_add t (hw1.comp_clm _) (hw2.comp_clm _)
  inputMap_smul := fun t c {w} hw ↦ by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun s ↦ euclideanCoordFin1CLM j (c • w s)) =
        fun s ↦ c • euclideanCoordFin1CLM j (w s) :=
      funext fun s ↦ map_smul _ _ _
    rw [heq]
    exact (ch j).inputMap_smul t c (hw.comp_clm _)
  inputMap_cocycle := fun {s t w} hs ht hw ↦ by
    have hsum : ∑ j : Fin n, (ch j).inputMap (s + t) (fun r ↦ euclideanCoordFin1CLM j (w r)) =
        ∑ j : Fin n, (semigroup.realOperator s
          ((ch j).inputMap t (fun r ↦ euclideanCoordFin1CLM j (w r))) +
          (ch j).inputMap s (fun r ↦ euclideanCoordFin1CLM j (w (r + t)))) :=
      Finset.sum_congr rfl fun j _ ↦ (ch j).inputMap_cocycle hs ht (hw.comp_clm _)
    rw [hsum, Finset.sum_add_distrib, ← map_sum (semigroup.realOperator s)]
  inputMap_bound_unit := by
    choose Cj hCj_nn hCj_b using fun j : Fin n ↦ (ch j).inputMap_bound_unit
    let M : ℝ := ∑ j : Fin n, Cj j
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ hCj_nn j
    refine ⟨Real.sqrt (n : ℝ) * M, mul_nonneg (Real.sqrt_nonneg _) hM_nn,
      fun {t w} ht ht1 hw ↦ ?_⟩
    have hsq_c : (Real.sqrt (n : ℝ) * M) ^ 2 = (n : ℝ) * M ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [hsq_c]
    refine (norm_fin_sum_sq_le _).trans ?_
    have hj_le : ∀ j : Fin n,
        ‖(ch j).inputMap t (fun s ↦ euclideanCoordFin1CLM j (w s))‖ ^ 2 ≤
          M ^ 2 * ∫ s in Ioc 0 t, ‖w s j‖ ^ 2 := fun j ↦ by
      have hb := hCj_b j ht ht1 (hw.comp_clm (euclideanCoordFin1CLM j))
      have hCj_le : Cj j ≤ M := Finset.single_le_sum (fun i _ ↦ hCj_nn i) (Finset.mem_univ j)
      have hCj_sq : Cj j ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hCj_nn j) hCj_le 2
      have hint_eq : (∫ s in Ioc 0 t, ‖euclideanCoordFin1CLM j (w s)‖ ^ 2) =
          ∫ s in Ioc 0 t, ‖w s j‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ norm_sq_euclideanCoordFin1CLM j (w s)
      rw [hint_eq] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right hCj_sq (integral_nonneg fun _ ↦ sq_nonneg _))
    have hi_coord : ∀ j : Fin n, IntegrableOn (fun s ↦ ‖w s j‖ ^ 2) (Ioc 0 t) volume := fun j ↦ by
      have heq : (fun s ↦ ‖euclideanCoordFin1CLM j (w s)‖ ^ 2) = fun s ↦ ‖w s j‖ ^ 2 :=
        funext fun s ↦ norm_sq_euclideanCoordFin1CLM j (w s)
      exact heq ▸ (hw.comp_clm (euclideanCoordFin1CLM j)).integrableOn_norm_sq ht
    calc (n : ℝ) * ∑ j : Fin n,
            ‖(ch j).inputMap t (fun s ↦ euclideanCoordFin1CLM j (w s))‖ ^ 2
        ≤ (n : ℝ) * ∑ j : Fin n, (M ^ 2 * ∫ s in Ioc 0 t, ‖w s j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj_le j) (Nat.cast_nonneg n)
      _ = ((n : ℝ) * M ^ 2) * ∑ j : Fin n, ∫ s in Ioc 0 t, ‖w s j‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ = ((n : ℝ) * M ^ 2) * ∫ s in Ioc 0 t, ‖w s‖ ^ 2 := by
          congr 1
          rw [← fin_integral_sum hi_coord]
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  inputMap_weak := fun {w} hw t phi ht ↦ by
    rw [sum_inner]
    have hj_eq : ∀ j : Fin n,
        ⟪(ch j).inputMap t (fun s ↦ euclideanCoordFin1CLM j (w s)), (phi : X)⟫_ℂ =
          ∫ s in Ioc 0 t,
            (⟪(ch j).inputMap s (fun r ↦ euclideanCoordFin1CLM j (w r)),
                (semigroup.complexGenerator isComplexLinear).adjoint phi⟫_ℂ +
              ⟪euclideanCoordFin1CLM j (w s), (ch j).controlAdj phi⟫_ℂ) :=
      fun j ↦ (ch j).inputMap_weak (hw.comp_clm _) t phi ht
    have hj_int : ∀ j : Fin n, IntegrableOn
        (fun s ↦
          ⟪(ch j).inputMap s (fun r ↦ euclideanCoordFin1CLM j (w r)),
              (semigroup.complexGenerator isComplexLinear).adjoint phi⟫_ℂ +
            ⟪euclideanCoordFin1CLM j (w s), (ch j).controlAdj phi⟫_ℂ)
        (Ioc 0 t) volume := fun j ↦ by
      have hc1 : IntegrableOn
          (fun s ↦ (ch j).inputMap s (fun r ↦ euclideanCoordFin1CLM j (w r))) (Ioc 0 t) volume :=
        ((((ch j).inputMap_continuousOn (hw.comp_clm _)).mono Icc_subset_Ici_self
          ).integrableOn_compact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self : Ioc (0 : ℝ) t ⊆ Icc 0 t)
      have hc2 : IntegrableOn (fun s ↦ euclideanCoordFin1CLM j (w s)) (Ioc 0 t) volume :=
        (hw.comp_clm (euclideanCoordFin1CLM j)).integrableOn ht
      exact (integrable_inner_left hc1 _).add (integrable_inner_left hc2 _)
    rw [Finset.sum_congr rfl fun j _ ↦ hj_eq j, ← fin_integral_sum hj_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [Finset.sum_add_distrib, ← sum_inner]
    congr 1
    change (∑ j : Fin n, ⟪euclideanCoordFin1CLM j (w s), (ch j).controlAdj phi⟫_ℂ) =
      ⟪w s, WithLp.toLp 2 (fun j : Fin n ↦ (ch j).controlAdj phi 0)⟫_ℂ
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      euclideanCoordFin1CLM_apply_zero]
  traj_obs_l2 := by
    choose Cj hCj_nn hCj_io using fun j : Fin n ↦ (ch j).traj_obs_l2
    let M : ℝ := ∑ j : Fin n, Cj j
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ hCj_nn j
    refine ⟨Real.sqrt (n : ℝ) * M, mul_nonneg (Real.sqrt_nonneg _) hM_nn, fun {w} hw ↦ ?_⟩
    choose yj hyj_l2 hyj_ae hyj_b using fun j : Fin n ↦
      hCj_io j (hw.comp_clm (euclideanCoordFin1CLM j))
    refine ⟨fun t ↦ ∑ j : Fin n, yj j t, memL2Loc_fin_sum hyj_l2, ?_, ?_⟩
    · have hall : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ j : Fin n,
          ∃ hx : (ch j).inputMap t (fun s ↦ euclideanCoordFin1CLM j (w s)) ∈ obsLambda.domain,
            yj j t = obsLambda ⟨(ch j).inputMap t (fun s ↦ euclideanCoordFin1CLM j (w s)), hx⟩ +
              (ch j).feedthrough (euclideanCoordFin1CLM j (w t)) :=
        ae_all_iff.mpr hyj_ae
      filter_upwards [hall] with t ht_all
      choose hxj hyjt using ht_all
      have hx_sum : (∑ j : Fin n, (ch j).inputMap t (fun s ↦ euclideanCoordFin1CLM j (w s))) ∈
          obsLambda.domain :=
        obsLambda.domain.sum_mem fun j _ ↦ hxj j
      refine ⟨hx_sum, ?_⟩
      have hsub_eq : (⟨∑ j : Fin n, (ch j).inputMap t (fun s ↦ euclideanCoordFin1CLM j (w s)),
          hx_sum⟩ : obsLambda.domain) =
          ∑ j : Fin n, ⟨(ch j).inputMap t (fun s ↦ euclideanCoordFin1CLM j (w s)), hxj j⟩ :=
        Subtype.ext (by simp)
      have hmap : obsLambda
          (∑ j : Fin n, ⟨(ch j).inputMap t (fun s ↦ euclideanCoordFin1CLM j (w s)), hxj j⟩) =
          ∑ j : Fin n,
            obsLambda ⟨(ch j).inputMap t (fun s ↦ euclideanCoordFin1CLM j (w s)), hxj j⟩ :=
        map_sum obsLambda.toFun _ _
      rw [Finset.sum_congr rfl fun j _ ↦ hyjt j, Finset.sum_add_distrib, hsub_eq, hmap,
        sum_apply]
      rfl
    · have hsq_c : (Real.sqrt (n : ℝ) * M) ^ 2 = (n : ℝ) * M ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [hsq_c]
      have hdom_sum : IntegrableOn
          (fun t ↦ (n : ℝ) * ∑ j : Fin n, ‖yj j t‖ ^ 2) (Ioc 0 1) volume :=
        (fin_integrableOn_sum fun j ↦ (hyj_l2 j).2 1 zero_lt_one).const_mul (n : ℝ)
      have h1 : (∫ t in Ioc 0 1, ‖∑ j : Fin n, yj j t‖ ^ 2) ≤
          (n : ℝ) * ∑ j : Fin n, ∫ t in Ioc 0 1, ‖yj j t‖ ^ 2 := by
        have hm := integral_mono_ae ((memL2Loc_fin_sum hyj_l2).2 1 zero_lt_one) hdom_sum
          (Eventually.of_forall fun t ↦ norm_fin_sum_sq_le fun j ↦ yj j t)
        rwa [integral_const_mul, fin_integral_sum fun j ↦ (hyj_l2 j).2 1 zero_lt_one] at hm
      have hj_le : ∀ j : Fin n,
          (∫ t in Ioc 0 1, ‖yj j t‖ ^ 2) ≤ M ^ 2 * ∫ s in Ioc 0 1, ‖w s j‖ ^ 2 := fun j ↦ by
        have hb := hyj_b j
        have hCj_le : Cj j ≤ M := Finset.single_le_sum (fun i _ ↦ hCj_nn i) (Finset.mem_univ j)
        have hCj_sq : Cj j ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hCj_nn j) hCj_le 2
        have hint_eq : (∫ s in Ioc 0 1, ‖euclideanCoordFin1CLM j (w s)‖ ^ 2) =
            ∫ s in Ioc 0 1, ‖w s j‖ ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ norm_sq_euclideanCoordFin1CLM j (w s)
        rw [hint_eq] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right hCj_sq (integral_nonneg fun _ ↦ sq_nonneg _))
      have hi_coord : ∀ j : Fin n, IntegrableOn (fun s ↦ ‖w s j‖ ^ 2) (Ioc 0 1) volume := fun j ↦ by
        have heq : (fun s ↦ ‖euclideanCoordFin1CLM j (w s)‖ ^ 2) = fun s ↦ ‖w s j‖ ^ 2 :=
          funext fun s ↦ norm_sq_euclideanCoordFin1CLM j (w s)
        exact heq ▸ (hw.comp_clm (euclideanCoordFin1CLM j)).integrableOn_norm_sq zero_le_one
      calc (∫ t in Ioc 0 1, ‖∑ j : Fin n, yj j t‖ ^ 2)
          ≤ (n : ℝ) * ∑ j : Fin n, (M ^ 2 * ∫ s in Ioc 0 1, ‖w s j‖ ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj_le j)
              (Nat.cast_nonneg n))
        _ = ((n : ℝ) * M ^ 2) * ∑ j : Fin n, ∫ s in Ioc 0 1, ‖w s j‖ ^ 2 := by
            rw [← Finset.mul_sum]; ring
        _ = ((n : ℝ) * M ^ 2) * ∫ s in Ioc 0 1, ‖w s‖ ^ 2 := by
            congr 1
            rw [← fin_integral_sum hi_coord]
            refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
            rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Left block projection $\mathbb{C}^{n_0 \oplus n_1} \to \mathbb{C}^{n_0}$. -/
def sumInlProjCLM (n0 n1 : ℕ) :
    EuclideanSpace ℂ (Fin n0 ⊕ Fin n1) →L[ℂ] EuclideanSpace ℂ (Fin n0) :=
  (EuclideanSpace.equiv (Fin n0) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj (𝕜 := ℂ) (Sum.inl i))

/-- Right block projection $\mathbb{C}^{n_0 \oplus n_1} \to \mathbb{C}^{n_1}$. -/
def sumInrProjCLM (n0 n1 : ℕ) :
    EuclideanSpace ℂ (Fin n0 ⊕ Fin n1) →L[ℂ] EuclideanSpace ℂ (Fin n1) :=
  (EuclideanSpace.equiv (Fin n1) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (𝕜 := ℂ) (Sum.inr j))

theorem norm_sq_sumProjCLM_eq (n0 n1 : ℕ) (w : EuclideanSpace ℂ (Fin n0 ⊕ Fin n1)) :
    ‖sumInlProjCLM n0 n1 w‖ ^ 2 + ‖sumInrProjCLM n0 n1 w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fintype.sum_sum_type]
  rfl

/-- Direct sum `[B_0, B_1]` of two `AdmissibleControlOperator` channels on
`EuclideanSpace ℂ (Fin n0 ⊕ Fin n1)`. -/
def AdmissibleControlOperator.sumElim {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {semigroup : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {isComplexLinear : semigroup.IsComplexLinear}
    {obsLambda : X →ₗ.[ℂ] Y} {n0 n1 : ℕ}
    (ch0 : AdmissibleControlOperator semigroup isComplexLinear obsLambda
      (EuclideanSpace ℂ (Fin n0)))
    (ch1 : AdmissibleControlOperator semigroup isComplexLinear obsLambda
      (EuclideanSpace ℂ (Fin n1))) :
    AdmissibleControlOperator semigroup isComplexLinear obsLambda
      (EuclideanSpace ℂ (Fin n0 ⊕ Fin n1)) where
  controlAdj :=
    { toFun := fun phi ↦ WithLp.toLp 2 (Sum.elim (ch0.controlAdj phi) (ch1.controlAdj phi))
      map_add' := fun phi psi ↦ by
        ext k; cases k <;> simp [map_add]
      map_smul' := fun c phi ↦ by
        ext k; cases k <;> simp [map_smul] }
  feedthrough := ch0.feedthrough.comp (sumInlProjCLM n0 n1) +
    ch1.feedthrough.comp (sumInrProjCLM n0 n1)
  inputMap := fun t w ↦ ch0.inputMap t (fun s ↦ sumInlProjCLM n0 n1 (w s)) +
    ch1.inputMap t (fun s ↦ sumInrProjCLM n0 n1 (w s))
  inputMap_nonpos := fun {_} _ ht ↦ by
    rw [ch0.inputMap_nonpos _ ht, ch1.inputMap_nonpos _ ht, add_zero]
  inputMap_congr := fun {_ _ _} ht h ↦
    congrArg₂ (· + ·)
      (ch0.inputMap_congr ht (by filter_upwards [h] with s hs; rw [hs]))
      (ch1.inputMap_congr ht (by filter_upwards [h] with s hs; rw [hs]))
  inputMap_add := fun t {w1 w2} hw1 hw2 ↦ by
    have h0 : (fun s ↦ sumInlProjCLM n0 n1 (w1 s + w2 s)) =
        fun s ↦ sumInlProjCLM n0 n1 (w1 s) + sumInlProjCLM n0 n1 (w2 s) :=
      funext fun s ↦ map_add _ _ _
    have h1 : (fun s ↦ sumInrProjCLM n0 n1 (w1 s + w2 s)) =
        fun s ↦ sumInrProjCLM n0 n1 (w1 s) + sumInrProjCLM n0 n1 (w2 s) :=
      funext fun s ↦ map_add _ _ _
    rw [h0, h1, ch0.inputMap_add t (hw1.comp_clm _) (hw2.comp_clm _),
      ch1.inputMap_add t (hw1.comp_clm _) (hw2.comp_clm _)]
    abel
  inputMap_smul := fun t c {w} hw ↦ by
    have h0 : (fun s ↦ sumInlProjCLM n0 n1 (c • w s)) =
        fun s ↦ c • sumInlProjCLM n0 n1 (w s) := funext fun s ↦ map_smul _ _ _
    have h1 : (fun s ↦ sumInrProjCLM n0 n1 (c • w s)) =
        fun s ↦ c • sumInrProjCLM n0 n1 (w s) := funext fun s ↦ map_smul _ _ _
    rw [h0, h1, ch0.inputMap_smul t c (hw.comp_clm _), ch1.inputMap_smul t c (hw.comp_clm _),
      smul_add]
  inputMap_cocycle := fun {s t w} hs ht hw ↦ by
    rw [ch0.inputMap_cocycle hs ht (hw.comp_clm _), ch1.inputMap_cocycle hs ht (hw.comp_clm _),
      map_add (semigroup.realOperator s)]
    abel
  inputMap_bound_unit := by
    obtain ⟨C0, hC0_nn, hb0⟩ := ch0.inputMap_bound_unit
    obtain ⟨C1, hC1_nn, hb1⟩ := ch1.inputMap_bound_unit
    refine ⟨Real.sqrt 2 * (C0 + C1), by positivity, fun {t w} ht ht1 hw ↦ ?_⟩
    have hsq_c : (Real.sqrt 2 * (C0 + C1)) ^ 2 = 2 * (C0 + C1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq_c]
    have htri := norm_add_le (ch0.inputMap t (fun s ↦ sumInlProjCLM n0 n1 (w s)))
      (ch1.inputMap t (fun s ↦ sumInrProjCLM n0 n1 (w s)))
    have h2 : ‖ch0.inputMap t (fun s ↦ sumInlProjCLM n0 n1 (w s)) +
          ch1.inputMap t (fun s ↦ sumInrProjCLM n0 n1 (w s))‖ ^ 2 ≤
        2 * ‖ch0.inputMap t (fun s ↦ sumInlProjCLM n0 n1 (w s))‖ ^ 2 +
          2 * ‖ch1.inputMap t (fun s ↦ sumInrProjCLM n0 n1 (w s))‖ ^ 2 := by
      nlinarith [norm_nonneg (ch0.inputMap t (fun s ↦ sumInlProjCLM n0 n1 (w s)) +
          ch1.inputMap t (fun s ↦ sumInrProjCLM n0 n1 (w s))),
        norm_nonneg (ch0.inputMap t (fun s ↦ sumInlProjCLM n0 n1 (w s))),
        norm_nonneg (ch1.inputMap t (fun s ↦ sumInrProjCLM n0 n1 (w s))),
        sq_nonneg (‖ch0.inputMap t (fun s ↦ sumInlProjCLM n0 n1 (w s))‖ -
          ‖ch1.inputMap t (fun s ↦ sumInrProjCLM n0 n1 (w s))‖)]
    have hi0 : (∫ s in Ioc 0 t, ‖sumInlProjCLM n0 n1 (w s)‖ ^ 2) ≤
        ∫ s in Ioc 0 t, ‖w s‖ ^ 2 :=
      integral_mono_ae ((hw.comp_clm _).integrableOn_norm_sq ht) (hw.integrableOn_norm_sq ht)
        (Eventually.of_forall fun s ↦ by
          dsimp only; linarith [norm_sq_sumProjCLM_eq n0 n1 (w s),
            sq_nonneg ‖sumInrProjCLM n0 n1 (w s)‖])
    have hi1 : (∫ s in Ioc 0 t, ‖sumInrProjCLM n0 n1 (w s)‖ ^ 2) ≤
        ∫ s in Ioc 0 t, ‖w s‖ ^ 2 :=
      integral_mono_ae ((hw.comp_clm _).integrableOn_norm_sq ht) (hw.integrableOn_norm_sq ht)
        (Eventually.of_forall fun s ↦ by
          dsimp only; linarith [norm_sq_sumProjCLM_eq n0 n1 (w s),
            sq_nonneg ‖sumInlProjCLM n0 n1 (w s)‖])
    have h0' := (hb0 ht ht1 (hw.comp_clm _)).trans
      (mul_le_mul_of_nonneg_left hi0 (sq_nonneg C0))
    have h1' := (hb1 ht ht1 (hw.comp_clm _)).trans
      (mul_le_mul_of_nonneg_left hi1 (sq_nonneg C1))
    have hcross : 0 ≤ 2 * C0 * C1 * ∫ s in Ioc 0 t, ‖w s‖ ^ 2 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  inputMap_weak := fun {w} hw t phi ht ↦ by
    rw [inner_add_left, ch0.inputMap_weak (hw.comp_clm _) t phi ht,
      ch1.inputMap_weak (hw.comp_clm _) t phi ht]
    have hi0 : IntegrableOn
        (fun s ↦ ⟪ch0.inputMap s (fun r ↦ sumInlProjCLM n0 n1 (w r)),
            (semigroup.complexGenerator isComplexLinear).adjoint phi⟫_ℂ +
          ⟪sumInlProjCLM n0 n1 (w s), ch0.controlAdj phi⟫_ℂ) (Ioc 0 t) volume :=
      (integrable_inner_left
        ((((ch0.inputMap_continuousOn (hw.comp_clm _)).mono Icc_subset_Ici_self
          ).integrableOn_compact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self : Ioc (0 : ℝ) t ⊆ Icc 0 t)) _).add
        (integrable_inner_left ((hw.comp_clm _).integrableOn ht) _)
    have hi1 : IntegrableOn
        (fun s ↦ ⟪ch1.inputMap s (fun r ↦ sumInrProjCLM n0 n1 (w r)),
            (semigroup.complexGenerator isComplexLinear).adjoint phi⟫_ℂ +
          ⟪sumInrProjCLM n0 n1 (w s), ch1.controlAdj phi⟫_ℂ) (Ioc 0 t) volume :=
      (integrable_inner_left
        ((((ch1.inputMap_continuousOn (hw.comp_clm _)).mono Icc_subset_Ici_self
          ).integrableOn_compact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self : Ioc (0 : ℝ) t ⊆ Icc 0 t)) _).add
        (integrable_inner_left ((hw.comp_clm _).integrableOn ht) _)
    rw [← integral_add hi0 hi1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only
    have hin : ⟪w s, WithLp.toLp 2 (Sum.elim (ch0.controlAdj phi) (ch1.controlAdj phi))⟫_ℂ =
        ⟪sumInlProjCLM n0 n1 (w s), ch0.controlAdj phi⟫_ℂ +
          ⟪sumInrProjCLM n0 n1 (w s), ch1.controlAdj phi⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
      rfl
    change (⟪ch0.inputMap s (fun r ↦ sumInlProjCLM n0 n1 (w r)),
          (semigroup.complexGenerator isComplexLinear).adjoint phi⟫_ℂ +
        ⟪sumInlProjCLM n0 n1 (w s), ch0.controlAdj phi⟫_ℂ) +
      (⟪ch1.inputMap s (fun r ↦ sumInrProjCLM n0 n1 (w r)),
          (semigroup.complexGenerator isComplexLinear).adjoint phi⟫_ℂ +
        ⟪sumInrProjCLM n0 n1 (w s), ch1.controlAdj phi⟫_ℂ) =
      ⟪ch0.inputMap s (fun r ↦ sumInlProjCLM n0 n1 (w r)) +
          ch1.inputMap s (fun r ↦ sumInrProjCLM n0 n1 (w r)),
          (semigroup.complexGenerator isComplexLinear).adjoint phi⟫_ℂ +
        ⟪w s, WithLp.toLp 2 (Sum.elim (ch0.controlAdj phi) (ch1.controlAdj phi))⟫_ℂ
    rw [hin, inner_add_left]
    ring
  traj_obs_l2 := by
    obtain ⟨C0, hC0_nn, hio0⟩ := ch0.traj_obs_l2
    obtain ⟨C1, hC1_nn, hio1⟩ := ch1.traj_obs_l2
    refine ⟨Real.sqrt 2 * (C0 + C1), by positivity, fun {w} hw ↦ ?_⟩
    obtain ⟨y0, hy0_l2, hy0_ae, hy0_b⟩ := hio0 (hw.comp_clm (sumInlProjCLM n0 n1))
    obtain ⟨y1, hy1_l2, hy1_ae, hy1_b⟩ := hio1 (hw.comp_clm (sumInrProjCLM n0 n1))
    refine ⟨fun t ↦ y0 t + y1 t, hy0_l2.add hy1_l2, ?_, ?_⟩
    · filter_upwards [hy0_ae, hy1_ae] with t ⟨hx0, hy0t⟩ ⟨hx1, hy1t⟩
      refine ⟨obsLambda.domain.add_mem hx0 hx1, ?_⟩
      have hsub : (⟨ch0.inputMap t (fun s ↦ sumInlProjCLM n0 n1 (w s)) +
          ch1.inputMap t (fun s ↦ sumInrProjCLM n0 n1 (w s)),
          obsLambda.domain.add_mem hx0 hx1⟩ : obsLambda.domain) =
          ⟨_, hx0⟩ + ⟨_, hx1⟩ := Subtype.ext rfl
      rw [hy0t, hy1t, hsub, obsLambda.map_add]
      change _ = _ + (ch0.feedthrough (sumInlProjCLM n0 n1 (w t)) +
        ch1.feedthrough (sumInrProjCLM n0 n1 (w t)))
      abel
    · have hsq_c : (Real.sqrt 2 * (C0 + C1)) ^ 2 = 2 * (C0 + C1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [hsq_c]
      have hsum_le : (∫ t in Ioc 0 1, ‖y0 t + y1 t‖ ^ 2) ≤
          2 * (∫ t in Ioc 0 1, ‖y0 t‖ ^ 2) + 2 * (∫ t in Ioc 0 1, ‖y1 t‖ ^ 2) := by
        have hdom := ((hy0_l2.2 1 zero_lt_one).const_mul 2).add
          ((hy1_l2.2 1 zero_lt_one).const_mul 2)
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hy0_l2.2 1 zero_lt_one).const_mul 2)
            ((hy1_l2.2 1 zero_lt_one).const_mul 2)]
        refine integral_mono_ae ((hy0_l2.add hy1_l2).2 1 zero_lt_one) hdom ?_
        filter_upwards with t
        have htri := norm_add_le (y0 t) (y1 t)
        nlinarith [norm_nonneg (y0 t + y1 t), norm_nonneg (y0 t), norm_nonneg (y1 t),
          sq_nonneg (‖y0 t‖ - ‖y1 t‖)]
      have hi0 : (∫ s in Ioc 0 1, ‖sumInlProjCLM n0 n1 (w s)‖ ^ 2) ≤
          ∫ s in Ioc 0 1, ‖w s‖ ^ 2 :=
        integral_mono_ae ((hw.comp_clm _).integrableOn_norm_sq zero_le_one)
          (hw.integrableOn_norm_sq zero_le_one)
          (Eventually.of_forall fun s ↦ by
            dsimp only; linarith [norm_sq_sumProjCLM_eq n0 n1 (w s),
              sq_nonneg ‖sumInrProjCLM n0 n1 (w s)‖])
      have hi1 : (∫ s in Ioc 0 1, ‖sumInrProjCLM n0 n1 (w s)‖ ^ 2) ≤
          ∫ s in Ioc 0 1, ‖w s‖ ^ 2 :=
        integral_mono_ae ((hw.comp_clm _).integrableOn_norm_sq zero_le_one)
          (hw.integrableOn_norm_sq zero_le_one)
          (Eventually.of_forall fun s ↦ by
            dsimp only; linarith [norm_sq_sumProjCLM_eq n0 n1 (w s),
              sq_nonneg ‖sumInlProjCLM n0 n1 (w s)‖])
      have hb0' := hy0_b.trans (mul_le_mul_of_nonneg_left hi0 (sq_nonneg C0))
      have hb1' := hy1_b.trans (mul_le_mul_of_nonneg_left hi1 (sq_nonneg C1))
      have hcross : 0 ≤ 2 * C0 * C1 * ∫ s in Ioc 0 1, ‖w s‖ ^ 2 :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
      linarith

/-! ### 5. Constructive `RegularLinearSystem` and `PlantWithDisturbance` for 1D Heat Equation -/

/-- Constructive instantiation of the 1D Neumann heat equation on $(a, b)$ (`a < b`,
`lines 763–771, 799–800`) as a `RegularLinearSystem` on $X = \ell^2(\mathbb{N}; \mathbb{C})$. -/
@[expose] def heatRegularSystem1D (a b : ℝ) (hab : a < b) (ba bb ca cb : ℝ) :
    RegularLinearSystem HeatState1D (EuclideanSpace ℂ (Fin 1)) (EuclideanSpace ℂ (Fin 1)) where
  semigroup := heatSemigroup1D a b
  isComplexLinear := heatSemigroup1D_isComplexLinear a b
  controlAdj :=
    (heatControlAdj1D a b hab ba bb).comp
      (LinearEquiv.ofEq
        ((heatSemigroup1D a b).complexGenerator
          (heatSemigroup1D_isComplexLinear a b)).adjoint.domain
        (heatGenerator1D a b).adjoint.domain
        (congrArg (fun T ↦ T.adjoint.domain)
          (heatSemigroup1D_complexGenerator_eq a b))).toLinearMap
  controlAdj_bound := by
    intro lambda hlambda
    rw [heatSemigroup1D_complexGenerator_eq a b] at hlambda
    let w_lam : HeatState1D :=
      ⟨fun k ↦ (neumannControlWeight a b ba bb k : ℂ) *
        (lambda + (neumannMultiplier a b k : ℂ))⁻¹,
        mul_weight_memℓp (abs_neumannControlWeight_le hab ba bb)
          (memℓp_inv_add_sq_bound (pi_div_len_sq_pos hab)
            (fun k _ ↦ neumannMultiplier_sq_bound k) lambda)⟩
    refine ⟨‖w_lam‖, norm_nonneg _, fun u phi ↦ ?_⟩
    have hphiA : (phi : HeatState1D) ∈ (heatGenerator1D a b).adjoint.domain :=
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ (phi : HeatState1D) ∈ T.adjoint.domain)
        (heatSemigroup1D_complexGenerator_eq a b)).mp phi.property
    let phiA : (heatGenerator1D a b).adjoint.domain := ⟨(phi : HeatState1D), hphiA⟩
    let psi : HeatState1D :=
      starRingEnd ℂ lambda • (phi : HeatState1D) - (heatGenerator1D a b).adjoint phiA
    have hpsi_coord (k : ℕ) :
        psi k = (starRingEnd ℂ lambda + (neumannMultiplier a b k : ℂ)) * (phi : HeatState1D) k := by
      simp only [psi, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        heatGenerator1D_adjoint_apply]; ring
    have hinner_w : ⟪w_lam, psi⟫_ℂ =
        ∑' k : ℕ, (neumannControlWeight a b ba bb k : ℂ) * (phi : HeatState1D) k := by
      rw [lp.inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
      rw [hpsi_coord k]
      dsimp only [w_lam]
      simp only [RCLike.inner_apply, map_mul, map_add, map_inv₀, Complex.conj_ofReal]
      have hden := neumann_resolvent_conj_den_ne_zero hlambda k
      calc ((starRingEnd ℂ) lambda + (neumannMultiplier a b k : ℂ)) * (phi : HeatState1D) k *
            ((neumannControlWeight a b ba bb k : ℂ) *
              ((starRingEnd ℂ) lambda + (neumannMultiplier a b k : ℂ))⁻¹)
          = (phi : HeatState1D) k * (neumannControlWeight a b ba bb k : ℂ) *
              (((starRingEnd ℂ) lambda + (neumannMultiplier a b k : ℂ)) *
                ((starRingEnd ℂ) lambda + (neumannMultiplier a b k : ℂ))⁻¹) := by ring
        _ = (phi : HeatState1D) k * (neumannControlWeight a b ba bb k : ℂ) := by
              rw [mul_inv_cancel₀ hden, mul_one]
        _ = (neumannControlWeight a b ba bb k : ℂ) * (phi : HeatState1D) k := by ring
    have hadjEq : ((heatSemigroup1D a b).complexGenerator
        (heatSemigroup1D_isComplexLinear a b)).adjoint = (heatGenerator1D a b).adjoint := by
      rw [heatSemigroup1D_complexGenerator_eq]
    have hgen_eq : starRingEnd ℂ lambda • (phi : HeatState1D) -
        ((heatSemigroup1D a b).complexGenerator (heatSemigroup1D_isComplexLinear a b)).adjoint phi =
        psi := by
      dsimp [psi]; congr 1
      exact linearPMap_apply_eq hadjEq phi phiA rfl
    rw [hgen_eq]
    have hinner_u : ‖⟪u, heatControlAdj1D a b hab ba bb phiA⟫_ℂ‖ ≤ ‖u‖ * ‖⟪w_lam, psi⟫_ℂ‖ := by
      rw [PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      simp only [heatControlAdj1D_apply_zero, hinner_w, RCLike.inner_apply, norm_mul,
        RCLike.norm_conj]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le u 0) (norm_nonneg _)
    exact hinner_u.trans (by
      rw [mul_comm ‖w_lam‖ ‖u‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm w_lam psi) (norm_nonneg _))
  obsLambda := heatObsLambda1D a b hab ca cb
  domain_le_obsLambda := fun x hx ↦ by
    rw [heatSemigroup1D_complexGenerator_eq a b] at hx
    exact summable_of_mem_heatGenerator1D_domain hab hx
  feedthrough := 0
  controlChannel := heatBoundaryChannel1D a b hab ba bb ca cb
  controlChannel_adj_eq := LinearMap.ext fun phi ↦ by
    ext i; fin_cases i
    change (heatBoundaryChannel1D a b hab ba bb ca cb).controlAdj phi 0 =
      heatControlAdj1D a b hab ba bb _ 0
    rw [heatControlAdj1D_apply_zero]
    exact lpWeightControlAdj_apply_zero _ _ _ _ _ phi
  controlChannel_feedthrough_eq := rfl
  unforced_obs_l2 :=
    lpDiag_unforced_obs_l2 (neumannMultiplier a b) (pi_div_len_sq_pos hab)
      (fun k _ ↦ neumannMultiplier_sq_bound k) (dirichletObsWeight a b ca cb)
      (by have hlen := sub_pos.mpr hab; positivity) (abs_dirichletObsWeight_le hab ca cb)
  stateInput_obs_l2 :=
    lpDiag_stateInput_obs_l2 (neumannMultiplier a b) (pi_div_len_sq_pos hab)
      (fun k _ ↦ neumannMultiplier_sq_bound k) (dirichletObsWeight a b ca cb)
      (by have hlen := sub_pos.mpr hab; positivity) (abs_dirichletObsWeight_le hab ca cb)
  transferOp := by
    classical
    exact fun lambda ↦
      if lambda ∈ LinearPMap.resolventSet (heatGenerator1D a b) then
        (∑' k : ℕ, (dirichletObsWeight a b ca cb k : ℂ) *
          ((neumannControlWeight a b ba bb k : ℂ) *
            (lambda + (neumannMultiplier a b k : ℂ))⁻¹)) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
      else 0
  transferOp_spec := by
    classical
    intro lambda hlambda u x_lam hweak
    rw [heatSemigroup1D_complexGenerator_eq a b] at hlambda
    have hcoord (k : ℕ) :
        x_lam k = (neumannControlWeight a b ba bb k : ℂ) *
          (lambda + (neumannMultiplier a b k : ℂ))⁻¹ * u 0 := by
      have hk := heatWeakAdjoint_basis_coord hab hweak k
      have hden := neumann_resolvent_den_ne_zero hlambda k
      calc (x_lam k : ℂ)
          = (lambda + (neumannMultiplier a b k : ℂ))⁻¹ *
              ((lambda + (neumannMultiplier a b k : ℂ)) * x_lam k) :=
            (inv_mul_cancel_left₀ hden _).symm
        _ = (lambda + (neumannMultiplier a b k : ℂ))⁻¹ *
              ((neumannControlWeight a b ba bb k : ℂ) * u 0) := by rw [hk]
        _ = (neumannControlWeight a b ba bb k : ℂ) *
              (lambda + (neumannMultiplier a b k : ℂ))⁻¹ * u 0 := by ring
    have hmem_obs : x_lam ∈ (heatObsLambda1D a b hab ca cb).domain := by
      have hs := summable_weight_mul_inv_add_sq_bound (pi_div_len_sq_pos hab)
        (fun k _ ↦ neumannMultiplier_sq_bound k) lambda
        (neumannControlWeight a b ba bb) (abs_neumannControlWeight_le hab ba bb)
      have heq : (fun k : ℕ ↦ x_lam k) = fun k : ℕ ↦ u 0 *
          ((neumannControlWeight a b ba bb k : ℂ) *
            (lambda + (neumannMultiplier a b k : ℂ))⁻¹) :=
        funext fun k ↦ by rw [hcoord k]; ring
      change Summable fun k : ℕ ↦ x_lam k
      rw [heq]; exact hs.mul_left (u 0)
    refine ⟨hmem_obs, ?_⟩
    simp only [hlambda, ↓reduceIte, smul_apply, ContinuousLinearMap.id_apply, zero_apply, add_zero]
    ext i; fin_cases i
    change ((∑' k : ℕ, (dirichletObsWeight a b ca cb k : ℂ) *
      ((neumannControlWeight a b ba bb k : ℂ) *
        (lambda + (neumannMultiplier a b k : ℂ))⁻¹)) * u 0) =
      heatObsLambda1D a b hab ca cb ⟨x_lam, hmem_obs⟩ 0
    rw [heatObsLambda1D_apply_zero, mul_comm, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [hcoord k]; ring
  obsResolvent := by
    classical
    exact fun lambda ↦
      if lambda ∈ LinearPMap.resolventSet (heatGenerator1D a b) then
        let g_lam : HeatState1D :=
          ⟨fun k ↦ (dirichletObsWeight a b ca cb k : ℂ) *
            (starRingEnd ℂ lambda + (neumannMultiplier a b k : ℂ))⁻¹,
            mul_weight_memℓp (abs_dirichletObsWeight_le hab ca cb)
              (memℓp_inv_add_sq_bound (pi_div_len_sq_pos hab)
                (fun k _ ↦ neumannMultiplier_sq_bound k) (starRingEnd ℂ lambda))⟩
        (innerSL ℂ g_lam).smulRight scalarOne
      else 0
  obsResolvent_spec := by
    classical
    intro lambda hlambda x
    have hlambda' : lambda ∈ LinearPMap.resolventSet (heatGenerator1D a b) := by
      rwa [heatSemigroup1D_complexGenerator_eq a b] at hlambda
    simp only [hlambda', ↓reduceIte, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    ext i; fin_cases i
    change (inner ℂ (⟨fun k ↦ (dirichletObsWeight a b ca cb k : ℂ) *
        (starRingEnd ℂ lambda + (neumannMultiplier a b k : ℂ))⁻¹, _⟩ : HeatState1D) x •
        scalarOne) 0 =
      heatObsLambda1D a b hab ca cb _ 0
    rw [heatObsLambda1D_apply_zero, PiLp.smul_apply, scalarOne_apply, smul_eq_mul, mul_one,
      lp.inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
    have hres_k : LinearPMap.resolvent
        ((heatSemigroup1D a b).complexGenerator (heatSemigroup1D_isComplexLinear a b))
        lambda x k = (lambda + (neumannMultiplier a b k : ℂ))⁻¹ * x k := by
      rw [congrArg (fun R : HeatState1D →L[ℂ] HeatState1D ↦ R x k)
        (congrArg (fun T ↦ LinearPMap.resolvent T lambda)
          (heatSemigroup1D_complexGenerator_eq a b))]
      exact lpDiagGenerator_resolvent_apply (neumannMultiplier a b) hlambda' x k
    rw [hres_k]
    simp only [RCLike.inner_apply, map_mul, map_inv₀, map_add, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  obsLambda_tendsto := fun x ↦ by
    classical
    have hlim := (lpDiag_obsLambda_tendsto_scalar (neumannMultiplier a b)
      (dirichletObsWeight a b ca cb) (by have hlen := sub_pos.mpr hab; positivity)
      (abs_dirichletObsWeight_le hab ca cb) x.property).smul_const scalarOne
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr_res : (r : ℂ) ∈ LinearPMap.resolventSet (heatGenerator1D a b) :=
      mem_resolventSet_lpDiagGenerator_of_one_le (neumannMultiplier a b) hr1
    simp only [hr_res, ↓reduceIte, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    congr 1
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [RCLike.inner_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      map_add, Complex.conj_ofReal]
    ring
  transferOp_tendsto := fun u ↦ by
    classical
    have hlim := (lpDiag_transferOp_tendsto_scalar (neumannMultiplier a b) (pi_div_len_sq_pos hab)
      (fun k _ ↦ neumannMultiplier_sq_bound k)
      (dirichletObsWeight a b ca cb) (by have hlen := sub_pos.mpr hab; positivity)
      (abs_dirichletObsWeight_le hab ca cb)
      (neumannControlWeight a b ba bb) (by have hlen := sub_pos.mpr hab; positivity)
      (abs_neumannControlWeight_le hab ba bb)).smul_const u
    rw [zero_smul] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr_res : (r : ℂ) ∈ LinearPMap.resolventSet (heatGenerator1D a b) :=
      mem_resolventSet_lpDiagGenerator_of_one_le (neumannMultiplier a b) hr1
    simp only [hr_res, ↓reduceIte, smul_apply, ContinuousLinearMap.id_apply]
  traj_obs_integral := fun ht hu hf hy hy_ae hX ↦
    lpDiag_traj_obs_integral (neumannMultiplier a b) (pi_div_len_sq_pos hab)
      (fun k _ ↦ neumannMultiplier_sq_bound k) (dirichletObsWeight a b ca cb)
      (by have hlen := sub_pos.mpr hab; positivity) (abs_dirichletObsWeight_le hab ca cb)
      (neumannControlWeight a b ba bb) (by have hlen := sub_pos.mpr hab; positivity)
      (abs_neumannControlWeight_le hab ba bb) ht hu hf hy hy_ae hX

/-- Disturbance channel `[B_{d0}, B_{d1}]` for distributed disturbance `bd0` and `n_d1` Neumann
boundary disturbance channels with endpoint weights `(bd1a j, bd1b j)` (`lines 763–770`). -/
def heatDistChannel1D (a b : ℝ) (hab : a < b) (ba bb ca cb : ℝ) {n_d0 n_d1 : ℕ}
    (bd0 : EuclideanSpace ℂ (Fin n_d0) →L[ℂ] HeatState1D)
    (bd1a bd1b : Fin n_d1 → ℝ) :
    AdmissibleControlOperator (heatSemigroup1D a b) (heatSemigroup1D_isComplexLinear a b)
      (heatObsLambda1D a b hab ca cb) (EuclideanSpace ℂ (Fin n_d0 ⊕ Fin n_d1)) :=
  AdmissibleControlOperator.sumElim
    (AdmissibleControlOperator.ofBounded (heatRegularSystem1D a b hab ba bb ca cb) bd0
      (0 : EuclideanSpace ℂ (Fin n_d0) →L[ℂ] EuclideanSpace ℂ (Fin 1)))
    (AdmissibleControlOperator.piFin fun j ↦
      heatBoundaryChannel1D a b hab (bd1a j) (bd1b j) ca cb)

/-- Controlled 1D Neumann heat plant `(A, [B, B_d], C, [0, 0])` (`lines 763–770`). -/
@[expose] def heatPlant1D (a b : ℝ) (hab : a < b) (ba bb ca cb : ℝ) {n_d0 n_d1 : ℕ}
    (bd0 : EuclideanSpace ℂ (Fin n_d0) →L[ℂ] HeatState1D)
    (bd1a bd1b : Fin n_d1 → ℝ) :
    PlantWithDisturbance HeatState1D (EuclideanSpace ℂ (Fin 1))
      (EuclideanSpace ℂ (Fin n_d0 ⊕ Fin n_d1)) (EuclideanSpace ℂ (Fin 1)) where
  toRegularLinearSystem := heatRegularSystem1D a b hab ba bb ca cb
  distControlAdj := (heatDistChannel1D a b hab ba bb ca cb bd0 bd1a bd1b).controlAdj
  distFeedthrough := 0
  distChannel := heatDistChannel1D a b hab ba bb ca cb bd0 bd1a bd1b
  distChannel_adj_eq := rfl
  distChannel_feedthrough_eq := by
    change (AdmissibleControlOperator.ofBounded (heatRegularSystem1D a b hab ba bb ca cb) bd0
          (0 : EuclideanSpace ℂ (Fin n_d0) →L[ℂ] EuclideanSpace ℂ (Fin 1))).feedthrough.comp
        (sumInlProjCLM n_d0 n_d1) +
      (∑ j : Fin n_d1,
        (heatBoundaryChannel1D a b hab (bd1a j) (bd1b j) ca cb).feedthrough.comp
          (euclideanCoordFin1CLM j)).comp (sumInrProjCLM n_d0 n_d1) = 0
    have h0 : (AdmissibleControlOperator.ofBounded
        (heatRegularSystem1D a b hab ba bb ca cb) bd0
        (0 : EuclideanSpace ℂ (Fin n_d0) →L[ℂ] EuclideanSpace ℂ (Fin 1))).feedthrough = 0 := rfl
    simp only [h0, heatBoundaryChannel1D_feedthrough, ContinuousLinearMap.zero_comp,
      Finset.sum_const_zero, add_zero]

@[simp] theorem heatRegularSystem1D_semigroup (a b : ℝ) (hab : a < b) (ba bb ca cb : ℝ) :
    (heatRegularSystem1D a b hab ba bb ca cb).semigroup = heatSemigroup1D a b := rfl

@[simp] theorem heatRegularSystem1D_controlAdj (a b : ℝ) (hab : a < b) (ba bb ca cb : ℝ) :
    (heatRegularSystem1D a b hab ba bb ca cb).controlAdj =
      (heatControlAdj1D a b hab ba bb).comp
        (LinearEquiv.ofEq
          ((heatSemigroup1D a b).complexGenerator
            (heatSemigroup1D_isComplexLinear a b)).adjoint.domain
          (heatGenerator1D a b).adjoint.domain
          (congrArg (fun T ↦ T.adjoint.domain)
            (heatSemigroup1D_complexGenerator_eq a b))).toLinearMap := rfl

@[simp] theorem heatRegularSystem1D_obsLambda (a b : ℝ) (hab : a < b) (ba bb ca cb : ℝ) :
    (heatRegularSystem1D a b hab ba bb ca cb).obsLambda = heatObsLambda1D a b hab ca cb := rfl

@[simp] theorem heatRegularSystem1D_feedthrough (a b : ℝ) (hab : a < b) (ba bb ca cb : ℝ) :
    (heatRegularSystem1D a b hab ba bb ca cb).feedthrough = 0 := rfl

@[simp] theorem heatPlant1D_toRegularLinearSystem (a b : ℝ) (hab : a < b) (ba bb ca cb : ℝ)
    {n_d0 n_d1 : ℕ} (bd0 : EuclideanSpace ℂ (Fin n_d0) →L[ℂ] HeatState1D)
    (bd1a bd1b : Fin n_d1 → ℝ) :
    (heatPlant1D a b hab ba bb ca cb bd0 bd1a bd1b).toRegularLinearSystem =
      heatRegularSystem1D a b hab ba bb ca cb := rfl

end Papers.arxiv_2203_09871
