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

public import PaperLib.NumericalAnalysis.LinearAlgebra.ButterflyFactorization
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2212_06068.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-!
# Complementary Low-Rank Helmholtz Compression and Butterfly Sandwich Layers

Formalization of Section 2.5 (complementary low-rank oscillatory Helmholtz kernel bounds and
middle-level truncated SVD compression) and Section 3.2 (two-sided butterfly sandwich layers,
nonlinear `SwitchResNet`, and `CompressedBackScatterNet` with coordinate parameter equivalence) of
Borong Zhang, Leonardo Zepeda-Núñez, and Qin Li, *Solving the wide-band inverse scattering problem
via equivariant neural networks* (`arXiv:2212.06068v3`,
`revision_clean.tex`).

## Main declarations

* `Papers.arxiv_2212_06068.helmholtzPhase`,
  `Papers.arxiv_2212_06068.norm_helmholtzKernel_sub_separable_le`,
  `Papers.arxiv_2212_06068.norm_helmholtzKernel_sub_separable_lt_one`,
  `Papers.arxiv_2212_06068.not_exists_quadTaylor_separable_bound`,
  `Papers.arxiv_2212_06068.helmholtzTaylorApprox`,
  `Papers.arxiv_2212_06068.rank_helmholtzTaylorApprox_le`,
  `Papers.arxiv_2212_06068.norm_helmholtzKernel_sub_taylorApprox_le`,
  `Papers.arxiv_2212_06068.midBlockTruncatedSVD`,
  `Papers.arxiv_2212_06068.rank_midBlockTruncatedSVD_le`,
  `Papers.arxiv_2212_06068.frobenius_norm_midBlock_sub_truncatedSVD_sq`
* `Papers.arxiv_2212_06068.uLayer`, `Papers.arxiv_2212_06068.gLayer`,
  `Papers.arxiv_2212_06068.mLayerLinear`, `Papers.arxiv_2212_06068.hLayer`,
  `Papers.arxiv_2212_06068.vLayer`, `Papers.arxiv_2212_06068.gLayerChain`,
  `Papers.arxiv_2212_06068.hLayerChain`,
  `Papers.arxiv_2212_06068.butterflySandwich_eq_conjTranspose_mul_self`,
  `Papers.arxiv_2212_06068.diag_butterflySandwich_eq_implTwo`,
  `Papers.arxiv_2212_06068.diag_butterflySandwich_eq_implOne`
* `Papers.arxiv_2212_06068.SwitchResNetLayer`, `Papers.arxiv_2212_06068.SwitchResNet`,
  `Papers.arxiv_2212_06068.switchResNet_zero_eq_mLayerLinear`,
  `Papers.arxiv_2212_06068.switchResNet_realParamCount`,
  `Papers.arxiv_2212_06068.CompressedBackScatterNet`,
  `Papers.arxiv_2212_06068.CompressedBackScatterNet.eval_zero_resNet_eq_implTwo`,
  `Papers.arxiv_2212_06068.CompressedBackScatterNet.eval_zero_resNet_re_eq_fourTerm`,
  `Papers.arxiv_2212_06068.CompressedBackScatterNet.eval_cyclicShift`,
  `Papers.arxiv_2212_06068.CompressedBackScatterNet.coordEquiv`,
  `Papers.arxiv_2212_06068.CompressedBackScatterNet.paramCount_eq`,
  `Papers.arxiv_2212_06068.compressedBackScatterFlops`

## Source correspondence (`revision_clean.tex`)

* `\label{sec:propertybutterfly}`,
  `\label{eqn:bfappendix}` (lines 420–524, 1173–1184):
  `helmholtzPhase`–`frobenius_norm_midBlock_sub_truncatedSVD_sq`.
* `\label{sec:butterfly}`, `\label{eqn:butterfly_2}` (lines 727–759): `uLayer`–
  `diag_butterflySandwich_eq_implOne`.
* `\label{compressed}` (lines 761–805): `SwitchResNetLayer`–`compressedBackScatterFlops`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2212_06068

/-! ### 1. Complementary Low-Rank Helmholtz Compression -/

section HelmholtzLowRank

/-- Helmholtz back-scattering phase $\phi(\rho, t) = -\rho \cos t$. -/
noncomputable def helmholtzPhase (ρ t : ℝ) : ℝ := -(ρ * Real.cos t)
theorem helmholtzPhase_def (ρ t : ℝ) : helmholtzPhase ρ t = -(ρ * Real.cos t) := by rfl

/-- Local rank-1 separable phase bound for $K^\omega(\rho, t) = e^{-\mathrm{i} \omega \rho \cos t}$
on $[\rho_0 - d_\rho, \rho_0 + d_\rho] \times [t_0 - d_t, t_0 + d_t]$. -/
theorem norm_helmholtzKernel_sub_separable_le {ω ρ₀ t₀ d_rho d_t ρ t : ℝ}
    (hρ : ρ ∈ Set.Icc (ρ₀ - d_rho) (ρ₀ + d_rho)) (ht : t ∈ Set.Icc (t₀ - d_t) (t₀ + d_t)) :
    ‖Complex.exp (-(Complex.I * ((ω * ρ * Real.cos t : ℝ) : ℂ))) -
        Complex.exp (-(Complex.I * ((ω * ρ * Real.cos t₀ : ℝ) : ℂ))) *
          Complex.exp (-(Complex.I * ((ω * ρ₀ * (Real.cos t - Real.cos t₀) : ℝ) : ℂ)))‖ ≤
      |ω| * d_rho * d_t := by
  have hφx : ∀ s ∈ Set.Icc (ρ₀ - d_rho) (ρ₀ + d_rho), ∀ u ∈ Set.Icc (t₀ - d_t) (t₀ + d_t),
      HasDerivWithinAt (fun x ↦ helmholtzPhase x u) (-Real.cos u)
        (Set.Icc (ρ₀ - d_rho) (ρ₀ + d_rho)) s := fun s _ u _ ↦ by
    have hd : HasDerivAt (fun x ↦ -(x * Real.cos u)) (-(1 * Real.cos u)) s :=
      ((hasDerivAt_id s).mul_const (Real.cos u)).fun_neg
    rw [one_mul] at hd; simpa only [helmholtzPhase_def] using hd.hasDerivWithinAt
  have hφxy : ∀ s ∈ Set.Icc (ρ₀ - d_rho) (ρ₀ + d_rho), ∀ u ∈ Set.Icc (t₀ - d_t) (t₀ + d_t),
      HasDerivWithinAt (fun v ↦ -Real.cos v) (Real.sin u)
        (Set.Icc (t₀ - d_t) (t₀ + d_t)) u := fun _ _ u _ ↦ by
    have hd := (Real.hasDerivAt_cos u).fun_neg; rw [neg_neg] at hd; exact hd.hasDerivWithinAt
  have hmain := Matrix.norm_cexp_sub_separable_le (ω := ω) hρ ht hφx hφxy
    (fun _ _ u _ ↦ Real.abs_sin_le_one u)
  rw [Matrix.phaseSliceLeft_apply, Matrix.phaseSliceRight_apply, helmholtzPhase_def,
    helmholtzPhase_def, helmholtzPhase_def, helmholtzPhase_def] at hmain
  have h1 : Complex.I * (ω : ℂ) * (-(ρ * Real.cos t) : ℝ) =
      -(Complex.I * ((ω * ρ * Real.cos t : ℝ) : ℂ)) := by push_cast; ring
  have h2 : Complex.I * (ω : ℂ) * (-(ρ * Real.cos t₀) : ℝ) =
      -(Complex.I * ((ω * ρ * Real.cos t₀ : ℝ) : ℂ)) := by push_cast; ring
  have h3 : Complex.I * (ω : ℂ) * ((-(ρ₀ * Real.cos t) - -(ρ₀ * Real.cos t₀) : ℝ) : ℂ) =
      -(Complex.I * ((ω * ρ₀ * (Real.cos t - Real.cos t₀) : ℝ) : ℂ)) := by push_cast; ring
  rw [h1, h2, h3, mul_one] at hmain; exact hmain

/-- Sub-wavelength box corollary: when $0 < |\omega|$ and
$d_\rho d_t < |\omega|^{-1}$, the local rank-1 separable phase error is strictly less than $1$. -/
theorem norm_helmholtzKernel_sub_separable_lt_one {ω ρ₀ t₀ d_rho d_t ρ t : ℝ}
    (hω : 0 < |ω|) (hρ : ρ ∈ Set.Icc (ρ₀ - d_rho) (ρ₀ + d_rho))
    (ht : t ∈ Set.Icc (t₀ - d_t) (t₀ + d_t)) (hbox : d_rho * d_t < |ω|⁻¹) :
    ‖Complex.exp (-(Complex.I * ((ω * ρ * Real.cos t : ℝ) : ℂ))) -
        Complex.exp (-(Complex.I * ((ω * ρ * Real.cos t₀ : ℝ) : ℂ))) *
          Complex.exp
            (-(Complex.I * ((ω * ρ₀ * (Real.cos t - Real.cos t₀) : ℝ) : ℂ)))‖ < 1 :=
  (norm_helmholtzKernel_sub_separable_le hρ ht).trans_lt <| by
    rw [mul_assoc, ← lt_div_iff₀' hω, one_div]; exact hbox

/-- Compiled-source discrepancy witness for lines 427–438: at
$(\rho_0, t_0) = (1, 0)$, neither the paper's unmixed quadratic expansion $\psi(\rho) + \xi(t) =
-\rho + t^2$ nor the $1/2$-corrected quadratic Taylor sum $-\rho + t^2 / 2$ admits a uniform
$C d_\rho d_t$ remainder bound across complementary boxes $|\rho - 1| < d_\rho$, $|t| < d_t$. -/
theorem not_exists_quadTaylor_separable_bound :
    (¬ ∃ C : ℝ, ∀ d_rho > 0, ∀ d_t > 0, ∀ ρ t : ℝ,
        |ρ - 1| < d_rho → |t| < d_t → |helmholtzPhase ρ t - (-ρ + t ^ 2)| ≤ C * d_rho * d_t) ∧
      (¬ ∃ C : ℝ, ∀ d_rho > 0, ∀ d_t > 0, ∀ ρ t : ℝ,
        |ρ - 1| < d_rho → |t| < d_t →
          |helmholtzPhase ρ t - (-ρ + t ^ 2 / 2)| ≤ C * d_rho * d_t) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have ht_lt : |2 * Real.pi| < 3 * Real.pi := by rw [abs_of_pos (by positivity)]; linarith
  have hphase : helmholtzPhase 1 (2 * Real.pi) = -1 := by
    rw [helmholtzPhase_def, Real.cos_two_pi, mul_one]
  constructor
  · rintro ⟨C, hC⟩
    let M : ℝ := max C 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right C 1)
    let d_rho : ℝ := Real.pi / (3 * M)
    have hd_pos : 0 < d_rho := by positivity
    have hle := hC d_rho hd_pos (3 * Real.pi) (by positivity) 1 (2 * Real.pi) (by simp [hd_pos])
      ht_lt
    have hrhs : C * d_rho * (3 * Real.pi) ≤ Real.pi ^ 2 := by
      have hCM : C * d_rho * (3 * Real.pi) ≤ M * d_rho * (3 * Real.pi) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1) hd_pos.le)
          (by positivity)
      have heq : M * d_rho * (3 * Real.pi) = Real.pi ^ 2 := by
        dsimp only [d_rho]; field_simp [hM_pos.ne']
      linarith
    have hlhs : |helmholtzPhase 1 (2 * Real.pi) - (-1 + (2 * Real.pi) ^ 2)| = 4 * Real.pi ^ 2 := by
      rw [hphase, show -1 - (-1 + (2 * Real.pi) ^ 2) = -(4 * Real.pi ^ 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
    nlinarith [sq_pos_of_pos hpi_pos]
  · rintro ⟨C, hC⟩
    let M : ℝ := max C 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right C 1)
    let d_rho : ℝ := Real.pi / (3 * M)
    have hd_pos : 0 < d_rho := by positivity
    have hle := hC d_rho hd_pos (3 * Real.pi) (by positivity) 1 (2 * Real.pi) (by simp [hd_pos])
      ht_lt
    have hrhs : C * d_rho * (3 * Real.pi) ≤ Real.pi ^ 2 := by
      have hCM : C * d_rho * (3 * Real.pi) ≤ M * d_rho * (3 * Real.pi) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1) hd_pos.le)
          (by positivity)
      have heq : M * d_rho * (3 * Real.pi) = Real.pi ^ 2 := by
        dsimp only [d_rho]; field_simp [hM_pos.ne']
      linarith
    have hlhs : |helmholtzPhase 1 (2 * Real.pi) - (-1 + (2 * Real.pi) ^ 2 / 2)| =
        2 * Real.pi ^ 2 := by
      rw [hphase, show -1 - (-1 + (2 * Real.pi) ^ 2 / 2) = -(2 * Real.pi ^ 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
    nlinarith [sq_pos_of_pos hpi_pos]

/-- Rank-`r` Taylor-separated matrix approximation to `helmholtzKernel ω ρ t` anchored at
`(t₀, ρ₀)`. -/
noncomputable def helmholtzTaylorApprox {n_sc n_rho : ℕ} (ω t₀ ρ₀ : ℝ) (r : ℕ)
    (ρ : Fin n_rho → ℝ) (t : Fin n_sc → ℝ) : Matrix (Fin n_sc) (Fin n_rho) ℂ :=
  Matrix.separablePhaseApprox ω t₀ ρ₀ (fun u ↦ -Real.cos u) id r t ρ
theorem helmholtzTaylorApprox_def {n_sc n_rho : ℕ} (ω t₀ ρ₀ : ℝ) (r : ℕ)
    (ρ : Fin n_rho → ℝ) (t : Fin n_sc → ℝ) : helmholtzTaylorApprox ω t₀ ρ₀ r ρ t =
      Matrix.separablePhaseApprox ω t₀ ρ₀ (fun u ↦ -Real.cos u) id r t ρ := by rfl

/-- The `r`-term Taylor-butterfly approximation `helmholtzTaylorApprox` has rank at most `r`. -/
theorem rank_helmholtzTaylorApprox_le {n_sc n_rho : ℕ} (ω t₀ ρ₀ : ℝ) (r : ℕ)
    (ρ : Fin n_rho → ℝ) (t : Fin n_sc → ℝ) :
    (helmholtzTaylorApprox ω t₀ ρ₀ r ρ t).rank ≤ r := by
  rw [helmholtzTaylorApprox_def]
  exact Matrix.rank_separablePhaseApprox_le ω t₀ ρ₀ (fun u ↦ -Real.cos u) id r t ρ

/-- Entrywise Taylor-butterfly approximation bound for `helmholtzKernel` on angular-radial boxes
$|t_m - t_0| \le d_t$, $|\rho_n - \rho_0| \le d_\rho$. -/
theorem norm_helmholtzKernel_sub_taylorApprox_le {n_sc n_rho : ℕ} (ω t₀ ρ₀ : ℝ) (r : ℕ)
    (ρ : Fin n_rho → ℝ) (t : Fin n_sc → ℝ) {d_t d_rho : ℝ}
    (ht : ∀ m, |t m - t₀| ≤ d_t) (hρ : ∀ n, |ρ n - ρ₀| ≤ d_rho) (m : Fin n_sc) (n : Fin n_rho) :
    ‖helmholtzKernel ω ρ t m n - helmholtzTaylorApprox ω t₀ ρ₀ r ρ t m n‖ ≤
      (|ω| * d_t * d_rho) ^ r / (r.factorial : ℝ) * Real.exp (|ω| * d_t * d_rho) := by
  have ha : ∀ i, |-Real.cos (t i) - -Real.cos t₀| ≤ d_t := fun i ↦ by
    rw [show -Real.cos (t i) - -Real.cos t₀ = -(Real.cos (t i) - Real.cos t₀) by ring, abs_neg]
    exact (Real.abs_cos_sub_cos_le (t i) t₀).trans (ht i)
  have hkern : helmholtzKernel ω ρ t m n =
      Complex.exp (Complex.I * (ω : ℂ) * ((-Real.cos (t m) : ℝ) * (id (ρ n) : ℝ))) := by
    rw [helmholtzKernel_apply]; congr 1; simp only [id_eq]; push_cast; ring
  rw [hkern, helmholtzTaylorApprox_def]
  exact Matrix.norm_cexp_sub_separablePhaseApprox_le ω t₀ ρ₀ (fun u ↦ -Real.cos u) id r t ρ
    ha hρ m n

/-- Stage-1 middle-level rank-`r` truncated SVD compression. -/
noncomputable def midBlockTruncatedSVD {k s : ℕ}
    (K : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) (r : ℕ)
    (i j : Fin (2 ^ k)) : Matrix (Fin (2 ^ k * s)) (Fin (2 ^ k * s)) ℂ :=
  (Matrix.midBlock K i j).truncatedSVD r
theorem midBlockTruncatedSVD_def {k s : ℕ}
    (K : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) (r : ℕ) (i j : Fin (2 ^ k)) :
    midBlockTruncatedSVD K r i j = (Matrix.midBlock K i j).truncatedSVD r := by rfl

/-- Every middle-level truncated SVD block `midBlockTruncatedSVD K r i j` has rank at most `r`. -/
theorem rank_midBlockTruncatedSVD_le {k s : ℕ}
    (K : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) (r : ℕ) (i j : Fin (2 ^ k)) :
    (midBlockTruncatedSVD K r i j).rank ≤ r := by
  rw [midBlockTruncatedSVD_def]; exact (Matrix.midBlock K i j).rank_truncatedSVD_le r

open scoped Matrix.Norms.Frobenius in
/-- Exact Mirsky–Eckart–Young squared Frobenius tail error of middle-level SVD compression. -/
theorem frobenius_norm_midBlock_sub_truncatedSVD_sq {k s : ℕ}
    (K : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) (r : ℕ) (i j : Fin (2 ^ k)) :
    ‖Matrix.midBlock K i j - midBlockTruncatedSVD K r i j‖ ^ 2 =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin (min (Fintype.card (Fin (2 ^ k * s)))
          (Fintype.card (Fin (2 ^ k * s)))) ↦ r ≤ (idx : ℕ)),
        ((Matrix.toEuclideanLin (Matrix.midBlock K i j)).singularValues idx) ^ 2 := by
  rw [midBlockTruncatedSVD_def]; exact (Matrix.midBlock K i j).frobenius_norm_sub_truncatedSVD_sq r

end HelmholtzLowRank

/-! ### 2. Two-Sided Butterfly Sandwich Layers & Exact Factorization -/

section ButterflySandwich

/-- Innermost leaf sandwich layer $X \mapsto (U^L)^{\mathrm{H}} X U^L$. -/
def uLayer {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r)
    (X : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ :=
  (Matrix.blockDiagonalFin F.leafLeft)ᴴ * X * Matrix.blockDiagonalFin F.leafLeft
theorem uLayer_def {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r)
    (X : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) : uLayer F X =
      (Matrix.blockDiagonalFin F.leafLeft)ᴴ * X * Matrix.blockDiagonalFin F.leafLeft := by rfl

/-- Left transfer sandwich layer $X \mapsto (G^{k + t})^{\mathrm{H}} X G^{k + t}$. -/
def gLayer {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r) (t : Fin k)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ :=
  (F.transferLeftMat t)ᴴ * X * F.transferLeftMat t
theorem gLayer_def {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r) (t : Fin k)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    gLayer F t X = (F.transferLeftMat t)ᴴ * X * F.transferLeftMat t := by rfl

/-- Middle linear switch sandwich layer $X \mapsto (M^k)^{\mathrm{H}} X M^k$. -/
def mLayerLinear {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ := F.switchMatᴴ * X * F.switchMat
theorem mLayerLinear_def {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    mLayerLinear F X = F.switchMatᴴ * X * F.switchMat := by rfl

/-- Right transfer sandwich layer $X \mapsto H^{k + t} X (H^{k + t})^{\mathrm{H}}$. -/
def hLayer {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r) (t : Fin k)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ :=
  F.transferRightMat t * X * (F.transferRightMat t)ᴴ
theorem hLayer_def {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r) (t : Fin k)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    hLayer F t X = F.transferRightMat t * X * (F.transferRightMat t)ᴴ := by rfl

/-- Outermost leaf sandwich layer $X \mapsto V^L X (V^L)^{\mathrm{H}}$. -/
def vLayer {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ :=
  Matrix.blockDiagonalFin F.leafRight * X * (Matrix.blockDiagonalFin F.leafRight)ᴴ
theorem vLayer_def {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) : vLayer F X =
      Matrix.blockDiagonalFin F.leafRight * X * (Matrix.blockDiagonalFin F.leafRight)ᴴ := by rfl

/-- Downward cascade of `gLayer` from level `k - 1` down to `t`. -/
def gLayerChain {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r) :
    (t : ℕ) → t ≤ k → Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ →
      Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ
  | t, _, X => if hlt : t < k then gLayer F ⟨t, hlt⟩ (gLayerChain F (t + 1) hlt X) else X
termination_by t _ _ => k - t
@[simp] theorem gLayerChain_self {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    gLayerChain F k le_rfl X = X := by rw [gLayerChain, dite_eq_right (lt_irrefl k)]
theorem gLayerChain_step {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r) (t : Fin k)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    gLayerChain F t.1 t.2.le X = gLayer F t (gLayerChain F (t.1 + 1) t.2 X) := by
  conv_lhs => rw [gLayerChain, dite_eq_left t.2]

/-- Upward cascade of `hLayer` from `t` up to `k - 1` followed by `vLayer`. -/
def hLayerChain {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r) :
    (t : ℕ) → t ≤ k → Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ →
      Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ
  | t, _, X => if hlt : t < k then hLayerChain F (t + 1) hlt (hLayer F ⟨t, hlt⟩ X) else vLayer F X
termination_by t _ _ => k - t
@[simp] theorem hLayerChain_self {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    hLayerChain F k le_rfl X = vLayer F X := by rw [hLayerChain, dite_eq_right (lt_irrefl k)]
theorem hLayerChain_step {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r) (t : Fin k)
    (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    hLayerChain F t.1 t.2.le X = hLayerChain F (t.1 + 1) t.2 (hLayer F t X) := by
  conv_lhs => rw [hLayerChain, dite_eq_left t.2]

/-- Telescoping identity `gLayerChain F t ht (uLayer F X) = (U^{k + t})ᴴ * X * U^{k + t}`. -/
theorem gLayerChain_uLayer_eq {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r) (t : ℕ)
    (ht : t ≤ k) (X : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    gLayerChain F t ht (uLayer F X) = (F.leftFactorAt ⟨t, Nat.lt_succ_of_le ht⟩)ᴴ * X *
      F.leftFactorAt ⟨t, Nat.lt_succ_of_le ht⟩ := by
  generalize hm : k - t = m; induction m generalizing t with
  | zero =>
    have htk : t = k := by omega
    subst t; rw [gLayerChain_self, uLayer_def,
      show (⟨k, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = Fin.last k from Fin.ext rfl,
      F.leftFactorAt_last]
  | succ m ih =>
    have hlt : t < k := by omega
    let tf : Fin k := ⟨t, hlt⟩
    rw [show gLayerChain F t ht (uLayer F X) = gLayerChain F tf.1 tf.2.le (uLayer F X) from rfl,
      gLayerChain_step F tf, ih (t + 1) hlt (by omega), gLayer_def,
      show (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = tf.castSucc from Fin.ext rfl,
      F.leftFactorAt_eq_succ_mul tf,
      show tf.succ = ⟨t + 1, Nat.lt_succ_of_le hlt⟩ from Fin.ext rfl, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Telescoping identity `hLayerChain F t ht Y = V^{k + t} * Y * (V^{k + t})ᴴ`. -/
theorem hLayerChain_eq {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r) (t : ℕ) (ht : t ≤ k)
    (Y : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    hLayerChain F t ht Y = F.rightFactorAt ⟨t, Nat.lt_succ_of_le ht⟩ * Y *
      (F.rightFactorAt ⟨t, Nat.lt_succ_of_le ht⟩)ᴴ := by
  generalize hm : k - t = m; induction m generalizing t Y with
  | zero =>
    have htk : t = k := by omega
    subst t; rw [hLayerChain_self, vLayer_def,
      show (⟨k, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = Fin.last k from Fin.ext rfl,
      F.rightFactorAt_last]
  | succ m ih =>
    have hlt : t < k := by omega
    let tf : Fin k := ⟨t, hlt⟩
    rw [show hLayerChain F t ht Y = hLayerChain F tf.1 tf.2.le Y from rfl,
      hLayerChain_step F tf, ih (t + 1) hlt (hLayer F tf Y) (by omega), hLayer_def,
      show (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = tf.castSucc from Fin.ext rfl,
      F.rightFactorAt_eq_succ_mul tf,
      show tf.succ = ⟨t + 1, Nat.lt_succ_of_le hlt⟩ from Fin.ext rfl, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- **Exact two-sided butterfly sandwich identity**: composing
`uLayer`, `gLayerChain`, `mLayerLinear`, and `hLayerChain` yields `F.toMatrixᴴ * Λ * F.toMatrix`. -/
theorem butterflySandwich_eq_conjTranspose_mul_self {k s r : ℕ}
    (F : Matrix.ButterflyFactors ℂ k s r)
    (Λ : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    hLayerChain F 0 (Nat.zero_le k)
      (mLayerLinear F (gLayerChain F 0 (Nat.zero_le k) (uLayer F Λ))) =
      F.toMatrixᴴ * Λ * F.toMatrix := by
  rw [hLayerChain_eq, gLayerChain_uLayer_eq, mLayerLinear_def,
    show (⟨0, Nat.lt_succ_of_le (Nat.zero_le k)⟩ : Fin (k + 1)) = 0 from Fin.ext rfl,
    F.toMatrix_eq_mid, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Diagonal extraction of the butterfly sandwich equals Implementation II (`implTwo`). -/
theorem diag_butterflySandwich_eq_implTwo {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r)
    (Λ : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    (hLayerChain F 0 (Nat.zero_le k)
      (mLayerLinear F (gLayerChain F 0 (Nat.zero_le k) (uLayer F Λ)))).diag =
      implTwo F.toMatrix Λ := by rw [butterflySandwich_eq_conjTranspose_mul_self, implTwo_def]

/-- Diagonal extraction of the butterfly sandwich equals Implementation I (`implOne`). -/
theorem diag_butterflySandwich_eq_implOne {k s r : ℕ} (F : Matrix.ButterflyFactors ℂ k s r)
    (Λ : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    (hLayerChain F 0 (Nat.zero_le k)
      (mLayerLinear F (gLayerChain F 0 (Nat.zero_le k) (uLayer F Λ)))).diag =
      implOne F.toMatrix Λ := by rw [diag_butterflySandwich_eq_implTwo, implOne_eq_implTwo]

end ButterflySandwich

/-! ### 3. Nonlinear `SwitchResNet` & `CompressedBackScatterNet` -/

section CompressedBackScatter

/-- One middle-level residual layer storing `2 ^ (2 * k)` complex `r × r` blocks. -/
@[ext] structure SwitchResNetLayer (k r : ℕ) where
  /-- Blockwise `r × r` complex residual weights on the condensed switch representation. -/
  weights : Fin (2 ^ (2 * k)) → Matrix (Fin r) (Fin r) ℂ

namespace SwitchResNetLayer
/-- Zero middle residual layer. -/
instance instZero {k r : ℕ} : Zero (SwitchResNetLayer k r) := ⟨{ weights := 0 }⟩
@[simp] theorem zero_weights {k r : ℕ} : (0 : SwitchResNetLayer k r).weights = 0 := by rfl
/-- Applies the residual update $Z \mapsto Z + \mathrm{blockDiag}(W) \cdot \sigma(Z)$. -/
def eval {k r : ℕ} (layer : SwitchResNetLayer k r) (σ : ℂ → ℂ)
    (Z : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ :=
  Z + Matrix.blockDiagonalFin layer.weights * Z.map σ
theorem eval_def {k r : ℕ} (layer : SwitchResNetLayer k r) (σ : ℂ → ℂ)
    (Z : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    layer.eval σ Z = Z + Matrix.blockDiagonalFin layer.weights * Z.map σ := by rfl
@[simp] theorem eval_zero_layer {k r : ℕ} (σ : ℂ → ℂ)
    (Z : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    (0 : SwitchResNetLayer k r).eval σ Z = Z := by
  rw [eval_def, zero_weights, Matrix.blockDiagonalFin_zero, Matrix.zero_mul, add_zero]
end SwitchResNetLayer

/-- Depth-`nSR` middle switch residual network lifting `mLayerLinear`. -/
@[ext] structure SwitchResNet (k r nSR : ℕ) where
  /-- Sequence of `nSR` block-diagonal residual layers. -/
  layers : Fin nSR → SwitchResNetLayer k r

namespace SwitchResNet
/-- Zero `SwitchResNet` with vanishing residual weights across all `nSR` layers. -/
instance instZero {k r nSR : ℕ} : Zero (SwitchResNet k r nSR) := ⟨{ layers := 0 }⟩
@[simp] theorem zero_layers {k r nSR : ℕ} : (0 : SwitchResNet k r nSR).layers = 0 := by rfl
/-- Applies the `nSR` residual updates sequentially to an initial representation `Z`. -/
def applyLayers {k r nSR : ℕ} (sr : SwitchResNet k r nSR) (σ : ℂ → ℂ)
    (Z : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ :=
  Fin.foldl nSR (fun acc ℓ ↦ (sr.layers ℓ).eval σ acc) Z
theorem applyLayers_def {k r nSR : ℕ} (sr : SwitchResNet k r nSR) (σ : ℂ → ℂ)
    (Z : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    sr.applyLayers σ Z = Fin.foldl nSR (fun acc ℓ ↦ (sr.layers ℓ).eval σ acc) Z := by rfl
@[simp] theorem applyLayers_zero_resNet {k r nSR : ℕ} (σ : ℂ → ℂ)
    (Z : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    (0 : SwitchResNet k r nSR).applyLayers σ Z = Z := by
  rw [applyLayers_def]; induction nSR with
  | zero => simp [Fin.foldl_zero]
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    have hprev : Fin.foldl n (fun acc (ℓ : Fin n) ↦
        ((0 : SwitchResNet k r (n + 1)).layers ℓ.castSucc).eval σ acc) Z =
        Fin.foldl n (fun acc (ℓ : Fin n) ↦ ((0 : SwitchResNet k r n).layers ℓ).eval σ acc) Z := rfl
    rw [hprev, ih, zero_layers, Pi.zero_apply, SwitchResNetLayer.eval_zero_layer]

/-- Full middle `SwitchResNet` stage applying `mLayerLinear F` then `nSR` residual updates. -/
def eval {k s r nSR : ℕ} (sr : SwitchResNet k r nSR) (F : Matrix.ButterflyFactors ℂ k s r)
    (σ : ℂ → ℂ) (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ := sr.applyLayers σ (mLayerLinear F X)
theorem eval_def {k s r nSR : ℕ} (sr : SwitchResNet k r nSR) (F : Matrix.ButterflyFactors ℂ k s r)
    (σ : ℂ → ℂ) (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    sr.eval F σ X = sr.applyLayers σ (mLayerLinear F X) := by rfl

/-- Real scalar parameter index type for `SwitchResNet k r nSR` (real and imaginary channels). -/
abbrev ParamIndex (k r nSR : ℕ) : Type := Fin nSR × Fin (2 ^ (2 * k)) × Fin r × Fin r × Fin 2
/-- Coordinate equivalence identifying `SwitchResNet k r nSR` with real scalar parameters. -/
noncomputable def coordEquiv (k r nSR : ℕ) : SwitchResNet k r nSR ≃ (ParamIndex k r nSR → ℝ) where
  toFun sr idx := match idx with
    | (ℓ, b, α, β, 0) => ((sr.layers ℓ).weights b α β).re
    | (ℓ, b, α, β, 1) => ((sr.layers ℓ).weights b α β).im
  invFun f := { layers := fun ℓ ↦ { weights := fun b ↦ Matrix.of fun α β ↦
    (f (ℓ, b, α, β, 0) : ℂ) + Complex.I * (f (ℓ, b, α, β, 1) : ℂ) } }
  left_inv sr := by ext ℓ b α β; apply Complex.ext <;> simp
  right_inv f := by funext ⟨ℓ, b, α, β, c⟩; fin_cases c <;> simp
/-- Number of real scalar trainable parameters in `SwitchResNet k r nSR`. -/
def realParamCount (k r nSR : ℕ) : ℕ := Fintype.card (ParamIndex k r nSR)
theorem realParamCount_def (k r nSR : ℕ) :
    realParamCount k r nSR = Fintype.card (ParamIndex k r nSR) := by rfl
end SwitchResNet

/-- At zero residual weights, `SwitchResNet` reduces identically to `mLayerLinear F`. -/
theorem switchResNet_zero_eq_mLayerLinear {k s r nSR : ℕ} (F : Matrix.ButterflyFactors ℂ k s r)
    (σ : ℂ → ℂ) (X : Matrix (Fin (2 ^ (2 * k) * r)) (Fin (2 ^ (2 * k) * r)) ℂ) :
    (0 : SwitchResNet k r nSR).eval F σ X = mLayerLinear F X := by
  rw [SwitchResNet.eval_def, SwitchResNet.applyLayers_zero_resNet]

/-- Exact real scalar parameter count of `SwitchResNet k r nSR`: $2 n_{\mathrm{SR}} r^2 2^{2k}$. -/
theorem switchResNet_realParamCount (k r nSR : ℕ) :
    SwitchResNet.realParamCount k r nSR = 2 * nSR * r ^ 2 * 2 ^ (2 * k) := by
  rw [SwitchResNet.realParamCount_def]; simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- Compressed equivariant back-scattering network combining butterfly factors with a middle
`SwitchResNet`. -/
@[ext] structure CompressedBackScatterNet (k s r nSR : ℕ) where
  /-- Multilevel butterfly factor weights (`U`, `G`, `M`, `H`, `V`). -/
  factors : Matrix.ButterflyFactors ℂ k s r
  /-- Middle nonlinear residual network on the switched representation. -/
  switchResNet : SwitchResNet k r nSR

namespace CompressedBackScatterNet
/-- Single-view evaluation extracting the diagonal of the five-stage `SwitchResNet` sandwich. -/
def evalRow {k s r nSR : ℕ} (net : CompressedBackScatterNet k s r nSR) (σ : ℂ → ℂ)
    (X : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) : Fin (2 ^ (2 * k) * s) → ℂ :=
  (hLayerChain net.factors 0 (Nat.zero_le k)
    (net.switchResNet.eval net.factors σ
      (gLayerChain net.factors 0 (Nat.zero_le k) (uLayer net.factors X)))).diag
theorem evalRow_def {k s r nSR : ℕ} (net : CompressedBackScatterNet k s r nSR) (σ : ℂ → ℂ)
    (X : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) : net.evalRow σ X =
      (hLayerChain net.factors 0 (Nat.zero_le k) (net.switchResNet.eval net.factors σ
        (gLayerChain net.factors 0 (Nat.zero_le k) (uLayer net.factors X)))).diag := by rfl

/-- Full shifted-view evaluation across all `j : Fin (2 ^ (2 * k) * s)` cyclic angular shifts. -/
def eval {k s r nSR : ℕ} (net : CompressedBackScatterNet k s r nSR) (σ : ℂ → ℂ)
    (Λ : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ :=
  Matrix.of fun j ↦ net.evalRow σ (cyclicShiftMat j Λ)
theorem eval_def {k s r nSR : ℕ} (net : CompressedBackScatterNet k s r nSR) (σ : ℂ → ℂ)
    (Λ : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    net.eval σ Λ = Matrix.of fun j ↦ net.evalRow σ (cyclicShiftMat j Λ) := by rfl
@[simp, grind =] theorem eval_apply {k s r nSR : ℕ} (net : CompressedBackScatterNet k s r nSR)
    (σ : ℂ → ℂ) (Λ : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ)
    (j i : Fin (2 ^ (2 * k) * s)) :
    net.eval σ Λ j i = net.evalRow σ (cyclicShiftMat j Λ) i := by
  rfl

/-- Linear reduction: when `net.switchResNet = 0`, row `j` of `net.eval σ Λ` equals
`implTwo net.factors.toMatrix (cyclicShiftMat j Λ)`. -/
theorem eval_zero_resNet_eq_implTwo {k s r nSR : ℕ} (net : CompressedBackScatterNet k s r nSR)
    (h0 : net.switchResNet = 0) (σ : ℂ → ℂ)
    (Λ : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) (j : Fin (2 ^ (2 * k) * s)) :
    net.eval σ Λ j = implTwo net.factors.toMatrix (cyclicShiftMat j Λ) := by
  ext i; rw [eval_apply, evalRow_def, h0, switchResNet_zero_eq_mLayerLinear,
    diag_butterflySandwich_eq_implTwo]

/-- Four-channel bridge: when `net.switchResNet = 0` and `net.factors.toMatrix = csCombine C S`,
the real part of `net.eval σ Λ` matches Algorithm 3's `fourTermRealBackScatter` across all shifts,
and its imaginary part vanishes whenever `Λ` is Hermitian. -/
theorem eval_zero_resNet_re_eq_fourTerm {k s r nSR : ℕ}
    (net : CompressedBackScatterNet k s r nSR) (h0 : net.switchResNet = 0)
    {C S : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℝ}
    (hK : net.factors.toMatrix = csCombine C S) (σ : ℂ → ℂ)
    (Λ_R Λ_I : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℝ)
    (j i : Fin (2 ^ (2 * k) * s)) :
    (net.eval σ (complexSplit Λ_R Λ_I) j i).re =
        fourTermRealBackScatter 1 1 1 (-1) C S (cyclicShiftMat j Λ_R) (cyclicShiftMat j Λ_I) i ∧
      ((complexSplit Λ_R Λ_I).IsHermitian →
        (net.eval σ (complexSplit Λ_R Λ_I) j i).im = 0) := by
  have hshift : cyclicShiftMat j (complexSplit Λ_R Λ_I) =
      complexSplit (cyclicShiftMat j Λ_R) (cyclicShiftMat j Λ_I) := by ext m p; simp
  have heq : net.eval σ (complexSplit Λ_R Λ_I) j i =
      implOne (csCombine C S) (complexSplit (cyclicShiftMat j Λ_R) (cyclicShiftMat j Λ_I)) i := by
    have hrow := congrArg (fun v ↦ v i)
      (net.eval_zero_resNet_eq_implTwo h0 σ (complexSplit Λ_R Λ_I) j)
    simpa only [hK, hshift, implOne_eq_implTwo] using hrow
  rw [heq]; refine ⟨re_implOne_eq_fourTerm C S _ _ i, fun hH ↦ ?_⟩
  exact im_implOne_eq_zero_of_isHermitian C S _ _ (hshift ▸ isHermitian_cyclicShiftMat hH) i

/-- **Exact discrete rotational equivariance** for arbitrary weights and activation `σ`. -/
theorem eval_cyclicShift {k s r nSR : ℕ} (net : CompressedBackScatterNet k s r nSR)
    (σ : ℂ → ℂ) (m : Fin (2 ^ (2 * k) * s))
    (Λ : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    net.eval σ (cyclicShiftMat (-m) Λ) = cyclicShiftRows (-m) (net.eval σ Λ) := by
  rw [eval_def, eval_def]; exact sharedKernel_cyclicShift (net.evalRow σ) m Λ

/-- Real scalar parameter index type for `CompressedBackScatterNet k s r nSR`. -/
abbrev ParamIndex (k s r nSR : ℕ) : Type :=
  (Matrix.ButterflyFactors.ParamIndex k s r × Fin 2) ⊕ SwitchResNet.ParamIndex k r nSR

private noncomputable def complexRealPairEquiv : ℂ ≃ (Fin 2 → ℝ) where
  toFun z c := if c = 0 then z.re else z.im
  invFun f := (f 0 : ℂ) + Complex.I * (f 1 : ℂ)
  left_inv z := by apply Complex.ext <;> simp
  right_inv f := by funext c; fin_cases c <;> simp

private def prodSplitEquiv (k s r nSR : ℕ) :
    CompressedBackScatterNet k s r nSR ≃
      Matrix.ButterflyFactors ℂ k s r × SwitchResNet k r nSR where
  toFun net := (net.factors, net.switchResNet)
  invFun p := ⟨p.1, p.2⟩
  left_inv net := by cases net; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Coordinate equivalence identifying `CompressedBackScatterNet k s r nSR` with real functions on
`ParamIndex k s r nSR`. -/
noncomputable def coordEquiv (k s r nSR : ℕ) :
    CompressedBackScatterNet k s r nSR ≃ (ParamIndex k s r nSR → ℝ) :=
  ((prodSplitEquiv k s r nSR).trans
    (Equiv.prodCongr
      ((Matrix.ButterflyFactors.coordEquiv ℂ k s r).trans
        ((Equiv.arrowCongr (Equiv.refl _) complexRealPairEquiv).trans (Equiv.curry _ _ _).symm))
      (SwitchResNet.coordEquiv k r nSR))).trans
    (Equiv.sumArrowEquivProdArrow _ _ ℝ).symm

/-- Number of real scalar trainable parameters in `CompressedBackScatterNet k s r nSR`. -/
def paramCount (k s r nSR : ℕ) : ℕ := Fintype.card (ParamIndex k s r nSR)
theorem paramCount_def (k s r nSR : ℕ) :
    paramCount k s r nSR = Fintype.card (ParamIndex k s r nSR) := by rfl

/-- Exact real parameter count of `CompressedBackScatterNet k s r nSR`:
$4 s r 2^{2k} + (8 k + 2 + 2 n_{\mathrm{SR}}) r^2 2^{2k}$. -/
theorem paramCount_eq (k s r nSR : ℕ) :
    paramCount k s r nSR =
      4 * s * r * 2 ^ (2 * k) + (8 * k + 2 + 2 * nSR) * r ^ 2 * 2 ^ (2 * k) := by
  rw [paramCount_def, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Matrix.ButterflyFactors.card_paramIndex_eq, Matrix.butterflyParamCount_def,
    ← SwitchResNet.realParamCount_def, switchResNet_realParamCount]
  ring
end CompressedBackScatterNet

/-- Real scalar FLOP count across all $N = 2^{2k} s$ angular shifts of one
`CompressedBackScatterNet` evaluation (`SwitchResNetLayer` multiplies $(2^{2k} r)^2$ matrices;
Section 3.2, line 803). -/
def compressedBackScatterFlops (k s r nSR : ℕ) : ℕ :=
  (2 ^ (2 * k) * s) *
    (8 * Matrix.butterflyMatMatFlops k s r + 8 * nSR * (2 ^ (2 * k) * r) * (r ^ 2 * 2 ^ (2 * k)))
theorem compressedBackScatterFlops_def (k s r nSR : ℕ) : compressedBackScatterFlops k s r nSR =
    (2 ^ (2 * k) * s) * (8 * Matrix.butterflyMatMatFlops k s r +
      8 * nSR * (2 ^ (2 * k) * r) * (r ^ 2 * 2 ^ (2 * k))) := by rfl

end CompressedBackScatter

end Papers.arxiv_2212_06068
