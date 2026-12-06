module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Wenmeng
   Zhang, "Smooth linearization of nonautonomous dynamics under polynomial behaviour",
   arXiv:2210.04804, https://arxiv.org/abs/2210.04804. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04804.NormEquivalence
public import Papers.arxiv_2210_04804.NonlinearCocycle
public import Papers.arxiv_2210_04804.SemilinearFlow
public import PaperLib.Dynamics.NonautonomousDichotomy.WeightedShiftSpace
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Examples 1 and 2: Linear Polynomial Dichotomies, Spectra, and Gaussian Bump Perturbations

Uniform norm-equivalence invariance of discrete and continuous strong polynomial dichotomies and
spectra, derivative and Lipschitz bounds for `ξ(s) = s^2 e^{-s^2}`, spectral band verification for
`![1/2, 2]`, and the linear and perturbation foundations of Examples 1 and 2 (`main.tex:951-974`,
`1542-1568`) of Backes, Dragičević, and Zhang (`arXiv:2210.04804v1`).
-/

public section
namespace Papers.arxiv_2210_04804
open Dynamics Set
open scoped ContDiff

/-! ### 1. Uniform norm-equivalence invariance of polynomial dichotomies and spectra -/

section UniformNormEquiv
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma norm_equiv_step {c₁ c₂ K W a₁ a₂ b₁ b₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hKW : 0 ≤ K * W) (ha : a₂ ≤ c₂ * a₁) (hb : c₁ * b₁ ≤ b₂) (h : a₁ ≤ K * W * b₁) :
    a₂ ≤ (c₂ / c₁ * K) * W * b₂ :=
  (ha.trans (mul_le_mul_of_nonneg_left h hc₂.le)).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hc₁).mpr hb) hKW) hc₂.le).trans_eq (by ring))
private lemma hasStrongPolyDichotomy_imp_of_uniformEquiv {S₁ S₂ : ℕ+ → ModuleNorm ℝ X}
    {A : ℕ+ → (X ≃L[ℝ] X)} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hS : ∀ (n : ℕ+) (x : X), c₁ * S₁ n x ≤ S₂ n x ∧ S₂ n x ≤ c₂ * S₁ n x)
    (h : HasStrongPolyDichotomy S₁ A) : HasStrongPolyDichotomy S₂ A := by
  rcases hasStrongPolyDichotomy_iff.mp h with ⟨P, K, a, lam, hdich⟩
  rcases hasStrongPolyDichotomyWith_iff.mp hdich with ⟨hK, hlam, hle, hIdem, hComm, hd, hbg⟩
  have hnn (m n : ℕ+) (c : ℝ) : 0 ≤ K * ((m : ℝ) / (n : ℝ)) ^ c :=
    mul_nonneg hK.le (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)) c)
  refine hasStrongPolyDichotomy_iff.mpr ⟨P, c₂ / c₁ * K, a, lam, hasStrongPolyDichotomyWith_iff.mpr
    ⟨by positivity, hlam, hle, hIdem, hComm, fun m n hnm ↦ ?_, fun m n hnm ↦ ?_⟩⟩
  · exact ⟨fun x ↦ norm_equiv_step hc₁ hc₂ (hnn m n _) (hS m _).2 (hS n x).1 ((hd m n hnm).1 x),
      fun x ↦ norm_equiv_step hc₁ hc₂ (hnn m n _) (hS n _).2 (hS m x).1 ((hd m n hnm).2 x)⟩
  · exact ⟨fun x ↦ norm_equiv_step hc₁ hc₂ (hnn m n _) (hS m _).2 (hS n x).1 ((hbg m n hnm).1 x),
      fun x ↦ norm_equiv_step hc₁ hc₂ (hnn m n _) (hS n _).2 (hS m x).1 ((hbg m n hnm).2 x)⟩
/-- Uniformly equivalent norm sequences on `ℕ+` admit the same strong polynomial dichotomies. -/
theorem hasStrongPolyDichotomy_of_uniformEquiv {S₁ S₂ : ℕ+ → ModuleNorm ℝ X}
    {A : ℕ+ → (X ≃L[ℝ] X)} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hS : ∀ (n : ℕ+) (x : X), c₁ * S₁ n x ≤ S₂ n x ∧ S₂ n x ≤ c₂ * S₁ n x) :
    HasStrongPolyDichotomy S₁ A ↔ HasStrongPolyDichotomy S₂ A :=
  ⟨hasStrongPolyDichotomy_imp_of_uniformEquiv hc₁ hc₂ hS,
    hasStrongPolyDichotomy_imp_of_uniformEquiv (inv_pos.mpr hc₂) (inv_pos.mpr hc₁) fun n x ↦
      ⟨(inv_mul_le_iff₀ hc₂).mpr (hS n x).2, (le_inv_mul_iff₀ hc₁).mpr (hS n x).1⟩⟩
/-- Uniformly equivalent norm sequences on `ℕ+` yield identical polynomial dichotomy spectra. -/
theorem polyDichotomySpectrum_eq_of_uniformEquiv {S₁ S₂ : ℕ+ → ModuleNorm ℝ X}
    {A : ℕ+ → (X ≃L[ℝ] X)} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hS : ∀ (n : ℕ+) (x : X), c₁ * S₁ n x ≤ S₂ n x ∧ S₂ n x ≤ c₂ * S₁ n x) :
    polyDichotomySpectrum S₁ A = polyDichotomySpectrum S₂ A := by
  ext; simp only [mem_polyDichotomySpectrum_iff]
  exact not_congr (hasStrongPolyDichotomy_of_uniformEquiv hc₁ hc₂ hS)
private lemma hasContStrongPolyDichotomy_imp_of_uniformEquiv {S₁ S₂ : ℝ → ModuleNorm ℝ X}
    {A : ℝ → (X →L[ℝ] X)} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hS : ∀ t : ℝ, 1 ≤ t → ∀ x : X, c₁ * S₁ t x ≤ S₂ t x ∧ S₂ t x ≤ c₂ * S₁ t x)
    (h : HasContStrongPolyDichotomy S₁ A) : HasContStrongPolyDichotomy S₂ A := by
  rcases hasContStrongPolyDichotomy_iff.mp h with ⟨P, K, a, lam, hdich⟩
  rcases hasContStrongPolyDichotomyWith_iff.mp hdich with ⟨hK, hlam, hle, hIdem, hComm, hd, hbg⟩
  have hnn {t s : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (c : ℝ) : 0 ≤ K * (t / s) ^ c :=
    mul_nonneg hK.le (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) c)
  refine hasContStrongPolyDichotomy_iff.mpr ⟨P, c₂ / c₁ * K, a, lam,
    hasContStrongPolyDichotomyWith_iff.mpr ⟨by positivity, hlam, hle, hIdem, hComm,
      fun t s hs hst ↦ ?_, fun t s hs hst ↦ ?_⟩⟩
  · exact ⟨fun x ↦ norm_equiv_step hc₁ hc₂ (hnn hs hst _) (hS t (hs.trans hst) _).2 (hS s hs x).1
      ((hd t s hs hst).1 x), fun x ↦ norm_equiv_step hc₁ hc₂ (hnn hs hst _) (hS s hs _).2
      (hS t (hs.trans hst) x).1 ((hd t s hs hst).2 x)⟩
  · exact ⟨fun x ↦ norm_equiv_step hc₁ hc₂ (hnn hs hst _) (hS t (hs.trans hst) _).2 (hS s hs x).1
      ((hbg t s hs hst).1 x), fun x ↦ norm_equiv_step hc₁ hc₂ (hnn hs hst _) (hS s hs _).2
      (hS t (hs.trans hst) x).1 ((hbg t s hs hst).2 x)⟩
/-- Uniformly equivalent `[1, ∞)` norm families admit the same strong polynomial dichotomies. -/
theorem hasContStrongPolyDichotomy_of_uniformEquiv {S₁ S₂ : ℝ → ModuleNorm ℝ X}
    {A : ℝ → (X →L[ℝ] X)} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hS : ∀ t : ℝ, 1 ≤ t → ∀ x : X, c₁ * S₁ t x ≤ S₂ t x ∧ S₂ t x ≤ c₂ * S₁ t x) :
    HasContStrongPolyDichotomy S₁ A ↔ HasContStrongPolyDichotomy S₂ A :=
  ⟨hasContStrongPolyDichotomy_imp_of_uniformEquiv hc₁ hc₂ hS,
    hasContStrongPolyDichotomy_imp_of_uniformEquiv (inv_pos.mpr hc₂) (inv_pos.mpr hc₁) fun t ht x ↦
      ⟨(inv_mul_le_iff₀ hc₂).mpr (hS t ht x).2, (le_inv_mul_iff₀ hc₁).mpr (hS t ht x).1⟩⟩
/-- Uniformly equivalent `[1, ∞)` norm families have equal polynomial dichotomy spectra. -/
theorem contPolyDichotomySpectrum_eq_of_uniformEquiv {S₁ S₂ : ℝ → ModuleNorm ℝ X}
    {A : ℝ → (X →L[ℝ] X)} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hS : ∀ t : ℝ, 1 ≤ t → ∀ x : X, c₁ * S₁ t x ≤ S₂ t x ∧ S₂ t x ≤ c₂ * S₁ t x) :
    contPolyDichotomySpectrum S₁ A = contPolyDichotomySpectrum S₂ A := by
  ext; simp only [mem_contPolyDichotomySpectrum_iff]
  exact not_congr (hasContStrongPolyDichotomy_of_uniformEquiv hc₁ hc₂ hS)
private lemma hasStrongPolyDichotomy_ambient_of_unif {A : ℕ+ → (X ≃L[ℝ] X)}
    {P : ℕ+ → (X →L[ℝ] X)} {K a lam : ℝ} (h : HasNonunifStrongPolyDichotomyWith A P K a lam 0) :
    HasStrongPolyDichotomy (fun _ ↦ ModuleNorm.ambient ℝ X) A := by
  have hK : 0 < K := (hasNonunifStrongPolyDichotomyWith_iff.mp h).1
  have hs := polyLyapunovNormSeq_spec h
  exact (hasStrongPolyDichotomy_of_uniformEquiv zero_lt_one (by positivity : 0 < 2 * (K + K ^ 2))
    fun n x ↦ ⟨by simpa only [ModuleNorm.ambient_apply, one_mul] using (hs.1 n x).1,
      by simpa only [ModuleNorm.ambient_apply, mul_zero, Real.rpow_zero, mul_one] using
        (hs.1 n x).2⟩).mpr hs.2.2.2
end UniformNormEquiv

/-! ### 2. Scalar Gaussian bump `ξ(s) = s^2 e^{-s^2}` (`main.tex:971`) -/

section ScalarBump
/-- Smooth scalar bump function `ξ(s) = s^2 e^{-s^2}` from Examples 1 and 2 (`main.tex:971`). -/
noncomputable def exampleScalarBump (s : ℝ) : ℝ := s ^ 2 * Real.exp (-(s ^ 2))
/-- Definitional formula for `exampleScalarBump`. -/
lemma exampleScalarBump_def (s : ℝ) : exampleScalarBump s = s ^ 2 * Real.exp (-(s ^ 2)) := by rfl
/-- Smoothness (`C^∞`) of `exampleScalarBump` on `ℝ`. -/
theorem contDiff_exampleScalarBump : ContDiff ℝ ⊤ exampleScalarBump :=
  (contDiff_id.pow 2).mul (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)
/-- `exampleScalarBump` vanishes at `0`. -/
@[simp] lemma exampleScalarBump_zero : exampleScalarBump 0 = 0 := by simp [exampleScalarBump_def]
/-- Exact derivative `ξ'(s) = 2 s e^{-s^2} (1 - s^2)` of `exampleScalarBump` (`main.tex:971`). -/
theorem hasDerivAt_exampleScalarBump (s : ℝ) :
    HasDerivAt exampleScalarBump (2 * s * Real.exp (-(s ^ 2)) * (1 - s ^ 2)) s := by
  have hd_sq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have hd_neg : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-(2 * s)) s := hd_sq.neg
  exact (hd_sq.mul hd_neg.exp).congr_deriv (by ring)
/-- Formula for `deriv exampleScalarBump s` (`main.tex:971`). -/
theorem deriv_exampleScalarBump (s : ℝ) :
    deriv exampleScalarBump s = 2 * s * Real.exp (-(s ^ 2)) * (1 - s ^ 2) :=
  (hasDerivAt_exampleScalarBump s).deriv
/-- `deriv exampleScalarBump` vanishes at `0`. -/
@[simp] lemma deriv_exampleScalarBump_zero : deriv exampleScalarBump 0 = 0 := by
  simp [deriv_exampleScalarBump]
/-- Global uniform bound `|ξ'(s)| ≤ 1` (`main.tex:971`). -/
theorem abs_deriv_exampleScalarBump_le_one (s : ℝ) : |deriv exampleScalarBump s| ≤ 1 := by
  rw [deriv_exampleScalarBump]; let u : ℝ := s ^ 2
  have hexp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * u) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
  have hpoly : (2 * s * (1 - s ^ 2)) ^ 2 ≤ (Real.exp u) ^ 2 := by
    have : (1 + 2 * u + 2 * u ^ 2 + 4 / 3 * u ^ 3 + 2 / 3 * u ^ 4) - (2 * s * (1 - s ^ 2)) ^ 2 =
        (1 - u) ^ 2 + u ^ 2 / 3 * (2 * (u - 2) ^ 2 + 19) := by dsimp only [u]; ring
    rw [sq (Real.exp u), ← Real.exp_add, ← two_mul]
    nlinarith [hexp, sq_nonneg (1 - u), sq_nonneg (u - 2), sq_nonneg u]
  have habs : |2 * s * (1 - s ^ 2)| ≤ Real.exp u :=
    abs_of_pos (Real.exp_pos u) ▸ sq_le_sq.mp hpoly
  rw [show 2 * s * Real.exp (-(s ^ 2)) * (1 - s ^ 2) = (2 * s * (1 - s ^ 2)) * Real.exp (-u) by
    dsimp [u]; ring, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
/-- Global Lipschitz bound `|ξ'(s) - ξ'(t)| ≤ 2 |s - t|` (`main.tex:971`). -/
theorem abs_deriv_exampleScalarBump_sub_le (s t : ℝ) :
    |deriv exampleScalarBump s - deriv exampleScalarBump t| ≤ 2 * |s - t| := by
  have hderiv (x : ℝ) : HasDerivWithinAt (deriv exampleScalarBump)
      ((2 - 10 * x ^ 2 + 4 * x ^ 4) * Real.exp (-(x ^ 2))) univ x := by
    rw [show deriv exampleScalarBump = fun z : ℝ ↦ (2 * z - 2 * z ^ 3) * Real.exp (-(z ^ 2)) from
      funext fun z ↦ by rw [deriv_exampleScalarBump]; ring]
    have hd_sq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hd_neg : HasDerivAt (fun z : ℝ ↦ -(z ^ 2)) (-(2 * x)) x := hd_sq.neg
    have hdp : HasDerivAt (fun z : ℝ ↦ 2 * z - 2 * z ^ 3) (2 * 1 - 2 * (3 * x ^ 2)) x :=
      ((hasDerivAt_id' x).const_mul 2).sub (by simpa using (hasDerivAt_pow 3 x).const_mul 2)
    exact ((hdp.mul hd_neg.exp).congr_deriv (by ring)).hasDerivWithinAt
  have h2 : ∀ x ∈ (univ : Set ℝ), ‖(2 - 10 * x ^ 2 + 4 * x ^ 4) * Real.exp (-(x ^ 2))‖ ≤ 2 := by
    intro x _; rw [Real.norm_eq_abs]; let u : ℝ := x ^ 2; have hu : 0 ≤ u := sq_nonneg x
    have hexp := Real.sum_le_exp_of_nonneg hu 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    have h_up : 2 - 10 * x ^ 2 + 4 * x ^ 4 ≤ 2 * Real.exp u := by
      have : 2 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - (2 - 10 * x ^ 2 + 4 * x ^ 4) =
          u / 3 * ((u - 9 / 2) ^ 2 + 63 / 4) := by dsimp only [u]; ring
      nlinarith [hexp, show 0 ≤ u / 3 * ((u - 9 / 2) ^ 2 + 63 / 4) by positivity]
    have h_low : -(2 * Real.exp u) ≤ 2 - 10 * x ^ 2 + 4 * x ^ 4 := by
      have : 2 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) + (2 - 10 * x ^ 2 + 4 * x ^ 4) =
          4 * (u - 1) ^ 2 + u ^ 2 + u ^ 3 / 3 := by dsimp only [u]; ring
      nlinarith [hexp, sq_nonneg (u - 1), sq_nonneg u, pow_nonneg hu 3]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨h_low, h_up⟩) (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ hderiv x) h2 (mem_univ t) (mem_univ s)
end ScalarBump

/-! ### 3. Spectral band parameters `r = 2, k = 1, a = b = ![1/2, 2]` (`main.tex:969, 1563`) -/

section SpectralBands
/-- Degenerate two-point spectral band endpoints `![1 / 2, 2]` (`main.tex:969, 1563`). -/
noncomputable def exampleBandEndpoint : Fin 2 → ℝ := ![1 / 2, 2]
/-- Definitional formula for `exampleBandEndpoint`. -/
lemma exampleBandEndpoint_def : exampleBandEndpoint = ![1 / 2, 2] := by rfl
@[simp] lemma exampleBandEndpoint_zero : exampleBandEndpoint 0 = 1 / 2 := by rfl
@[simp] lemma exampleBandEndpoint_one : exampleBandEndpoint 1 = 2 := by rfl
/-- `exampleBandEndpoint` forms a valid hyperbolic ordered spectral band family (`r = 2, k = 1`). -/
theorem isSpectralBandFamily_exampleBandEndpoint :
    IsSpectralBandFamily 2 1 exampleBandEndpoint exampleBandEndpoint := by
  rw [isSpectralBandFamily_iff]
  refine ⟨le_rfl, by omega, by norm_num, fun _ ↦ le_rfl, fun i j hij ↦ ?_, by norm_num, by norm_num⟩
  fin_cases i <;> fin_cases j <;> simp_all; norm_num
/-- `exampleBandEndpoint` satisfies the spectral gap condition `\eqref{sp2}` (`2 < 4`). -/
theorem hasSpectralBandGap_exampleBandEndpoint :
    HasSpectralBandGap 2 1 exampleBandEndpoint exampleBandEndpoint := by
  rw [hasSpectralBandGap_iff]; refine ⟨le_rfl, by omega, ?_⟩
  change max (2 : ℝ) (1 / 2)⁻¹ < 2 / (1 / 2); norm_num
/-- `exampleBandEndpoint` satisfies the narrow-band non-resonance condition `\eqref{sp1}`. -/
theorem hasNarrowSpectralBands_exampleBandEndpoint :
    HasNarrowSpectralBands 2 1 exampleBandEndpoint exampleBandEndpoint := by
  rw [hasNarrowSpectralBands_iff]; refine ⟨le_rfl, by omega, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases i <;> [(change (1 / 2 : ℝ) / (1 / 2) < (1 / 2)⁻¹; norm_num); simp at hi]
  · fin_cases j <;> [simp at hj; (change (2 : ℝ) / 2 < 2; norm_num)]
/-- The critical Hölder bound `\eqref{alpha1}` for `exampleBandEndpoint` equals `2`. -/
theorem spectralHolderBound_exampleBandEndpoint :
    spectralHolderBound 2 1 (by omega) (by omega) exampleBandEndpoint exampleBandEndpoint = 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [spectralHolderBound_def]; change min ((Real.log 2 - Real.log (1 / 2)) / Real.log 2)
    ((Real.log 2 - Real.log (1 / 2)) / Real.log (1 / 2)⁻¹) = 2
  rw [one_div, Real.log_inv, inv_inv, min_self]; field_simp [hlog2]; ring
/-- Base-`2` logarithmic image of the spectral bands of `exampleBandEndpoint` equals `{-1, 1}`. -/
theorem iUnion_log_exampleBandEndpoint :
    (⋃ i : Fin 2, Icc (Real.log (exampleBandEndpoint i) / Real.log 2)
      (Real.log (exampleBandEndpoint i) / Real.log 2)) = ({-1, 1} : Set ℝ) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  ext x; simp only [mem_iUnion, Icc_self, mem_singleton_iff, Fin.exists_fin_two,
    exampleBandEndpoint_zero, exampleBandEndpoint_one, one_div, Real.log_inv, neg_div,
    div_self hlog2, mem_insert_iff]
end SpectralBands

/-! ### 4. Planar diagonal infrastructure, Example 2, and Example 1 (`main.tex:951-974, 1542`) -/

/-- Canonical two-dimensional Euclidean plane `ℝ²` used in Examples 1 and 2. -/
abbrev ExamplePlane := EuclideanSpace ℝ (Fin 2)

section PlaneHelpers
private lemma plane_ext {x y : ExamplePlane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption
private lemma plane_clm_ext {T S : ExamplePlane →L[ℝ] ExamplePlane}
    (h0 : ∀ x, T x 0 = S x 0) (h1 : ∀ x, T x 1 = S x 1) : T = S :=
  ContinuousLinearMap.ext fun x ↦ plane_ext (h0 x) (h1 x)
private lemma plane_norm_sq (x : ExamplePlane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]; simp [sq_abs]
private lemma norm_fst_plane (a : ℝ) : ‖(!₂[a, 0] : ExamplePlane)‖ = |a| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg a)).mp (by rw [plane_norm_sq, sq_abs]; simp)
private lemma abs_coord_le_norm (x : ExamplePlane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  refine abs_of_nonneg (norm_nonneg x) ▸ sq_le_sq.mp ?_; rw [plane_norm_sq]
  fin_cases i <;> [exact le_add_of_nonneg_right (sq_nonneg _);
    exact le_add_of_nonneg_left (sq_nonneg _)]
private lemma norm_pair_le_max_mul {α β : ℝ} (x : ExamplePlane) :
    ‖(!₂[α * x 0, β * x 1] : ExamplePlane)‖ ≤ max |α| |β| * ‖x‖ := by
  have hα : α ^ 2 ≤ max |α| |β| ^ 2 := sq_le_sq.mpr ((le_max_left _ _).trans (le_abs_self _))
  have hβ : β ^ 2 ≤ max |α| |β| ^ 2 := sq_le_sq.mpr ((le_max_right _ _).trans (le_abs_self _))
  refine le_of_sq_le_sq ?_ (mul_nonneg (le_max_of_le_left (abs_nonneg α)) (norm_nonneg x))
  rw [plane_norm_sq, mul_pow, plane_norm_sq]
  change (α * x 0) ^ 2 + (β * x 1) ^ 2 ≤ max |α| |β| ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
private noncomputable def diagCLM (α β : ℝ) : ExamplePlane →L[ℝ] ExamplePlane :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ !₂[α * x 0, β * x 1]
      map_add' := fun x y ↦ plane_ext (mul_add α (x 0) (y 0)) (mul_add β (x 1) (y 1))
      map_smul' := fun _ _ ↦ plane_ext (by dsimp; ring) (by dsimp; ring) }
    (max |α| |β|) norm_pair_le_max_mul
@[simp] private lemma diagCLM_apply_zero (α β : ℝ) (x : ExamplePlane) :
    diagCLM α β x 0 = α * x 0 := rfl
@[simp] private lemma diagCLM_apply_one (α β : ℝ) (x : ExamplePlane) :
    diagCLM α β x 1 = β * x 1 := rfl
@[simp] private lemma diagCLM_comp (α₁ β₁ α₂ β₂ : ℝ) :
    (diagCLM α₁ β₁).comp (diagCLM α₂ β₂) = diagCLM (α₁ * α₂) (β₁ * β₂) :=
  plane_clm_ext (fun _ ↦ by simp; ring) (fun _ ↦ by simp; ring)
@[simp] private lemma diagCLM_mul (α₁ β₁ α₂ β₂ : ℝ) :
    diagCLM α₁ β₁ * diagCLM α₂ β₂ = diagCLM (α₁ * α₂) (β₁ * β₂) := diagCLM_comp α₁ β₁ α₂ β₂
@[simp] private lemma diagCLM_sub (α₁ β₁ α₂ β₂ : ℝ) :
    diagCLM α₁ β₁ - diagCLM α₂ β₂ = diagCLM (α₁ - α₂) (β₁ - β₂) :=
  plane_clm_ext (fun _ ↦ by simp [sub_mul]) (fun _ ↦ by simp [sub_mul])
private lemma id_eq_diagCLM : ContinuousLinearMap.id ℝ ExamplePlane = diagCLM 1 1 :=
  plane_clm_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
private lemma norm_diagCLM_le (α β : ℝ) : ‖diagCLM α β‖ ≤ max |α| |β| :=
  ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (abs_nonneg α)) norm_pair_le_max_mul
private lemma norm_diagCLM_div_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖diagCLM (a / b) (b / a)‖ ≤ b / a ∧ ‖diagCLM (b / a) (a / b)‖ ≤ b / a := by
  have hb : 0 < b := ha.trans_le hab; have hb_abs : |b / a| = b / a := abs_of_pos (div_pos hb ha)
  have hle : |a / b| ≤ |b / a| := by
    rw [abs_of_pos (div_pos ha hb), hb_abs]
    exact ((div_le_one hb).mpr hab).trans ((one_le_div ha).mpr hab)
  exact ⟨(norm_diagCLM_le _ _).trans_eq ((max_eq_right hle).trans hb_abs),
    (norm_diagCLM_le _ _).trans_eq ((max_eq_left hle).trans hb_abs)⟩
private noncomputable def exampleVecBump (x : ExamplePlane) : ExamplePlane :=
  !₂[exampleScalarBump (x 0), exampleScalarBump (x 1)]
private lemma exampleVecBump_eq_sum : exampleVecBump = fun x : ExamplePlane ↦
    exampleScalarBump ((EuclideanSpace.proj (0 : Fin 2) : ExamplePlane →L[ℝ] ℝ) x) • !₂[1, 0] +
    exampleScalarBump ((EuclideanSpace.proj (1 : Fin 2) : ExamplePlane →L[ℝ] ℝ) x) • !₂[0, 1] :=
  funext fun _ ↦ plane_ext (by simp [exampleVecBump]) (by simp [exampleVecBump])
private lemma contDiff_exampleVecBump : ContDiff ℝ ⊤ exampleVecBump := by
  have hc (i : Fin 2) (v : ExamplePlane) : ContDiff ℝ ⊤ fun x : ExamplePlane ↦
      exampleScalarBump ((EuclideanSpace.proj i : ExamplePlane →L[ℝ] ℝ) x) • v :=
    (contDiff_exampleScalarBump.comp
      (EuclideanSpace.proj i : ExamplePlane →L[ℝ] ℝ).contDiff).smul contDiff_const
  rw [exampleVecBump_eq_sum]; exact (hc 0 !₂[1, 0]).add (hc 1 !₂[0, 1])
private lemma hasFDerivAt_exampleVecBump (x : ExamplePlane) : HasFDerivAt exampleVecBump
    (diagCLM (deriv exampleScalarBump (x 0)) (deriv exampleScalarBump (x 1))) x := by
  have hf (i : Fin 2) (v : ExamplePlane) :=
    (((contDiff_exampleScalarBump.differentiable (by decide)).differentiableAt.hasDerivAt
      ).comp_hasFDerivAt x (EuclideanSpace.proj i : ExamplePlane →L[ℝ] ℝ).hasFDerivAt).smul_const v
  rw [exampleVecBump_eq_sum]
  exact ((hf 0 !₂[1, 0]).add (hf 1 !₂[0, 1])).congr_fderiv
    (plane_clm_ext (fun _ ↦ by simp) (fun _ ↦ by simp))
private lemma smul_exampleVecBump_bounds {s : ℝ} (hs : 0 ≤ s) :
    (s • exampleVecBump 0 = 0 ∧ fderiv ℝ (fun x ↦ s • exampleVecBump x) 0 = 0) ∧
    (∀ x, ‖fderiv ℝ (fun x ↦ s • exampleVecBump x) x‖ ≤ s) ∧
    (∀ x y, ‖fderiv ℝ (fun x ↦ s • exampleVecBump x) x -
      fderiv ℝ (fun x ↦ s • exampleVecBump x) y‖ ≤ 2 * s * ‖x - y‖) := by
  have hf (x : ExamplePlane) : fderiv ℝ (fun z ↦ s • exampleVecBump z) x =
      s • diagCLM (deriv exampleScalarBump (x 0)) (deriv exampleScalarBump (x 1)) :=
    ((hasFDerivAt_exampleVecBump x).const_smul s).fderiv
  refine ⟨⟨plane_ext (by simp [exampleVecBump]) (by simp [exampleVecBump]),
    by rw [hf]; exact plane_clm_ext (fun _ ↦ by simp) (fun _ ↦ by simp)⟩, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hf, norm_smul, Real.norm_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left ((norm_diagCLM_le _ _).trans (max_le
      (abs_deriv_exampleScalarBump_le_one _) (abs_deriv_exampleScalarBump_le_one _))) hs).trans_eq
      (mul_one s)
  · have hlip (i : Fin 2) :
        |deriv exampleScalarBump (x i) - deriv exampleScalarBump (y i)| ≤ 2 * ‖x - y‖ :=
      (abs_deriv_exampleScalarBump_sub_le (x i) (y i)).trans
        (mul_le_mul_of_nonneg_left (abs_coord_le_norm (x - y) i) (by norm_num))
    rw [hf, hf, show _ - _ = s • diagCLM (deriv exampleScalarBump (x 0) -
      deriv exampleScalarBump (y 0)) (deriv exampleScalarBump (x 1) -
      deriv exampleScalarBump (y 1)) from plane_clm_ext (fun _ ↦ by simp; ring)
      (fun _ ↦ by simp; ring), norm_smul, Real.norm_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left ((norm_diagCLM_le _ _).trans (max_le (hlip 0) (hlip 1)))
      hs).trans_eq (by ring)
private lemma exists_nat_mul_gt (a : ℝ) {b : ℝ} (hb : 0 < b) : ∃ k : ℕ, a < b * (k : ℝ) :=
  ⟨⌈a / b⌉₊ + 1, (div_lt_iff₀' hb).mp
    ((Nat.le_ceil (a / b)).trans_lt (Nat.cast_lt.mpr (lt_add_one _)))⟩
private lemma nonpos_of_forall_le_rpow_neg {A B lam : ℝ} (hB : 0 ≤ B) (hlam : 0 < lam)
    (h : ∀ m : ℕ+, A ≤ B * (m : ℝ) ^ (-lam)) : A ≤ 0 := by
  by_contra! hA; obtain ⟨k, hk⟩ := exists_nat_mul_gt ((B / A + 1) ^ lam⁻¹) zero_lt_one
  let m : ℕ+ := ⟨k + 1, k.succ_pos⟩; have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hBA : 0 < B / A + 1 := add_pos_of_nonneg_of_pos (div_nonneg hB hA.le) zero_lt_one
  have hlt : (B / A + 1) ^ lam⁻¹ < (m : ℝ) := by change _ < ((k + 1 : ℕ) : ℝ); push_cast; linarith
  have hm : B / A < (m : ℝ) ^ lam := (lt_add_one (B / A)).trans_le (by
    simpa [← Real.rpow_mul hBA.le, hlam.ne'] using
      (Real.rpow_lt_rpow (Real.rpow_nonneg hBA.le _) hlt hlam).le)
  have hmul := (mul_le_mul_of_nonneg_right (h m) (Real.rpow_nonneg hm0.le lam)).trans_eq
    (by rw [mul_assoc, ← Real.rpow_add hm0, neg_add_cancel, Real.rpow_zero, mul_one])
  linarith [(div_lt_iff₀ hA).mp hm]
private lemma not_hasStrongPolyDichotomy_ambient_of_fixed {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {B : ℕ+ → (X ≃L[ℝ] X)} {v : X} (hv : v ≠ 0)
    (hfix : ∀ m : ℕ+, pnatCocycle B m 1 v = v) :
    ¬ HasStrongPolyDichotomy (fun _ ↦ ModuleNorm.ambient ℝ X) B := by
  intro hdich; rcases hasStrongPolyDichotomy_iff.mp hdich with ⟨P, K, a, lam, hdich⟩
  rcases hasStrongPolyDichotomyWith_iff.mp hdich with ⟨hK, hlam, _, _, hComm, hd, _⟩
  have hB : 0 ≤ K * ‖v‖ := mul_nonneg hK.le (norm_nonneg v)
  have hu : ‖(ContinuousLinearMap.id ℝ X - P 1) v‖ ≤ 0 :=
    nonpos_of_forall_le_rpow_neg hB hlam fun m ↦ by
      have hback : pnatCocycle B 1 m ((ContinuousLinearMap.id ℝ X - P m) v) =
          (ContinuousLinearMap.id ℝ X - P 1) v := by
        have := pnatCocycle_id_sub_proj_apply hComm m 1 v; rw [hfix m] at this
        rw [← this, pnatCocycle_comp_apply, pnatCocycle_self, ContinuousLinearEquiv.refl_apply]
      simpa only [ModuleNorm.ambient_apply, PNat.one_coe, Nat.cast_one, div_one, hback,
        mul_right_comm K _ ‖v‖] using (hd m 1 m.pos).2 v
  have hPv : P 1 v = v := (sub_eq_zero.mp (norm_le_zero_iff.mp hu)).symm
  exact hv (norm_le_zero_iff.mp (nonpos_of_forall_le_rpow_neg hB hlam fun m ↦ by
    simpa only [ModuleNorm.ambient_apply, PNat.one_coe, Nat.cast_one, div_one, hPv, hfix m,
      mul_right_comm K _ ‖v‖] using (hd m 1 m.pos).1 v))
end PlaneHelpers

section Examples1And2
/-- Coordinate projection `P(x_0, x_1) = (x_0, 0)` on `ExamplePlane` (`main.tex:957-960, 1547`). -/
noncomputable def exampleProj : ExamplePlane →L[ℝ] ExamplePlane := diagCLM 1 0
/-- Pointwise evaluation of `exampleProj` on `ExamplePlane`. -/
lemma exampleProj_apply (x : ExamplePlane) : exampleProj x = !₂[1 * x 0, 0 * x 1] := by rfl
@[simp] lemma exampleProj_zero (x : ExamplePlane) : exampleProj x 0 = x 0 := one_mul (x 0)
@[simp] lemma exampleProj_one (x : ExamplePlane) : exampleProj x 1 = 0 := zero_mul (x 1)
/-- `exampleProj` is idempotent (`P^2 = P`). -/
lemma isIdempotentElem_exampleProj : IsIdempotentElem exampleProj := by
  simp [IsIdempotentElem, exampleProj]
/-- Linear sequence `A_n = diag(n / (n + 1), (n + 1) / n)` from Example 1 (`main.tex:954-957`). -/
noncomputable def exampleDiscreteOp (n : ℕ+) : ExamplePlane ≃L[ℝ] ExamplePlane :=
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr n.pos).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  ContinuousLinearEquiv.equivOfInverse
    (diagCLM ((n : ℝ) / ((n : ℝ) + 1)) (((n : ℝ) + 1) / (n : ℝ)))
    (diagCLM (((n : ℝ) + 1) / (n : ℝ)) ((n : ℝ) / ((n : ℝ) + 1)))
    (fun x ↦ plane_ext (by simp; field_simp [hn, hn1]) (by simp; field_simp [hn, hn1]))
    (fun x ↦ plane_ext (by simp; field_simp [hn, hn1]) (by simp; field_simp [hn, hn1]))
private lemma coe_exampleDiscreteOp (n : ℕ+) :
    (exampleDiscreteOp n : ExamplePlane →L[ℝ] ExamplePlane) =
      diagCLM ((n : ℝ) / ((n : ℝ) + 1)) (((n : ℝ) + 1) / (n : ℝ)) := rfl
/-- Pointwise formula for `exampleDiscreteOp n x`. -/
lemma exampleDiscreteOp_apply (n : ℕ+) (x : ExamplePlane) : exampleDiscreteOp n x =
    !₂[((n : ℝ) / ((n : ℝ) + 1)) * x 0, (((n : ℝ) + 1) / (n : ℝ)) * x 1] := by rfl
/-- Continuous-time generator `A(t) = diag(-1 / t, 1 / t)` from Example 2 (`main.tex:1544-1547`). -/
noncomputable def exampleContGen (t : ℝ) : ExamplePlane →L[ℝ] ExamplePlane :=
  diagCLM (-1 / t) (1 / t)
/-- Pointwise formula for `exampleContGen t x`. -/
lemma exampleContGen_apply (t : ℝ) (x : ExamplePlane) :
    exampleContGen t x = !₂[(-1 / t) * x 0, (1 / t) * x 1] := by rfl
/-- `exampleContGen` is continuous on `[1, ∞)`. -/
theorem continuousOn_exampleContGen : ContinuousOn exampleContGen (Ici 1) := by
  have hd : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ici 1) :=
    continuousOn_id.inv₀ fun _ ht ↦ (zero_lt_one.trans_le ht).ne'
  rw [show exampleContGen = fun t : ℝ ↦ (-t⁻¹) • diagCLM 1 0 + t⁻¹ • diagCLM 0 1 from
    funext fun _ ↦ plane_clm_ext (fun _ ↦ by simp [exampleContGen, neg_div, one_div])
      (fun _ ↦ by simp [exampleContGen, one_div])]
  exact (hd.neg.smul continuousOn_const).add (hd.smul continuousOn_const)
/-- Evolution `T(t, s) = diag(s / t, t / s)` of `x' = exampleContGen(t) x` (`main.tex:1553`). -/
theorem contLinearEvol_exampleContGen {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) (x : ExamplePlane) :
    contLinearEvol exampleContGen t s x = !₂[(s / t) * x 0, (t / s) * x 1] := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  let u (r : ℝ) : ExamplePlane := (s / r) • !₂[x 0, 0] + (r / s) • !₂[0, x 1]
  have hu (r : ℝ) : u r = !₂[(s / r) * x 0, (r / s) * x 1] := plane_ext (by simp [u]) (by simp [u])
  have hsol : IsLinearODESolOnIciOne exampleContGen u :=
    isLinearODESolOnIciOne_iff.mpr fun r hr ↦ by
      have hr0 : 0 < r := zero_lt_one.trans_le hr
      have hd1 : HasDerivAt (fun τ : ℝ ↦ s / τ) (-(s / r ^ 2)) r := by
        simpa [div_eq_mul_inv, mul_neg, mul_comm s] using (hasDerivAt_inv hr0.ne').const_mul s
      refine (((hd1.smul_const !₂[x 0, 0]).add (((hasDerivAt_id' r).div_const s).smul_const
        !₂[0, x 1])).congr_deriv ?_).hasDerivWithinAt
      rw [hu r, exampleContGen_apply]
      exact plane_ext (by simp; field_simp [hr0.ne']) (by simp; field_simp [hr0.ne', hs0.ne'])
  have heq := hsol.eq_contLinearEvol continuousOn_exampleContGen ht hs
  rw [hu s, div_self hs0.ne', show (!₂[1 * x 0, 1 * x 1] : ExamplePlane) = x from
    plane_ext (one_mul _) (one_mul _)] at heq
  exact heq.symm.trans (hu t)
private lemma coe_contLinearEvol_exampleContGen {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    contLinearEvol exampleContGen t s = diagCLM (s / t) (t / s) :=
  plane_clm_ext (fun _ ↦ by rw [contLinearEvol_exampleContGen ht hs]; rfl)
    (fun _ ↦ by rw [contLinearEvol_exampleContGen ht hs]; rfl)
/-- Time-one discretization of `exampleContGen` equals `exampleDiscreteOp` (`main.tex:1559`). -/
theorem contTimeOneOp_exampleContGen :
    contTimeOneOp exampleContGen continuousOn_exampleContGen = exampleDiscreteOp := by
  funext n; ext x; have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  rw [contTimeOneOp_apply, contLinearEvol_exampleContGen (by linarith) hn1, exampleDiscreteOp_apply]
/-- Cocycle `\cA(m, n) = diag(n / m, m / n)` for `exampleDiscreteOp` (`main.tex:963-967`). -/
theorem pnatCocycle_exampleDiscreteOp_apply (m n : ℕ+) (x : ExamplePlane) :
    pnatCocycle exampleDiscreteOp m n x =
      !₂[((n : ℝ) / (m : ℝ)) * x 0, ((m : ℝ) / (n : ℝ)) * x 1] := by
  rw [← contTimeOneOp_exampleContGen, pnatCocycle_contTimeOneOp,
    contLinearEvol_exampleContGen (Nat.one_le_cast.mpr m.pos) (Nat.one_le_cast.mpr n.pos)]
/-- Dyadic block operator `B_n = \cA(2^{n+1}, 2^n)` of `exampleDiscreteOp` is `diag(1 / 2, 2)`. -/
theorem dyadicBlockOp_exampleDiscreteOp_apply (n : ℕ) (x : ExamplePlane) :
    dyadicBlockOp exampleDiscreteOp n x = !₂[(1 / 2 : ℝ) * x 0, 2 * x 1] := by
  rw [dyadicBlockOp_apply, pnatCocycle_exampleDiscreteOp_apply, coe_real_dyadicPNat,
    coe_real_dyadicPNat, pow_succ]; have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  exact plane_ext
    (by change ((2 : ℝ) ^ n / ((2 : ℝ) ^ n * 2)) * x 0 = (1 / 2 : ℝ) * x 0; field_simp [h2n])
    (by change (((2 : ℝ) ^ n * 2) / (2 : ℝ) ^ n) * x 1 = 2 * x 1; field_simp [h2n])
/-- `exampleContGen` admits `HasContNonunifStrongPolyDichotomyWith` (`K = a = lam = 1, ε = 0`). -/
theorem hasContNonunifStrongPolyDichotomyWith_exampleContGen :
    HasContNonunifStrongPolyDichotomyWith exampleContGen (fun _ ↦ exampleProj) 1 1 1 0 := by
  rw [hasContNonunifStrongPolyDichotomyWith_iff]
  refine ⟨zero_lt_one, zero_lt_one, le_rfl, le_rfl, fun _ _ ↦ isIdempotentElem_exampleProj,
    fun t s hs hst ↦ by simp [coe_contLinearEvol_exampleContGen (hs.trans hst) hs, exampleProj],
    fun t s hs hst ↦ ?_, fun t s hs hst ↦ ?_⟩
  · have ht : 1 ≤ t := hs.trans hst
    have hpos : 0 < s / t := div_pos (zero_lt_one.trans_le hs) (zero_lt_one.trans_le ht)
    rw [coe_contLinearEvol_exampleContGen ht hs, coe_contLinearEvol_exampleContGen hs ht,
      id_eq_diagCLM, exampleProj, diagCLM_sub, diagCLM_comp, diagCLM_comp]
    simp only [mul_one, mul_zero, sub_self, sub_zero, Real.rpow_zero, one_mul, Real.rpow_neg_one,
      inv_div]
    exact ⟨(norm_diagCLM_le _ _).trans_eq (by rw [abs_of_pos hpos, abs_zero, max_eq_left hpos.le]),
      (norm_diagCLM_le _ _).trans_eq (by rw [abs_zero, abs_of_pos hpos, max_eq_right hpos.le])⟩
  · rw [coe_contLinearEvol_exampleContGen (hs.trans hst) hs,
      coe_contLinearEvol_exampleContGen hs (hs.trans hst)]
    simpa only [Real.rpow_one, Real.rpow_zero, mul_one, one_mul] using
      norm_diagCLM_div_le (zero_lt_one.trans_le hs) hst
/-- `exampleContGen` admits a uniform strong polynomial dichotomy on `[1, ∞)` (`main.tex:1559`). -/
theorem hasContUnifStrongPolyDichotomy_exampleContGen :
    HasContUnifStrongPolyDichotomy exampleContGen :=
  hasContUnifStrongPolyDichotomy_iff.mpr
    ⟨fun _ ↦ exampleProj, 1, 1, 1, hasContNonunifStrongPolyDichotomyWith_exampleContGen⟩
private lemma contLyapunov_equiv_ambient (t : ℝ) (ht : 1 ≤ t) (x : ExamplePlane) :
    1 * ModuleNorm.ambient ℝ ExamplePlane x ≤ contLyapunovNormFamily continuousOn_exampleContGen
      hasContNonunifStrongPolyDichotomyWith_exampleContGen t x ∧
    contLyapunovNormFamily continuousOn_exampleContGen
      hasContNonunifStrongPolyDichotomyWith_exampleContGen t x ≤
      4 * ModuleNorm.ambient ℝ ExamplePlane x := by
  have hs := (contLyapunovNormFamily_spec continuousOn_exampleContGen
    hasContNonunifStrongPolyDichotomyWith_exampleContGen).1 t ht x
  exact ⟨by simpa only [ModuleNorm.ambient_apply, one_mul] using hs.1,
    hs.2.trans_eq (by simp only [ModuleNorm.ambient_apply, mul_zero, Real.rpow_zero]; ring)⟩
/-- `exampleContGen` admits a strong polynomial dichotomy under the Euclidean norm family. -/
theorem hasContStrongPolyDichotomy_ambient_exampleContGen :
    HasContStrongPolyDichotomy (fun _ ↦ ModuleNorm.ambient ℝ ExamplePlane) exampleContGen :=
  (hasContStrongPolyDichotomy_of_uniformEquiv zero_lt_one (by norm_num : (0 : ℝ) < 4)
    contLyapunov_equiv_ambient).mpr (hasContStrongPolyDichotomy_iff.mpr ⟨_, _, _, _,
      (contLyapunovNormFamily_spec continuousOn_exampleContGen
        hasContNonunifStrongPolyDichotomyWith_exampleContGen).2⟩)
/-- `exampleDiscreteOp` admits `HasNonunifStrongPolyDichotomyWith` (`K = a = lam = 1, ε = 0`). -/
theorem hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp :
    HasNonunifStrongPolyDichotomyWith exampleDiscreteOp (fun _ ↦ exampleProj) 1 1 1 0 := by
  have hc := hasContNonunifStrongPolyDichotomyWith_iff.mp
    hasContNonunifStrongPolyDichotomyWith_exampleContGen
  have hcoc (m n : ℕ+) : (pnatCocycle exampleDiscreteOp m n : ExamplePlane →L[ℝ] ExamplePlane) =
      contLinearEvol exampleContGen (m : ℝ) (n : ℝ) := by
    rw [← contTimeOneOp_exampleContGen, coe_pnatCocycle_contTimeOneOp]
  rw [hasNonunifStrongPolyDichotomyWith_iff]
  refine ⟨zero_lt_one, zero_lt_one, le_rfl, le_rfl, fun _ ↦ isIdempotentElem_exampleProj,
    fun n ↦ by simp [coe_exampleDiscreteOp, exampleProj],
    fun m n hnm ↦ ?_, fun m n hnm ↦ ?_⟩ <;> rw [hcoc m n, hcoc n m]
  · exact hc.2.2.2.2.2.2.1 (m : ℝ) (n : ℝ) (Nat.one_le_cast.mpr n.pos) (Nat.cast_le.mpr hnm)
  · exact hc.2.2.2.2.2.2.2 (m : ℝ) (n : ℝ) (Nat.one_le_cast.mpr n.pos) (Nat.cast_le.mpr hnm)
/-- `exampleDiscreteOp` admits a uniform strong polynomial dichotomy (`main.tex:969`). -/
theorem hasUnifStrongPolyDichotomy_exampleDiscreteOp :
    HasUnifStrongPolyDichotomy exampleDiscreteOp :=
  hasUnifStrongPolyDichotomy_iff.mpr
    ⟨fun _ ↦ exampleProj, 1, 1, 1, hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp⟩
/-- `exampleDiscreteOp` admits a strong polynomial dichotomy under the Euclidean norm sequence. -/
theorem hasStrongPolyDichotomy_ambient_exampleDiscreteOp :
    HasStrongPolyDichotomy (fun _ ↦ ModuleNorm.ambient ℝ ExamplePlane) exampleDiscreteOp :=
  hasStrongPolyDichotomy_ambient_of_unif hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp
private lemma coe_pnatCocycle_polyRescaleSeq_exampleDiscreteOp (τ : ℝ) (m n : ℕ+) :
    (pnatCocycle (polyRescaleSeq τ exampleDiscreteOp) m n : ExamplePlane →L[ℝ] ExamplePlane) =
      diagCLM (((m : ℝ) / (n : ℝ)) ^ (-1 - τ)) (((m : ℝ) / (n : ℝ)) ^ (1 - τ)) := by
  have hpos := div_pos ((Nat.cast_pos (α := ℝ)).mpr m.pos) ((Nat.cast_pos (α := ℝ)).mpr n.pos)
  refine plane_clm_ext (fun x ↦ ?_) (fun x ↦ ?_) <;>
    rw [ContinuousLinearEquiv.coe_coe, pnatCocycle_polyRescaleSeq,
      pnatCocycle_exampleDiscreteOp_apply]
  · change ((m : ℝ) / (n : ℝ)) ^ (-τ) * (((n : ℝ) / (m : ℝ)) * x 0) = _
    rw [show (n : ℝ) / (m : ℝ) = ((m : ℝ) / (n : ℝ)) ^ (-(1 : ℝ)) by
      rw [Real.rpow_neg_one, inv_div], ← mul_assoc, ← Real.rpow_add hpos,
      show -τ + -(1 : ℝ) = -1 - τ by ring]; rfl
  · change ((m : ℝ) / (n : ℝ)) ^ (-τ) * (((m : ℝ) / (n : ℝ)) * x 1) = _
    rw [← mul_assoc, ← Real.rpow_add_one hpos.ne', show -τ + 1 = 1 - τ by ring]; rfl
/-- Euclidean polynomial dichotomy spectrum of `exampleDiscreteOp` is `{-1, 1}` (`main.tex:969`). -/
theorem polyDichotomySpectrum_ambient_exampleDiscreteOp :
    polyDichotomySpectrum (fun _ ↦ ModuleNorm.ambient ℝ ExamplePlane) exampleDiscreteOp =
      {-1, 1} := by
  ext τ; simp only [mem_polyDichotomySpectrum_iff, mem_insert_iff, mem_singleton_iff]; constructor
  · intro hnot; by_contra hne; rcases not_or.mp hne with ⟨hne_neg, hne_pos⟩; apply hnot
    let p : ℝ := -1 - τ; let q : ℝ := 1 - τ; let lam : ℝ := min |p| |q|
    have hp0 : p ≠ 0 := fun h ↦ hne_neg (by dsimp [p] at h; linarith)
    have hq0 : q ≠ 0 := fun h ↦ hne_pos (by dsimp [q] at h; linarith)
    let sel (s : ℝ) : ℝ := if s < 0 then 1 else 0
    let P : ExamplePlane →L[ℝ] ExamplePlane := diagCLM (sel p) (sel q)
    have hsel_sq (s : ℝ) : sel s * sel s = sel s := by dsimp [sel]; split_ifs <;> norm_num
    have hsel_bd {s r : ℝ} (hs : s ≠ 0) (hsl : lam ≤ |s|) (hr : 1 ≤ r) :
        |r ^ s * sel s| ≤ r ^ (-lam) ∧ |r ^ (-s) * (1 - sel s)| ≤ r ^ (-lam) := by
      have hr0 : 0 < r := zero_lt_one.trans_le hr; dsimp [sel]; split_ifs with hlt
      · rw [mul_one, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
        exact ⟨Real.rpow_le_rpow_of_exponent_le hr (by linarith [abs_of_neg hlt]),
          by simp [(Real.rpow_pos_of_pos hr0 _).le]⟩
      · rw [sub_zero, mul_one, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
        exact ⟨by simp [(Real.rpow_pos_of_pos hr0 _).le], Real.rpow_le_rpow_of_exponent_le hr
          (by linarith [abs_of_pos (lt_of_le_of_ne (not_lt.mp hlt) hs.symm)])⟩
    have hrpow_bd {s r b : ℝ} (hr : 1 ≤ r) (hs : s ≤ b) : |r ^ s| ≤ r ^ b :=
      (abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) _)).trans_le
        (Real.rpow_le_rpow_of_exponent_le hr hs)
    have hge1 {m n : ℕ+} (hnm : n ≤ m) : 1 ≤ (m : ℝ) / (n : ℝ) :=
      (one_le_div ((Nat.cast_pos (α := ℝ)).mpr n.pos)).mpr (Nat.cast_le.mpr hnm)
    have hback (m n : ℕ+) :
        (pnatCocycle (polyRescaleSeq τ exampleDiscreteOp) n m : ExamplePlane →L[ℝ] ExamplePlane) =
          diagCLM (((m : ℝ) / (n : ℝ)) ^ (-p)) (((m : ℝ) / (n : ℝ)) ^ (-q)) := by
      have hp := div_pos ((Nat.cast_pos (α := ℝ)).mpr m.pos) ((Nat.cast_pos (α := ℝ)).mpr n.pos)
      rw [coe_pnatCocycle_polyRescaleSeq_exampleDiscreteOp, ← inv_div, Real.inv_rpow hp.le,
        Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, ← Real.rpow_neg hp.le]
    refine hasStrongPolyDichotomy_ambient_of_unif (P := fun _ ↦ P) (K := 1) (a := |τ| + 1)
      (lam := lam) (hasNonunifStrongPolyDichotomyWith_iff.mpr
      ⟨zero_lt_one, lt_min (abs_pos.mpr hp0) (abs_pos.mpr hq0),
        (min_le_left _ _).trans (by dsimp [p]; rw [show -1 - τ = -(τ + 1) by ring, abs_neg]
                                    exact (abs_add_le τ 1).trans_eq (by rw [abs_one])), le_rfl,
        fun _ ↦ by simp [IsIdempotentElem, P, hsel_sq],
        fun n ↦ by rw [← pnatCocycle_add_one_self (polyRescaleSeq τ exampleDiscreteOp) n,
          coe_pnatCocycle_polyRescaleSeq_exampleDiscreteOp]; simp [P, mul_comm],
        fun m n hnm ↦ ⟨?_, ?_⟩, fun m n hnm ↦ ⟨?_, ?_⟩⟩)
    · rw [coe_pnatCocycle_polyRescaleSeq_exampleDiscreteOp, diagCLM_comp, Real.rpow_zero,
        mul_one, one_mul]
      exact (norm_diagCLM_le _ _).trans (max_le (hsel_bd hp0 (min_le_left _ _) (hge1 hnm)).1
        (hsel_bd hq0 (min_le_right _ _) (hge1 hnm)).1)
    · rw [hback, id_eq_diagCLM, diagCLM_sub, diagCLM_comp, Real.rpow_zero, mul_one, one_mul]
      exact (norm_diagCLM_le _ _).trans (max_le (hsel_bd hp0 (min_le_left _ _) (hge1 hnm)).2
        (hsel_bd hq0 (min_le_right _ _) (hge1 hnm)).2)
    · rw [coe_pnatCocycle_polyRescaleSeq_exampleDiscreteOp, Real.rpow_zero, mul_one, one_mul]
      exact (norm_diagCLM_le _ _).trans (max_le (hrpow_bd (hge1 hnm) (by linarith [neg_le_abs τ]))
        (hrpow_bd (hge1 hnm) (by linarith [neg_le_abs τ])))
    · rw [hback, Real.rpow_zero, mul_one, one_mul]
      exact (norm_diagCLM_le _ _).trans (max_le
        (hrpow_bd (hge1 hnm) (by dsimp [p]; linarith [le_abs_self τ]))
        (hrpow_bd (hge1 hnm) (by dsimp [q]; linarith [le_abs_self τ])))
  · have hfix (τ₀ : ℝ) (v : ExamplePlane) (hv : v ≠ 0)
        (hv0 : ∀ m : ℕ+, diagCLM (((m : ℝ) / ((1 : ℕ+) : ℝ)) ^ (-1 - τ₀))
          (((m : ℝ) / ((1 : ℕ+) : ℝ)) ^ (1 - τ₀)) v = v) :
        ¬ HasStrongPolyDichotomy (fun _ ↦ ModuleNorm.ambient ℝ ExamplePlane)
          (polyRescaleSeq τ₀ exampleDiscreteOp) :=
      not_hasStrongPolyDichotomy_ambient_of_fixed hv fun m ↦ (DFunLike.congr_fun
        (coe_pnatCocycle_polyRescaleSeq_exampleDiscreteOp τ₀ m 1) v).trans (hv0 m)
    rintro (rfl | rfl)
    · exact hfix (-1) !₂[1, 0] (fun h ↦ by simpa using congrArg (· 0) h)
        fun _ ↦ plane_ext (by simp) (by simp)
    · exact hfix 1 !₂[0, 1] (fun h ↦ by simpa using congrArg (· 1) h)
        fun _ ↦ plane_ext (by simp) (by simp)
/-- Lyapunov-norm polynomial dichotomy spectrum of `exampleDiscreteOp` equals `{-1, 1}`. -/
theorem polyDichotomySpectrum_lyapunov_exampleDiscreteOp :
    polyDichotomySpectrum (polyLyapunovNormSeq hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp)
      exampleDiscreteOp = {-1, 1} := by
  have hspec := (polyLyapunovNormSeq_spec hasNonunifStrongPolyDichotomyWith_exampleDiscreteOp).1
  rw [← polyDichotomySpectrum_eq_of_uniformEquiv
    (S₁ := fun _ ↦ ModuleNorm.ambient ℝ ExamplePlane) zero_lt_one (by norm_num : (0 : ℝ) < 4)
    fun n x ↦ ⟨by simpa only [ModuleNorm.ambient_apply, one_mul] using (hspec n x).1,
      ((hspec n x).2).trans_eq (by simp only [ModuleNorm.ambient_apply, mul_zero, Real.rpow_zero]
                                   ring)⟩]
  exact polyDichotomySpectrum_ambient_exampleDiscreteOp
/-- Euclidean continuous polynomial dichotomy spectrum of `exampleContGen` equals `{-1, 1}`. -/
theorem contPolyDichotomySpectrum_ambient_exampleContGen :
    contPolyDichotomySpectrum (fun _ ↦ ModuleNorm.ambient ℝ ExamplePlane) exampleContGen =
      {-1, 1} :=
  (contPolyDichotomySpectrum_eq_polyDichotomySpectrum continuousOn_exampleContGen
    hasContStrongPolyDichotomy_ambient_exampleContGen.hasContPolyGrowth).trans
    (contTimeOneOp_exampleContGen ▸ polyDichotomySpectrum_ambient_exampleDiscreteOp)
/-- Lyapunov-norm continuous polynomial dichotomy spectrum of `exampleContGen` equals `{-1, 1}`. -/
theorem contPolyDichotomySpectrum_lyapunov_exampleContGen :
    contPolyDichotomySpectrum (contLyapunovNormFamily continuousOn_exampleContGen
      hasContNonunifStrongPolyDichotomyWith_exampleContGen) exampleContGen = {-1, 1} :=
  (contPolyDichotomySpectrum_eq_of_uniformEquiv zero_lt_one (by norm_num : (0 : ℝ) < 4)
    contLyapunov_equiv_ambient).symm.trans contPolyDichotomySpectrum_ambient_exampleContGen
/-- Perturbation sequence `g_n(x_0, x_1) = (c / (n + 1)) (ξ(x_0), ξ(x_1))` (`main.tex:972`). -/
noncomputable def exampleDiscretePerturbation (c : ℝ) (n : ℕ+) (x : ExamplePlane) : ExamplePlane :=
  !₂[(c / ((n : ℝ) + 1)) * exampleScalarBump (x 0), (c / ((n : ℝ) + 1)) * exampleScalarBump (x 1)]
/-- Definitional formula for `exampleDiscretePerturbation`. -/
lemma exampleDiscretePerturbation_def (c : ℝ) (n : ℕ+) (x : ExamplePlane) :
    exampleDiscretePerturbation c n x = !₂[(c / ((n : ℝ) + 1)) * exampleScalarBump (x 0),
      (c / ((n : ℝ) + 1)) * exampleScalarBump (x 1)] := by rfl
/-- For `0 < c ≤ 1`, `exampleDiscretePerturbation c` satisfies `IsPolyC11Perturbation 0 c 2`. -/
theorem isPolyC11Perturbation_exampleDiscretePerturbation {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    IsPolyC11Perturbation 0 c 2 (exampleDiscretePerturbation c) := by
  have heq (n : ℕ+) : exampleDiscretePerturbation c n =
      fun x ↦ (c / ((n : ℝ) + 1)) • exampleVecBump x := funext fun _ ↦ plane_ext rfl rfl
  have hb (n : ℕ+) := smul_exampleVecBump_bounds (by positivity : 0 ≤ c / ((n : ℝ) + 1))
  rw [isPolyC11Perturbation_iff]
  refine ⟨hc, by norm_num, fun n ↦ ?_, fun n ↦ heq n ▸ (hb n).1, fun n x ↦ ?_, fun n x y ↦ ?_⟩
  · rw [heq n]; exact ((contDiff_const : ContDiff ℝ ⊤ fun _ : ExamplePlane ↦
      c / ((n : ℝ) + 1)).smul contDiff_exampleVecBump).of_le le_top
  · rw [heq n, mul_zero, add_zero, Real.rpow_one]; exact (hb n).2.1 x
  · rw [heq n, mul_zero, add_zero, Real.rpow_one]
    exact (((hb n).2.2 x y).trans_eq (by ring : 2 * (c / ((n : ℝ) + 1)) * ‖x - y‖ =
      (2 * c / ((n : ℝ) + 1)) * ‖x - y‖)).trans (by gcongr; linarith)
/-- Semilinear perturbation `f(t, x) = (η / (t + 1)) (ξ(x_0), ξ(x_1))` (`main.tex:1565-1566`). -/
noncomputable def exampleContPerturbation (η : ℝ) (t : ℝ) (x : ExamplePlane) : ExamplePlane :=
  (η / (t + 1)) • !₂[exampleScalarBump (x 0), exampleScalarBump (x 1)]
/-- Definitional formula for `exampleContPerturbation`. -/
lemma exampleContPerturbation_def (η : ℝ) (t : ℝ) (x : ExamplePlane) :
    exampleContPerturbation η t x =
      (η / (t + 1)) • !₂[exampleScalarBump (x 0), exampleScalarBump (x 1)] := by rfl
/-- For `0 < η ≤ 1`, `exampleContPerturbation η` satisfies `IsContPolyC11Perturbation 0 η 2`. -/
theorem isContPolyC11Perturbation_exampleContPerturbation {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    IsContPolyC11Perturbation 0 η 2 (exampleContPerturbation η) := by
  have hb {t : ℝ} (ht : 1 ≤ t) :=
    smul_exampleVecBump_bounds (div_nonneg hη.le (by linarith) : 0 ≤ η / (t + 1))
  refine isContPolyC11Perturbation_iff.mpr ⟨hη, by norm_num,
    (contDiffOn_const.div (contDiff_fst.contDiffOn.add contDiffOn_const)
      (s := Ici (1 : ℝ) ×ˢ (univ : Set ExamplePlane)) fun p hp ↦ by linarith [mem_Ici.mp hp.1]).smul
      ((contDiff_exampleVecBump.comp contDiff_snd).contDiffOn.of_le le_top),
    fun t ht ↦ (hb ht).1, fun t ht x ↦ ?_, fun t ht x y ↦ ?_⟩ <;>
    (have ht0 : 0 < t := zero_lt_one.trans_le ht; rw [mul_zero, add_zero, Real.rpow_one])
  · exact ((hb ht).2.1 x).trans (div_le_div_of_nonneg_left hη.le ht0 (by linarith))
  · exact (((hb ht).2.2 x y).trans_eq (by ring : 2 * (η / (t + 1)) * ‖x - y‖ =
      (2 * η / (t + 1)) * ‖x - y‖)).trans (mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_left (by positivity) ht0 (by linarith)).trans
          (by gcongr; linarith)) (norm_nonneg _))
/-- `ℤ`-indexed extension of `exampleDiscreteOp` on `ℤ⁺ = Ici 0` (`main.tex:196, 973`). -/
noncomputable def exampleDiscreteOpInt (n : ℤ) : ExamplePlane ≃L[ℝ] ExamplePlane :=
  if 0 ≤ n then exampleDiscreteOp ⟨n.toNat + 1, Nat.succ_pos _⟩
  else ContinuousLinearEquiv.refl ℝ ExamplePlane
/-- Definitional formula for `exampleDiscreteOpInt`. -/
lemma exampleDiscreteOpInt_def (n : ℤ) :
    exampleDiscreteOpInt n = if 0 ≤ n then exampleDiscreteOp ⟨n.toNat + 1, Nat.succ_pos _⟩
      else ContinuousLinearEquiv.refl ℝ ExamplePlane := by rfl
private def natSuccPNat (k : ℕ) : ℕ+ := ⟨k + 1, k.succ_pos⟩
private lemma intCocycle_exampleDiscreteOpInt_apply {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (x : ExamplePlane) : intCocycle exampleDiscreteOpInt m n x =
      !₂[(((n : ℝ) + 1) / ((m : ℝ) + 1)) * x 0, (((m : ℝ) + 1) / ((n : ℝ) + 1)) * x 1] := by
  lift m to ℕ using hm; lift n to ℕ using hn
  have h0 (k : ℕ) : intCocycle exampleDiscreteOpInt (k : ℤ) 0 =
      pnatCocycle exampleDiscreteOp (natSuccPNat k) 1 := by
    induction k with
    | zero => exact (intCocycle_self _ 0).trans (pnatCocycle_self _ 1).symm
    | succ k ih =>
      refine ContinuousLinearEquiv.ext (funext fun z ↦ ?_)
      rw [Nat.cast_succ, intCocycle_add_one_left, ih,
        show natSuccPNat (k + 1) = natSuccPNat k + 1 from Subtype.ext rfl,
        show exampleDiscreteOpInt (k : ℤ) = exampleDiscreteOp (natSuccPNat k) by
          simp [exampleDiscreteOpInt_def, natSuccPNat], ← pnatCocycle_add_one_left]
  have hc (k : ℕ) : ((natSuccPNat k : ℕ+) : ℝ) = ((k : ℤ) : ℝ) + 1 := by
    change ((k + 1 : ℕ) : ℝ) = _; push_cast; rfl
  rw [← intCocycle_comp_apply exampleDiscreteOpInt (m : ℤ) 0 (n : ℤ),
    ← intCocycle_symm exampleDiscreteOpInt (n : ℤ) 0, h0 m, h0 n, pnatCocycle_symm,
    pnatCocycle_comp_apply, pnatCocycle_exampleDiscreteOp_apply, hc m, hc n]
private lemma coe_intCocycle_exampleDiscreteOpInt {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    (intCocycle exampleDiscreteOpInt m n : ExamplePlane →L[ℝ] ExamplePlane) =
      diagCLM (((n : ℝ) + 1) / ((m : ℝ) + 1)) (((m : ℝ) + 1) / ((n : ℝ) + 1)) :=
  plane_clm_ext (fun x ↦ congrArg (· 0) (intCocycle_exampleDiscreteOpInt_apply hm hn x))
    (fun x ↦ congrArg (· 1) (intCocycle_exampleDiscreteOpInt_apply hm hn x))
/-- Under `ε < lam`, `exampleDiscreteOpInt` admits NO nonuniform strong exponential dichotomy on
`ℤ⁺ = Ici 0` (`main.tex:973`). -/
theorem not_hasNonunifStrongExpDichotomyOnWith_lt_exampleDiscreteOp
    (P : ℤ → (ExamplePlane →L[ℝ] ExamplePlane)) (K a lam ε : ℝ) (hε : ε < lam) :
    ¬ HasNonunifStrongExpDichotomyOnWith (Ici 0) exampleDiscreteOpInt P K a lam ε := by
  intro hdich
  rcases hasNonunifStrongExpDichotomyOnWith_iff.mp hdich with ⟨hK, hlam, _, _, _, hComm, hd, _⟩
  have hmem (k : ℕ) : (k : ℤ) ∈ Ici (0 : ℤ) := mem_Ici.mpr (Nat.cast_nonneg k)
  have hproj (k : ℕ) (z : ExamplePlane) : intCocycle exampleDiscreteOpInt (k : ℤ) 0 (P 0 z) =
      P (k : ℤ) (intCocycle exampleDiscreteOpInt (k : ℤ) 0 z) := by
    induction k with
    | zero => simp [intCocycle_self]
    | succ k ih =>
      have hs := DFunLike.congr_fun (hComm k (hmem k) (mem_Ici.mpr (by positivity)))
        (intCocycle exampleDiscreteOpInt k 0 z)
      rw [Nat.cast_succ, intCocycle_add_one_left, ih, intCocycle_add_one_left]; exact hs
  let e₀ : ExamplePlane := !₂[1, 0]; have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_fst_plane]
  have hc_e₀ (k : ℕ) : ‖intCocycle exampleDiscreteOpInt (k : ℤ) 0 e₀‖ = 1 / ((k : ℝ) + 1) := by
    rw [intCocycle_exampleDiscreteOpInt_apply (Nat.cast_nonneg k) le_rfl]
    simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, Int.cast_zero,
      zero_add, Int.cast_natCast, norm_fst_plane]; exact abs_of_pos (by positivity)
  have hPe₀ : P 0 e₀ = e₀ := by
    by_contra hne
    have hu_pos : 0 < ‖e₀ - P 0 e₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    obtain ⟨k, hk_gt⟩ := exists_nat_mul_gt (K / ‖e₀ - P 0 e₀‖) (sub_pos.mpr hε)
    have hback : ((intCocycle exampleDiscreteOpInt 0 (k : ℤ) :
        ExamplePlane →L[ℝ] ExamplePlane).comp (ContinuousLinearMap.id ℝ ExamplePlane - P (k : ℤ)))
        (intCocycle exampleDiscreteOpInt (k : ℤ) 0 e₀) = e₀ - P 0 e₀ := by
      simp [intCocycle_comp_apply, intCocycle_self, ← hproj k e₀]
    have hbd := (hd (k : ℤ) (hmem k) 0 (mem_Ici.mpr le_rfl) (Nat.cast_nonneg k)).2
    have hu_le : ‖e₀ - P 0 e₀‖ * Real.exp ((lam - ε) * (k : ℝ)) ≤ K := by
      rw [← le_div_iff₀ (Real.exp_pos _), ← hback]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_; rw [hc_e₀ k]
      refine (mul_le_mul hbd (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by positivity)) (by positivity) (by positivity)).trans_eq ?_
      rw [Int.cast_natCast, Int.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg k), mul_one,
        show -lam * (k : ℝ) + ε * (k : ℝ) = -((lam - ε) * (k : ℝ)) by ring, Real.exp_neg,
        div_eq_mul_inv]
    nlinarith [(div_lt_iff₀ hu_pos).mp hk_gt,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((lam - ε) * (k : ℝ))) hu_pos.le]
  obtain ⟨m₀, hm₀⟩ := exists_nat_mul_gt (8 * K) (sq_pos_of_pos hlam)
  let m : ℕ := m₀ + 1; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hbd1 := (hd (m : ℤ) (hmem m) 0 (mem_Ici.mpr le_rfl) (Nat.cast_nonneg m)).1
  have h1_le : 1 / ((m : ℝ) + 1) ≤ K * Real.exp (-lam * (m : ℝ)) :=
    (by simp [ContinuousLinearMap.comp_apply, hPe₀, hc_e₀ m] :
      1 / ((m : ℝ) + 1) = ‖((intCocycle exampleDiscreteOpInt (m : ℤ) 0 :
        ExamplePlane →L[ℝ] ExamplePlane).comp (P 0)) e₀‖).trans_le
      ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [he₀, mul_one]; simpa using hbd1))
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (Real.exp_pos _), one_mul] at h1_le
  have hexp_low : (lam * (m : ℝ) / 2 + 1) ^ 2 ≤ Real.exp (lam * (m : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (lam * (m : ℝ) / 2)) 2).trans_eq
      (by rw [sq, ← Real.exp_add, add_halves])
  have hm_big : 8 * K < lam ^ 2 * (m : ℝ) := by
    have : (m₀ : ℝ) < (m : ℝ) := by dsimp [m]; push_cast; linarith
    nlinarith [sq_pos_of_pos hlam]
  nlinarith [mul_lt_mul_of_pos_right hm_big hm_pos,
    show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast m₀.succ_pos]
/-- `exampleDiscreteOpInt` admits no uniform strong exponential dichotomy on `ℤ⁺ = Ici 0`. -/
theorem not_hasUnifStrongExpDichotomyOn_exampleDiscreteOp :
    ¬ HasUnifStrongExpDichotomyOn (Ici 0) exampleDiscreteOpInt := fun hu ↦
  let ⟨P, K, a, lam, h⟩ := hasUnifStrongExpDichotomyOn_iff.mp hu
  not_hasNonunifStrongExpDichotomyOnWith_lt_exampleDiscreteOp P K a lam 0
    (hasNonunifStrongExpDichotomyOnWith_iff.mp h).2.1 h
/-- When `ε ≥ lam` is permitted (`K = a = lam = 1`, `ε = 2`, `P = 0`), `exampleDiscreteOpInt`
satisfies `HasNonunifStrongExpDichotomyOnWith (Ici 0)` (`main.tex:196, 973`). -/
theorem hasNonunifStrongExpDichotomyOnWith_ge_exampleDiscreteOp :
    HasNonunifStrongExpDichotomyOnWith (Ici 0) exampleDiscreteOpInt (fun _ ↦ 0) 1 1 1 2 := by
  have hnp {m n : ℤ} (hm : m ∈ Ici 0) (hn : n ∈ Ici 0) (hnm : n ≤ m) :
      ‖(intCocycle exampleDiscreteOpInt m n : ExamplePlane →L[ℝ] ExamplePlane)‖ ≤
        ((m : ℝ) + 1) / ((n : ℝ) + 1) ∧
      ‖(intCocycle exampleDiscreteOpInt n m : ExamplePlane →L[ℝ] ExamplePlane)‖ ≤
        ((m : ℝ) + 1) / ((n : ℝ) + 1) := by
    have hm0 : (0 : ℝ) ≤ m := Int.cast_nonneg hm; have hn0 : (0 : ℝ) ≤ n := Int.cast_nonneg hn
    rw [coe_intCocycle_exampleDiscreteOpInt hm hn, coe_intCocycle_exampleDiscreteOpInt hn hm]
    exact norm_diagCLM_div_le (by linarith) (by linarith [Int.cast_le (R := ℝ).mpr hnm])
  rw [hasNonunifStrongExpDichotomyOnWith_iff]
  refine ⟨zero_lt_one, zero_lt_one, le_rfl, by norm_num, fun _ _ ↦ mul_zero _,
    fun _ _ _ ↦ plane_clm_ext (fun _ ↦ by simp) (fun _ ↦ by simp),
    fun m hm n hn hnm ↦ ⟨by rw [ContinuousLinearMap.comp_zero, norm_zero]; positivity, ?_⟩,
    fun m hm n hn hnm ↦ ?_⟩
  · have hm0 : (0 : ℝ) ≤ m := Int.cast_nonneg hm; have hn0 : (0 : ℝ) ≤ n := Int.cast_nonneg hn
    rw [sub_zero, ContinuousLinearMap.comp_id, one_mul, abs_of_nonneg hm0]
    exact ((hnp hm hn hnm).2.trans (div_le_self (by linarith [Int.cast_le (R := ℝ).mpr hnm])
      (by linarith))).trans ((Real.add_one_le_exp m).trans (Real.exp_le_exp.mpr (by linarith)))
  · have hn0 := (Int.cast_nonneg_iff (R := ℝ)).mpr hn; have hle : (n : ℝ) ≤ m := Int.cast_le.mpr hnm
    have hdiv : ((m : ℝ) + 1) / ((n : ℝ) + 1) ≤ Real.exp ((m : ℝ) - n) :=
      ((div_le_iff₀ (by linarith)).mpr (by nlinarith) :
        ((m : ℝ) + 1) / ((n : ℝ) + 1) ≤ ((m : ℝ) - n) + 1).trans (Real.add_one_le_exp _)
    have hexp (z : ℝ) : Real.exp ((m : ℝ) - n) ≤ Real.exp ((m : ℝ) - n + 2 * |z|) :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
    simpa only [one_mul] using ⟨(hnp hm hn hnm).1.trans (hdiv.trans (hexp _)),
      (hnp hm hn hnm).2.trans (hdiv.trans (hexp _))⟩
/-- Existential form of `hasNonunifStrongExpDichotomyOnWith_ge_exampleDiscreteOp` on `Ici 0`. -/
theorem hasNonunifStrongExpDichotomyOn_unconstrained_exampleDiscreteOp :
    HasNonunifStrongExpDichotomyOn (Ici 0) exampleDiscreteOpInt :=
  hasNonunifStrongExpDichotomyOn_iff.mpr
    ⟨fun _ ↦ 0, 1, 1, 1, 2, hasNonunifStrongExpDichotomyOnWith_ge_exampleDiscreteOp⟩
end Examples1And2
end Papers.arxiv_2210_04804
