module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaditya V. Rangan, Leslie Greengard,
   "Robust ab initio solution of the cryo-EM reconstruction problem at low resolution with small
   data sets", arXiv:2209.06420, https://arxiv.org/abs/2209.06420. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2209_06420.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Volume Reconstruction, Principal-Mode Least Squares, QBP, MRA, and MSA

This module formalizes the volume reconstruction theory and lower-dimensional alignment models of
Rangan and Greengard (`arXiv:2209.06420v2`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms: weighted shell/full least squares (`shellLSQObjective`,
`fullLSQObjective`, `forall_le_fullLSQObjective_iff`, `gaussianRingMahalanobis`), principal-mode
least squares and commuting-diagram regimes (`ctfModPrincipalVol`, `projRHS`, `pmLSQObjective`,
`pmLSQObjective_ctfModPrincipalVol_eq_fullLSQObjective`, `sum_norm_sq_ctf_truncation_residual_le`,
`not_commuting_diagram_heterogeneous_ctf`, `commuting_diagram_full_radial_modes`,
`commuting_diagram_rank_one_ctf`, `commuting_diagram_noiseless`), quadrature back-propagation
(`qbpLocalObjective`, `qbpEstimator`, `qbpEstimator_unique_minimizer`, `qbpEstimator_const_one`),
and MRA/MSA (`msaSliceRay_piecewise`, `msaTrigCurve`, Vandermonde uniqueness, noiseless ML-AM
stability, underdetermined non-uniqueness, `msaCurveError`, and `vonMisesDensity`).

## Source correspondence

* `main.tex` (`arXiv:2209.06420v2`): Appendix A
  `\ref{sec_Variance_Scaling}` (lines 1514–1550), `\ref{sec_Volume_Reconstruction}`
  (`\label{eq_0lsq_orig}`, lines 1753–1965), `\ref{sec:qbp}` (lines
  1966–2028); Appendix B `\ref{sec_MRA}` (lines 2106–2127); Appendix C `\ref{sec_MSA}` and Figure
  `\ref{Fig_MSA_sheres_beta}` caption (lines 2128–2252, 2365–2389).

## Formalization notes

* `not_commuting_diagram_heterogeneous_ctf` refutes the unqualified commuting-diagram remark in
  `main.tex` (`arXiv:2209.06420v2`, lines 1952–1955) for `H < R`
  under noisy rank-`2` heterogeneous CTFs (`D.IsCompactSVD ctfMat`), while
  `commuting_diagram_full_radial_modes`, `commuting_diagram_rank_one_ctf`, and
  `commuting_diagram_noiseless` prove commutativity in all three valid regimes (`README.md`).
-/

public section
noncomputable section
namespace Papers.arxiv_2209_06420

open MeasureTheory Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix Real

variable {R NA H' H P Q d_vol d_img : ℕ}

/-! ### Section 1: Weighted Least-Squares Reconstruction and Gaussian Likelihood -/

/-- Weighted least-squares residual on a single radial frequency shell `r`. -/
def shellLSQObjective (w_r : ℝ) (ctf_r : Fin NA → ℝ)
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (b_r : Fin NA → EuclideanSpace ℂ (Fin d_img)) (f_r : EuclideanSpace ℂ (Fin d_vol)) : ℝ :=
  ∑ j, ‖((Real.sqrt w_r * ctf_r j : ℝ) : ℂ) • S_op j f_r - ((Real.sqrt w_r : ℝ) : ℂ) • b_r j‖ ^ 2
@[simp, grind =] theorem shellLSQObjective_apply {NA d_vol d_img : ℕ} (w_r ctf_r S_op b_r f_r) :
    shellLSQObjective (NA := NA) (d_vol := d_vol) (d_img := d_img) w_r ctf_r S_op b_r f_r = ∑ j,
      ‖((Real.sqrt w_r * ctf_r j : ℝ) : ℂ) • S_op j f_r -
        ((Real.sqrt w_r : ℝ) : ℂ) • b_r j‖ ^ 2 := by rfl

/-- Full radially weighted least-squares reconstruction objective across all `R` shells. -/
def fullLSQObjective (w : Fin R → ℝ) (ctfMat : Matrix (Fin R) (Fin NA) ℝ)
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (b : Fin NA → Fin R → EuclideanSpace ℂ (Fin d_img))
    (fF : Fin R → EuclideanSpace ℂ (Fin d_vol)) : ℝ :=
  ∑ r, shellLSQObjective (w r) (ctfMat r ·) S_op (b · r) (fF r)
theorem fullLSQObjective_def {R NA d_vol d_img : ℕ} (w ctfMat S_op b fF) :
    fullLSQObjective (R := R) (NA := NA) (d_vol := d_vol) (d_img := d_img) w ctfMat S_op b fF =
      ∑ r, shellLSQObjective (w r) (ctfMat r ·) S_op (b · r) (fF r) := by rfl
@[simp, grind =] theorem fullLSQObjective_apply {R NA d_vol d_img : ℕ} (w ctfMat S_op b fF) :
    fullLSQObjective (R := R) (NA := NA) (d_vol := d_vol) (d_img := d_img) w ctfMat S_op b fF =
      ∑ r, ∑ j, ‖((Real.sqrt (w r) * ctfMat r j : ℝ) : ℂ) • S_op j (fF r) -
        ((Real.sqrt (w r) : ℝ) : ℂ) • b j r‖ ^ 2 := by rfl

/-- Radial shell block decoupling of `fullLSQObjective` into independent `shellLSQObjective`s. -/
theorem forall_le_fullLSQObjective_iff (w : Fin R → ℝ) (ctfMat : Matrix (Fin R) (Fin NA) ℝ)
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (b : Fin NA → Fin R → EuclideanSpace ℂ (Fin d_img))
    (fF : Fin R → EuclideanSpace ℂ (Fin d_vol)) :
    (∀ fF', fullLSQObjective w ctfMat S_op b fF ≤ fullLSQObjective w ctfMat S_op b fF') ↔
      ∀ r f_r, shellLSQObjective (w r) (ctfMat r ·) S_op (b · r) (fF r) ≤
        shellLSQObjective (w r) (ctfMat r ·) S_op (b · r) f_r := by
  refine ⟨fun hmin r f_r ↦ ?_, fun hshell fF' ↦ Finset.sum_le_sum fun r _ ↦ hshell r (fF' r)⟩
  classical
  let g := fun x v ↦ shellLSQObjective (w x) (ctfMat x ·) S_op (b · x) v
  have h : (∑ x, g x (fF x)) ≤ ∑ x, g x (Function.update fF r f_r x) := by
    simpa only [fullLSQObjective_def, g] using hmin (Function.update fF r f_r)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase _ (fun x ↦ g x (Function.update fF r f_r x)) (Finset.mem_univ r),
    Function.update_self, show (∑ x ∈ Finset.univ.erase r, g x (Function.update fF r f_r x)) =
      ∑ x ∈ Finset.univ.erase r, g x (fF x) from Finset.sum_congr rfl fun x hx ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]] at h; linarith

/-- Quadratic Mahalanobis negative log-likelihood exponent under Gaussian ring noise. -/
def gaussianRingMahalanobis (fsigma dpsi : ℝ) (w : Fin R → ℝ) (ctfMat : Matrix (Fin R) (Fin NA) ℝ)
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (b : Fin NA → Fin R → EuclideanSpace ℂ (Fin d_img))
    (fF : Fin R → EuclideanSpace ℂ (Fin d_vol)) : ℝ :=
  ∑ r, ∑ j, ‖(ctfMat r j : ℂ) • S_op j (fF r) - b j r‖ ^ 2 / (2 * (fsigma ^ 2 / (w r * dpsi)))
@[simp, grind =] theorem gaussianRingMahalanobis_apply {R NA d_vol d_img : ℕ}
    (fsigma dpsi w ctfMat S_op b fF) :
    gaussianRingMahalanobis (R := R) (NA := NA) (d_vol := d_vol) (d_img := d_img)
      fsigma dpsi w ctfMat S_op b fF = ∑ r, ∑ j,
      ‖(ctfMat r j : ℂ) • S_op j (fF r) - b j r‖ ^ 2 / (2 * (fsigma ^ 2 / (w r * dpsi))) := by rfl

/-- Exact proportionality between `gaussianRingMahalanobis` and `fullLSQObjective`. -/
theorem gaussianRingMahalanobis_eq_mul_fullLSQObjective {fsigma dpsi : ℝ} {w : Fin R → ℝ}
    (hσ : 0 < fsigma) (hdpsi : 0 < dpsi) (hw : ∀ r, 0 < w r) (ctfMat : Matrix (Fin R) (Fin NA) ℝ)
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (b : Fin NA → Fin R → EuclideanSpace ℂ (Fin d_img))
    (fF : Fin R → EuclideanSpace ℂ (Fin d_vol)) :
    gaussianRingMahalanobis fsigma dpsi w ctfMat S_op b fF =
      (2 * fsigma ^ 2)⁻¹ * dpsi * fullLSQObjective w ctfMat S_op b fF := by
  simp only [gaussianRingMahalanobis_apply, fullLSQObjective_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((Real.sqrt (w r) * ctfMat r j : ℝ) : ℂ) • S_op j (fF r) -
      ((Real.sqrt (w r) : ℝ) : ℂ) • b j r =
      ((Real.sqrt (w r) : ℝ) : ℂ) • ((ctfMat r j : ℂ) • S_op j (fF r) - b j r) by
      rw [smul_sub, smul_smul]; push_cast; rfl,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hw r).le]
  have := hσ.ne'; have := hdpsi.ne'; have := (hw r).ne'; field_simp

/-- Minimizing `fullLSQObjective` is equivalent to maximizing the Gaussian likelihood. -/
theorem exp_neg_gaussianRingMahalanobis_le_iff {fsigma dpsi : ℝ} {w : Fin R → ℝ}
    (hσ : 0 < fsigma) (hdpsi : 0 < dpsi) (hw : ∀ r, 0 < w r) (ctfMat : Matrix (Fin R) (Fin NA) ℝ)
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (b : Fin NA → Fin R → EuclideanSpace ℂ (Fin d_img))
    (fF₁ fF₂ : Fin R → EuclideanSpace ℂ (Fin d_vol)) :
    Real.exp (-gaussianRingMahalanobis fsigma dpsi w ctfMat S_op b fF₂) ≤
      Real.exp (-gaussianRingMahalanobis fsigma dpsi w ctfMat S_op b fF₁) ↔
      fullLSQObjective w ctfMat S_op b fF₁ ≤ fullLSQObjective w ctfMat S_op b fF₂ := by
  rw [Real.exp_le_exp, neg_le_neg_iff,
    gaussianRingMahalanobis_eq_mul_fullLSQObjective hσ hdpsi hw,
    gaussianRingMahalanobis_eq_mul_fullLSQObjective hσ hdpsi hw,
    mul_le_mul_iff_right₀ (by positivity)]

/-! ### Section 2: Principal-Mode Least-Squares Reconstruction and Commuting Diagram -/

/-- CTF-modulated principal volume `G(h', h)` obtained by radially compressing `u'_{h'} ⊙ fF`. -/
def ctfModPrincipalVol (w : Fin R → ℝ) (U : Matrix (Fin R) (Fin H) ℝ)
    (D : Matrix.CompactSVD R NA H') (fF : Fin R → EuclideanSpace ℂ (Fin d_vol))
    (h' : Fin H') (h : Fin H) : EuclideanSpace ℂ (Fin d_vol) :=
  ∑ r, ((U r h * Real.sqrt (w r) * D.U r h' : ℝ) : ℂ) • fF r
@[simp, grind =] theorem ctfModPrincipalVol_apply {R NA H' H d_vol : ℕ} (w U D fF h' h) :
    ctfModPrincipalVol (R := R) (NA := NA) (H' := H') (H := H) (d_vol := d_vol) w U D fF h' h =
      ∑ r, ((U r h * Real.sqrt (w r) * D.U r h' : ℝ) : ℂ) • fF r := by rfl

/-- Radially projected translation-corrected image ring `[Uᵀ b_j]_h`. -/
def projRHS (w : Fin R → ℝ) (U : Matrix (Fin R) (Fin H) ℝ)
    (b : Fin NA → Fin R → EuclideanSpace ℂ (Fin d_img)) (j : Fin NA) (h : Fin H) :
    EuclideanSpace ℂ (Fin d_img) := ∑ r, ((U r h * Real.sqrt (w r) : ℝ) : ℂ) • b j r
@[simp, grind =] theorem projRHS_apply {R NA H d_img : ℕ} (w U b j h) :
    projRHS (R := R) (NA := NA) (H := H) (d_img := d_img) w U b j h =
      ∑ r, ((U r h * Real.sqrt (w r) : ℝ) : ℂ) • b j r := by rfl

/-- Principal-mode compressed least-squares objective over CTF-modulated principal volumes `G`. -/
def pmLSQObjective (U : Matrix (Fin R) (Fin H) ℝ) (D : Matrix.CompactSVD R NA H')
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (w : Fin R → ℝ) (b : Fin NA → Fin R → EuclideanSpace ℂ (Fin d_img))
    (G : Fin H' → Fin H → EuclideanSpace ℂ (Fin d_vol)) : ℝ :=
  ∑ j, ∑ h, ‖(∑ h', ((D.s h' * D.V j h' : ℝ) : ℂ) • S_op j (G h' h)) - projRHS w U b j h‖ ^ 2
@[simp, grind =] theorem pmLSQObjective_apply {R NA H' H d_vol d_img : ℕ} (U D S_op w b G) :
    pmLSQObjective (R := R) (NA := NA) (H' := H') (H := H) (d_vol := d_vol) (d_img := d_img)
      U D S_op w b G = ∑ j, ∑ h, ‖(∑ h', ((D.s h' * D.V j h' : ℝ) : ℂ) • S_op j (G h' h)) -
        projRHS w U b j h‖ ^ 2 := by rfl

private lemma sum_s_V_smul_ctfModPrincipalVol (w : Fin R → ℝ) (U : Matrix (Fin R) (Fin H) ℝ)
    (D : Matrix.CompactSVD R NA H')
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (fF : Fin R → EuclideanSpace ℂ (Fin d_vol)) (j : Fin NA) (h : Fin H) :
    (∑ h', ((D.s h' * D.V j h' : ℝ) : ℂ) • S_op j (ctfModPrincipalVol w U D fF h' h)) =
      ∑ r, ((U r h * Real.sqrt (w r) * D.eval r j : ℝ) : ℂ) • S_op j (fF r) := by
  simp only [ctfModPrincipalVol_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.CompactSVD.eval_apply]; congr 1; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_norm_sq_orthonormalCols_mul_le {U : Matrix (Fin R) (Fin H) ℝ}
    (hU : U.IsOrthonormalCols) (z : Fin R → ℂ) :
    (∑ h, ‖∑ r, (U r h : ℂ) * z r‖ ^ 2) ≤ ∑ r, ‖z r‖ ^ 2 := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  let u : Fin H → EuclideanSpace ℂ (Fin R) := fun h ↦ WithLp.toLp 2 fun r ↦ (U r h : ℂ)
  have hu : Orthonormal ℂ u := orthonormal_iff_ite.mpr fun h₁ h₂ ↦ by
    have hreal : (∑ r, U r h₂ * U r h₁) = if h₁ = h₂ then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using congr_fun (congr_fun hUtU h₂) h₁
    have hcast := congr_arg (Complex.ofReal : ℝ → ℂ) hreal
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    split_ifs at hcast ⊢ <;> simpa [u, dotProduct, mul_comm] using hcast
  simpa [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, PiLp.norm_sq_eq_of_L2]
    using hu.sum_inner_products_le (s := Finset.univ) (WithLp.toLp 2 z)
private lemma sum_norm_sq_orthonormalCols_smul_le {d : ℕ} {U : Matrix (Fin R) (Fin H) ℝ}
    (hU : U.IsOrthonormalCols) (v : Fin R → EuclideanSpace ℂ (Fin d)) :
    (∑ h, ‖∑ r, (U r h : ℂ) • v r‖ ^ 2) ≤ ∑ r, ‖v r‖ ^ 2 := by
  simp_rw [PiLp.norm_sq_eq_of_L2]; rw [Finset.sum_comm]; nth_rw 2 [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [Finset.sum_apply] using sum_norm_sq_orthonormalCols_mul_le hU (v · i)
private lemma sum_norm_sq_orthogonal_smul {d : ℕ} {U : Matrix (Fin R) (Fin R) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin R) ℝ) (v : Fin R → EuclideanSpace ℂ (Fin d)) :
    (∑ h, ‖∑ r, (U r h : ℂ) • v r‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin R) ℝ).mp hU
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin R) ℝ).mp hU
  have h1 := sum_norm_sq_orthonormalCols_smul_le (Matrix.isOrthonormalCols_iff.mpr hUtU) v
  have h2 := sum_norm_sq_orthonormalCols_smul_le (U := Uᵀ)
    (Matrix.isOrthonormalCols_iff.mpr (by simpa using hUUt)) fun h ↦ ∑ r', (U r' h : ℂ) • v r'
  have hinv : ∀ r, (∑ h, (Uᵀ h r : ℂ) • ∑ r', (U r' h : ℂ) • v r') = v r := fun r ↦ by
    simp_rw [Finset.smul_sum, smul_smul, Matrix.transpose_apply]; rw [Finset.sum_comm]
    have hrow : ∀ r', (∑ h, (U r h : ℂ) * (U r' h : ℂ)) = if r = r' then 1 else 0 := fun r' ↦ by
      have hreal : (∑ h, U r h * U r' h) = if r = r' then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hUUt r) r'
      have hcast := congr_arg (Complex.ofReal : ℝ → ℂ) hreal
      split_ifs at hcast ⊢ <;> simpa [Complex.ofReal_sum] using hcast
    simp [← Finset.sum_smul, hrow]
  simp_rw [hinv] at h2; exact le_antisymm h1 h2

/-- Full-rank equivalence between `pmLSQObjective` and `fullLSQObjective` when `H = R`. -/
theorem pmLSQObjective_ctfModPrincipalVol_eq_fullLSQObjective {U : Matrix (Fin R) (Fin R) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin R) ℝ) {ctfMat : Matrix (Fin R) (Fin NA) ℝ}
    {D : Matrix.CompactSVD R NA H'} (hD : ctfMat = D.eval)
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (w : Fin R → ℝ) (b : Fin NA → Fin R → EuclideanSpace ℂ (Fin d_img))
    (fF : Fin R → EuclideanSpace ℂ (Fin d_vol)) :
    pmLSQObjective U D S_op w b (ctfModPrincipalVol w U D fF) =
      fullLSQObjective w ctfMat S_op b fF := by
  subst hD; rw [pmLSQObjective_apply, fullLSQObjective_apply]
  symm; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]; symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [show ∀ h, (∑ h', ((D.s h' * D.V j h' : ℝ) : ℂ) •
      S_op j (ctfModPrincipalVol w U D fF h' h)) - projRHS w U b j h = ∑ r, (U r h : ℂ) •
        (((Real.sqrt (w r) * D.eval r j : ℝ) : ℂ) • S_op j (fF r) -
          ((Real.sqrt (w r) : ℝ) : ℂ) • b j r) from fun h ↦ by
    rw [sum_s_V_smul_ctfModPrincipalVol, projRHS_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [smul_sub, smul_smul, smul_smul]; push_cast; ring_nf]
  exact sum_norm_sq_orthogonal_smul hU _

/-- CTF SVD truncation template approximation bound under `U.IsOrthonormalCols` and `0 ≤ w r`. -/
theorem sum_norm_sq_ctf_truncation_residual_le {U : Matrix (Fin R) (Fin H) ℝ}
    (hU : U.IsOrthonormalCols) {w : Fin R → ℝ} (hw : ∀ r, 0 ≤ w r)
    (ctfMat : Matrix (Fin R) (Fin NA) ℝ) (D : Matrix.CompactSVD R NA H')
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (fF : Fin R → EuclideanSpace ℂ (Fin d_vol)) (j : Fin NA) :
    (∑ h, ‖(∑ r, ((U r h * Real.sqrt (w r) * ctfMat r j : ℝ) : ℂ) • S_op j (fF r)) -
        ∑ h', ((D.s h' * D.V j h' : ℝ) : ℂ) • S_op j (ctfModPrincipalVol w U D fF h' h)‖ ^ 2) ≤
      (∑ r, (ctfMat r j - D.eval r j) ^ 2) * ∑ r, w r * ‖S_op j (fF r)‖ ^ 2 := by
  simp_rw [show ∀ h, (∑ r, ((U r h * Real.sqrt (w r) * ctfMat r j : ℝ) : ℂ) • S_op j (fF r)) -
      (∑ h', ((D.s h' * D.V j h' : ℝ) : ℂ) • S_op j (ctfModPrincipalVol w U D fF h' h)) =
      ∑ r, (U r h : ℂ) • (((Real.sqrt (w r) * (ctfMat r j - D.eval r j) : ℝ) : ℂ) • S_op j (fF r))
    from fun h ↦ by
      rw [sum_s_V_smul_ctfModPrincipalVol, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← sub_smul, smul_smul]; congr 1; push_cast; ring]
  refine (sum_norm_sq_orthonormalCols_smul_le hU _).trans ?_
  have hnorm : ∀ r, ‖((Real.sqrt (w r) * (ctfMat r j - D.eval r j) : ℝ) : ℂ) •
      S_op j (fF r)‖ ^ 2 = (ctfMat r j - D.eval r j) ^ 2 * (w r * ‖S_op j (fF r)‖ ^ 2) :=
    fun r ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
        Real.sq_sqrt (hw r)]; ring
  simp_rw [hnorm]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun r' ↦ w r' * ‖S_op j (fF r')‖ ^ 2)
      (fun r' _ ↦ mul_nonneg (hw r') (sq_nonneg _)) (Finset.mem_univ r)) (sq_nonneg _)

/-- Genuine-carrier counterexample refuting the unqualified commuting-diagram claim (`H < R`). -/
theorem not_commuting_diagram_heterogeneous_ctf :
    ∃ (w : Fin 2 → ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ) (ctfMat : Matrix (Fin 2) (Fin 2) ℝ)
      (D : Matrix.CompactSVD 2 2 2)
      (S_op : Fin 2 → (EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1)))
      (b : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 1)) (fF_opt : Fin 2 → EuclideanSpace ℂ (Fin 1))
      (G_opt : Fin 2 → Fin 1 → EuclideanSpace ℂ (Fin 1)),
      (∀ r, 0 < w r) ∧ U.IsOrthonormalCols ∧ D.IsCompactSVD ctfMat ∧
      G_opt ∈ Set.range (ctfModPrincipalVol w U D) ∧
      (∀ fF, fullLSQObjective w ctfMat S_op b fF ≤ fullLSQObjective w ctfMat S_op b fF_opt ↔
        fF = fF_opt) ∧
      (∀ G, pmLSQObjective U D S_op w b G ≤ pmLSQObjective U D S_op w b G_opt ↔ G = G_opt) ∧
      G_opt ≠ ctfModPrincipalVol w U D fF_opt ∧
      (∑ r, ((U r 0 * Real.sqrt (w r) * ctfMat r 0 : ℝ) : ℂ) • S_op 0 (fF_opt r)) ≠
        ∑ h', ((D.s h' * D.V 0 h' : ℝ) : ℂ) • S_op 0 (G_opt h' 0) := by
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1; let w : Fin 2 → ℝ := ![1, 1]
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1 / Real.sqrt 2], ![1 / Real.sqrt 2]]
  let ctfMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  let D : Matrix.CompactSVD 2 2 2 := ⟨1, ![1, 2], 1⟩
  let S_op : Fin 2 → (EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1)) := fun _ ↦ .id
  let b : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 1) := fun j r ↦ if j = 0 ∧ r = 1 then e₀ else 0
  let fF_opt : Fin 2 → EuclideanSpace ℂ (Fin 1) := 0
  let G_opt : Fin 2 → Fin 1 → EuclideanSpace ℂ (Fin 1) :=
    fun h' _ ↦ if h' = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) • e₀ else 0
  have hnorm1 : ∀ v : EuclideanSpace ℂ (Fin 1), ‖v‖ ^ 2 = ‖v.ofLp 0‖ ^ 2 := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  have he₀0 : e₀.ofLp 0 = 1 := by simp [e₀]
  refine ⟨w, U, ctfMat, D, S_op, b, fF_opt, G_opt, fun r ↦ by fin_cases r <;> norm_num [w],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    suffices (1 / Real.sqrt 2) * (1 / Real.sqrt 2) + (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 by
      simpa [U, Matrix.mul_apply, Fin.sum_univ_two] using this
    rw [← mul_two, ← sq, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  · rw [Matrix.CompactSVD.isCompactSVD_iff]
    refine ⟨by simp [D], by simp [D], fun i ↦ by fin_cases i <;> norm_num [D], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ctfMat, D, Matrix.CompactSVD.eval_apply, Fin.sum_univ_two]
  · refine ⟨![e₀, 0], ?_⟩; ext h' h i; fin_cases h' <;> fin_cases h <;> fin_cases i <;>
      simp [G_opt, ctfModPrincipalVol_apply, U, w, D, Fin.sum_univ_two]
  · intro fF
    have hfull : ∀ x, fullLSQObjective w ctfMat S_op b x =
        ‖(x 0).ofLp 0‖ ^ 2 + 1 + 4 * ‖(x 1).ofLp 0‖ ^ 2 := fun x ↦ by
      simp only [fullLSQObjective_apply, Fin.sum_univ_two, hnorm1]
      simp [w, ctfMat, S_op, b, he₀0]; ring
    have hf0 : fullLSQObjective w ctfMat S_op b fF_opt = 1 := by rw [hfull]; simp [fF_opt]
    rw [hfull fF, hf0]; refine ⟨fun hle ↦ ?_, fun hEq ↦ by rw [hEq, ← hfull fF_opt, hf0]⟩
    have h0 : (fF 0).ofLp 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖(fF 1).ofLp 0‖]) (sq_nonneg _)))
    have h1 : (fF 1).ofLp 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖(fF 0).ofLp 0‖]) (sq_nonneg _)))
    ext r i; fin_cases i; fin_cases r <;> simp [h0, h1, fF_opt]
  · intro G
    have hpm : ∀ X, pmLSQObjective U D S_op w b X =
        ‖(X 0 0).ofLp 0 - ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 + 4 * ‖(X 1 0).ofLp 0‖ ^ 2 :=
      fun X ↦ by
        simp only [pmLSQObjective_apply, projRHS_apply, Fin.sum_univ_two, Fin.sum_univ_one,
          hnorm1]; simp [U, D, S_op, w, b, he₀0]; ring
    have hG0 : (G_opt 0 0).ofLp 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [G_opt, he₀0]
    have hG1 : (G_opt 1 0).ofLp 0 = 0 := by simp [G_opt]
    have hpm0 : pmLSQObjective U D S_op w b G_opt = 0 := by rw [hpm]; simp [hG0, hG1]
    rw [hpm G, hpm0]; refine ⟨fun hle ↦ ?_, fun hEq ↦ by rw [hEq, ← hpm G_opt, hpm0]⟩
    have h0 : (G 0 0).ofLp 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖(G 1 0).ofLp 0‖]) (sq_nonneg _))))
    have h1 : (G 1 0).ofLp 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg ‖(G 0 0).ofLp 0 - ((1 / Real.sqrt 2 : ℝ) : ℂ)‖]) (sq_nonneg _)))
    ext h' h i; fin_cases h; fin_cases i; fin_cases h' <;> simp [h0, h1, hG0, hG1]
  · intro hEq; have h0 := congr_arg (·.ofLp 0) (congr_fun (congr_fun hEq 0) 0)
    simp [G_opt, he₀0, ctfModPrincipalVol_apply, fF_opt] at h0
  · intro hEq; have h0 := congr_arg (·.ofLp 0) hEq
    simp [fF_opt, D, S_op, G_opt, he₀0] at h0; norm_cast at h0
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- Valid commuting-diagram regime 1 (full radial modes `H = R` with orthogonal `U`). -/
theorem commuting_diagram_full_radial_modes {U : Matrix (Fin R) (Fin R) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin R) ℝ) {ctfMat : Matrix (Fin R) (Fin NA) ℝ}
    {D : Matrix.CompactSVD R NA H'} (hD : ctfMat = D.eval)
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (w : Fin R → ℝ) (b : Fin NA → Fin R → EuclideanSpace ℂ (Fin d_img))
    (fF_opt : Fin R → EuclideanSpace ℂ (Fin d_vol)) :
    ((∀ fF, fullLSQObjective w ctfMat S_op b fF_opt ≤ fullLSQObjective w ctfMat S_op b fF) ↔
      ∀ G ∈ Set.range (ctfModPrincipalVol w U D),
        pmLSQObjective U D S_op w b (ctfModPrincipalVol w U D fF_opt) ≤
          pmLSQObjective U D S_op w b G) ∧
      ∀ j h,
        (∑ h', ((D.s h' * D.V j h' : ℝ) : ℂ) • S_op j (ctfModPrincipalVol w U D fF_opt h' h)) =
          ∑ r, ((U r h * Real.sqrt (w r) * ctfMat r j : ℝ) : ℂ) • S_op j (fF_opt r) := by
  refine ⟨⟨?_, fun hmin fF ↦ ?_⟩,
    fun j h ↦ hD ▸ sum_s_V_smul_ctfModPrincipalVol w U D S_op fF_opt j h⟩
  · rintro hmin _ ⟨fF, rfl⟩
    rw [pmLSQObjective_ctfModPrincipalVol_eq_fullLSQObjective hU hD,
      pmLSQObjective_ctfModPrincipalVol_eq_fullLSQObjective hU hD]; exact hmin fF
  · rw [← pmLSQObjective_ctfModPrincipalVol_eq_fullLSQObjective hU hD S_op w b fF_opt,
      ← pmLSQObjective_ctfModPrincipalVol_eq_fullLSQObjective hU hD S_op w b fF]
    exact hmin _ ⟨fF, rfl⟩

private lemma lsq_normal_eq_and_pythagoras
    (T : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (y : Fin NA → EuclideanSpace ℂ (Fin d_img)) (x : EuclideanSpace ℂ (Fin d_vol)) :
    ((∀ x', (∑ j, ‖T j x - y j‖ ^ 2) ≤ ∑ j, ‖T j x' - y j‖ ^ 2) ↔
      ∀ z, (∑ j, (⟪T j z, T j x - y j⟫_ℂ).re) = 0) ∧
    ((∀ z, (∑ j, (⟪T j z, T j x - y j⟫_ℂ).re) = 0) →
      ∀ x', (∑ j, ‖T j x' - y j‖ ^ 2) = (∑ j, ‖T j x - y j‖ ^ 2) + ∑ j, ‖T j (x' - x)‖ ^ 2) := by
  have hexp : ∀ z (t : ℝ), (∑ j, ‖T j (x + (t : ℂ) • z) - y j‖ ^ 2) = (∑ j, ‖T j x - y j‖ ^ 2) +
      2 * t * (∑ j, (⟪T j z, T j x - y j⟫_ℂ).re) + t ^ 2 * ∑ j, ‖T j z‖ ^ 2 := fun z t ↦ by
    have hj : ∀ j, ‖T j (x + (t : ℂ) • z) - y j‖ ^ 2 =
        ‖T j x - y j‖ ^ 2 + 2 * t * (⟪T j z, T j x - y j⟫_ℂ).re + t ^ 2 * ‖T j z‖ ^ 2 :=
      fun j ↦ by
        rw [show T j (x + (t : ℂ) • z) - y j = (T j x - y j) + (t : ℂ) • T j z by
            rw [map_add, map_smul, sub_add_eq_add_sub],
          @norm_add_sq ℂ, RCLike.re_to_complex, inner_smul_right, Complex.re_ofReal_mul,
          ← inner_conj_symm, Complex.conj_re, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]; ring
    simp_rw [hj, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpyth : (∀ z, (∑ j, (⟪T j z, T j x - y j⟫_ℂ).re) = 0) → ∀ x',
      (∑ j, ‖T j x' - y j‖ ^ 2) = (∑ j, ‖T j x - y j‖ ^ 2) + ∑ j, ‖T j (x' - x)‖ ^ 2 :=
    fun horth x' ↦ by
      have h1 := hexp (x' - x) 1
      simp only [Complex.ofReal_one, one_smul, add_sub_cancel, mul_one, one_pow, one_mul,
        horth (x' - x), mul_zero, add_zero] at h1; exact h1
  refine ⟨⟨fun hmin z ↦ ?_, fun horth x' ↦ ?_⟩, hpyth⟩
  · set L : ℝ := ∑ j, (⟪T j z, T j x - y j⟫_ℂ).re; set Q : ℝ := ∑ j, ‖T j z‖ ^ 2
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hne : Q + 1 ≠ 0 := by positivity
    have hineq := hmin (x + ((-L / (Q + 1) : ℝ) : ℂ) • z); rw [hexp z (-L / (Q + 1))] at hineq
    change (∑ j, ‖T j x - y j‖ ^ 2) ≤
      (∑ j, ‖T j x - y j‖ ^ 2) + 2 * (-L / (Q + 1)) * L + (-L / (Q + 1)) ^ 2 * Q at hineq
    have hmul := mul_nonneg (by linarith : 0 ≤ 2 * (-L / (Q + 1)) * L + (-L / (Q + 1)) ^ 2 * Q)
      (sq_nonneg (Q + 1))
    rw [show (2 * (-L / (Q + 1)) * L + (-L / (Q + 1)) ^ 2 * Q) * (Q + 1) ^ 2 =
      -(L ^ 2 * (Q + 2)) by field_simp; ring] at hmul; nlinarith
  · rw [hpyth horth x']
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖T j (x' - x)‖]

/-- Valid commuting-diagram regime 2 (rank-1 CTF `H' = 1` for arbitrary `H` and noisy data). -/
theorem commuting_diagram_rank_one_ctf (U : Matrix (Fin R) (Fin H) ℝ)
    {ctfMat : Matrix (Fin R) (Fin NA) ℝ} {D : Matrix.CompactSVD R NA 1} (hD : ctfMat = D.eval)
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    {w : Fin R → ℝ} (hw : ∀ r, 0 < w r) (hU0 : ∀ r, D.U r 0 ≠ 0)
    (b : Fin NA → Fin R → EuclideanSpace ℂ (Fin d_img))
    {fF_opt : Fin R → EuclideanSpace ℂ (Fin d_vol)}
    (hfF : ∀ fF, fullLSQObjective w ctfMat S_op b fF_opt ≤ fullLSQObjective w ctfMat S_op b fF) :
    (∀ G, pmLSQObjective U D S_op w b (ctfModPrincipalVol w U D fF_opt) ≤
        pmLSQObjective U D S_op w b G) ∧
      (D.s 0 ≠ 0 →
        Function.Injective
          (fun x : EuclideanSpace ℂ (Fin d_vol) ↦ fun j : Fin NA ↦ (D.V j 0 : ℂ) • S_op j x) →
        ∀ G_opt, (∀ G, pmLSQObjective U D S_op w b G_opt ≤ pmLSQObjective U D S_op w b G) →
          G_opt = ctfModPrincipalVol w U D fF_opt ∧ ∀ j h,
            (∑ h', ((D.s h' * D.V j h' : ℝ) : ℂ) • S_op j (G_opt h' h)) =
              ∑ r, ((U r h * Real.sqrt (w r) * ctfMat r j : ℝ) : ℂ) • S_op j (fF_opt r)) := by
  subst hD
  let T : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)) :=
    fun j ↦ ((D.s 0 * D.V j 0 : ℝ) : ℂ) • S_op j
  let α : Fin R → ℝ := fun r ↦ Real.sqrt (w r) * D.U r 0
  have hα_ne : ∀ r, (α r : ℂ) ≠ 0 := fun r ↦
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.sqrt_pos.mpr (hw r)).ne' (hU0 r))
  have hshell_min := (forall_le_fullLSQObjective_iff w D.eval S_op b fF_opt).mp hfF
  have hT_shell : ∀ r j x, ((Real.sqrt (w r) * D.eval r j : ℝ) : ℂ) • S_op j x =
      T j ((α r : ℂ) • x) := fun r j x ↦ by
    simp only [T, α, Matrix.CompactSVD.eval_apply, Fin.sum_univ_one, LinearMap.smul_apply,
      map_smul, smul_smul]; congr 1; push_cast; ring
  have horth_r : ∀ r z,
      (∑ j, (⟪T j z, T j ((α r : ℂ) • fF_opt r) - ((Real.sqrt (w r) : ℝ) : ℂ) • b j r⟫_ℂ).re) =
        0 := fun r ↦
    (lsq_normal_eq_and_pythagoras T (fun j ↦ ((Real.sqrt (w r) : ℝ) : ℂ) • b j r)
      ((α r : ℂ) • fF_opt r)).1.mp fun x' ↦ by
        have htest := hshell_min r ((α r : ℂ)⁻¹ • x')
        simp only [shellLSQObjective_apply, hT_shell] at htest
        simpa [smul_inv_smul₀ (hα_ne r)] using htest
  have horth_h : ∀ h z,
      (∑ j, (⟪T j z, T j (ctfModPrincipalVol w U D fF_opt 0 h) - projRHS w U b j h⟫_ℂ).re) = 0 :=
    fun h z ↦ by
      simp_rw [show ∀ j, T j (ctfModPrincipalVol w U D fF_opt 0 h) - projRHS w U b j h =
          ∑ r, (U r h : ℂ) • (T j ((α r : ℂ) • fF_opt r) - ((Real.sqrt (w r) : ℝ) : ℂ) • b j r)
        from fun j ↦ by
          simp only [ctfModPrincipalVol_apply, projRHS_apply, α, map_sum, map_smul, smul_sub,
            Finset.sum_sub_distrib, smul_smul]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
          · congr 2; push_cast; ring
          · push_cast; rfl, inner_sum, Complex.re_sum]
      rw [Finset.sum_comm]; simp_rw [inner_smul_right, Complex.re_ofReal_mul, ← Finset.mul_sum,
        horth_r, mul_zero, Finset.sum_const_zero]
  have hpm_eq : ∀ G, pmLSQObjective U D S_op w b G =
      ∑ h, ∑ j, ‖T j (G 0 h) - projRHS w U b j h‖ ^ 2 := fun G ↦ by
    simp only [pmLSQObjective_apply, Fin.sum_univ_one, T, LinearMap.smul_apply]
    exact Finset.sum_comm
  have hpyth_h : ∀ h v, (∑ j, ‖T j v - projRHS w U b j h‖ ^ 2) =
      (∑ j, ‖T j (ctfModPrincipalVol w U D fF_opt 0 h) - projRHS w U b j h‖ ^ 2) +
        ∑ j, ‖T j (v - ctfModPrincipalVol w U D fF_opt 0 h)‖ ^ 2 :=
    fun h ↦ (lsq_normal_eq_and_pythagoras T (projRHS w U b · h) _).2 (horth_h h)
  refine ⟨fun G ↦ ?_, fun hs0 hinj G_opt hGopt ↦ ?_⟩
  · rw [hpm_eq, hpm_eq]; refine Finset.sum_le_sum fun h _ ↦ ?_; rw [hpyth_h h (G 0 h)]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      sq_nonneg ‖T j (G 0 h - ctfModPrincipalVol w U D fF_opt 0 h)‖]
  · have hG_eq : G_opt = ctfModPrincipalVol w U D fF_opt := by
      have hle_sum := hGopt (ctfModPrincipalVol w U D fF_opt); rw [hpm_eq, hpm_eq] at hle_sum
      simp_rw [hpyth_h _ (G_opt 0 _), Finset.sum_add_distrib] at hle_sum
      have hrem_sum :
          (∑ h, ∑ j, ‖T j (G_opt 0 h - ctfModPrincipalVol w U D fF_opt 0 h)‖ ^ 2) = 0 :=
        le_antisymm (by linarith)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      refine funext fun h' ↦ funext fun h ↦ ?_; fin_cases h'
      have hh0 := (Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hrem_sum h (Finset.mem_univ h)
      refine sub_eq_zero.mp (hinj (funext fun j ↦ ?_))
      have hj0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hh0 j (Finset.mem_univ j)))
      simp only [T, LinearMap.smul_apply] at hj0
      have hmul : (D.s 0 : ℂ) • (D.V j 0 : ℂ) •
          S_op j (G_opt 0 h - ctfModPrincipalVol w U D fF_opt 0 h) = 0 := by
        simpa [smul_smul, Complex.ofReal_mul] using hj0
      exact ((smul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hs0)).trans (by simp)
    exact ⟨hG_eq, fun j h ↦ hG_eq ▸ sum_s_V_smul_ctfModPrincipalVol w U D S_op fF_opt j h⟩

/-- Valid commuting-diagram regime 3 (noiseless/consistent observations `b` for arbitrary `U`). -/
theorem commuting_diagram_noiseless (U : Matrix (Fin R) (Fin H) ℝ)
    {ctfMat : Matrix (Fin R) (Fin NA) ℝ} {D : Matrix.CompactSVD R NA H'} (hD : ctfMat = D.eval)
    (S_op : Fin NA → (EuclideanSpace ℂ (Fin d_vol) →ₗ[ℂ] EuclideanSpace ℂ (Fin d_img)))
    (w : Fin R → ℝ) {b : Fin NA → Fin R → EuclideanSpace ℂ (Fin d_img)}
    {fF_true : Fin R → EuclideanSpace ℂ (Fin d_vol)}
    (hb : ∀ j r, b j r = (ctfMat r j : ℂ) • S_op j (fF_true r)) :
    fullLSQObjective w ctfMat S_op b fF_true = 0 ∧
      pmLSQObjective U D S_op w b (ctfModPrincipalVol w U D fF_true) = 0 ∧
      (∀ G, pmLSQObjective U D S_op w b (ctfModPrincipalVol w U D fF_true) ≤
        pmLSQObjective U D S_op w b G) ∧
      ∀ j h,
        (∑ h', ((D.s h' * D.V j h' : ℝ) : ℂ) • S_op j (ctfModPrincipalVol w U D fF_true h' h)) =
          ∑ r, ((U r h * Real.sqrt (w r) * ctfMat r j : ℝ) : ℂ) • S_op j (fF_true r) := by
  subst hD
  have hfull0 : fullLSQObjective w D.eval S_op b fF_true = 0 := by
    simp only [fullLSQObjective_apply, hb, smul_smul]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show ((Real.sqrt (w r) * D.eval r j : ℝ) : ℂ) =
      ((Real.sqrt (w r) : ℝ) : ℂ) * (D.eval r j : ℂ) by push_cast; rfl,
      sub_self, norm_zero, zero_pow two_ne_zero]
  have hpm0 : pmLSQObjective U D S_op w b (ctfModPrincipalVol w U D fF_true) = 0 := by
    simp only [pmLSQObjective_apply]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun h _ ↦ ?_
    rw [sum_s_V_smul_ctfModPrincipalVol, projRHS_apply, show (∑ r,
        ((U r h * Real.sqrt (w r) * D.eval r j : ℝ) : ℂ) • S_op j (fF_true r)) =
        ∑ r, ((U r h * Real.sqrt (w r) : ℝ) : ℂ) • b j r from
      Finset.sum_congr rfl fun _ _ ↦ by rw [hb, smul_smul]; push_cast; rfl,
      sub_self, norm_zero, zero_pow two_ne_zero]
  exact ⟨hfull0, hpm0, fun _ ↦ hpm0.symm ▸
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    fun j h ↦ sum_s_V_smul_ctfModPrincipalVol w U D S_op fF_true j h⟩

/-! ### Section 3: Quadrature Back-Propagation (QBP) Local CTF-Weighted MLE -/

/-- Local weighted CTF least-squares objective around a spherical quadrature node. -/
def qbpLocalObjective (w c : Fin P → ℝ) (y : Fin P → ℂ) (z : ℂ) : ℝ :=
  ∑ p, w p * ‖(c p : ℂ) * z - y p‖ ^ 2
@[simp, grind =] theorem qbpLocalObjective_apply (w c : Fin P → ℝ) (y : Fin P → ℂ) (z : ℂ) :
    qbpLocalObjective w c y z = ∑ p, w p * ‖(c p : ℂ) * z - y p‖ ^ 2 := by rfl

/-- Closed-form QBP local CTF-weighted estimator `(∑ w_p c_p y_p) / (∑ w_p c_p²)`. -/
def qbpEstimator (w c : Fin P → ℝ) (y : Fin P → ℂ) : ℂ :=
  (∑ p, ((w p * c p : ℝ) : ℂ) * y p) / ((∑ p, w p * c p ^ 2 : ℝ) : ℂ)
theorem qbpEstimator_def (w c : Fin P → ℝ) (y : Fin P → ℂ) : qbpEstimator w c y =
    (∑ p, ((w p * c p : ℝ) : ℂ) * y p) / ((∑ p, w p * c p ^ 2 : ℝ) : ℂ) := by rfl

/-- Exact quadratic excess identity around `qbpEstimator`. -/
theorem qbpLocalObjective_sub_qbpEstimator {w c : Fin P → ℝ}
    (hden : 0 < ∑ p, w p * c p ^ 2) (y : Fin P → ℂ) (z : ℂ) :
    qbpLocalObjective w c y z - qbpLocalObjective w c y (qbpEstimator w c y) =
      (∑ p, w p * c p ^ 2) * ‖z - qbpEstimator w c y‖ ^ 2 := by
  set z₀ : ℂ := qbpEstimator w c y; set S : ℝ := ∑ p, w p * c p ^ 2
  have hSz₀ : (S : ℂ) * z₀ = ∑ p, ((w p * c p : ℝ) : ℂ) * y p :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hden.ne')
  have hterm : ∀ p, w p * ‖(c p : ℂ) * z - y p‖ ^ 2 - w p * ‖(c p : ℂ) * z₀ - y p‖ ^ 2 =
      (w p * c p ^ 2) * ‖z - z₀‖ ^ 2 + 2 * (star (z - z₀) *
        (((w p * c p ^ 2 : ℝ) : ℂ) * z₀ - ((w p * c p : ℝ) : ℂ) * y p)).re := fun p ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [qbpLocalObjective_apply, qbpLocalObjective_apply, ← Finset.sum_sub_distrib]; simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.re_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    show ((∑ p, ((w p * c p ^ 2 : ℝ) : ℂ)) * z₀ - ∑ p, ((w p * c p : ℝ) : ℂ) * y p) = 0 by
      rw [← Complex.ofReal_sum]; exact sub_eq_zero.mpr hSz₀,
    mul_zero, Complex.zero_re, mul_zero, add_zero]

/-- `qbpEstimator` is the unique global minimizer of `qbpLocalObjective`. -/
theorem qbpEstimator_unique_minimizer {w c : Fin P → ℝ}
    (hden : 0 < ∑ p, w p * c p ^ 2) (y : Fin P → ℂ) (z : ℂ) :
    qbpLocalObjective w c y (qbpEstimator w c y) ≤ qbpLocalObjective w c y z ∧
      (qbpLocalObjective w c y z ≤ qbpLocalObjective w c y (qbpEstimator w c y) ↔
        z = qbpEstimator w c y) := by
  have hdiff := qbpLocalObjective_sub_qbpEstimator hden y z
  exact ⟨by linarith [mul_nonneg hden.le (sq_nonneg ‖z - qbpEstimator w c y‖)],
    ⟨fun hle ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg ‖z - qbpEstimator w c y‖]))), fun hEq ↦ by rw [hEq]⟩⟩
/-- Under unit CTF (`c_p = 1`), `qbpEstimator` reduces to the weighted local sample average. -/
theorem qbpEstimator_const_one (w : Fin P → ℝ) (y : Fin P → ℂ) :
    qbpEstimator w (fun _ ↦ 1) y = (∑ p, (w p : ℂ) * y p) / ((∑ p, w p : ℝ) : ℂ) := by
  simp [qbpEstimator_def]

/-! ### Section 4: Multi-Reference Alignment (MRA) and Multi-Slice Alignment (MSA) -/

private lemma rotateImage2D_polarVec2D' (γ : ℝ) (fF : EuclideanSpace ℝ (Fin 2) → ℂ) (k ψ : ℝ) :
    rotateImage2D γ fF (polarVec2D k ψ) = fF (polarVec2D k (ψ - γ)) := by
  rw [rotateImage2D_apply, MeasureTheory.toLinearIsometryEquiv_so2Rotation_inv_polarVec2D]
/-- Single-ring rotational $L^2(0, 2\pi)$ norm invariance for MRA. -/
theorem integral_norm_sq_rotateImage2D_polarVec2D (γ : ℝ) (fF : EuclideanSpace ℝ (Fin 2) → ℂ)
    (k : ℝ) : (∫ ψ in (0 : ℝ)..(2 * π), ‖rotateImage2D γ fF (polarVec2D k ψ)‖ ^ 2) =
      ∫ ψ in (0 : ℝ)..(2 * π), ‖fF (polarVec2D k ψ)‖ ^ 2 := by
  simp_rw [rotateImage2D_polarVec2D']
  have hper : Function.Periodic (fun ψ : ℝ ↦ ‖fF (polarVec2D k ψ)‖ ^ 2) (2 * π) := fun ψ ↦ by
    dsimp only; rw [MeasureTheory.polarVec2D_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun ψ ↦ ‖fF (polarVec2D k ψ)‖ ^ 2) γ, zero_sub]
  simpa [sub_eq_add_neg, add_comm] using hper.intervalIntegral_add_eq (-γ) 0
/-- MRA angular Fourier–Bessel phase-shift relation under planar rotation by `γ`. -/
theorem mra_fbCoeff2D_rotateImage2D (γ : ℝ) (fF : EuclideanSpace ℝ (Fin 2) → ℂ) (q : ℤ) (k : ℝ) :
    MeasureTheory.fbCoeff2D (rotateImage2D γ fF) q k =
      Complex.exp (-Complex.I * (q : ℂ) * (γ : ℂ)) * MeasureTheory.fbCoeff2D fF q k := by
  rw [rotateImage2D_def, MeasureTheory.fbCoeff2D_comp_so2Rotation_inv]
/-- Positive-radius polar ray identity `polarVec2D k ψ = polarVec2D |k| ψ`. -/
theorem polarVec2D_eq_abs_of_pos {k : ℝ} (hk : 0 < k) (ψ : ℝ) :
    polarVec2D k ψ = polarVec2D |k| ψ := by rw [abs_of_pos hk]
/-- Negative-radius polar ray identity `polarVec2D k ψ = polarVec2D |k| (ψ + π)`. -/
theorem polarVec2D_eq_abs_add_pi_of_neg {k : ℝ} (hk : k < 0) (ψ : ℝ) :
    polarVec2D k ψ = polarVec2D |k| (ψ + π) := by
  ext i; fin_cases i
  · simp [MeasureTheory.polarVec2D_apply_zero, abs_of_neg hk, Real.cos_add_pi]
  · simp [MeasureTheory.polarVec2D_apply_one, abs_of_neg hk, Real.sin_add_pi]
/-- MSA 1D equatorial slice ray representation along `k ∈ ℝ \ {0}`. -/
theorem msaSliceRay_piecewise (fF : EuclideanSpace ℝ (Fin 2) → ℂ) (k ψ : ℝ) :
    (0 < k → fF (polarVec2D k ψ) = fF (polarVec2D |k| ψ)) ∧
      (k < 0 → fF (polarVec2D k ψ) = fF (polarVec2D |k| (ψ + π))) :=
  ⟨fun hk ↦ congr_arg fF (polarVec2D_eq_abs_of_pos hk ψ),
    fun hk ↦ congr_arg fF (polarVec2D_eq_abs_add_pi_of_neg hk ψ)⟩

/-- Bandlimited MSA trigonometric curve `∑_{q=-Q}^{+Q} g_q exp(i q ψ)` on `Fin (2 * Q + 1)`. -/
def msaTrigCurve (g : Fin (2 * Q + 1) → ℂ) (ψ : ℝ) : ℂ :=
  ∑ idx, g idx * Complex.exp (Complex.I * (((idx.val : ℤ) - (Q : ℤ)) : ℂ) * (ψ : ℂ))
theorem msaTrigCurve_def (g : Fin (2 * Q + 1) → ℂ) : msaTrigCurve g = fun ψ : ℝ ↦
    ∑ idx, g idx * Complex.exp (Complex.I * (((idx.val : ℤ) - (Q : ℤ)) : ℂ) * (ψ : ℂ)) := by rfl
@[simp, grind =] theorem msaTrigCurve_apply (g : Fin (2 * Q + 1) → ℂ) (ψ : ℝ) : msaTrigCurve g ψ =
    ∑ idx, g idx * Complex.exp (Complex.I * (((idx.val : ℤ) - (Q : ℤ)) : ℂ) * (ψ : ℂ)) := by rfl
/-- Every bandlimited MSA trigonometric curve is continuous on `ℝ`. -/
theorem continuous_msaTrigCurve (g : Fin (2 * Q + 1) → ℂ) : Continuous (msaTrigCurve g) := by
  rw [msaTrigCurve_def]; fun_prop
/-- Every bandlimited MSA trigonometric curve is `2π`-periodic. -/
theorem periodic_msaTrigCurve (g : Fin (2 * Q + 1) → ℂ) :
    Function.Periodic (msaTrigCurve g) (2 * π) := fun ψ ↦ by
  simp only [msaTrigCurve_apply]; refine Finset.sum_congr rfl fun idx _ ↦ congr_arg (g idx * ·) ?_
  let m : ℤ := (idx.val : ℤ) - (Q : ℤ)
  rw [show Complex.I * (((idx.val : ℤ) - (Q : ℤ)) : ℂ) * ((ψ + 2 * π : ℝ) : ℂ) =
      Complex.I * (((idx.val : ℤ) - (Q : ℤ)) : ℂ) * (ψ : ℂ) + (m : ℂ) * (2 * (π : ℂ) * Complex.I)
    by simp only [m]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma msaTrigCurve_eq_exp_mul_sum_pow (g : Fin (2 * Q + 1) → ℂ) (ψ : ℝ) :
    msaTrigCurve g ψ = Complex.exp (-Complex.I * (Q : ℂ) * (ψ : ℂ)) *
      ∑ idx, g idx * Complex.exp (Complex.I * (ψ : ℂ)) ^ (idx : ℕ) := by
  rw [msaTrigCurve_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [← Complex.exp_nat_mul, show Complex.exp (-Complex.I * (Q : ℂ) * (ψ : ℂ)) *
      (g idx * Complex.exp ((idx.val : ℂ) * (Complex.I * (ψ : ℂ)))) =
      g idx * (Complex.exp (-Complex.I * (Q : ℂ) * (ψ : ℂ)) *
        Complex.exp ((idx.val : ℂ) * (Complex.I * (ψ : ℂ)))) by ring, ← Complex.exp_add]
  congr 2; push_cast; ring
private lemma exp_I_mul_injOn_Ico_two_pi :
    Set.InjOn (fun ψ : ℝ ↦ Complex.exp (Complex.I * (ψ : ℂ))) (Set.Ico 0 (2 * π)) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hEq; rcases Complex.exp_eq_exp_iff_exists_int.mp hEq with ⟨n, hn⟩
  have hre : ψ₁ = ψ₂ + (n : ℝ) * (2 * π) := by
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hn :
      Complex.I * (ψ₁ : ℂ) = Complex.I * ((ψ₂ : ℂ) + (n : ℂ) * (2 * (π : ℂ))))
  have hn_lt : n < 1 := by
    exact_mod_cast (by nlinarith [hψ₁.1, hψ₁.2, hψ₂.1, hψ₂.2] : (n : ℝ) < 1)
  have hn_gt : -1 < n := by
    exact_mod_cast (by nlinarith [hψ₁.1, hψ₁.2, hψ₂.1, hψ₂.2] : (-1 : ℝ) < (n : ℝ))
  simpa [show n = 0 by omega] using hre

/-- Vandermonde uniqueness for `msaTrigCurve` on `2 * Q + 1` distinct unit-circle nodes. -/
theorem msaTrigCurve_unique_of_distinct_nodes {ψ_sample : Fin NA → ℝ}
    (emb : Fin (2 * Q + 1) ↪ Fin NA)
    (hdistinct : Function.Injective fun m ↦ Complex.exp (Complex.I * (ψ_sample (emb m) : ℂ)))
    {g₁ g₂ : Fin (2 * Q + 1) → ℂ}
    (heval : ∀ j, msaTrigCurve g₁ (ψ_sample j) = msaTrigCurve g₂ (ψ_sample j)) : g₁ = g₂ := by
  refine sub_eq_zero.mp (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hdistinct fun m ↦ ?_)
  have hm := heval (emb m)
  rw [msaTrigCurve_eq_exp_mul_sum_pow, msaTrigCurve_eq_exp_mul_sum_pow] at hm
  have hsub := sub_eq_zero.mpr (mul_left_cancel₀ (Complex.exp_ne_zero _) hm)
  rw [← Finset.sum_sub_distrib] at hsub; simpa [Pi.sub_apply, sub_mul] using hsub
/-- Vandermonde uniqueness for `2 * Q + 1` distinct sample angles in `[0, 2π)`. -/
theorem msaTrigCurve_unique_of_inj_Ico {ψ_sample : Fin NA → ℝ} (emb : Fin (2 * Q + 1) ↪ Fin NA)
    (hmem : ∀ m, ψ_sample (emb m) ∈ Set.Ico 0 (2 * π))
    (hinj : Function.Injective fun m ↦ ψ_sample (emb m)) {g₁ g₂ : Fin (2 * Q + 1) → ℂ}
    (heval : ∀ j, msaTrigCurve g₁ (ψ_sample j) = msaTrigCurve g₂ (ψ_sample j)) : g₁ = g₂ :=
  msaTrigCurve_unique_of_distinct_nodes emb
    (fun _ _ hEq ↦ hinj (exp_I_mul_injOn_Ico_two_pi (hmem _) (hmem _) hEq)) heval

/-- Least-squares MSA curve reconstruction objective at estimated angles `ψ_hat`. -/
def msaLSQObjective (ψ_hat : Fin NA → ℝ) (A_obs : Fin NA → ℂ) (g : Fin (2 * Q + 1) → ℂ) : ℝ :=
  ∑ j, ‖msaTrigCurve g (ψ_hat j) - A_obs j‖ ^ 2
@[simp, grind =] theorem msaLSQObjective_apply (ψ_hat : Fin NA → ℝ) (A_obs : Fin NA → ℂ)
    (g : Fin (2 * Q + 1) → ℂ) :
    msaLSQObjective ψ_hat A_obs g = ∑ j, ‖msaTrigCurve g (ψ_hat j) - A_obs j‖ ^ 2 := by rfl

/-- Noiseless MSA maximum-likelihood alignment stability starting at `g_true`. -/
theorem msa_noiseless_alignment_stability (g_true : Fin (2 * Q + 1) → ℂ) {ψ_true : Fin NA → ℝ}
    (hψ_true : ∀ j, ψ_true j ∈ Set.Icc 0 (2 * π)) {A_obs : Fin NA → ℂ}
    (hA : ∀ j, A_obs j = msaTrigCurve g_true (ψ_true j)) (j : Fin NA) :
    sInf ((fun ψ ↦ ‖A_obs j - msaTrigCurve g_true ψ‖) '' Set.Icc 0 (2 * π)) = 0 ∧
      ‖A_obs j - msaTrigCurve g_true (ψ_true j)‖ = 0 ∧
      ∀ ψ_hat_j : ℝ, ‖A_obs j - msaTrigCurve g_true ψ_hat_j‖ =
        sInf ((fun ψ ↦ ‖A_obs j - msaTrigCurve g_true ψ‖) '' Set.Icc 0 (2 * π)) →
        msaTrigCurve g_true ψ_hat_j = A_obs j ∧
          (Set.InjOn (msaTrigCurve g_true) (Set.Ico 0 (2 * π)) →
            ψ_true j ∈ Set.Ico 0 (2 * π) → ψ_hat_j ∈ Set.Ico 0 (2 * π) → ψ_hat_j = ψ_true j) := by
  have hat_true : ‖A_obs j - msaTrigCurve g_true (ψ_true j)‖ = 0 := by simp [hA j]
  have hlow : ∀ y ∈ (fun ψ ↦ ‖A_obs j - msaTrigCurve g_true ψ‖) '' Set.Icc 0 (2 * π), 0 ≤ y := by
    rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _
  have hinf0 : sInf ((fun ψ ↦ ‖A_obs j - msaTrigCurve g_true ψ‖) '' Set.Icc 0 (2 * π)) = 0 :=
    le_antisymm (csInf_le ⟨0, hlow⟩ ⟨ψ_true j, hψ_true j, hat_true⟩)
      (le_csInf ⟨_, ⟨ψ_true j, hψ_true j, rfl⟩⟩ hlow)
  refine ⟨hinf0, hat_true, fun ψ_hat_j hmin ↦ ?_⟩
  have heval : msaTrigCurve g_true ψ_hat_j = A_obs j :=
    (sub_eq_zero.mp (norm_eq_zero.mp (hmin.trans hinf0))).symm
  exact ⟨heval, fun hinj htrue hhat ↦ hinj hhat htrue (by rw [heval, hA j])⟩

/-- Noiseless MSA ML-AM reconstruction stability on `2 * Q + 1` distinct angles in `[0, 2π)`. -/
theorem msa_noiseless_reconstruction_unique_minimizer (g_true : Fin (2 * Q + 1) → ℂ)
    {ψ_true ψ_hat : Fin NA → ℝ} (hψ_true : ∀ j, ψ_true j ∈ Set.Icc 0 (2 * π))
    {A_obs : Fin NA → ℂ} (hA : ∀ j, A_obs j = msaTrigCurve g_true (ψ_true j))
    (halign : ∀ j, ‖A_obs j - msaTrigCurve g_true (ψ_hat j)‖ =
      sInf ((fun ψ ↦ ‖A_obs j - msaTrigCurve g_true ψ‖) '' Set.Icc 0 (2 * π)))
    (emb : Fin (2 * Q + 1) ↪ Fin NA) (hmem : ∀ m, ψ_hat (emb m) ∈ Set.Ico 0 (2 * π))
    (hinj : Function.Injective fun m ↦ ψ_hat (emb m)) :
    msaLSQObjective ψ_hat A_obs g_true = 0 ∧ ∀ g,
      msaLSQObjective ψ_hat A_obs g ≤ msaLSQObjective ψ_hat A_obs g_true ↔ g = g_true := by
  have hfit : ∀ j, msaTrigCurve g_true (ψ_hat j) = A_obs j := fun j ↦
    ((msa_noiseless_alignment_stability g_true hψ_true hA j).2.2 (ψ_hat j) (halign j)).1
  have hzero : msaLSQObjective ψ_hat A_obs g_true = 0 := by
    rw [msaLSQObjective_apply]; simp_rw [hfit]; simp
  refine ⟨hzero, fun g ↦ ?_⟩; rw [hzero]
  refine ⟨fun hle ↦ msaTrigCurve_unique_of_inj_Ico emb hmem hinj fun j ↦ ?_,
    fun hEq ↦ by rw [hEq, hzero]⟩
  have hsum0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j
    (Finset.mem_univ j)
  rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)), hfit j]

/-- Underdetermined MSA non-uniqueness whenever `NA < 2 * Q + 1`. -/
theorem msaTrigCurve_exists_ne_of_lt (hNA : NA < 2 * Q + 1) (ψ_sample : Fin NA → ℝ)
    (g_true : Fin (2 * Q + 1) → ℂ) : ∃ g_other, g_other ≠ g_true ∧
      ∀ j, msaTrigCurve g_other (ψ_sample j) = msaTrigCurve g_true (ψ_sample j) := by
  let L : (Fin (2 * Q + 1) → ℂ) →ₗ[ℂ] (Fin NA → ℂ) :=
    { toFun := fun g j ↦ msaTrigCurve g (ψ_sample j)
      map_add' := fun _ _ ↦ by ext; simp [msaTrigCurve_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext; simp [msaTrigCurve_apply, Finset.mul_sum, mul_assoc] }
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℂ, Module.finrank_fin_fun ℂ] at hle; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.ker_eq_bot.mp hnot_inj) with
    ⟨δ, hδ_ker, hδ_ne⟩
  exact ⟨g_true + δ, fun hEq ↦ hδ_ne (add_eq_left.mp hEq), fun j ↦
    congr_fun (show L (g_true + δ) = L g_true by
      rw [map_add, LinearMap.mem_ker.mp hδ_ker, add_zero]) j⟩

/-! ### Section 5: Symmetric Curve-to-Curve $L^2$ Chamfer Error and Von Mises Density -/

/-- Point-to-curve distance `inf_{ψ ∈ [0, 2π]} ‖z - G ψ‖` in `ℂ`. -/
def curvePointDist (G : ℝ → ℂ) (z : ℂ) : ℝ := sInf ((fun ψ ↦ ‖z - G ψ‖) '' Set.Icc 0 (2 * π))
@[simp, grind =] theorem curvePointDist_apply (G : ℝ → ℂ) (z : ℂ) :
    curvePointDist G z = sInf ((fun ψ ↦ ‖z - G ψ‖) '' Set.Icc 0 (2 * π)) := by rfl
/-- Directed squared curve-to-curve error `∫_{0}^{2π} d(G_target ← G_src(ψ))² dψ`. -/
def directedCurveError (G_target G_src : ℝ → ℂ) : ℝ :=
  ∫ ψ in (0 : ℝ)..(2 * π), curvePointDist G_target (G_src ψ) ^ 2
theorem directedCurveError_def (G_target G_src : ℝ → ℂ) : directedCurveError G_target G_src =
    ∫ ψ in (0 : ℝ)..(2 * π), curvePointDist G_target (G_src ψ) ^ 2 := by rfl
/-- Symmetric curve-to-curve $L^2$ Chamfer error `max(E(G₁ ← G₂), E(G₂ ← G₁))`. -/
def msaCurveError (G₁ G₂ : ℝ → ℂ) : ℝ := max (directedCurveError G₁ G₂) (directedCurveError G₂ G₁)
theorem msaCurveError_def (G₁ G₂ : ℝ → ℂ) :
    msaCurveError G₁ G₂ = max (directedCurveError G₁ G₂) (directedCurveError G₂ G₁) := by rfl

private lemma curvePointDist_lower (G : ℝ → ℂ) (z : ℂ) :
    ∀ y ∈ (fun ψ ↦ ‖z - G ψ‖) '' Set.Icc 0 (2 * π), 0 ≤ y := by
  rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _
private lemma curvePointDist_nonneg (G : ℝ → ℂ) (z : ℂ) : 0 ≤ curvePointDist G z :=
  le_csInf ⟨_, ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, rfl⟩⟩ (curvePointDist_lower G z)
private lemma continuous_curvePointDist (G : ℝ → ℂ) : Continuous (curvePointDist G) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun z₁ z₂ ↦ ?_).continuous
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, Complex.dist_eq]
  have hle : ∀ w₁ w₂ : ℂ, curvePointDist G w₁ - curvePointDist G w₂ ≤ ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    suffices curvePointDist G w₁ - ‖w₁ - w₂‖ ≤ curvePointDist G w₂ by linarith
    refine le_csInf ⟨_, ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, rfl⟩⟩ ?_; rintro _ ⟨ψ, hψ, rfl⟩
    have hcs : curvePointDist G w₁ ≤ ‖w₁ - G ψ‖ :=
      csInf_le ⟨0, curvePointDist_lower G w₁⟩ ⟨ψ, hψ, rfl⟩
    linarith [norm_sub_le_norm_sub_add_norm_sub w₁ w₂ (G ψ)]
  exact abs_sub_le_iff.mpr ⟨hle z₁ z₂, by simpa [norm_sub_rev] using hle z₂ z₁⟩
private lemma curvePointDist_eq_zero_iff {G : ℝ → ℂ} (hG : Continuous G) (z : ℂ) :
    curvePointDist G z = 0 ↔ z ∈ G '' Set.Icc 0 (2 * π) := by
  refine ⟨fun h0 ↦ ?_, fun ⟨ψ₀, hψ₀, hz⟩ ↦ ?_⟩
  · rcases isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩
      (continuous_const.sub hG).norm.continuousOn with ⟨ψ₀, hψ₀, hmin⟩
    have hmin_eq : ‖z - G ψ₀‖ = curvePointDist G z :=
      le_antisymm (le_csInf ⟨_, ⟨ψ₀, hψ₀, rfl⟩⟩ (by rintro _ ⟨ψ, hψ, rfl⟩; exact hmin hψ))
        (csInf_le ⟨0, curvePointDist_lower G z⟩ ⟨ψ₀, hψ₀, rfl⟩)
    exact ⟨ψ₀, hψ₀, (sub_eq_zero.mp (norm_eq_zero.mp (hmin_eq.trans h0))).symm⟩
  · subst hz; exact le_antisymm (csInf_le ⟨0, curvePointDist_lower G (G ψ₀)⟩ ⟨ψ₀, hψ₀, by simp⟩)
      (curvePointDist_nonneg G (G ψ₀))
private lemma directedCurveError_nonneg (G₁ G₂ : ℝ → ℂ) : 0 ≤ directedCurveError G₁ G₂ :=
  intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
private lemma intervalIntegral_eq_zero_iff_forall_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ ψ : ℝ, 0 ≤ f ψ) :
    (∫ ψ in (0 : ℝ)..(2 * π), f ψ) = 0 ↔ ∀ ψ ∈ Set.Icc 0 (2 * π), f ψ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hall ↦ ?_⟩
  · have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae Real.two_pi_pos.le
      (Filter.Eventually.of_forall hnn) (hf.intervalIntegrable 0 (2 * π))).mp h0
    rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc] at hae
    exact MeasureTheory.Measure.eqOn_Icc_of_ae_eq (μ := volume) Real.two_pi_pos.ne hae
      hf.continuousOn continuousOn_const
  · rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun ψ hψ ↦
      hall ψ (Set.Ioc_subset_Icc_self hψ)

/-- Nonnegativity of `msaCurveError`. -/
theorem msaCurveError_nonneg (G₁ G₂ : ℝ → ℂ) : 0 ≤ msaCurveError G₁ G₂ :=
  le_max_of_le_left (directedCurveError_nonneg G₁ G₂)
/-- Symmetry of `msaCurveError`. -/
theorem msaCurveError_comm (G₁ G₂ : ℝ → ℂ) : msaCurveError G₁ G₂ = msaCurveError G₂ G₁ :=
  max_comm _ _
/-- Exact zero characterization: `msaCurveError G₁ G₂ = 0` iff images over `[0, 2π]` coincide. -/
theorem msaCurveError_eq_zero_iff {G₁ G₂ : ℝ → ℂ} (hG₁ : Continuous G₁) (hG₂ : Continuous G₂) :
    msaCurveError G₁ G₂ = 0 ↔ G₁ '' Set.Icc 0 (2 * π) = G₂ '' Set.Icc 0 (2 * π) := by
  have hdir : ∀ {F₁ F₂ : ℝ → ℂ}, Continuous F₁ → Continuous F₂ →
      (directedCurveError F₁ F₂ = 0 ↔ F₂ '' Set.Icc 0 (2 * π) ⊆ F₁ '' Set.Icc 0 (2 * π)) := by
    intro F₁ F₂ hF₁ hF₂
    have hcont : Continuous fun ψ : ℝ ↦ curvePointDist F₁ (F₂ ψ) ^ 2 :=
      ((continuous_curvePointDist F₁).comp hF₂).pow 2
    rw [directedCurveError_def, intervalIntegral_eq_zero_iff_forall_Icc hcont fun _ ↦ sq_nonneg _]
    refine ⟨?_, fun hsub ψ hψ ↦ sq_eq_zero_iff.mpr
      ((curvePointDist_eq_zero_iff hF₁ (F₂ ψ)).mpr (hsub ⟨ψ, hψ, rfl⟩))⟩
    rintro hall _ ⟨ψ, hψ, rfl⟩
    exact (curvePointDist_eq_zero_iff hF₁ (F₂ ψ)).mp (sq_eq_zero_iff.mp (hall ψ hψ))
  have hmax : msaCurveError G₁ G₂ = 0 ↔
      directedCurveError G₁ G₂ = 0 ∧ directedCurveError G₂ G₁ = 0 := by
    rw [msaCurveError_def]
    exact ⟨fun h0 ↦ ⟨le_antisymm (h0 ▸ le_max_left _ _) (directedCurveError_nonneg G₁ G₂),
        le_antisymm (h0 ▸ le_max_right _ _) (directedCurveError_nonneg G₂ G₁)⟩,
      fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  rw [hmax, hdir hG₁ hG₂, hdir hG₂ hG₁, Set.Subset.antisymm_iff, and_comm]

private lemma image_Icc_two_pi_eq_range_of_periodic {G : ℝ → ℂ}
    (hper : Function.Periodic G (2 * π)) : G '' Set.Icc 0 (2 * π) = Set.range G := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_; rintro _ ⟨ψ, rfl⟩
  have h2pi : 0 < 2 * π := Real.two_pi_pos; let r : ℝ := Int.fract (ψ / (2 * π)) * (2 * π)
  refine ⟨r, ⟨mul_nonneg (Int.fract_nonneg _) h2pi.le,
    mul_le_of_le_one_left h2pi.le (Int.fract_lt_one _).le⟩, ?_⟩
  rw [show ψ = r + ⌊ψ / (2 * π)⌋ * (2 * π) by
    calc ψ = (ψ / (2 * π)) * (2 * π) := (div_mul_cancel₀ ψ h2pi.ne').symm
      _ = (Int.fract (ψ / (2 * π)) + ⌊ψ / (2 * π)⌋) * (2 * π) := by rw [Int.fract_add_floor]
      _ = r + ⌊ψ / (2 * π)⌋ * (2 * π) := by ring, hper.int_mul ⌊ψ / (2 * π)⌋ r]
/-- Phase-shift reparametrization invariance of `msaCurveError` on continuous periodic curves. -/
theorem msaCurveError_sub_right_eq_zero {G : ℝ → ℂ} (hG : Continuous G)
    (hper : Function.Periodic G (2 * π)) (γ : ℝ) :
    msaCurveError (fun ψ ↦ G (ψ - γ)) G = 0 := by
  have hper_shift : Function.Periodic (fun ψ ↦ G (ψ - γ)) (2 * π) := fun ψ ↦ by
    simpa [sub_add_eq_add_sub] using hper (ψ - γ)
  rw [msaCurveError_eq_zero_iff (by fun_prop) hG,
    image_Icc_two_pi_eq_range_of_periodic hper_shift, image_Icc_two_pi_eq_range_of_periodic hper]
  ext z; simp only [Set.mem_range]
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ - γ, hψ⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ + γ, by simpa using hψ⟩⟩

/-- Von Mises viewing-angle probability density `exp(β cos ψ) / (2π I₀(β))`. -/
def vonMisesDensity (β ψ : ℝ) : ℝ := Real.exp (β * Real.cos ψ) / (2 * π * Real.besselI 0 β)
theorem vonMisesDensity_def (β : ℝ) :
    vonMisesDensity β = fun ψ ↦ Real.exp (β * Real.cos ψ) / (2 * π * Real.besselI 0 β) := by rfl
@[simp, grind =] theorem vonMisesDensity_apply (β ψ : ℝ) :
    vonMisesDensity β ψ = Real.exp (β * Real.cos ψ) / (2 * π * Real.besselI 0 β) := by rfl
/-- Strict positivity of `vonMisesDensity` for all `β, ψ : ℝ`. -/
theorem vonMisesDensity_pos (β ψ : ℝ) : 0 < vonMisesDensity β ψ :=
  div_pos (Real.exp_pos _) (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos β))
/-- Exact normalization of `vonMisesDensity` over `[-π, π]`. -/
theorem integral_vonMisesDensity_neg_pi_to_pi (β : ℝ) :
    (∫ ψ in (-π)..π, vonMisesDensity β ψ) = 1 := by
  simp only [vonMisesDensity_apply, intervalIntegral.integral_div]
  have hbessel := Real.integral_exp_mul_cos_mul_cos β 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hbessel
  rw [hbessel]; exact div_self (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos β)).ne'
/-- Exact normalization of `vonMisesDensity` over `[0, 2π]`. -/
theorem integral_vonMisesDensity_zero_to_two_pi (β : ℝ) :
    (∫ ψ in (0 : ℝ)..(2 * π), vonMisesDensity β ψ) = 1 := by
  have hper : Function.Periodic (vonMisesDensity β) (2 * π) := fun ψ ↦ by
    simp [vonMisesDensity_apply, Real.cos_add_two_pi]
  rw [show (∫ ψ in (0 : ℝ)..(2 * π), vonMisesDensity β ψ) = ∫ ψ in (-π)..π, vonMisesDensity β ψ by
    simpa [show -π + 2 * π = π by ring] using (hper.intervalIntegral_add_eq (-π) 0).symm,
    integral_vonMisesDensity_neg_pi_to_pi]
/-- Uniform viewing-angle density `(2π)⁻¹` at concentration parameter `β = 0`. -/
theorem vonMisesDensity_zero_left (ψ : ℝ) : vonMisesDensity 0 ψ = (2 * π)⁻¹ := by
  simp [vonMisesDensity_apply, Real.besselI_zero]
/-- For `0 ≤ β`, `vonMisesDensity β` attains its minimum at `ψ = π` and maximum at `ψ = 0`. -/
theorem vonMisesDensity_extremal_bounds {β : ℝ} (hβ : 0 ≤ β) (ψ : ℝ) :
    vonMisesDensity β π ≤ vonMisesDensity β ψ ∧ vonMisesDensity β ψ ≤ vonMisesDensity β 0 := by
  have hden := mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos β)
  simp only [vonMisesDensity_apply, Real.cos_pi, Real.cos_zero, mul_neg, mul_one]
  exact ⟨div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [Real.neg_one_le_cos ψ])) hden.le,
    div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one ψ])) hden.le⟩
/-- Max-to-min density ratio `vonMisesDensity β 0 / vonMisesDensity β π = exp (2 * β)`. -/
theorem vonMisesDensity_ratio_zero_pi (β : ℝ) :
    vonMisesDensity β 0 / vonMisesDensity β π = Real.exp (2 * β) ∧
      vonMisesDensity 1 0 / vonMisesDensity 1 π = Real.exp 2 ∧
      vonMisesDensity 3 0 / vonMisesDensity 3 π = Real.exp 6 := by
  have hratio : ∀ b : ℝ, vonMisesDensity b 0 / vonMisesDensity b π = Real.exp (2 * b) :=
    fun b ↦ by
      have hden_ne := (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos b)).ne'
      simp only [vonMisesDensity_apply, Real.cos_zero, Real.cos_pi, mul_one, mul_neg]
      rw [div_div_div_cancel_right₀ hden_ne, ← Real.exp_sub]; congr 1; ring
  exact ⟨hratio β, by simpa using hratio 1,
    by simpa [show (2 : ℝ) * 3 = 6 by norm_num] using hratio 3⟩

end Papers.arxiv_2209_06420
