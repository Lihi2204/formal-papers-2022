module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Khasawneh, Mohammed F. Daqaq,
   "Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations",
   arXiv:2202.00351, https://arxiv.org/abs/2202.00351. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2202_00351.Model
public import Papers.arxiv_2202_00351.MultipleScales

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Jacobian Stability, Cyclic-Fold Bifurcations, and Potential-Shape Comparison

This module formalizes the steady-state Jacobian stability analysis, cyclic-fold bifurcation
loci (`Cf₁`, `Cf₂`, `Cf₃`), the intra-well cusp / linear-response threshold, effective bandwidth,
and potential-well shape comparisons for the bi-stable point wave energy absorber of Khasawneh
and Daqaq (`arXiv:2202.00351v1`), under standard Lean axioms.

## Main declarations

- **Intra-well stability and cyclic-fold loci (`Cf₂`, `Cf₃`)**: `intraSteadyJacobian`,
  `hasDerivAt_intraModulation`, `trace_intraSteadyJacobian`, `det_intraSteadyJacobian`,
  `charpoly_intraSteadyJacobian`, `intraFRCPoly`, `hasDerivAt_intraFRCPoly`,
  `deriv_intraFRCPoly_eq_det`, `intraSteadyJacobian_det_pos_iff_real_eigenvalues_neg`,
  `intraSteadyJacobian_nonreal_eigenvalue_re_eq`,
  `intraSteadyJacobian_complex_eigenvalue_re_neg`,
  `intraSteadyJacobian_det_neg_iff_exists_pos_eigenvalue`, `det_intraSteadyJacobian_eq_zero_iff`,
  `intraCyclicFoldSqPos`, `intraCyclicFoldSqNeg`, `det_intraSteadyJacobian_eq_zero_iff_roots`,
  `exists_intraCyclicFold_iff`, `intraCuspForceSq`, `intra_cusp_point`,
  `intra_frc_unique_and_stable_below_cusp`.
- **Inter-well stability and cyclic-fold locus (`Cf₁`)**: `interSteadyJacobian`,
  `hasDerivAt_interModulation`, `trace_interSteadyJacobian`, `charpoly_interSteadyJacobian`,
  `interFRCPoly`, `hasDerivAt_interFRCPoly`, `interCyclicFoldPolyExact`,
  `interCyclicFoldPolyPrinted`, `interCyclicFoldPolyExact_sub_printed`,
  `deriv_interFRCPoly_eq_interCyclicFoldPolyExact`,
  `det_interSteadyJacobian_eq_deriv_interFRCPoly`,
  `det_interSteadyJacobian_eq_interCyclicFoldPolyExact`,
  `interSteadyJacobian_det_pos_iff_real_eigenvalues_neg`,
  `interSteadyJacobian_complex_eigenvalue_re_neg`,
  `interSteadyJacobian_det_neg_iff_exists_pos_eigenvalue`,
  `exists_interCyclicFold_and_upper_branch_stable`.
- **Effective bandwidth, potential-shape comparison, and intended-domain witness**:
  `effectiveBandwidthWidth`, `inEffectiveBandwidth`, `effectiveBandwidthWidth_pos_iff`,
  `exists_inEffectiveBandwidth_iff`, `potential_shape_comparison`,
  `avgPower_interWellResponse_strictMono_amp`, `intraCuspForceSq_strictAnti_nonlin`,
  `exists_bifurcationStability_table2_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.00351v1`):
- `\label{sec:bifurcations}`: steady-state Jacobian matrices and eigenvalue criteria.
- `\label{eq: CF1}`: `interCyclicFoldPolyExact`, `interCyclicFoldPolyPrinted`,
  `det_interSteadyJacobian_eq_interCyclicFoldPolyExact`,
  `exists_interCyclicFold_and_upper_branch_stable`.
- `\label{eq: intra-well CF loci}`: `det_intraSteadyJacobian_eq_zero_iff_roots`,
  `exists_intraCyclicFold_iff`.
- `\label{sec: maps}`: `intraCuspForceSq`, `intra_frc_unique_and_stable_below_cusp`,
  `effectiveBandwidthWidth`, `inEffectiveBandwidth`, `potential_shape_comparison`,
  `avgPower_interWellResponse_strictMono_amp`, `exists_bifurcationStability_table2_witness`.
-/

public section

namespace Papers.arxiv_2202_00351

/-! ### Private spectral helpers for `2 × 2` real matrices -/

private lemma charpoly_fin2_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly =
      Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    map_add, map_sub, map_mul]
  ring

private lemma eval_charpoly_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) (d lam : ℝ)
    (htr : M.trace = -2 * d) :
    Polynomial.eval lam M.charpoly = lam ^ 2 + 2 * d * lam + M.det := by
  rw [charpoly_fin2_eq, htr]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

private lemma aeval_charpoly_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) (d : ℝ) (z : ℂ)
    (htr : M.trace = -2 * d) :
    Polynomial.aeval z M.charpoly = z ^ 2 + 2 * (d : ℂ) * z + (M.det : ℂ) := by
  rw [charpoly_fin2_eq, htr]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, Polynomial.aeval_X,
    Polynomial.aeval_C]
  change z ^ 2 - -(2 : ℂ) * (d : ℂ) * z + (M.det : ℂ) = _
  ring

private lemma fin2_det_pos_iff_real_eigs_neg {M : Matrix (Fin 2) (Fin 2) ℝ} {d : ℝ}
    (hd : 0 < d) (htr : M.trace = -2 * d) :
    0 < M.det ↔ ∀ lam : ℝ, Polynomial.eval lam M.charpoly = 0 → lam < 0 := by
  constructor
  · intro hdet lam hlam
    rw [eval_charpoly_fin2 M d lam htr] at hlam; nlinarith [sq_nonneg lam]
  · intro hneg; by_contra hle; push Not at hle
    have hdisc : 0 ≤ d ^ 2 - M.det := by nlinarith
    have heval : Polynomial.eval (-d + Real.sqrt (d ^ 2 - M.det)) M.charpoly = 0 := by
      rw [eval_charpoly_fin2 M d _ htr]; nlinarith [Real.sq_sqrt hdisc]
    have hlt := hneg _ heval
    have hge : d ≤ Real.sqrt (d ^ 2 - M.det) := by
      simpa [Real.sqrt_sq hd.le] using Real.sqrt_le_sqrt (show d ^ 2 ≤ d ^ 2 - M.det by linarith)
    linarith

private lemma fin2_nonreal_eig_re_eq {M : Matrix (Fin 2) (Fin 2) ℝ} {d : ℝ}
    (htr : M.trace = -2 * d) {z : ℂ} (hz : Polynomial.aeval z M.charpoly = 0)
    (him : z.im ≠ 0) : z.re = -d := by
  rw [aeval_charpoly_fin2 M d z htr] at hz
  have him_eq := congr_arg Complex.im hz
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, sq, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat] at him_eq
  have hsum : z.re + d = 0 :=
    (mul_eq_zero.mp (by linarith : 2 * z.im * (z.re + d) = 0)).resolve_left
      (mul_ne_zero two_ne_zero him)
  linarith

private lemma fin2_complex_eig_re_neg {M : Matrix (Fin 2) (Fin 2) ℝ} {d : ℝ}
    (hd : 0 < d) (htr : M.trace = -2 * d) (hdet : 0 < M.det) {z : ℂ}
    (hz : Polynomial.aeval z M.charpoly = 0) : z.re < 0 := by
  by_cases him : z.im = 0
  · rw [aeval_charpoly_fin2 M d z htr] at hz
    have hre := congr_arg Complex.re hz
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, sq, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, Complex.re_ofNat, Complex.im_ofNat, him] at hre
    nlinarith [sq_nonneg z.re]
  · rw [fin2_nonreal_eig_re_eq htr hz him]; linarith

private lemma fin2_det_neg_iff_exists_pos_eig {M : Matrix (Fin 2) (Fin 2) ℝ} {d : ℝ}
    (hd : 0 < d) (htr : M.trace = -2 * d) :
    M.det < 0 ↔ ∃ lam : ℝ, Polynomial.eval lam M.charpoly = 0 ∧ 0 < lam := by
  constructor
  · intro hdet
    have hdisc : 0 ≤ d ^ 2 - M.det := by nlinarith
    refine ⟨-d + Real.sqrt (d ^ 2 - M.det), ?_, ?_⟩
    · rw [eval_charpoly_fin2 M d _ htr]; nlinarith [Real.sq_sqrt hdisc]
    · have hlt := Real.sqrt_lt_sqrt (sq_nonneg d) (by linarith : d ^ 2 < d ^ 2 - M.det)
      rw [Real.sqrt_sq hd.le] at hlt; linarith
  · rintro ⟨lam, hlam, hpos⟩
    rw [eval_charpoly_fin2 M d lam htr] at hlam; nlinarith [sq_nonneg lam]

/-! ### 1. Intra-Well Jacobian Stability, Cyclic-Fold Loci `Cf₂, Cf₃`, and Cusp Threshold -/

/-- Steady-state `2 × 2` Jacobian matrix of the intra-well polar modulation equations `(a', ψ')`
at amplitude `a` with damping `D_in`, detuning `Δ`, and effective cubic nonlinearity `α`. -/
noncomputable def intraSteadyJacobian (D_in Δ α a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-D_in, -(a * (Δ + α * a ^ 2)); (Δ + 3 * α * a ^ 2) / a, -D_in]

/-- Definitional unfolding of `intraSteadyJacobian`. -/
theorem intraSteadyJacobian_def (D_in Δ α a : ℝ) : intraSteadyJacobian D_in Δ α a =
    !![-D_in, -(a * (Δ + α * a ^ 2)); (Δ + 3 * α * a ^ 2) / a, -D_in] := by rfl

/-- Evaluation of `intraSteadyJacobian`. -/
@[simp, grind =]
theorem intraSteadyJacobian_apply (D_in Δ α a : ℝ) : intraSteadyJacobian D_in Δ α a =
    !![-D_in, -(a * (Δ + α * a ^ 2)); (Δ + 3 * α * a ^ 2) / a, -D_in] := by rfl

/-- At a nonzero steady state `(a, ψ)` with `intraAmpRHS = 0` and `intraPhaseRHS = 0`, the four
partial derivatives of `(a, ψ) ↦ (intraAmpRHS, intraPhaseRHS / a)` equal the entries of
`intraSteadyJacobian`. -/
theorem hasDerivAt_intraModulation {σ δ₁ δ₂ ξ₀ ξ₀Bar η γ gWave ω₀ a ψ : ℝ} (ha : a ≠ 0)
    (hamp : intraAmpRHS δ₁ δ₂ ξ₀Bar gWave ω₀ a ψ = 0)
    (hph : intraPhaseRHS σ δ₁ ξ₀ η γ gWave ω₀ a ψ = 0) :
    let J := intraSteadyJacobian (intraDampingCoeff δ₁ δ₂ ξ₀Bar)
      (intraDetuningCoeff σ δ₁ ξ₀) (intraNonlinCoeff η γ ω₀) a
    HasDerivAt (fun x ↦ intraAmpRHS δ₁ δ₂ ξ₀Bar gWave ω₀ x ψ) (J 0 0) a ∧
      HasDerivAt (fun φ ↦ intraAmpRHS δ₁ δ₂ ξ₀Bar gWave ω₀ a φ) (J 0 1) ψ ∧
      HasDerivAt (fun x ↦ intraPhaseRHS σ δ₁ ξ₀ η γ gWave ω₀ x ψ / x) (J 1 0) a ∧
      HasDerivAt (fun φ ↦ intraPhaseRHS σ δ₁ ξ₀ η γ gWave ω₀ a φ / a) (J 1 1) ψ := by
  dsimp only
  set D_in := intraDampingCoeff δ₁ δ₂ ξ₀Bar
  set Δ := intraDetuningCoeff σ δ₁ ξ₀
  set α := intraNonlinCoeff η γ ω₀
  rw [intraAmpRHS_def] at hamp; rw [intraPhaseRHS_def] at hph
  have h00 : HasDerivAt (fun x ↦ intraAmpRHS δ₁ δ₂ ξ₀Bar gWave ω₀ x ψ) (-D_in) a := by
    simp_rw [intraAmpRHS_def]
    exact (((hasDerivAt_id' a).const_mul D_in).neg.add_const _).congr_deriv (by ring)
  have h01 : HasDerivAt (fun φ ↦ intraAmpRHS δ₁ δ₂ ξ₀Bar gWave ω₀ a φ)
      (-(a * (Δ + α * a ^ 2))) ψ := by
    simp_rw [intraAmpRHS_def]
    exact (((Real.hasDerivAt_sin ψ).const_mul (gWave / (2 * ω₀))).const_add _).congr_deriv
      (by linarith)
  have h10 : HasDerivAt (fun x ↦ intraPhaseRHS σ δ₁ ξ₀ η γ gWave ω₀ x ψ / x)
      ((Δ + 3 * α * a ^ 2) / a) a := by
    simp_rw [intraPhaseRHS_def]
    have hnum := (((hasDerivAt_id' a).const_mul Δ).add
      ((hasDerivAt_pow 3 a).const_mul α)).add_const (gWave / (2 * ω₀) * Real.cos ψ)
    refine (hnum.div (hasDerivAt_id' a) ha).congr_deriv ?_
    simp only [Pi.add_apply]
    rw [hph]; field_simp [ha]; norm_num; ring
  have h11 : HasDerivAt (fun φ ↦ intraPhaseRHS σ δ₁ ξ₀ η γ gWave ω₀ a φ / a) (-D_in) ψ := by
    simp_rw [intraPhaseRHS_def]
    refine ((((Real.hasDerivAt_cos ψ).const_mul (gWave / (2 * ω₀))).const_add _).div_const
      a).congr_deriv ?_
    have hneg : gWave / (2 * ω₀) * -Real.sin ψ = -(D_in * a) := by linarith
    rw [hneg]; field_simp [ha]
  exact ⟨by simpa [intraSteadyJacobian_def] using h00,
    by simpa [intraSteadyJacobian_def] using h01,
    by simpa [intraSteadyJacobian_def] using h10,
    by simpa [intraSteadyJacobian_def] using h11⟩

/-- Trace of the intra-well steady-state Jacobian equals `-2 * D_in`. -/
theorem trace_intraSteadyJacobian (D_in Δ α a : ℝ) :
    (intraSteadyJacobian D_in Δ α a).trace = -2 * D_in := by
  rw [intraSteadyJacobian_def, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Determinant of the intra-well steady-state Jacobian at nonzero amplitude `a`. -/
theorem det_intraSteadyJacobian (D_in Δ α : ℝ) {a : ℝ} (ha : a ≠ 0) :
    (intraSteadyJacobian D_in Δ α a).det = D_in ^ 2 + (Δ + α * a ^ 2) * (Δ + 3 * α * a ^ 2) := by
  rw [intraSteadyJacobian_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ha]; ring

/-- Characteristic polynomial of `intraSteadyJacobian`. -/
theorem charpoly_intraSteadyJacobian (D_in Δ α a : ℝ) :
    (intraSteadyJacobian D_in Δ α a).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (2 * D_in) * Polynomial.X +
        Polynomial.C (intraSteadyJacobian D_in Δ α a).det := by
  rw [charpoly_fin2_eq, trace_intraSteadyJacobian]
  simp only [neg_mul, map_neg, sub_neg_eq_add]

/-- Intra-well squared frequency-response polynomial `u ↦ u * (D_in ^ 2 + (Δ + α * u) ^ 2)` in
the squared amplitude `u = a ^ 2`. -/
noncomputable def intraFRCPoly (D_in Δ α u : ℝ) : ℝ :=
  u * (D_in ^ 2 + (Δ + α * u) ^ 2)

/-- Definitional unfolding of `intraFRCPoly`. -/
theorem intraFRCPoly_def (D_in Δ α u : ℝ) :
    intraFRCPoly D_in Δ α u = u * (D_in ^ 2 + (Δ + α * u) ^ 2) := by rfl

/-- Evaluation of `intraFRCPoly`. -/
@[simp, grind =]
theorem intraFRCPoly_apply (D_in Δ α u : ℝ) :
    intraFRCPoly D_in Δ α u = u * (D_in ^ 2 + (Δ + α * u) ^ 2) := by rfl

/-- Derivative of `intraFRCPoly D_in Δ α` with respect to `u = a ^ 2`. -/
theorem hasDerivAt_intraFRCPoly (D_in Δ α u : ℝ) :
    HasDerivAt (intraFRCPoly D_in Δ α) (D_in ^ 2 + (Δ + α * u) * (Δ + 3 * α * u)) u := by
  have hfun : intraFRCPoly D_in Δ α = fun x ↦ x * (D_in ^ 2 + (Δ + α * x) ^ 2) :=
    funext (intraFRCPoly_def D_in Δ α)
  rw [hfun]
  have hlin : HasDerivAt (fun x ↦ Δ + α * x) α u := by
    simpa using ((hasDerivAt_id' u).const_mul α).const_add Δ
  have hsq : HasDerivAt (fun x ↦ D_in ^ 2 + (Δ + α * x) ^ 2) (2 * (Δ + α * u) * α) u := by
    simpa [mul_assoc] using (hlin.pow 2).const_add (D_in ^ 2)
  exact ((hasDerivAt_id' u).mul hsq).congr_deriv (by ring)

/-- At `u = a ^ 2` with `a ≠ 0`, `deriv (intraFRCPoly D_in Δ α) (a ^ 2)` equals the Jacobian
determinant, identifying vertical FRC tangencies with cyclic-fold bifurcations. -/
theorem deriv_intraFRCPoly_eq_det (D_in Δ α : ℝ) {a : ℝ} (ha : a ≠ 0) :
    deriv (intraFRCPoly D_in Δ α) (a ^ 2) = (intraSteadyJacobian D_in Δ α a).det := by
  rw [(hasDerivAt_intraFRCPoly D_in Δ α (a ^ 2)).deriv, det_intraSteadyJacobian D_in Δ α ha]

/-- For `0 < D_in`, `intraSteadyJacobian` has positive determinant iff all real eigenvalues are
strictly negative. -/
theorem intraSteadyJacobian_det_pos_iff_real_eigenvalues_neg {D_in : ℝ} (hD : 0 < D_in)
    (Δ α a : ℝ) :
    0 < (intraSteadyJacobian D_in Δ α a).det ↔
      ∀ lam : ℝ, Polynomial.eval lam (intraSteadyJacobian D_in Δ α a).charpoly = 0 → lam < 0 :=
  fin2_det_pos_iff_real_eigs_neg hD (trace_intraSteadyJacobian D_in Δ α a)

/-- Any non-real complex eigenvalue of `intraSteadyJacobian` has real part `-D_in`. -/
theorem intraSteadyJacobian_nonreal_eigenvalue_re_eq (D_in Δ α a : ℝ) {z : ℂ}
    (hz : Polynomial.aeval z (intraSteadyJacobian D_in Δ α a).charpoly = 0) (him : z.im ≠ 0) :
    z.re = -D_in :=
  fin2_nonreal_eig_re_eq (trace_intraSteadyJacobian D_in Δ α a) hz him

/-- For `0 < D_in` and positive determinant, every complex eigenvalue of `intraSteadyJacobian`
satisfies `z.re < 0`. -/
theorem intraSteadyJacobian_complex_eigenvalue_re_neg {D_in : ℝ} (hD : 0 < D_in) {Δ α a : ℝ}
    (hdet : 0 < (intraSteadyJacobian D_in Δ α a).det) {z : ℂ}
    (hz : Polynomial.aeval z (intraSteadyJacobian D_in Δ α a).charpoly = 0) : z.re < 0 :=
  fin2_complex_eig_re_neg hD (trace_intraSteadyJacobian D_in Δ α a) hdet hz

/-- For `0 < D_in`, `intraSteadyJacobian` has negative determinant iff it has a strictly positive
real eigenvalue (unstable saddle branch). -/
theorem intraSteadyJacobian_det_neg_iff_exists_pos_eigenvalue {D_in : ℝ} (hD : 0 < D_in)
    (Δ α a : ℝ) :
    (intraSteadyJacobian D_in Δ α a).det < 0 ↔
      ∃ lam : ℝ, Polynomial.eval lam (intraSteadyJacobian D_in Δ α a).charpoly = 0 ∧ 0 < lam :=
  fin2_det_neg_iff_exists_pos_eig hD (trace_intraSteadyJacobian D_in Δ α a)

/-- Completed-square characterization of vanishing intra-well Jacobian determinant at `a ≠ 0`. -/
theorem det_intraSteadyJacobian_eq_zero_iff (D_in Δ : ℝ) {α a : ℝ} (ha : a ≠ 0) :
    (intraSteadyJacobian D_in Δ α a).det = 0 ↔
      (3 * α * a ^ 2 + 2 * Δ) ^ 2 = Δ ^ 2 - 3 * D_in ^ 2 := by
  rw [det_intraSteadyJacobian D_in Δ α ha]; constructor <;> intro h <;> nlinarith

/-- Upper-sign closed-form intra-well cyclic-fold squared amplitude `a_b ^ 2`. -/
noncomputable def intraCyclicFoldSqPos (D_in Δ α : ℝ) : ℝ :=
  (-2 * Δ + Real.sqrt (Δ ^ 2 - 3 * D_in ^ 2)) / (3 * α)

/-- Definitional unfolding of `intraCyclicFoldSqPos`. -/
theorem intraCyclicFoldSqPos_def (D_in Δ α : ℝ) :
    intraCyclicFoldSqPos D_in Δ α = (-2 * Δ + Real.sqrt (Δ ^ 2 - 3 * D_in ^ 2)) / (3 * α) := by
  rfl

/-- Evaluation of `intraCyclicFoldSqPos`. -/
@[simp, grind =]
theorem intraCyclicFoldSqPos_apply (D_in Δ α : ℝ) :
    intraCyclicFoldSqPos D_in Δ α = (-(2 * Δ) + Real.sqrt (Δ ^ 2 - 3 * D_in ^ 2)) / (3 * α) := by
  simp [intraCyclicFoldSqPos_def]

/-- Lower-sign closed-form intra-well cyclic-fold squared amplitude `a_b ^ 2`. -/
noncomputable def intraCyclicFoldSqNeg (D_in Δ α : ℝ) : ℝ :=
  (-2 * Δ - Real.sqrt (Δ ^ 2 - 3 * D_in ^ 2)) / (3 * α)

/-- Definitional unfolding of `intraCyclicFoldSqNeg`. -/
theorem intraCyclicFoldSqNeg_def (D_in Δ α : ℝ) :
    intraCyclicFoldSqNeg D_in Δ α = (-2 * Δ - Real.sqrt (Δ ^ 2 - 3 * D_in ^ 2)) / (3 * α) := by
  rfl

/-- Evaluation of `intraCyclicFoldSqNeg`. -/
@[simp, grind =]
theorem intraCyclicFoldSqNeg_apply (D_in Δ α : ℝ) :
    intraCyclicFoldSqNeg D_in Δ α = (-(2 * Δ) - Real.sqrt (Δ ^ 2 - 3 * D_in ^ 2)) / (3 * α) := by
  simp [intraCyclicFoldSqNeg_def]

/-- Closed-form quadratic root characterization of the intra-well cyclic-fold loci `Cf₂, Cf₃`. -/
theorem det_intraSteadyJacobian_eq_zero_iff_roots (D_in Δ : ℝ) {α a : ℝ} (hα : α ≠ 0)
    (ha : a ≠ 0) :
    (intraSteadyJacobian D_in Δ α a).det = 0 ↔
      3 * D_in ^ 2 ≤ Δ ^ 2 ∧
        (a ^ 2 = intraCyclicFoldSqPos D_in Δ α ∨ a ^ 2 = intraCyclicFoldSqNeg D_in Δ α) := by
  rw [det_intraSteadyJacobian_eq_zero_iff D_in Δ ha]
  have h3α : 3 * α ≠ 0 := mul_ne_zero (by norm_num) hα
  constructor
  · intro hsq
    have hdisc : 3 * D_in ^ 2 ≤ Δ ^ 2 := by nlinarith [sq_nonneg (3 * α * a ^ 2 + 2 * Δ)]
    refine ⟨hdisc, ?_⟩
    have hrt : (3 * α * a ^ 2 + 2 * Δ) ^ 2 = (Real.sqrt (Δ ^ 2 - 3 * D_in ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith), hsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrt with h1 | h2
    · exact Or.inl (by rw [intraCyclicFoldSqPos_def, eq_div_iff h3α]; linarith)
    · exact Or.inr (by rw [intraCyclicFoldSqNeg_def, eq_div_iff h3α]; linarith)
  · rintro ⟨hdisc, hroot | hroot⟩
    · rw [intraCyclicFoldSqPos_def, eq_div_iff h3α] at hroot
      rw [show 3 * α * a ^ 2 + 2 * Δ = Real.sqrt (Δ ^ 2 - 3 * D_in ^ 2) by linarith,
        Real.sq_sqrt (by linarith)]
    · rw [intraCyclicFoldSqNeg_def, eq_div_iff h3α] at hroot
      rw [show 3 * α * a ^ 2 + 2 * Δ = -Real.sqrt (Δ ^ 2 - 3 * D_in ^ 2) by linarith,
        neg_sq, Real.sq_sqrt (by linarith)]

/-- Positive intra-well cyclic-fold amplitudes `a > 0` with vanishing Jacobian determinant exist
iff `3 * D_in ^ 2 ≤ Δ ^ 2` and `Δ * α < 0` (for `α ≠ 0`). -/
theorem exists_intraCyclicFold_iff (D_in Δ : ℝ) {α : ℝ} (hα : α ≠ 0) :
    (∃ a : ℝ, 0 < a ∧ (intraSteadyJacobian D_in Δ α a).det = 0) ↔
      3 * D_in ^ 2 ≤ Δ ^ 2 ∧ Δ * α < 0 := by
  constructor
  · rintro ⟨a, ha_pos, hdet⟩
    have hdisc := ((det_intraSteadyJacobian_eq_zero_iff_roots D_in Δ hα ha_pos.ne').mp hdet).1
    rw [det_intraSteadyJacobian D_in Δ α ha_pos.ne'] at hdet
    have hpos : 0 < 3 * (α * a ^ 2) ^ 2 := by positivity
    have hneg : Δ * α * a ^ 2 < 0 := by nlinarith [sq_nonneg D_in, sq_nonneg Δ]
    exact ⟨hdisc, by nlinarith [sq_pos_of_pos ha_pos]⟩
  · rintro ⟨hdisc, hsign⟩
    have hsqrt_le : Real.sqrt (Δ ^ 2 - 3 * D_in ^ 2) ≤ |Δ| := by
      calc Real.sqrt (Δ ^ 2 - 3 * D_in ^ 2) ≤ Real.sqrt (Δ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg D_in])
        _ = |Δ| := Real.sqrt_sq_eq_abs Δ
    have hu_pos : 0 < intraCyclicFoldSqPos D_in Δ α := by
      rw [intraCyclicFoldSqPos_def]
      rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
      · have hΔ_pos : 0 < Δ := by nlinarith
        rw [abs_of_pos hΔ_pos] at hsqrt_le
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · have hΔ_neg : Δ < 0 := by nlinarith
        exact div_pos (by linarith [Real.sqrt_nonneg (Δ ^ 2 - 3 * D_in ^ 2)]) (by linarith)
    refine ⟨Real.sqrt (intraCyclicFoldSqPos D_in Δ α), Real.sqrt_pos.mpr hu_pos, ?_⟩
    rw [det_intraSteadyJacobian_eq_zero_iff_roots D_in Δ hα (Real.sqrt_pos.mpr hu_pos).ne']
    exact ⟨hdisc, Or.inl (Real.sq_sqrt hu_pos.le)⟩

/-- Squared critical excitation threshold `8 * D_in ^ 3 / (3 * √3 * |α|)` at the cusp
coalescence of `Cf₂` and `Cf₃`. -/
noncomputable def intraCuspForceSq (D_in α : ℝ) : ℝ :=
  8 * D_in ^ 3 / (3 * Real.sqrt 3 * |α|)

/-- Definitional unfolding of `intraCuspForceSq`. -/
theorem intraCuspForceSq_def (D_in α : ℝ) :
    intraCuspForceSq D_in α = 8 * D_in ^ 3 / (3 * Real.sqrt 3 * |α|) := by rfl

/-- Evaluation of `intraCuspForceSq`. -/
@[simp, grind =]
theorem intraCuspForceSq_apply (D_in α : ℝ) :
    intraCuspForceSq D_in α = 8 * D_in ^ 3 / (3 * Real.sqrt 3 * |α|) := by rfl

/-- At the cusp (`Δ ^ 2 = 3 * D_in ^ 2`, `Δ * α < 0`) and `u = 2 * D_in / (√3 * |α|)`, the
intra-well Jacobian determinant vanishes and `intraFRCPoly` equals `intraCuspForceSq D_in α`. -/
theorem intra_cusp_point {D_in Δ α : ℝ} (hD : 0 < D_in) (hα : α ≠ 0)
    (hΔ_sq : Δ ^ 2 = 3 * D_in ^ 2) (hsign : Δ * α < 0) :
    let u := 2 * D_in / (Real.sqrt 3 * |α|)
    let a := Real.sqrt u
    0 < a ∧ (intraSteadyJacobian D_in Δ α a).det = 0 ∧
      intraFRCPoly D_in Δ α (a ^ 2) = intraCuspForceSq D_in α := by
  dsimp only
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hprod_pos : 0 < Real.sqrt 3 * D_in := mul_pos hsqrt3_pos hD
  have habs_pos : 0 < |α| := abs_pos.mpr hα
  have hu_pos : 0 < 2 * D_in / (Real.sqrt 3 * |α|) := by positivity
  have ha_pos := Real.sqrt_pos.mpr hu_pos
  have ha_sq : Real.sqrt (2 * D_in / (Real.sqrt 3 * |α|)) ^ 2 =
      2 * D_in / (Real.sqrt 3 * |α|) := Real.sq_sqrt hu_pos.le
  have hsq' : Δ ^ 2 = (Real.sqrt 3 * D_in) ^ 2 := by rw [mul_pow, hsqrt3_sq, hΔ_sq]
  have hΔ_eq : (0 < α ∧ Δ = -(Real.sqrt 3 * D_in)) ∨ (α < 0 ∧ Δ = Real.sqrt 3 * D_in) := by
    rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
    · right; refine ⟨hα_neg, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h | h
      · exact h
      · exfalso; nlinarith [mul_neg_of_neg_of_pos hα_neg hprod_pos]
    · left; refine ⟨hα_pos, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h | h
      · exfalso; nlinarith [mul_pos hα_pos hprod_pos]
      · exact h
  refine ⟨ha_pos, ?_, ?_⟩
  · rw [det_intraSteadyJacobian D_in Δ α ha_pos.ne', ha_sq]
    rcases hΔ_eq with ⟨hα_pos, rfl⟩ | ⟨hα_neg, rfl⟩
    · rw [abs_of_pos hα_pos]; field_simp [hsqrt3_pos.ne', hα_pos.ne']; nlinarith [hsqrt3_sq]
    · rw [abs_of_neg hα_neg]; field_simp [hsqrt3_pos.ne', hα_neg.ne']; nlinarith [hsqrt3_sq]
  · rw [intraFRCPoly_def, intraCuspForceSq_def, ha_sq]
    rcases hΔ_eq with ⟨hα_pos, rfl⟩ | ⟨hα_neg, rfl⟩
    · rw [abs_of_pos hα_pos]; field_simp [hsqrt3_pos.ne', hα_pos.ne']; nlinarith [hsqrt3_sq]
    · rw [abs_of_neg hα_neg]; field_simp [hsqrt3_pos.ne', hα_neg.ne']; nlinarith [hsqrt3_sq]

private lemma normCubic_unique_below_cusp {k F : ℝ} (hF_pos : 0 < F)
    (hF_lt : F < 8 / (3 * Real.sqrt 3)) :
    (∃! t : ℝ, 0 < t ∧ t * (1 + (t - k) ^ 2) = F) ∧
      ∀ t : ℝ, 0 < t → t * (1 + (t - k) ^ 2) = F → 0 < 1 + (t - k) * (3 * t - k) := by
  let g : ℝ → ℝ := fun x ↦ x * (1 + (x - k) ^ 2)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hF_mem_big : F ∈ Set.Icc (g 0) (g (F + 1)) := by
    have hg0 : g 0 = 0 := by dsimp [g]; ring
    have hg1 : F + 1 ≤ g (F + 1) := by dsimp [g]; nlinarith [sq_nonneg (F + 1 - k)]
    exact ⟨by linarith, by linarith⟩
  by_cases hk0 : k ≤ 0
  · have hmono : StrictMonoOn g (Set.Ici 0) := by
      intro x hx y hy hxy
      have hdiff : g y - g x = (y - x) * (1 + y ^ 2 + x * y + x ^ 2 + (-2 * k) * (x + y) +
          k ^ 2) := by dsimp [g]; ring
      have hfac : 0 < 1 + y ^ 2 + x * y + x ^ 2 + (-2 * k) * (x + y) + k ^ 2 := by
        have hx0 : 0 ≤ x := hx; have hy0 : 0 ≤ y := hy
        nlinarith [sq_nonneg y, sq_nonneg x, sq_nonneg k]
      nlinarith
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ F + 1)
      hg_cont.continuousOn hF_mem_big
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ by
      rw [← h0] at ht₀_eq; dsimp [g] at ht₀_eq; linarith
    refine ⟨⟨t₀, ⟨ht₀_pos, ht₀_eq⟩, fun t ⟨ht_pos, ht_eq⟩ ↦
      hmono.injOn ht_pos.le ht₀_pos.le (ht_eq.trans ht₀_eq.symm)⟩, fun t ht_pos _ ↦ by nlinarith⟩
  · push Not at hk0
    by_cases hk : k ≤ Real.sqrt 3
    · have hk2 : k ^ 2 ≤ 3 := by nlinarith [hsqrt3_sq]
      have hmono : StrictMono g := by
        intro x y hxy
        have hdep : ∀ z : ℝ, g z = (z - 2 * k / 3) ^ 3 + (3 - k ^ 2) / 3 * (z - 2 * k / 3) +
            2 * k * (k ^ 2 + 9) / 27 := fun z ↦ by dsimp [g]; ring
        rw [hdep x, hdep y]
        have hpow := Odd.strictMono_pow (by decide : Odd 3)
          (by linarith : x - 2 * k / 3 < y - 2 * k / 3)
        have hlin := mul_le_mul_of_nonneg_left (by linarith : x - 2 * k / 3 ≤ y - 2 * k / 3)
          (by linarith : 0 ≤ (3 - k ^ 2) / 3)
        linarith
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ F + 1)
        hg_cont.continuousOn hF_mem_big
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ by
        rw [← h0] at ht₀_eq; dsimp [g] at ht₀_eq; linarith
      refine ⟨⟨t₀, ⟨ht₀_pos, ht₀_eq⟩, fun t ⟨_, ht_eq⟩ ↦
        hmono.injective (ht_eq.trans ht₀_eq.symm)⟩, fun t _ hgt ↦ ?_⟩
      have hfac : 3 * (1 + (t - k) * (3 * t - k)) = (3 * t - 2 * k) ^ 2 + (3 - k ^ 2) := by ring
      rcases eq_or_lt_of_le hk2 with hk_eq | hk_lt
      · have hne : 3 * t - 2 * k ≠ 0 := by
          intro h0
          have ht_eq : t = 2 * k / 3 := by linarith
          have hk_val : k = Real.sqrt 3 := by nlinarith [hsqrt3_sq]
          have hgt_val : g t = 2 * k * (k ^ 2 + 9) / 27 := by dsimp [g]; rw [ht_eq]; ring
          have hcusp : 2 * k * (k ^ 2 + 9) / 27 = 8 / (3 * Real.sqrt 3) := by
            rw [hk_val, hsqrt3_sq]; field_simp [hsqrt3_pos.ne']; nlinarith [hsqrt3_sq]
          linarith
        nlinarith [sq_pos_of_ne_zero hne]
      · nlinarith [sq_nonneg (3 * t - 2 * k)]
    · push Not at hk
      have hdisc_pos : 0 < k ^ 2 - 3 := by nlinarith [hsqrt3_sq]
      set s := Real.sqrt (k ^ 2 - 3)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
      have hs_sq : s ^ 2 = k ^ 2 - 3 := Real.sq_sqrt hdisc_pos.le
      have hs_lt_k : s < k := by nlinarith
      set t_m := (2 * k - s) / 3
      set t_p := (2 * k + s) / 3
      set t_0 := (2 * k - 2 * s) / 3
      have ht_0_pos : 0 < t_0 := by dsimp [t_0]; linarith
      have ht_m_pos : 0 < t_m := by dsimp [t_m]; linarith
      have htm_lt_tp : t_m < t_p := by dsimp [t_m, t_p]; linarith
      have hgtp_gt : 8 / (3 * Real.sqrt 3) < g t_p := by
        have hgtp_eq : 27 * g t_p = 2 * (k * (s ^ 2 + 12) - s ^ 3) := by
          dsimp [g, t_p]; nlinarith [hs_sq]
        have hsq_diff : (k * (s ^ 2 + 12)) ^ 2 - (s ^ 3 + 12 * Real.sqrt 3) ^ 2 =
            s ^ 2 * ((3 * Real.sqrt 3 * s - 4) ^ 2 + 200) := by
          have hk2 : k ^ 2 = s ^ 2 + 3 := by linarith
          calc (k * (s ^ 2 + 12)) ^ 2 - (s ^ 3 + 12 * Real.sqrt 3) ^ 2
              = k ^ 2 * (s ^ 2 + 12) ^ 2 - (s ^ 6 + 24 * Real.sqrt 3 * s ^ 3 +
                  144 * Real.sqrt 3 ^ 2) := by ring
            _ = (s ^ 2 + 3) * (s ^ 2 + 12) ^ 2 - (s ^ 6 + 24 * Real.sqrt 3 * s ^ 3 + 144 * 3) := by
                rw [hk2, hsqrt3_sq]
            _ = s ^ 2 * ((9 * Real.sqrt 3 ^ 2 * s ^ 2 - 24 * Real.sqrt 3 * s + 16) + 200) := by
                rw [hsqrt3_sq]; ring
            _ = s ^ 2 * ((3 * Real.sqrt 3 * s - 4) ^ 2 + 200) := by ring
        have hpos_diff : 0 < (k * (s ^ 2 + 12)) ^ 2 - (s ^ 3 + 12 * Real.sqrt 3) ^ 2 := by
          rw [hsq_diff]; positivity
        have hcomp : s ^ 3 + 12 * Real.sqrt 3 < k * (s ^ 2 + 12) := by
          nlinarith [mul_pos hk0 (by positivity : 0 < s ^ 2 + 12),
            add_pos (pow_pos hs_pos 3) (mul_pos (by norm_num : (0 : ℝ) < 12) hsqrt3_pos)]
        have hcusp : 27 * (8 / (3 * Real.sqrt 3)) = 24 * Real.sqrt 3 := by
          field_simp [hsqrt3_pos.ne']; nlinarith [hsqrt3_sq]
        linarith
      have hge_tp : ∀ x : ℝ, t_m ≤ x → g t_p ≤ g x := fun x hx ↦ by
        have hdiff : g x - g t_p = (x - t_p) ^ 2 * (x - t_0) := by
          dsimp [g, t_p, t_0]; nlinarith [hs_sq]
        have : 0 < x - t_0 := by dsimp [t_0, t_m] at *; linarith
        nlinarith [sq_nonneg (x - t_p)]
      have hlt_tm : ∀ t : ℝ, g t = F → t < t_m := fun t hgt ↦ by
        by_contra hge; push Not at hge; linarith [hge_tp t hge]
      have hderiv_fac : ∀ x : ℝ, 1 + (x - k) * (3 * x - k) = 3 * (x - t_m) * (x - t_p) := fun x ↦ by
        dsimp [t_m, t_p]; nlinarith [hs_sq]
      have hg_deriv : ∀ x : ℝ, HasDerivAt g (1 + (x - k) * (3 * x - k)) x := fun x ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ y - k) 1 x := by
          simpa using (hasDerivAt_id' x).sub_const k
        exact ((hasDerivAt_id' x).mul (by simpa using (h1.pow 2).const_add 1)).congr_deriv (by ring)
      have hmono : StrictMonoOn g (Set.Icc 0 t_m) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 t_m) hg_cont.continuousOn fun x hx ↦ ?_
        rw [interior_Icc] at hx; rw [(hg_deriv x).deriv, hderiv_fac]
        nlinarith [hx.2, lt_trans hx.2 htm_lt_tp]
      have hF_mem : F ∈ Set.Icc (g 0) (g t_m) :=
        ⟨by dsimp [g]; linarith, by linarith [hge_tp t_m le_rfl]⟩
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc ht_m_pos.le hg_cont.continuousOn hF_mem
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ by
        rw [← h0] at ht₀_eq; dsimp [g] at ht₀_eq; linarith
      refine ⟨⟨t₀, ⟨ht₀_pos, ht₀_eq⟩, fun t ⟨ht_pos, ht_eq⟩ ↦
        hmono.injOn ⟨ht_pos.le, (hlt_tm t ht_eq).le⟩ ht₀_mem (ht_eq.trans ht₀_eq.symm)⟩,
        fun t _ ht_eq ↦ ?_⟩
      rw [hderiv_fac]; nlinarith [hlt_tm t ht_eq, lt_trans (hlt_tm t ht_eq) htm_lt_tp]

/-- **Global uniqueness and unconditional linear stability below the intra-well cusp threshold**:
for `0 < D_in`, `α ≠ 0`, any detuning `Δ`, and `0 < F_sq < intraCuspForceSq D_in α`, there is a
unique positive amplitude `a > 0` solving `intraFRCPoly D_in Δ α (a ^ 2) = F_sq`, and its
steady-state Jacobian has positive determinant and all complex eigenvalues in `{re < 0}`. -/
theorem intra_frc_unique_and_stable_below_cusp {D_in α F_sq : ℝ} (hD : 0 < D_in) (hα : α ≠ 0)
    (Δ : ℝ) (hF_pos : 0 < F_sq) (hF_lt : F_sq < intraCuspForceSq D_in α) :
    (∃! a : ℝ, 0 < a ∧ intraFRCPoly D_in Δ α (a ^ 2) = F_sq) ∧
      ∀ a : ℝ, 0 < a → intraFRCPoly D_in Δ α (a ^ 2) = F_sq →
        0 < (intraSteadyJacobian D_in Δ α a).det ∧
          ∀ z : ℂ, Polynomial.aeval z (intraSteadyJacobian D_in Δ α a).charpoly = 0 → z.re < 0 := by
  have habs_pos : 0 < |α| := abs_pos.mpr hα
  have hscale_pos : 0 < D_in ^ 3 / |α| := by positivity
  set sgn : ℝ := if 0 < α then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_mul : sgn * α = |α| := by
    dsimp [sgn]; split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hα)]
  set k : ℝ := -(sgn * Δ / D_in)
  set F_norm : ℝ := F_sq / (D_in ^ 3 / |α|)
  have hF_norm_lt : F_norm < 8 / (3 * Real.sqrt 3) := by
    rw [intraCuspForceSq_def] at hF_lt
    dsimp only [F_norm]; rw [div_lt_iff₀ hscale_pos]
    linarith [show 8 / (3 * Real.sqrt 3) * (D_in ^ 3 / |α|) =
      8 * D_in ^ 3 / (3 * Real.sqrt 3 * |α|) by ring]
  have hrel : ∀ u : ℝ, intraFRCPoly D_in Δ α u =
      (D_in ^ 3 / |α|) * ((|α| * u / D_in) * (1 + (|α| * u / D_in - k) ^ 2)) := fun u ↦ by
    rw [intraFRCPoly_def]
    have h1 : |α| * u / D_in - k = sgn * (Δ + α * u) / D_in := by
      dsimp only [k]; rw [← hsgn_mul]; ring
    rw [h1, div_pow, mul_pow, hsgn_sq, one_mul]; field_simp [hD.ne', habs_pos.ne']
  have hdet_rel : ∀ a : ℝ, a ≠ 0 →
      (intraSteadyJacobian D_in Δ α a).det =
        D_in ^ 2 * (1 + (|α| * a ^ 2 / D_in - k) * (3 * (|α| * a ^ 2 / D_in) - k)) := fun a ha ↦ by
    rw [det_intraSteadyJacobian D_in Δ α ha]
    have h1 : |α| * a ^ 2 / D_in - k = sgn * (Δ + α * a ^ 2) / D_in := by
      dsimp only [k]; rw [← hsgn_mul]; ring
    have h2 : 3 * (|α| * a ^ 2 / D_in) - k = sgn * (Δ + 3 * α * a ^ 2) / D_in := by
      dsimp only [k]; rw [← hsgn_mul]; ring
    rw [h1, h2, show sgn * (Δ + α * a ^ 2) / D_in * (sgn * (Δ + 3 * α * a ^ 2) / D_in) =
      sgn ^ 2 * ((Δ + α * a ^ 2) * (Δ + 3 * α * a ^ 2)) / D_in ^ 2 by ring, hsgn_sq, one_mul]
    field_simp [hD.ne']
  obtain ⟨⟨t₀, ⟨ht₀_pos, ht₀_eq⟩, ht₀_uniq⟩, hderiv_pos⟩ :=
    normCubic_unique_below_cusp (k := k) (div_pos hF_pos hscale_pos) hF_norm_lt
  set u₀ : ℝ := D_in * t₀ / |α|
  have hu₀_pos : 0 < u₀ := by positivity
  have ht_of_u : ∀ a : ℝ, intraFRCPoly D_in Δ α (a ^ 2) = F_sq ↔
      (|α| * a ^ 2 / D_in) * (1 + (|α| * a ^ 2 / D_in - k) ^ 2) = F_norm := fun a ↦ by
    rw [hrel (a ^ 2)]; dsimp only [F_norm]; rw [eq_div_iff hscale_pos.ne', mul_comm]
  constructor
  · refine ⟨Real.sqrt u₀, ⟨Real.sqrt_pos.mpr hu₀_pos, ?_⟩, ?_⟩
    · rw [ht_of_u, Real.sq_sqrt hu₀_pos.le,
        show |α| * u₀ / D_in = t₀ by dsimp [u₀]; field_simp [hD.ne', habs_pos.ne']]
      exact ht₀_eq
    · rintro a ⟨ha_pos, ha_frc⟩
      have ht_eq := ht₀_uniq _ ⟨by positivity, (ht_of_u a).mp ha_frc⟩
      have ha2 : a ^ 2 = Real.sqrt u₀ ^ 2 := by
        rw [Real.sq_sqrt hu₀_pos.le]
        have hmul : |α| * a ^ 2 = D_in * t₀ := by
          have := congr_arg (· * D_in) ht_eq; rw [div_mul_cancel₀ _ hD.ne'] at this; linarith
        dsimp only [u₀]; field_simp [habs_pos.ne']; linarith
      nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp ha2, Real.sqrt_pos.mpr hu₀_pos]
  · intro a ha_pos ha_frc
    have hdet : 0 < (intraSteadyJacobian D_in Δ α a).det := by
      rw [hdet_rel a ha_pos.ne']
      exact mul_pos (sq_pos_of_pos hD) (hderiv_pos _ (by positivity) ((ht_of_u a).mp ha_frc))
    exact ⟨hdet, fun z hz ↦ intraSteadyJacobian_complex_eigenvalue_re_neg hD hdet hz⟩

/-! ### 2. Inter-Well Jacobian Stability and Cyclic-Fold Locus `Cf₁` -/

/-- Steady-state `2 × 2` Jacobian matrix of the inter-well polar modulation equations `(a', ψ')`
at amplitude `a` with damping `δ₁, δ₂, ξ₁Bar`, detuning `B`, stiffness `γ`, and frequency `ωRef`.
-/
noncomputable def interSteadyJacobian (δ₁ δ₂ ξ₁Bar B γ ωRef a : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![-((δ₁ * ξ₁Bar + δ₂) / 2),
      -(a * (-(B / (2 * ωRef)) + 3 * γ / (8 * ωRef) * a ^ 2 +
        3 * γ ^ 2 / (256 * ωRef ^ 3) * a ^ 4));
     (-(B / (2 * ωRef)) + 9 * γ / (8 * ωRef) * a ^ 2 +
        15 * γ ^ 2 / (256 * ωRef ^ 3) * a ^ 4) / a,
      -((δ₁ * ξ₁Bar + δ₂) / 2)]

/-- Definitional unfolding of `interSteadyJacobian`. -/
theorem interSteadyJacobian_def (δ₁ δ₂ ξ₁Bar B γ ωRef a : ℝ) :
    interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a =
      !![-((δ₁ * ξ₁Bar + δ₂) / 2),
          -(a * (-(B / (2 * ωRef)) + 3 * γ / (8 * ωRef) * a ^ 2 +
            3 * γ ^ 2 / (256 * ωRef ^ 3) * a ^ 4));
         (-(B / (2 * ωRef)) + 9 * γ / (8 * ωRef) * a ^ 2 +
            15 * γ ^ 2 / (256 * ωRef ^ 3) * a ^ 4) / a,
          -((δ₁ * ξ₁Bar + δ₂) / 2)] := by rfl

/-- Evaluation of `interSteadyJacobian`. -/
@[simp, grind =]
theorem interSteadyJacobian_apply (δ₁ δ₂ ξ₁Bar B γ ωRef a : ℝ) :
    interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a =
      !![-((δ₁ * ξ₁Bar + δ₂) / 2),
          -(a * (-(B / (2 * ωRef)) + 3 * γ / (8 * ωRef) * a ^ 2 +
            3 * γ ^ 2 / (256 * ωRef ^ 3) * a ^ 4));
         (-(B / (2 * ωRef)) + 9 * γ / (8 * ωRef) * a ^ 2 +
            15 * γ ^ 2 / (256 * ωRef ^ 3) * a ^ 4) / a,
          -((δ₁ * ξ₁Bar + δ₂) / 2)] := by rfl

/-- At a nonzero steady state `(a, ψ)` with `ωRef ≠ 0`, `interAmpRHS = 0`, and `interPhaseRHS = 0`,
the four partial derivatives of `(interAmpRHS / ωRef, interPhaseRHS / (ωRef * a))` equal the
entries of `interSteadyJacobian` at `B = Ω ^ 2 + ωn ^ 2 - cXi * ωRef * δ₁ * ξ₁`. -/
theorem hasDerivAt_interModulation {ωRef Ω ωn δ₁ δ₂ ξ₁ ξ₁Bar cXi γ fWave a ψ : ℝ}
    (hω : ωRef ≠ 0) (ha : a ≠ 0)
    (hamp : interAmpRHS ωRef δ₁ δ₂ ξ₁Bar fWave a ψ = 0)
    (hph : interPhaseRHS ωRef Ω ωn δ₁ ξ₁ cXi γ fWave a ψ = 0) :
    let B := Ω ^ 2 + ωn ^ 2 - cXi * ωRef * δ₁ * ξ₁
    let J := interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a
    HasDerivAt (fun x ↦ interAmpRHS ωRef δ₁ δ₂ ξ₁Bar fWave x ψ / ωRef) (J 0 0) a ∧
      HasDerivAt (fun φ ↦ interAmpRHS ωRef δ₁ δ₂ ξ₁Bar fWave a φ / ωRef) (J 0 1) ψ ∧
      HasDerivAt (fun x ↦ interPhaseRHS ωRef Ω ωn δ₁ ξ₁ cXi γ fWave x ψ / (ωRef * x)) (J 1 0) a ∧
      HasDerivAt (fun φ ↦ interPhaseRHS ωRef Ω ωn δ₁ ξ₁ cXi γ fWave a φ / (ωRef * a))
        (J 1 1) ψ := by
  dsimp only
  set B := Ω ^ 2 + ωn ^ 2 - cXi * ωRef * δ₁ * ξ₁
  rw [interAmpRHS_def] at hamp; rw [interPhaseRHS_def] at hph
  have hcos : fWave / 2 * Real.cos ψ =
      -((Ω ^ 2 + ωn ^ 2) / 2 - cXi / 2 * ωRef * δ₁ * ξ₁) * a +
        3 * γ / 8 * a ^ 3 + 3 * γ ^ 2 / (256 * ωRef ^ 2) * a ^ 5 := by linarith
  have h00 : HasDerivAt (fun x ↦ interAmpRHS ωRef δ₁ δ₂ ξ₁Bar fWave x ψ / ωRef)
      (-((δ₁ * ξ₁Bar + δ₂) / 2)) a := by
    simp_rw [interAmpRHS_def]
    have hd := ((((hasDerivAt_id' a).const_mul ((ωRef * δ₁ * ξ₁Bar + ωRef * δ₂) / 2)).neg).sub_const
      (fWave / 2 * Real.sin ψ)).div_const ωRef
    exact hd.congr_deriv (by field_simp [hω])
  have h01 : HasDerivAt (fun φ ↦ interAmpRHS ωRef δ₁ δ₂ ξ₁Bar fWave a φ / ωRef)
      (-(a * (-(B / (2 * ωRef)) + 3 * γ / (8 * ωRef) * a ^ 2 +
        3 * γ ^ 2 / (256 * ωRef ^ 3) * a ^ 4))) ψ := by
    simp_rw [interAmpRHS_def]
    refine ((((Real.hasDerivAt_sin ψ).const_mul (fWave / 2)).const_sub _).div_const
      ωRef).congr_deriv ?_
    rw [neg_div, hcos]; dsimp only [B]; field_simp [hω]
  have h10 : HasDerivAt (fun x ↦ interPhaseRHS ωRef Ω ωn δ₁ ξ₁ cXi γ fWave x ψ / (ωRef * x))
      ((-(B / (2 * ωRef)) + 9 * γ / (8 * ωRef) * a ^ 2 +
        15 * γ ^ 2 / (256 * ωRef ^ 3) * a ^ 4) / a) a := by
    simp_rw [interPhaseRHS_def]
    have hnum := ((((hasDerivAt_id' a).const_mul (-((Ω ^ 2 + ωn ^ 2) / 2 -
      cXi / 2 * ωRef * δ₁ * ξ₁))).add ((hasDerivAt_pow 3 a).const_mul (3 * γ / 8))).add
      ((hasDerivAt_pow 5 a).const_mul (3 * γ ^ 2 / (256 * ωRef ^ 2)))).sub_const
      (fWave / 2 * Real.cos ψ)
    refine (hnum.div ((hasDerivAt_id' a).const_mul ωRef) (mul_ne_zero hω ha)).congr_deriv ?_
    simp only [Pi.add_apply]
    rw [hph]; dsimp only [B]; field_simp [hω, ha]; norm_num; ring
  have h11 : HasDerivAt (fun φ ↦ interPhaseRHS ωRef Ω ωn δ₁ ξ₁ cXi γ fWave a φ / (ωRef * a))
      (-((δ₁ * ξ₁Bar + δ₂) / 2)) ψ := by
    simp_rw [interPhaseRHS_def]
    refine ((((Real.hasDerivAt_cos ψ).const_mul (fWave / 2)).const_sub _).div_const
      (ωRef * a)).congr_deriv ?_
    rw [show -(fWave / 2 * -Real.sin ψ) = -((ωRef * δ₁ * ξ₁Bar + ωRef * δ₂) / 2 * a) by linarith]
    field_simp [hω, ha]
  exact ⟨by simpa [interSteadyJacobian_def] using h00,
    by simpa [interSteadyJacobian_def] using h01,
    by simpa [interSteadyJacobian_def] using h10,
    by simpa [interSteadyJacobian_def] using h11⟩

/-- Trace of the inter-well steady-state Jacobian equals `-(δ₁ * ξ₁Bar + δ₂)`. -/
theorem trace_interSteadyJacobian (δ₁ δ₂ ξ₁Bar B γ ωRef a : ℝ) :
    (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a).trace = -(δ₁ * ξ₁Bar + δ₂) := by
  rw [interSteadyJacobian_def, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Characteristic polynomial of `interSteadyJacobian`. -/
theorem charpoly_interSteadyJacobian (δ₁ δ₂ ξ₁Bar B γ ωRef a : ℝ) :
    (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (δ₁ * ξ₁Bar + δ₂) * Polynomial.X +
        Polynomial.C (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a).det := by
  rw [charpoly_fin2_eq, trace_interSteadyJacobian]
  simp only [map_neg, neg_mul, sub_neg_eq_add]

/-- Inter-well squared frequency-response polynomial in `u = a ^ 2`. -/
noncomputable def interFRCPoly (D_ex B γ ωRef u : ℝ) : ℝ :=
  u * (D_ex ^ 2 + (B - 3 * γ / 4 * u - 3 * γ ^ 2 / (128 * ωRef ^ 2) * u ^ 2) ^ 2)

/-- Definitional unfolding of `interFRCPoly`. -/
theorem interFRCPoly_def (D_ex B γ ωRef u : ℝ) : interFRCPoly D_ex B γ ωRef u =
    u * (D_ex ^ 2 + (B - 3 * γ / 4 * u - 3 * γ ^ 2 / (128 * ωRef ^ 2) * u ^ 2) ^ 2) := by rfl

/-- Evaluation of `interFRCPoly`. -/
@[simp, grind =]
theorem interFRCPoly_apply (D_ex B γ ωRef u : ℝ) : interFRCPoly D_ex B γ ωRef u =
    u * (D_ex ^ 2 + (B - 3 * γ / 4 * u - 3 * γ ^ 2 / (128 * ωRef ^ 2) * u ^ 2) ^ 2) := by rfl

/-- Derivative of `interFRCPoly D_ex B γ ωRef` with respect to `u = a ^ 2`. -/
theorem hasDerivAt_interFRCPoly (D_ex B γ ωRef u : ℝ) :
    let P := B - 3 * γ / 4 * u - 3 * γ ^ 2 / (128 * ωRef ^ 2) * u ^ 2
    let Q' := 3 * γ / 4 + 3 * γ ^ 2 / (64 * ωRef ^ 2) * u
    HasDerivAt (interFRCPoly D_ex B γ ωRef) (D_ex ^ 2 + P * (P - 2 * u * Q')) u := by
  dsimp only
  have hfun : interFRCPoly D_ex B γ ωRef = fun x ↦
      x * (D_ex ^ 2 + (B - 3 * γ / 4 * x - 3 * γ ^ 2 / (128 * ωRef ^ 2) * x ^ 2) ^ 2) :=
    funext (interFRCPoly_def D_ex B γ ωRef)
  rw [hfun]
  have hP : HasDerivAt (fun x ↦ B - 3 * γ / 4 * x - 3 * γ ^ 2 / (128 * ωRef ^ 2) * x ^ 2)
      (-(3 * γ / 4 + 3 * γ ^ 2 / (64 * ωRef ^ 2) * u)) u :=
    ((((hasDerivAt_id' u).const_mul (3 * γ / 4)).const_sub B).sub
      ((hasDerivAt_pow 2 u).const_mul (3 * γ ^ 2 / (128 * ωRef ^ 2)))).congr_deriv
      (by norm_num; ring)
  refine ((hasDerivAt_id' u).mul ((hP.pow 2).const_add (D_ex ^ 2))).congr_deriv ?_
  simp only [Pi.pow_apply]; ring

/-- Exact quartic cyclic-fold polynomial in `u = a_b ^ 2` obtained by differentiating the
inter-well frequency-response curve with respect to `a₀ ^ 2`. -/
noncomputable def interCyclicFoldPolyExact (δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi u : ℝ) : ℝ :=
  (45 * γ ^ 4 / (16384 * ωn ^ 4)) * u ^ 4 + (9 * γ ^ 3 / (64 * ωn ^ 2)) * u ^ 3 +
    (99 * γ ^ 2 / 64 - 9 * γ ^ 2 * Ω ^ 2 / (64 * ωn ^ 2) +
      9 * cXi * γ ^ 2 * δ₁ * ξ₁ / (64 * ωn)) * u ^ 2 -
    3 * γ * (Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁) * u +
    (Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁) ^ 2 + (δ₂ * ωn + δ₁ * ωn * ξ₁Bar) ^ 2

/-- Definitional unfolding of `interCyclicFoldPolyExact`. -/
theorem interCyclicFoldPolyExact_def (δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi u : ℝ) :
    interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi u =
      (45 * γ ^ 4 / (16384 * ωn ^ 4)) * u ^ 4 + (9 * γ ^ 3 / (64 * ωn ^ 2)) * u ^ 3 +
        (99 * γ ^ 2 / 64 - 9 * γ ^ 2 * Ω ^ 2 / (64 * ωn ^ 2) +
          9 * cXi * γ ^ 2 * δ₁ * ξ₁ / (64 * ωn)) * u ^ 2 -
        3 * γ * (Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁) * u +
        (Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁) ^ 2 + (δ₂ * ωn + δ₁ * ωn * ξ₁Bar) ^ 2 := by rfl

/-- Evaluation of `interCyclicFoldPolyExact`. -/
@[simp, grind =]
theorem interCyclicFoldPolyExact_apply (δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi u : ℝ) :
    interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi u =
      (45 * γ ^ 4 / (16384 * ωn ^ 4)) * u ^ 4 + (9 * γ ^ 3 / (64 * ωn ^ 2)) * u ^ 3 +
        (99 * γ ^ 2 / 64 - 9 * γ ^ 2 * Ω ^ 2 / (64 * ωn ^ 2) +
          9 * cXi * γ ^ 2 * δ₁ * ξ₁ / (64 * ωn)) * u ^ 2 -
        3 * γ * (Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁) * u +
        (Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁) ^ 2 + (δ₂ * ωn + δ₁ * ωn * ξ₁Bar) ^ 2 := by rfl

/-- Printed inter-well cyclic-fold polynomial in `u = a_b ^ 2` with the coefficients printed in
the source preprint. -/
noncomputable def interCyclicFoldPolyPrinted (δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn u : ℝ) : ℝ :=
  (45 * γ ^ 4 / (4096 * ωn ^ 4)) * u ^ 4 + (9 * γ ^ 3 / (128 * ωn ^ 2)) * u ^ 3 +
    (99 * γ ^ 2 / 64 - 3 * γ ^ 2 * Ω ^ 2 / (128 * ωn ^ 2) +
      3 * γ ^ 2 * δ₁ * ξ₁ / (64 * ωn)) * u ^ 2 -
    3 * γ * (Ω ^ 2 + ωn ^ 2 - δ₁ * ωn * ξ₁) * u +
    (Ω ^ 2 + ωn ^ 2 - δ₁ * ωn * ξ₁) ^ 2 + (δ₂ * ωn + δ₁ * ωn * ξ₁Bar) ^ 2

/-- Definitional unfolding of `interCyclicFoldPolyPrinted`. -/
theorem interCyclicFoldPolyPrinted_def (δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn u : ℝ) :
    interCyclicFoldPolyPrinted δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn u =
      (45 * γ ^ 4 / (4096 * ωn ^ 4)) * u ^ 4 + (9 * γ ^ 3 / (128 * ωn ^ 2)) * u ^ 3 +
        (99 * γ ^ 2 / 64 - 3 * γ ^ 2 * Ω ^ 2 / (128 * ωn ^ 2) +
          3 * γ ^ 2 * δ₁ * ξ₁ / (64 * ωn)) * u ^ 2 -
        3 * γ * (Ω ^ 2 + ωn ^ 2 - δ₁ * ωn * ξ₁) * u +
        (Ω ^ 2 + ωn ^ 2 - δ₁ * ωn * ξ₁) ^ 2 + (δ₂ * ωn + δ₁ * ωn * ξ₁Bar) ^ 2 := by rfl

/-- Evaluation of `interCyclicFoldPolyPrinted`. -/
@[simp, grind =]
theorem interCyclicFoldPolyPrinted_apply (δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn u : ℝ) :
    interCyclicFoldPolyPrinted δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn u =
      (45 * γ ^ 4 / (4096 * ωn ^ 4)) * u ^ 4 + (9 * γ ^ 3 / (128 * ωn ^ 2)) * u ^ 3 +
        (99 * γ ^ 2 / 64 - 3 * γ ^ 2 * Ω ^ 2 / (128 * ωn ^ 2) +
          3 * γ ^ 2 * δ₁ * ξ₁ / (64 * ωn)) * u ^ 2 -
        3 * γ * (Ω ^ 2 + ωn ^ 2 - δ₁ * ωn * ξ₁) * u +
        (Ω ^ 2 + ωn ^ 2 - δ₁ * ωn * ξ₁) ^ 2 + (δ₂ * ωn + δ₁ * ωn * ξ₁Bar) ^ 2 := by rfl

/-- Exact algebraic discrepancy between `interCyclicFoldPolyExact` (at `cXi = 1`) and
`interCyclicFoldPolyPrinted`. -/
theorem interCyclicFoldPolyExact_sub_printed (δ₁ δ₂ ξ₁ ξ₁Bar Ω γ : ℝ) {ωn : ℝ} (hωn : ωn ≠ 0)
    (u : ℝ) :
    interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn 1 u -
        interCyclicFoldPolyPrinted δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn u =
      -(135 * γ ^ 4 / (16384 * ωn ^ 4)) * u ^ 4 + (9 * γ ^ 3 / (128 * ωn ^ 2)) * u ^ 3 +
        (-(15 * γ ^ 2 * Ω ^ 2 / (128 * ωn ^ 2)) + 3 * γ ^ 2 * δ₁ * ξ₁ / (32 * ωn)) * u ^ 2 := by
  rw [interCyclicFoldPolyExact_def, interCyclicFoldPolyPrinted_def]; field_simp [hωn]; ring

/-- Exact equality between `deriv (interFRCPoly ...)` and `interCyclicFoldPolyExact`. -/
theorem deriv_interFRCPoly_eq_interCyclicFoldPolyExact (δ₁ δ₂ ξ₁ ξ₁Bar Ω γ cXi : ℝ) {ωn : ℝ}
    (hωn : ωn ≠ 0) (u : ℝ) :
    deriv (interFRCPoly (ωn * (δ₁ * ξ₁Bar + δ₂)) (Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁) γ ωn) u =
      interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi u := by
  rw [(hasDerivAt_interFRCPoly _ _ γ ωn u).deriv, interCyclicFoldPolyExact_def]
  field_simp [hωn]; ring

/-- Exact equality between `4 * ωn ^ 2 * det(interSteadyJacobian)` and `deriv (interFRCPoly ...)`
at `u = a ^ 2` for `ωn ≠ 0`, `a ≠ 0`. -/
theorem det_interSteadyJacobian_eq_deriv_interFRCPoly (δ₁ δ₂ ξ₁ ξ₁Bar Ω γ cXi : ℝ)
    {ωn a : ℝ} (hωn : ωn ≠ 0) (ha : a ≠ 0) :
    4 * ωn ^ 2 *
        (interSteadyJacobian δ₁ δ₂ ξ₁Bar (Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁) γ ωn a).det =
      deriv (interFRCPoly (ωn * (δ₁ * ξ₁Bar + δ₂))
        (Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁) γ ωn) (a ^ 2) := by
  rw [interSteadyJacobian_def, Matrix.det_fin_two, (hasDerivAt_interFRCPoly _ _ γ ωn (a ^ 2)).deriv]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hωn, ha]; ring

/-- Exact equality between `4 * ωn ^ 2 * det(interSteadyJacobian)` and `interCyclicFoldPolyExact`
at `u = a ^ 2` for `ωn ≠ 0`, `a ≠ 0`. -/
theorem det_interSteadyJacobian_eq_interCyclicFoldPolyExact (δ₁ δ₂ ξ₁ ξ₁Bar Ω γ cXi : ℝ)
    {ωn a : ℝ} (hωn : ωn ≠ 0) (ha : a ≠ 0) :
    4 * ωn ^ 2 *
        (interSteadyJacobian δ₁ δ₂ ξ₁Bar (Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁) γ ωn a).det =
      interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi (a ^ 2) := by
  rw [det_interSteadyJacobian_eq_deriv_interFRCPoly δ₁ δ₂ ξ₁ ξ₁Bar Ω γ cXi hωn ha,
    deriv_interFRCPoly_eq_interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ cXi hωn (a ^ 2)]

/-- For positive total damping `0 < δ₁ * ξ₁Bar + δ₂`, `interSteadyJacobian` has positive
determinant iff all real eigenvalues are strictly negative. -/
theorem interSteadyJacobian_det_pos_iff_real_eigenvalues_neg {δ₁ δ₂ ξ₁Bar : ℝ}
    (hD : 0 < δ₁ * ξ₁Bar + δ₂) (B γ ωRef a : ℝ) :
    0 < (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a).det ↔
      ∀ lam : ℝ,
        Polynomial.eval lam (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a).charpoly = 0 →
          lam < 0 :=
  fin2_det_pos_iff_real_eigs_neg (d := (δ₁ * ξ₁Bar + δ₂) / 2) (by linarith)
    (by rw [trace_interSteadyJacobian]; ring)

/-- For positive total damping `0 < δ₁ * ξ₁Bar + δ₂` and positive determinant, every complex
eigenvalue of `interSteadyJacobian` satisfies `z.re < 0`. -/
theorem interSteadyJacobian_complex_eigenvalue_re_neg {δ₁ δ₂ ξ₁Bar : ℝ}
    (hD : 0 < δ₁ * ξ₁Bar + δ₂) {B γ ωRef a : ℝ}
    (hdet : 0 < (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a).det) {z : ℂ}
    (hz : Polynomial.aeval z (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a).charpoly = 0) :
    z.re < 0 :=
  fin2_complex_eig_re_neg (d := (δ₁ * ξ₁Bar + δ₂) / 2) (by linarith)
    (by rw [trace_interSteadyJacobian]; ring) hdet hz

/-- For positive total damping `0 < δ₁ * ξ₁Bar + δ₂`, `interSteadyJacobian` has negative
determinant iff it admits a strictly positive real eigenvalue. -/
theorem interSteadyJacobian_det_neg_iff_exists_pos_eigenvalue {δ₁ δ₂ ξ₁Bar : ℝ}
    (hD : 0 < δ₁ * ξ₁Bar + δ₂) (B γ ωRef a : ℝ) :
    (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a).det < 0 ↔
      ∃ lam : ℝ,
        Polynomial.eval lam (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωRef a).charpoly = 0 ∧
          0 < lam :=
  fin2_det_neg_iff_exists_pos_eig (d := (δ₁ * ξ₁Bar + δ₂) / 2) (by linarith)
    (by rw [trace_interSteadyJacobian]; ring)

private lemma interBackbone_quad_eq {ωn γ c : ℝ} (hωn : ωn ≠ 0) (hγ : 0 < γ) (hc : 0 ≤ c) :
    let u := (16 * ωn ^ 2 / γ) * (Real.sqrt (1 + c / (6 * ωn ^ 2)) - 1)
    3 * γ / 4 * u + 3 * γ ^ 2 / (128 * ωn ^ 2) * u ^ 2 = c := by
  dsimp only
  have hsq : Real.sqrt (1 + c / (6 * ωn ^ 2)) ^ 2 = 1 + c / (6 * ωn ^ 2) :=
    Real.sq_sqrt (by positivity)
  set r := Real.sqrt (1 + c / (6 * ωn ^ 2))
  calc 3 * γ / 4 * ((16 * ωn ^ 2 / γ) * (r - 1)) +
        3 * γ ^ 2 / (128 * ωn ^ 2) * ((16 * ωn ^ 2 / γ) * (r - 1)) ^ 2
      = 6 * ωn ^ 2 * (r ^ 2 - 1) := by field_simp [hωn, hγ.ne']; ring
    _ = 6 * ωn ^ 2 * (1 + c / (6 * ωn ^ 2) - 1) := by rw [hsq]
    _ = c := by field_simp [hωn]; ring

/-- **Existence of the inter-well cyclic-fold locus `Cf₁` and linear stability of the upper
branch `B_L`**: when `ωn ≠ 0`, `0 < γ`, `0 < δ₁ * ξ₁Bar + δ₂`, and
`2 * |ωn * (δ₁ * ξ₁Bar + δ₂)| < B` (`B = Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁`), the quartic
`interCyclicFoldPolyExact` changes sign from negative at `u₀` to positive at `u₁` (while positive
at `0`), yielding a cyclic-fold root `a_b > 0` with `u₀ < a_b ^ 2 < u₁` and `det = 0`, and every
amplitude with `u₁ ≤ a ^ 2` has strictly positive determinant and all eigenvalues in `{re < 0}`.
-/
theorem exists_interCyclicFold_and_upper_branch_stable {δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi : ℝ}
    (hωn : ωn ≠ 0) (hγ : 0 < γ) (hD : 0 < δ₁ * ξ₁Bar + δ₂)
    (hB : 2 * |ωn * (δ₁ * ξ₁Bar + δ₂)| < Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁) :
    let B := Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁
    let u₀ := (16 * ωn ^ 2 / γ) * (Real.sqrt (1 + B / (12 * ωn ^ 2)) - 1)
    let u₁ := (16 * ωn ^ 2 / γ) * (Real.sqrt (1 + B / (6 * ωn ^ 2)) - 1)
    0 < u₀ ∧ u₀ < u₁ ∧
      0 < interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi 0 ∧
      interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi u₀ < 0 ∧
      0 < interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi u₁ ∧
      (∃ a_b : ℝ, 0 < a_b ∧ u₀ < a_b ^ 2 ∧ a_b ^ 2 < u₁ ∧
        interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi (a_b ^ 2) = 0 ∧
        (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωn a_b).det = 0) ∧
      ∀ a : ℝ, u₁ ≤ a ^ 2 →
        0 < (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωn a).det ∧
          ∀ z : ℂ, Polynomial.aeval z
            (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωn a).charpoly = 0 → z.re < 0 := by
  dsimp only
  set B := Ω ^ 2 + ωn ^ 2 - cXi * ωn * δ₁ * ξ₁
  set D_ex := ωn * (δ₁ * ξ₁Bar + δ₂)
  set u₀ := (16 * ωn ^ 2 / γ) * (Real.sqrt (1 + B / (12 * ωn ^ 2)) - 1)
  set u₁ := (16 * ωn ^ 2 / γ) * (Real.sqrt (1 + B / (6 * ωn ^ 2)) - 1)
  have hω2 : 0 < ωn ^ 2 := sq_pos_of_ne_zero hωn
  have hD_ex_sq : 0 < D_ex ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hωn hD.ne')
  have hB_pos : 0 < B := lt_of_le_of_lt (by positivity) hB
  have h4D : 4 * D_ex ^ 2 < B ^ 2 := by
    have h1 : (2 * |D_ex|) ^ 2 < B ^ 2 := pow_lt_pow_left₀ hB (by positivity) two_ne_zero
    rw [mul_pow, sq_abs] at h1; linarith
  have hu₀_pos : 0 < u₀ := by
    have hgt1 : 1 < Real.sqrt (1 + B / (12 * ωn ^ 2)) := by
      simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one
        (lt_add_of_pos_right 1 (div_pos hB_pos (mul_pos (by norm_num : (0 : ℝ) < 12) hω2)))
    exact mul_pos (by positivity) (by linarith)
  have hu₀_lt_u₁ : u₀ < u₁ := by
    have hdiv : B / (12 * ωn ^ 2) < B / (6 * ωn ^ 2) :=
      div_lt_div_of_pos_left hB_pos (by positivity) (by linarith)
    have hlt := Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ 1 + B / (12 * ωn ^ 2))
      (show 1 + B / (12 * ωn ^ 2) < 1 + B / (6 * ωn ^ 2) by linarith)
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hQ_u₀ : 3 * γ / 4 * u₀ + 3 * γ ^ 2 / (128 * ωn ^ 2) * u₀ ^ 2 = B / 2 := by
    simpa only [show B / 2 / (6 * ωn ^ 2) = B / (12 * ωn ^ 2) by ring] using
      interBackbone_quad_eq hωn hγ (by linarith : 0 ≤ B / 2)
  have hQ_u₁ : 3 * γ / 4 * u₁ + 3 * γ ^ 2 / (128 * ωn ^ 2) * u₁ ^ 2 = B :=
    interBackbone_quad_eq hωn hγ hB_pos.le
  have hpoly_eq : ∀ u : ℝ, interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi u =
      D_ex ^ 2 + (B - 3 * γ / 4 * u - 3 * γ ^ 2 / (128 * ωn ^ 2) * u ^ 2) *
        ((B - 3 * γ / 4 * u - 3 * γ ^ 2 / (128 * ωn ^ 2) * u ^ 2) -
          2 * u * (3 * γ / 4 + 3 * γ ^ 2 / (64 * ωn ^ 2) * u)) := fun u ↦ by
    rw [← deriv_interFRCPoly_eq_interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ cXi hωn u,
      (hasDerivAt_interFRCPoly D_ex B γ ωn u).deriv]
  have hval_0 : 0 < interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi 0 := by
    rw [hpoly_eq 0]; have : 0 < B ^ 2 := sq_pos_of_pos hB_pos; linarith [show
      (B - 3 * γ / 4 * 0 - 3 * γ ^ 2 / (128 * ωn ^ 2) * 0 ^ 2) *
        (B - 3 * γ / 4 * 0 - 3 * γ ^ 2 / (128 * ωn ^ 2) * 0 ^ 2 -
          2 * 0 * (3 * γ / 4 + 3 * γ ^ 2 / (64 * ωn ^ 2) * 0)) = B ^ 2 by ring]
  have hval_u₀ : interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi u₀ < 0 := by
    rw [hpoly_eq u₀]
    have hP₀ : B - 3 * γ / 4 * u₀ - 3 * γ ^ 2 / (128 * ωn ^ 2) * u₀ ^ 2 = B / 2 := by linarith
    have h2Q : 2 * u₀ * (3 * γ / 4 + 3 * γ ^ 2 / (64 * ωn ^ 2) * u₀) =
        B + 3 * γ ^ 2 / (64 * ωn ^ 2) * u₀ ^ 2 := by linear_combination 2 * hQ_u₀
    rw [hP₀, h2Q]
    have hneg_extra : 0 < B / 2 * (3 * γ ^ 2 / (64 * ωn ^ 2) * u₀ ^ 2) := by positivity
    have halg : B / 2 * (B / 2 - (B + 3 * γ ^ 2 / (64 * ωn ^ 2) * u₀ ^ 2)) =
        -(B ^ 2 / 4) - B / 2 * (3 * γ ^ 2 / (64 * ωn ^ 2) * u₀ ^ 2) := by ring
    linarith
  have hval_u₁ : 0 < interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi u₁ := by
    rw [hpoly_eq u₁, show B - 3 * γ / 4 * u₁ - 3 * γ ^ 2 / (128 * ωn ^ 2) * u₁ ^ 2 = 0 by linarith]
    linarith
  have hcont : Continuous (interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi) := by
    have hfn : interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi = fun u ↦ _ :=
      funext (interCyclicFoldPolyExact_def δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi)
    rw [hfn]; fun_prop
  obtain ⟨u_b, hu_b_mem, hu_b_zero⟩ := intermediate_value_Ioo hu₀_lt_u₁.le hcont.continuousOn
    ⟨hval_u₀, hval_u₁⟩
  have hu_b_pos : 0 < u_b := lt_trans hu₀_pos hu_b_mem.1
  have ha_b_pos := Real.sqrt_pos.mpr hu_b_pos
  have ha_b_sq : Real.sqrt u_b ^ 2 = u_b := Real.sq_sqrt hu_b_pos.le
  have hdet_zero : (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωn (Real.sqrt u_b)).det = 0 := by
    have hsc := det_interSteadyJacobian_eq_interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ cXi
      hωn ha_b_pos.ne'
    rw [ha_b_sq, hu_b_zero] at hsc
    exact (mul_eq_zero.mp hsc).resolve_left (by positivity)
  refine ⟨hu₀_pos, hu₀_lt_u₁, hval_0, hval_u₀, hval_u₁,
    ⟨Real.sqrt u_b, ha_b_pos, by rw [ha_b_sq]; exact hu_b_mem.1,
      by rw [ha_b_sq]; exact hu_b_mem.2, by rw [ha_b_sq]; exact hu_b_zero, hdet_zero⟩,
    fun a ha_ge ↦ ?_⟩
  have hu₁_pos : 0 < u₁ := lt_trans hu₀_pos hu₀_lt_u₁
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at ha_ge; linarith
  have hP_nonpos : B - 3 * γ / 4 * a ^ 2 - 3 * γ ^ 2 / (128 * ωn ^ 2) * (a ^ 2) ^ 2 ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left ha_ge (by positivity : 0 ≤ 3 * γ / 4)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₁_pos.le ha_ge 2)
      (by positivity : 0 ≤ 3 * γ ^ 2 / (128 * ωn ^ 2))
    linarith
  have hQ'_nonneg : 0 ≤ 2 * a ^ 2 * (3 * γ / 4 + 3 * γ ^ 2 / (64 * ωn ^ 2) * a ^ 2) := by
    positivity
  have hpoly_pos : 0 < interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ ωn cXi (a ^ 2) := by
    rw [hpoly_eq (a ^ 2)]
    set P := B - 3 * γ / 4 * a ^ 2 - 3 * γ ^ 2 / (128 * ωn ^ 2) * (a ^ 2) ^ 2
    have hprod := mul_nonneg_of_nonpos_of_nonpos hP_nonpos
      (show P - 2 * a ^ 2 * (3 * γ / 4 + 3 * γ ^ 2 / (64 * ωn ^ 2) * a ^ 2) ≤ 0 by linarith)
    linarith
  have hdet_pos : 0 < (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωn a).det := by
    have hsc := det_interSteadyJacobian_eq_interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar Ω γ cXi hωn ha_ne
    exact pos_of_mul_pos_right (hsc.symm ▸ hpoly_pos) (by positivity)
  exact ⟨hdet_pos, fun z hz ↦ interSteadyJacobian_complex_eigenvalue_re_neg hD hdet_pos hz⟩

/-! ### 3. Effective Bandwidth, Potential-Shape Comparison, and Intended-Domain Witness -/

/-- Width `ωSB2 - ωSB1` of the effective bandwidth bounded by symmetry-breaking frequencies. -/
def effectiveBandwidthWidth (ωSB1 ωSB2 : ℝ) : ℝ := ωSB2 - ωSB1

/-- Definitional unfolding of `effectiveBandwidthWidth`. -/
theorem effectiveBandwidthWidth_def (ωSB1 ωSB2 : ℝ) :
    effectiveBandwidthWidth ωSB1 ωSB2 = ωSB2 - ωSB1 := by rfl

/-- Evaluation of `effectiveBandwidthWidth`. -/
@[simp, grind =]
theorem effectiveBandwidthWidth_apply (ωSB1 ωSB2 : ℝ) :
    effectiveBandwidthWidth ωSB1 ωSB2 = ωSB2 - ωSB1 := by rfl

/-- Membership predicate stating that wave frequency `Ω` lies strictly inside `(ωSB1, ωSB2)`. -/
def inEffectiveBandwidth (Ω ωSB1 ωSB2 : ℝ) : Prop := ωSB1 < Ω ∧ Ω < ωSB2

/-- Definitional unfolding of `inEffectiveBandwidth`. -/
theorem inEffectiveBandwidth_def (Ω ωSB1 ωSB2 : ℝ) :
    inEffectiveBandwidth Ω ωSB1 ωSB2 = (ωSB1 < Ω ∧ Ω < ωSB2) := by rfl

/-- Characterization of `inEffectiveBandwidth`. -/
@[simp, grind =]
theorem inEffectiveBandwidth_iff (Ω ωSB1 ωSB2 : ℝ) :
    inEffectiveBandwidth Ω ωSB1 ωSB2 ↔ ωSB1 < Ω ∧ Ω < ωSB2 := Iff.rfl

/-- Effective bandwidth width is strictly positive iff `ωSB1 < ωSB2`. -/
theorem effectiveBandwidthWidth_pos_iff (ωSB1 ωSB2 : ℝ) :
    0 < effectiveBandwidthWidth ωSB1 ωSB2 ↔ ωSB1 < ωSB2 := by
  rw [effectiveBandwidthWidth_def, sub_pos]

/-- The effective bandwidth is nonempty iff its width is strictly positive. -/
theorem exists_inEffectiveBandwidth_iff (ωSB1 ωSB2 : ℝ) :
    (∃ Ω : ℝ, inEffectiveBandwidth Ω ωSB1 ωSB2) ↔ 0 < effectiveBandwidthWidth ωSB1 ωSB2 := by
  rw [effectiveBandwidthWidth_pos_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ lt_trans h1 h2,
    fun h ↦ ⟨(ωSB1 + ωSB2) / 2, by rw [inEffectiveBandwidth_iff]; constructor <;> linarith⟩⟩

/-- Potential-shape comparison for `0 < γ₁ < γ₂` and `ωn ≠ 0`: smaller `γ` yields strictly deeper
potential wells and strictly wider equilibrium separation `2 √(ωn ^ 2 / γ)`. -/
theorem potential_shape_comparison {ωn γ₁ γ₂ : ℝ} (hωn : ωn ≠ 0) (hγ₁ : 0 < γ₁)
    (hγ : γ₁ < γ₂) :
    bistablePotential ωn γ₂ 0 - bistablePotential ωn γ₂ (Real.sqrt (ωn ^ 2 / γ₂)) <
        bistablePotential ωn γ₁ 0 - bistablePotential ωn γ₁ (Real.sqrt (ωn ^ 2 / γ₁)) ∧
      2 * Real.sqrt (ωn ^ 2 / γ₂) < 2 * Real.sqrt (ωn ^ 2 / γ₁) := by
  have hγ₂ : 0 < γ₂ := lt_trans hγ₁ hγ
  rw [bistablePotential_barrier_eq hγ₁, bistablePotential_barrier_eq hγ₂]
  exact ⟨strictAntiOn_potentialBarrierDepth hωn hγ₁ hγ₂ hγ,
    strictAntiOn_wellSeparation hωn hγ₁ hγ₂ hγ⟩

/-- At fixed `0 < Ω`, `ωn ≠ 0`, `0 < δ₂`, and `0 ≤ γ`, period-averaged power of
`interWellResponse` is strictly increasing in positive amplitude `a₀ > 0`. -/
theorem avgPower_interWellResponse_strictMono_amp {Ω ωn δ₂ γ : ℝ} (hΩ : 0 < Ω) (hωn : ωn ≠ 0)
    (hδ₂ : 0 < δ₂) (hγ : 0 ≤ γ) (ψ₀ : ℝ) :
    StrictMonoOn (fun a₀ : ℝ ↦ avgPower Ω δ₂ (deriv (interWellResponse a₀ Ω ψ₀ γ ωn)))
      (Set.Ioi 0) := by
  intro a₁ ha₁ a₂ _ hlt
  dsimp only
  rw [avgPower_interWellResponse hΩ hωn, avgPower_interWellResponse hΩ hωn]
  have ha₁_pos : 0 < a₁ := ha₁
  have h1 : δ₂ * (Ω ^ 2 * a₁ ^ 2 / 2) < δ₂ * (Ω ^ 2 * a₂ ^ 2 / 2) := by
    have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt ha₁_pos.le two_ne_zero)
      (by positivity : 0 < δ₂ * Ω ^ 2 / 2)
    convert h using 1 <;> ring
  have h6 : δ₂ * (9 * γ ^ 2 * Ω ^ 2 * a₁ ^ 6 / (2048 * ωn ^ 4)) ≤
      δ₂ * (9 * γ ^ 2 * Ω ^ 2 * a₂ ^ 6 / (2048 * ωn ^ 4)) := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₁_pos.le hlt.le 6)
      (by positivity : 0 ≤ δ₂ * (9 * γ ^ 2 * Ω ^ 2 / (2048 * ωn ^ 4)))
    convert h using 1 <;> ring
  have h8 : δ₂ * Ω ^ 2 * (27 * γ ^ 3 * a₁ ^ 8 / (32768 * ωn ^ 6)) ≤
      δ₂ * Ω ^ 2 * (27 * γ ^ 3 * a₂ ^ 8 / (32768 * ωn ^ 6)) := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₁_pos.le hlt.le 8)
      (by positivity : 0 ≤ δ₂ * Ω ^ 2 * (27 * γ ^ 3 / (32768 * ωn ^ 6)))
    convert h using 1 <;> ring
  have h10 : δ₂ * Ω ^ 2 * (53 * γ ^ 4 * a₁ ^ 10 / (1048576 * ωn ^ 8)) ≤
      δ₂ * Ω ^ 2 * (53 * γ ^ 4 * a₂ ^ 10 / (1048576 * ωn ^ 8)) := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha₁_pos.le hlt.le 10)
      (by positivity : 0 ≤ δ₂ * Ω ^ 2 * (53 * γ ^ 4 / (1048576 * ωn ^ 8)))
    convert h using 1 <;> ring
  rw [mul_add, mul_add, mul_add, mul_add]
  linarith

/-- For fixed `0 < D_in`, the squared intra-well cusp threshold `intraCuspForceSq D_in α` is
strictly decreasing in `|α|`. -/
theorem intraCuspForceSq_strictAnti_nonlin {D_in α₁ α₂ : ℝ} (hD : 0 < D_in) (hα₁ : 0 < |α₁|)
    (hα : |α₁| < |α₂|) :
    intraCuspForceSq D_in α₂ < intraCuspForceSq D_in α₁ := by
  rw [intraCuspForceSq_def, intraCuspForceSq_def]
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)

/-- Joint intended-domain non-vacuity witness at physical absorber and ERA radiation parameters
(`ωn = 78/100`, `γ = 50`, `δ₂ = 13/100`, `δ₁ = 1/2`, `μ = 4/5`, `λ₁ = -272/625`,
`λ₂ = 1541/2500`, `λ₃ = 591/2500`): verifies strict potential-well depth and separation ordering
across `γ ∈ {30, 50, 90}`, inter-well `Cf₁` existence and upper-branch `B_L` linear stability,
intra-well `Cf₂, Cf₃` existence, and global uniqueness and stability below `intraCuspForceSq`. -/
theorem exists_bifurcationStability_table2_witness :
    let ωn : ℝ := 78 / 100
    let γ : ℝ := 50
    let δ₂ : ℝ := 13 / 100
    let δ₁ : ℝ := 1 / 2
    let μ : ℝ := 4 / 5
    let lam₁ : ℝ := -272 / 625
    let lam₂ : ℝ := 1541 / 2500
    let lam₃ : ℝ := 591 / 2500
    let ω₀ : ℝ := Real.sqrt 2 * ωn
    let η : ℝ := 3 * ωn * Real.sqrt γ
    let ξ₁ : ℝ := radXi μ lam₁ lam₂ lam₃ ωn
    let ξ₁Bar : ℝ := radXiBar μ lam₁ lam₂ lam₃ ωn
    let ξ₀ : ℝ := radXi μ lam₁ lam₂ lam₃ ω₀
    let ξ₀Bar : ℝ := radXiBar μ lam₁ lam₂ lam₃ ω₀
    let D_in : ℝ := intraDampingCoeff δ₁ δ₂ ξ₀Bar
    let Δ : ℝ := intraDetuningCoeff (1 / 2 - ω₀) δ₁ ξ₀
    let α : ℝ := intraNonlinCoeff η γ ω₀
    let B : ℝ := 1 ^ 2 + ωn ^ 2 - 1 * ωn * δ₁ * ξ₁
    (bistablePotential ωn 90 0 - bistablePotential ωn 90 (Real.sqrt (ωn ^ 2 / 90)) <
        bistablePotential ωn 50 0 - bistablePotential ωn 50 (Real.sqrt (ωn ^ 2 / 50)) ∧
      bistablePotential ωn 50 0 - bistablePotential ωn 50 (Real.sqrt (ωn ^ 2 / 50)) <
        bistablePotential ωn 30 0 - bistablePotential ωn 30 (Real.sqrt (ωn ^ 2 / 30)) ∧
      2 * Real.sqrt (ωn ^ 2 / 90) < 2 * Real.sqrt (ωn ^ 2 / 50) ∧
      2 * Real.sqrt (ωn ^ 2 / 50) < 2 * Real.sqrt (ωn ^ 2 / 30)) ∧
    (∃ a_b : ℝ, 0 < a_b ∧
      interCyclicFoldPolyExact δ₁ δ₂ ξ₁ ξ₁Bar 1 γ ωn 1 (a_b ^ 2) = 0 ∧
      (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωn a_b).det = 0) ∧
    (∃ a_u : ℝ, 0 < a_u ∧
      0 < (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωn a_u).det ∧
      ∀ z : ℂ, Polynomial.aeval z
        (interSteadyJacobian δ₁ δ₂ ξ₁Bar B γ ωn a_u).charpoly = 0 → z.re < 0) ∧
    (3 * D_in ^ 2 < Δ ^ 2 ∧ Δ * α < 0 ∧
      ∃ a_cf : ℝ, 0 < a_cf ∧ (intraSteadyJacobian D_in Δ α a_cf).det = 0) ∧
    ((∃! a : ℝ, 0 < a ∧ intraFRCPoly D_in Δ α (a ^ 2) = 1 / 100000) ∧
      ∀ a : ℝ, 0 < a → intraFRCPoly D_in Δ α (a ^ 2) = 1 / 100000 →
        0 < (intraSteadyJacobian D_in Δ α a).det ∧
          ∀ z : ℂ, Polynomial.aeval z (intraSteadyJacobian D_in Δ α a).charpoly = 0 →
            z.re < 0) := by
  dsimp only
  set ωn : ℝ := 78 / 100; set γ : ℝ := 50; set δ₂ : ℝ := 13 / 100; set δ₁ : ℝ := 1 / 2
  set μ : ℝ := 4 / 5; set lam₁ : ℝ := -272 / 625; set lam₂ : ℝ := 1541 / 2500
  set lam₃ : ℝ := 591 / 2500; set ω₀ : ℝ := Real.sqrt 2 * ωn; set η : ℝ := 3 * ωn * Real.sqrt γ
  set ξ₁ : ℝ := radXi μ lam₁ lam₂ lam₃ ωn; set ξ₁Bar : ℝ := radXiBar μ lam₁ lam₂ lam₃ ωn
  set ξ₀ : ℝ := radXi μ lam₁ lam₂ lam₃ ω₀; set ξ₀Bar : ℝ := radXiBar μ lam₁ lam₂ lam₃ ω₀
  set D_in : ℝ := intraDampingCoeff δ₁ δ₂ ξ₀Bar
  set Δ : ℝ := intraDetuningCoeff (1 / 2 - ω₀) δ₁ ξ₀
  set α : ℝ := intraNonlinCoeff η γ ω₀
  set B : ℝ := 1 ^ 2 + ωn ^ 2 - 1 * ωn * δ₁ * ξ₁
  have hωn_ne : ωn ≠ 0 := by norm_num [ωn]
  have hpot1 := potential_shape_comparison (γ₁ := 30) (γ₂ := 50) hωn_ne (by norm_num) (by norm_num)
  have hpot2 := potential_shape_comparison (γ₁ := 50) (γ₂ := 90) hωn_ne (by norm_num) (by norm_num)
  have hξ₁ : ξ₁ = -17180218653 / 1958964468050 := by
    dsimp only [ξ₁, μ, lam₁, lam₂, lam₃, ωn]; rw [radXi_def]; norm_num
  have hξ₁Bar : ξ₁Bar = 48577022168 / 195896446805 := by
    dsimp only [ξ₁Bar, μ, lam₁, lam₂, lam₃, ωn]; rw [radXiBar_def]; norm_num
  have hD_ex_pos : 0 < δ₁ * ξ₁Bar + δ₂ := by rw [hξ₁Bar]; dsimp only [δ₁, δ₂]; norm_num
  have hB_cond : 2 * |ωn * (δ₁ * ξ₁Bar + δ₂)| < B := by
    dsimp only [B]; rw [hξ₁, hξ₁Bar]; dsimp only [ωn, δ₁, δ₂]; norm_num
  obtain ⟨_, _, _, _, _, ⟨a_b, ha_b_pos, _, _, hcf1_eq, hcf1_det⟩, hupper⟩ :=
    exists_interCyclicFold_and_upper_branch_stable (Ω := 1) (cXi := 1) hωn_ne
      (by norm_num : (0 : ℝ) < γ) hD_ex_pos hB_cond
  set u₁ := (16 * ωn ^ 2 / γ) * (Real.sqrt (1 + B / (6 * ωn ^ 2)) - 1)
  have hu₁_pos : 0 < u₁ := by
    have hω2 : 0 < ωn ^ 2 := sq_pos_of_ne_zero hωn_ne
    have hB_pos : 0 < B := lt_of_le_of_lt (by positivity) hB_cond
    have hgt1 : 1 < Real.sqrt (1 + B / (6 * ωn ^ 2)) := by
      simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one
        (lt_add_of_pos_right 1 (div_pos hB_pos (mul_pos (by norm_num : (0 : ℝ) < 6) hω2)))
    exact mul_pos (by positivity) (by linarith)
  have hupper_u₁ := hupper (Real.sqrt u₁) (by rw [Real.sq_sqrt hu₁_pos.le])
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hω₀_sq : ω₀ ^ 2 = 2 * ωn ^ 2 := by
    dsimp only [ω₀]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hω₀_pos : 0 < ω₀ := by dsimp only [ω₀, ωn]; positivity
  have hη_sq : η ^ 2 = 9 * γ * ωn ^ 2 := by
    dsimp only [η]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ γ)]; ring
  have hα_eq : α = 3 * γ / (2 * ω₀) := intraNonlinCoeff_shifted_eq hω₀_pos.ne' hω₀_sq hη_sq
  have hα_pos : 0 < α := by rw [hα_eq]; dsimp only [γ]; positivity
  have hξ₀Bar : ξ₀Bar = 11937640684 / 56556282805 := by
    dsimp only [ξ₀Bar, μ, lam₁, lam₂, lam₃]; rw [radXiBar_def]
    rw [show ω₀ ^ 4 = (ω₀ ^ 2) ^ 2 by ring, hω₀_sq]; dsimp only [ωn]; norm_num
  have hD_in_val : D_in = 11937640684 / 226225131220 + 13 / 200 := by
    dsimp only [D_in]; rw [intraDampingCoeff_def, hξ₀Bar]; dsimp only [δ₁, δ₂]; norm_num
  have hD_in_pos : 0 < D_in := by rw [hD_in_val]; norm_num
  have hξ₀_pos : 0 < ξ₀ := by
    dsimp only [ξ₀, μ, lam₁, lam₂, lam₃]; rw [radXi_def]
    have hfac : (-272 / 625) * ω₀ / ((4 / 5) ^ 2 + ω₀ ^ 2) +
        ((1541 / 2500) * ω₀ ^ 3 + 2 * (591 / 2500) * (4 / 5) ^ 2 * ω₀) /
          (4 * (4 / 5) ^ 4 + ω₀ ^ 4) =
        ω₀ * ((-272 / 625) / ((4 / 5) ^ 2 + ω₀ ^ 2) +
          ((1541 / 2500) * ω₀ ^ 2 + 2 * (591 / 2500) * (4 / 5) ^ 2) /
            (4 * (4 / 5) ^ 4 + (ω₀ ^ 2) ^ 2)) := by ring
    rw [hfac, hω₀_sq]; dsimp only [ωn]; exact mul_pos hω₀_pos (by norm_num)
  have hω₀_gt : (78 / 100 : ℝ) < ω₀ := by
    have := mul_lt_mul_of_pos_right hsqrt2_gt1 (by norm_num : (0 : ℝ) < 78 / 100)
    dsimp only [ω₀, ωn]; linarith
  have hΔ_lt : Δ < -(28 / 100) := by
    dsimp only [Δ]; rw [intraDetuningCoeff_def]; dsimp only [δ₁]; linarith
  have hdisc_strict : 3 * D_in ^ 2 < Δ ^ 2 := by
    have hD_lt : D_in < 12 / 100 := by rw [hD_in_val]; norm_num
    have hD2 : D_in ^ 2 < (12 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ hD_lt hD_in_pos.le two_ne_zero
    have hΔ2 : (28 / 100 : ℝ) ^ 2 < (-Δ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) two_ne_zero
    rw [neg_sq] at hΔ2; linarith
  have hsign_neg : Δ * α < 0 := mul_neg_of_neg_of_pos (by linarith) hα_pos
  have hF_lt_cusp : (1 / 100000 : ℝ) < intraCuspForceSq D_in α := by
    rw [intraCuspForceSq_def, abs_of_pos hα_pos]
    have hD_gt : (11 / 100 : ℝ) < D_in := by rw [hD_in_val]; norm_num
    have hD3 : (11 / 100 : ℝ) ^ 3 < D_in ^ 3 := pow_lt_pow_left₀ hD_gt (by norm_num) (by norm_num)
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
        Real.sqrt_lt_sqrt (by norm_num) (show (3 : ℝ) < 2 ^ 2 by norm_num)
    have hα_lt100 : α < 100 := by
      rw [hα_eq, div_lt_iff₀ (by positivity : 0 < 2 * ω₀)]; dsimp only [γ]; linarith
    have hden_lt : 3 * Real.sqrt 3 * α < 600 := by
      have h1 : 3 * Real.sqrt 3 < 6 := by linarith
      have h2 := mul_lt_mul' h1.le hα_lt100 hα_pos.le (by norm_num)
      linarith
    rw [lt_div_iff₀ (by positivity : 0 < 3 * Real.sqrt 3 * α)]; linarith
  exact ⟨⟨hpot2.1, hpot1.1, hpot2.2, hpot1.2⟩,
    ⟨a_b, ha_b_pos, hcf1_eq, hcf1_det⟩,
    ⟨Real.sqrt u₁, Real.sqrt_pos.mpr hu₁_pos, hupper_u₁.1, hupper_u₁.2⟩,
    ⟨hdisc_strict, hsign_neg,
      (exists_intraCyclicFold_iff D_in Δ hα_pos.ne').mpr ⟨hdisc_strict.le, hsign_neg⟩⟩,
    intra_frc_unique_and_stable_below_cusp hD_in_pos hα_pos.ne' Δ
      (by norm_num : (0 : ℝ) < 1 / 100000) hF_lt_cusp⟩

end Papers.arxiv_2202_00351
