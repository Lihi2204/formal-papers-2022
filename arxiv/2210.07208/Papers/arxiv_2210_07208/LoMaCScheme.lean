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

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import Papers.arxiv_2210_07208.WeightedSVD

/-!
# LoMaC Low-Rank Nodal DG Scheme and Local/Global Conservation

Formalization of Section 3.3 (`\eqref{eq: fn3}`–`\eqref{eq: f_update}`, conservation proposition at
`algorithm.tex:399-402`) of Guo, Ema, and Qiu (`arXiv:2210.07208v1`) under standard Lean axioms:
- Second-order three-step explicit SSP linear multistep method (`sspMultistep3`) verified for
  normalization, explicitness, order-2 consistency, and Dahlquist root condition on
  `PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic`.
- Step 1 low-rank kinetic intermediate update (`lowRankStep1Update`, `\eqref{eq:lowrankmethod}`)
  and its exact equivalence with the 2D upwind nodal DG SSP2 step (`dg2dUpwindSspStep`).
- Step 3 kinetic flux vector splitting (`kfvsFluxRhoPos`, `kfvsFluxRhoNeg`, `kfvsFluxJPos`,
  `kfvsFluxJNeg`, `kfvsFluxEPos`, `kfvsFluxENeg`, `\eqref{eq:Fpm}`), low-rank evaluation,
  flux-sum consistency, conservative macroscopic DG update (`\eqref{eq:Uupdate_0}`), periodic 1D
  local DG Poisson solver (`IsPeriodicLDGPoisson`) with charge neutrality preservation, and
  kinetic energy recovery (`\eqref{eq:kinetic_update}`).
- Step 4 full LoMaC update (`lomacStep`, `\eqref{eq: f_update}`), proof of pointwise/local
  macroscopic moment conservation, cell-level conservative flux-difference balances, and global
  periodic conservation (`lomac_local_and_global_conservation`), plus a non-degenerate 1D1V
  intended-domain witness (`lomacStep_intended_domain_witness`).
-/

public section
namespace Papers.arxiv_2210_07208

section SSPMultistep

/-- Three-step explicit second-order SSP linear multistep method
`y^{n+1} = \frac{1}{4} y^{n-2} + \frac{3}{4} y^n + \frac{3}{2} \Delta t\, y'(y^n)`
(`\eqref{eq: fn3}`, `\eqref{eq:Uupdate_0}`). -/
noncomputable def sspMultistep3 : LinearMultistep 3 where
  alpha j := match j with
    | 0 => -1 / 4
    | 1 => 0
    | 2 => -3 / 4
    | 3 => 1
  beta j := match j with
    | 0 => 0
    | 1 => 0
    | 2 => 3 / 2
    | 3 => 0

theorem sspMultistep3_isNormalized : sspMultistep3.IsNormalized := by
  rw [LinearMultistep.isNormalized_iff]; rfl

theorem sspMultistep3_isExplicit : sspMultistep3.IsExplicit := by
  rw [LinearMultistep.isExplicit_iff]; rfl

theorem sspMultistep3_isConsistentOfOrder_two : sspMultistep3.IsConsistentOfOrder 2 := by
  rw [LinearMultistep.isConsistentOfOrder_iff]
  intro q hq
  interval_cases q
  · rw [LinearMultistep.errorConstant_zero]
    simp [Fin.sum_univ_four, sspMultistep3]; norm_num
  · rw [LinearMultistep.errorConstant_succ]
    simp [Fin.sum_univ_four, sspMultistep3]; norm_num
  · rw [LinearMultistep.errorConstant_succ]
    simp [Fin.sum_univ_four, sspMultistep3]; norm_num

private theorem aeval_sspMultistep3_rhoPoly (ζ : ℂ) :
    Polynomial.aeval ζ sspMultistep3.rhoPoly =
      (ζ - 1) * (ζ ^ 2 + (1 / 4 : ℂ) * ζ + (1 / 4 : ℂ)) := by
  rw [LinearMultistep.rhoPoly_def, Fin.sum_univ_four]
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Fin.val_zero,
    Fin.val_one, Fin.val_two, sspMultistep3]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  push_cast
  ring

private theorem aeval_sspMultistep3_rhoPoly_deriv_one :
    Polynomial.aeval (1 : ℂ) sspMultistep3.rhoPoly.derivative = (3 / 2 : ℂ) := by
  rw [LinearMultistep.rhoPoly_def, Fin.sum_univ_four]
  simp only [Polynomial.derivative_C_mul_X_pow, map_add, map_mul,
    map_natCast, Polynomial.aeval_C, Polynomial.aeval_X_pow, Fin.val_zero, Fin.val_one,
    Fin.val_two, sspMultistep3]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  norm_num

/-- `sspMultistep3` satisfies the Dahlquist root condition: its characteristic polynomial
`\rho(\zeta) = \zeta^3 - \frac{3}{4}\zeta^2 - \frac{1}{4}` factors as
`(\zeta - 1)(\zeta^2 + \frac{1}{4}\zeta + \frac{1}{4})`
with simple root `\zeta = 1` and two conjugate roots of modulus `\frac{1}{2} < 1`. -/
theorem sspMultistep3_dahlquistRootCondition :
    LinearMultistep.SatisfiesDahlquistRootCondition sspMultistep3.rhoPoly := by
  rw [LinearMultistep.satisfiesDahlquistRootCondition_iff]
  intro ζ hζ
  rw [aeval_sspMultistep3_rhoPoly, mul_eq_zero] at hζ
  rcases hζ with h1 | h2
  · have hζ1 : ζ = 1 := sub_eq_zero.mp h1
    subst hζ1
    refine ⟨by simp, fun _ ↦ ?_⟩
    rw [aeval_sspMultistep3_rhoPoly_deriv_one]
    norm_num
  · have hsq : (ζ + (1 / 8 : ℂ)) ^ 2 = (-15 / 64 : ℂ) := by
      linear_combination h2
    have hnorm_sq : ‖ζ + (1 / 8 : ℂ)‖ ^ 2 = 15 / 64 := by
      have hn := congrArg (fun z : ℂ ↦ ‖z‖) hsq
      rw [norm_pow] at hn
      have hr : ‖(-15 / 64 : ℂ)‖ = 15 / 64 := by
        rw [show (-15 / 64 : ℂ) = ((-15 / 64 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs]
        norm_num
      linarith
    have hnorm_le : ‖ζ + (1 / 8 : ℂ)‖ ≤ 1 / 2 := by
      nlinarith [norm_nonneg (ζ + (1 / 8 : ℂ))]
    have htri : ‖ζ‖ ≤ 5 / 8 := by
      have h18 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by
        rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs]
        norm_num
      calc ‖ζ‖ = ‖(ζ + (1 / 8 : ℂ)) - (1 / 8 : ℂ)‖ := by ring_nf
        _ ≤ ‖ζ + (1 / 8 : ℂ)‖ + ‖(1 / 8 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 / 2 + 1 / 8 := by linarith
        _ = 5 / 8 := by norm_num
    exact ⟨by linarith, fun h1 ↦ by linarith⟩

theorem sspMultistep3_multistepDefect_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y y' : ℝ → E) (t Δt : ℝ) :
    sspMultistep3.multistepDefect y y' t Δt =
      y (t + (3 : ℕ) * Δt) - ((1 / 4 : ℝ) • y t + (3 / 4 : ℝ) • y (t + (2 : ℕ) * Δt) +
        ((3 / 2 : ℝ) * Δt) • y' (t + (2 : ℕ) * Δt)) := by
  rw [LinearMultistep.multistepDefect_apply, Fin.sum_univ_four]
  have h3 : (((3 : Fin 4) : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, sspMultistep3,
    Nat.cast_zero, zero_mul, add_zero, zero_smul, sub_zero, one_smul, mul_zero]
  rw [h3]
  module

end SSPMultistep

section Step1LowRank
variable {k : ℕ} (PM : PhaseMesh1D1V k)

/-- Periodic 2D upwind nodal DG operator for `-v \partial_x F`. -/
noncomputable def periodicUpwindXNegDiv
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  Matrix.of fun p q ↦
    max (vGridVec PM q) 0 * periodicNegDivPos PM.xMesh k (fun i ig ↦ F (i, ig) q) p.1 p.2 +
    min (vGridVec PM q) 0 * periodicNegDivNeg PM.xMesh k (fun i ig ↦ F (i, ig) q) p.1 p.2
theorem periodicUpwindXNegDiv_def (F) : periodicUpwindXNegDiv PM F =
    Matrix.of fun p q ↦
      max (vGridVec PM q) 0 * periodicNegDivPos PM.xMesh k (fun i ig ↦ F (i, ig) q) p.1 p.2 +
      min (vGridVec PM q) 0 * periodicNegDivNeg PM.xMesh k (fun i ig ↦ F (i, ig) q) p.1 p.2 := by
  rfl
@[simp, grind =] theorem periodicUpwindXNegDiv_apply (F p q) :
    periodicUpwindXNegDiv PM F p q =
      max (vGridVec PM q) 0 * periodicNegDivPos PM.xMesh k (fun i ig ↦ F (i, ig) q) p.1 p.2 +
      min (vGridVec PM q) 0 * periodicNegDivNeg PM.xMesh k (fun i ig ↦ F (i, ig) q) p.1 p.2 := by
  rfl

/-- Periodic 2D upwind nodal DG operator for `-E \partial_v F`. -/
noncomputable def periodicUpwindVNegDiv (E : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  Matrix.of fun p q ↦
    max (E p) 0 * periodicNegDivPos PM.vMesh k (fun j jg ↦ F p (j, jg)) q.1 q.2 +
    min (E p) 0 * periodicNegDivNeg PM.vMesh k (fun j jg ↦ F p (j, jg)) q.1 q.2
theorem periodicUpwindVNegDiv_def (E F) : periodicUpwindVNegDiv PM E F =
    Matrix.of fun p q ↦
      max (E p) 0 * periodicNegDivPos PM.vMesh k (fun j jg ↦ F p (j, jg)) q.1 q.2 +
      min (E p) 0 * periodicNegDivNeg PM.vMesh k (fun j jg ↦ F p (j, jg)) q.1 q.2 := by
  rfl
@[simp, grind =] theorem periodicUpwindVNegDiv_apply (E F p q) :
    periodicUpwindVNegDiv PM E F p q =
      max (E p) 0 * periodicNegDivPos PM.vMesh k (fun j jg ↦ F p (j, jg)) q.1 q.2 +
      min (E p) 0 * periodicNegDivNeg PM.vMesh k (fun j jg ↦ F p (j, jg)) q.1 q.2 := by
  rfl

/-- Full matrix-level Step 1 SSP2 2D upwind DG kinetic update `f^{n+1, *}` (`\eqref{eq: fn3}`). -/
noncomputable def dg2dUpwindSspStep (Δt : ℝ) (E : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (Fn2 Fn : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  (1 / 4 : ℝ) • Fn2 + (3 / 4 : ℝ) • Fn +
    ((3 / 2 : ℝ) * Δt) • (periodicUpwindXNegDiv PM Fn + periodicUpwindVNegDiv PM E Fn)

/-- Low-rank tensor Step 1 kinetic update (`\eqref{eq:lowrankmethod}`). -/
noncomputable def lowRankStep1Update (Δt : ℝ) (E : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    {rn2 rn : ℕ}
    (Cn2 : Fin rn2 → ℝ) (U1n2 : Fin rn2 → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2n2 : Fin rn2 → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)
    (Cn : Fin rn → ℝ) (U1n : Fin rn → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2n : Fin rn → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  (∑ l : Fin rn2, ((1 / 4 : ℝ) * Cn2 l) • outerProd PM (U1n2 l) (U2n2 l)) +
  (∑ l : Fin rn, (
    ((3 / 4 : ℝ) * Cn l) • outerProd PM (U1n l) (U2n l) +
    ((3 / 2 : ℝ) * Δt * Cn l) •
      (outerProd PM (fun p ↦ periodicNegDivPos PM.xMesh k (fun i ig ↦ U1n l (i, ig)) p.1 p.2)
        (fun q ↦ max (vGridVec PM q) 0 * U2n l q) +
       outerProd PM (fun p ↦ periodicNegDivNeg PM.xMesh k (fun i ig ↦ U1n l (i, ig)) p.1 p.2)
        (fun q ↦ min (vGridVec PM q) 0 * U2n l q)) +
    ((3 / 2 : ℝ) * Δt * Cn l) •
      (outerProd PM (fun p ↦ max (E p) 0 * U1n l p)
        (fun q ↦ periodicNegDivPos PM.vMesh k (fun j jg ↦ U2n l (j, jg)) q.1 q.2) +
       outerProd PM (fun p ↦ min (E p) 0 * U1n l p)
        (fun q ↦ periodicNegDivNeg PM.vMesh k (fun j jg ↦ U2n l (j, jg)) q.1 q.2))))

private theorem periodicNegDivPos_smul (M : GridPartition1D) (k : ℕ) (c : ℝ)
    (u : Fin M.numCells → Fin (k + 1) → ℝ) (i : Fin M.numCells) (ig : Fin (k + 1)) :
    periodicNegDivPos M k (fun i' ig' ↦ c * u i' ig') i ig =
      c * periodicNegDivPos M k u i ig := by
  simp only [periodicNegDivPos_apply, upwindNegDivPos_apply, nodalRes1D_apply,
    cellTraceRight_apply]
  have h1 : ∑ x : Fin (k + 1), refGLWeights k x *
      (lagrange1D k ig).derivative.eval (refGLNodes k x) * (c * u i x) =
      c * ∑ x : Fin (k + 1), refGLWeights k x *
        (lagrange1D k ig).derivative.eval (refGLNodes k x) * u i x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ x : Fin (k + 1), (c * u i x) * (lagrange1D k x).eval (1 / 2) =
      c * ∑ x : Fin (k + 1), u i x * (lagrange1D k x).eval (1 / 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ x : Fin (k + 1), (c * u (i - 1) x) * (lagrange1D k x).eval (1 / 2) =
      c * ∑ x : Fin (k + 1), u (i - 1) x * (lagrange1D k x).eval (1 / 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h3]; ring

private theorem periodicNegDivNeg_smul (M : GridPartition1D) (k : ℕ) (c : ℝ)
    (u : Fin M.numCells → Fin (k + 1) → ℝ) (i : Fin M.numCells) (ig : Fin (k + 1)) :
    periodicNegDivNeg M k (fun i' ig' ↦ c * u i' ig') i ig =
      c * periodicNegDivNeg M k u i ig := by
  simp only [periodicNegDivNeg_apply, upwindNegDivNeg_apply, nodalRes1D_apply,
    cellTraceLeft_apply]
  have h1 : ∑ x : Fin (k + 1), refGLWeights k x *
      (lagrange1D k ig).derivative.eval (refGLNodes k x) * (c * u i x) =
      c * ∑ x : Fin (k + 1), refGLWeights k x *
        (lagrange1D k ig).derivative.eval (refGLNodes k x) * u i x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ x : Fin (k + 1), (c * u (i + 1) x) * (lagrange1D k x).eval (-1 / 2) =
      c * ∑ x : Fin (k + 1), u (i + 1) x * (lagrange1D k x).eval (-1 / 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ x : Fin (k + 1), (c * u i x) * (lagrange1D k x).eval (-1 / 2) =
      c * ∑ x : Fin (k + 1), u i x * (lagrange1D k x).eval (-1 / 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h3]; ring

private theorem periodicNegDivPos_sum {ι : Type*} (s : Finset ι) (M : GridPartition1D) (k : ℕ)
    (u : ι → Fin M.numCells → Fin (k + 1) → ℝ) (i : Fin M.numCells) (ig : Fin (k + 1)) :
    periodicNegDivPos M k (fun i' ig' ↦ ∑ l ∈ s, u l i' ig') i ig =
      ∑ l ∈ s, periodicNegDivPos M k (u l) i ig := by
  simp only [periodicNegDivPos_apply, upwindNegDivPos_apply, nodalRes1D_apply,
    cellTraceRight_apply, mul_add, mul_sub, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (k + 1)))) (t := s)]

private theorem periodicNegDivNeg_sum {ι : Type*} (s : Finset ι) (M : GridPartition1D) (k : ℕ)
    (u : ι → Fin M.numCells → Fin (k + 1) → ℝ) (i : Fin M.numCells) (ig : Fin (k + 1)) :
    periodicNegDivNeg M k (fun i' ig' ↦ ∑ l ∈ s, u l i' ig') i ig =
      ∑ l ∈ s, periodicNegDivNeg M k (u l) i ig := by
  simp only [periodicNegDivNeg_apply, upwindNegDivNeg_apply, nodalRes1D_apply,
    cellTraceLeft_apply, mul_add, mul_sub, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (k + 1)))) (t := s)]

/-- The low-rank tensor Step 1 update (`\eqref{eq:lowrankmethod}`) reproduces the full 2D upwind
nodal DG SSP2 update (`\eqref{eq: fn3}`) entrywise. -/
theorem lowRankStep1Update_eq_dg2dUpwindSspStep (Δt : ℝ)
    (E : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ) {rn2 rn : ℕ}
    (Cn2 : Fin rn2 → ℝ) (U1n2 : Fin rn2 → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2n2 : Fin rn2 → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)
    (Cn : Fin rn → ℝ) (U1n : Fin rn → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2n : Fin rn → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    lowRankStep1Update PM Δt E Cn2 U1n2 U2n2 Cn U1n U2n =
      dg2dUpwindSspStep PM Δt E
        (∑ l : Fin rn2, Cn2 l • outerProd PM (U1n2 l) (U2n2 l))
        (∑ l : Fin rn, Cn l • outerProd PM (U1n l) (U2n l)) := by
  ext p q
  simp only [lowRankStep1Update, dg2dUpwindSspStep, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sum_apply, outerProd_apply, smul_eq_mul, periodicUpwindXNegDiv_apply,
    periodicUpwindVNegDiv_apply, Finset.mul_sum]
  have hx1 : periodicNegDivPos PM.xMesh k
      (fun i ig ↦ ∑ l : Fin rn, Cn l * (U1n l (i, ig) * U2n l q)) p.1 p.2 =
      ∑ l : Fin rn, Cn l * U2n l q *
        periodicNegDivPos PM.xMesh k (fun i ig ↦ U1n l (i, ig)) p.1 p.2 := by
    rw [periodicNegDivPos_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : (fun i ig ↦ Cn l * (U1n l (i, ig) * U2n l q)) =
        fun i ig ↦ (Cn l * U2n l q) * U1n l (i, ig) := by
      ext i ig; ring
    rw [hmul, periodicNegDivPos_smul]
  have hx2 : periodicNegDivNeg PM.xMesh k
      (fun i ig ↦ ∑ l : Fin rn, Cn l * (U1n l (i, ig) * U2n l q)) p.1 p.2 =
      ∑ l : Fin rn, Cn l * U2n l q *
        periodicNegDivNeg PM.xMesh k (fun i ig ↦ U1n l (i, ig)) p.1 p.2 := by
    rw [periodicNegDivNeg_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : (fun i ig ↦ Cn l * (U1n l (i, ig) * U2n l q)) =
        fun i ig ↦ (Cn l * U2n l q) * U1n l (i, ig) := by
      ext i ig; ring
    rw [hmul, periodicNegDivNeg_smul]
  have hv1 : periodicNegDivPos PM.vMesh k
      (fun j jg ↦ ∑ l : Fin rn, Cn l * (U1n l p * U2n l (j, jg))) q.1 q.2 =
      ∑ l : Fin rn, Cn l * U1n l p *
        periodicNegDivPos PM.vMesh k (fun j jg ↦ U2n l (j, jg)) q.1 q.2 := by
    rw [periodicNegDivPos_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : (fun j jg ↦ Cn l * (U1n l p * U2n l (j, jg))) =
        fun j jg ↦ (Cn l * U1n l p) * U2n l (j, jg) := by
      ext j jg; ring
    rw [hmul, periodicNegDivPos_smul]
  have hv2 : periodicNegDivNeg PM.vMesh k
      (fun j jg ↦ ∑ l : Fin rn, Cn l * (U1n l p * U2n l (j, jg))) q.1 q.2 =
      ∑ l : Fin rn, Cn l * U1n l p *
        periodicNegDivNeg PM.vMesh k (fun j jg ↦ U2n l (j, jg)) q.1 q.2 := by
    rw [periodicNegDivNeg_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : (fun j jg ↦ Cn l * (U1n l p * U2n l (j, jg))) =
        fun j jg ↦ (Cn l * U1n l p) * U2n l (j, jg) := by
      ext j jg; ring
    rw [hmul, periodicNegDivNeg_smul]
  rw [hx1, hx2, hv1, hv2]
  simp only [Finset.mul_sum, mul_add, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun l _ ↦ by ring
  · exact Finset.sum_congr rfl fun l _ ↦ by ring

end Step1LowRank

section Step3MacroscopicAndStep4LoMaC
variable {k : ℕ} (PM : PhaseMesh1D1V k)

/-- Positive and negative velocity grid vectors `v^+ = \max(v, 0)` and `v^- = \min(v, 0)`. -/
noncomputable def vPosVec (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ := max (vGridVec PM q) 0
theorem vPosVec_def : vPosVec PM = fun q ↦ max (vGridVec PM q) 0 := by rfl
@[simp, grind =] theorem vPosVec_apply (q) : vPosVec PM q = max (vGridVec PM q) 0 := by rfl

/-- Negative velocity grid vector `v^- = \min(v, 0)`. -/
noncomputable def vNegVec (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ := min (vGridVec PM q) 0
theorem vNegVec_def : vNegVec PM = fun q ↦ min (vGridVec PM q) 0 := by rfl
@[simp, grind =] theorem vNegVec_apply (q) : vNegVec PM q = min (vGridVec PM q) 0 := by rfl

/-- Element-wise square `(v^+)^2` of the positive velocity grid vector. -/
noncomputable def vPosSqVec (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ := (vPosVec PM q) ^ 2
theorem vPosSqVec_def : vPosSqVec PM = fun q ↦ (vPosVec PM q) ^ 2 := by rfl
@[simp, grind =] theorem vPosSqVec_apply (q) : vPosSqVec PM q = (vPosVec PM q) ^ 2 := by rfl

/-- Element-wise square `(v^-)^2` of the negative velocity grid vector. -/
noncomputable def vNegSqVec (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ := (vNegVec PM q) ^ 2
theorem vNegSqVec_def : vNegSqVec PM = fun q ↦ (vNegVec PM q) ^ 2 := by rfl
@[simp, grind =] theorem vNegSqVec_apply (q) : vNegSqVec PM q = (vNegVec PM q) ^ 2 := by rfl

/-- Scaled positive kinetic energy flux weight `\frac{1}{2} (v^+)^3`. -/
noncomputable def vPosHalfCubeVec (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ :=
  (1 / 2 : ℝ) * (vPosVec PM q) ^ 3
theorem vPosHalfCubeVec_def : vPosHalfCubeVec PM = fun q ↦ (1 / 2 : ℝ) * (vPosVec PM q) ^ 3 := by
  rfl
@[simp, grind =] theorem vPosHalfCubeVec_apply (q) :
    vPosHalfCubeVec PM q = (1 / 2 : ℝ) * (vPosVec PM q) ^ 3 := by rfl

/-- Scaled negative kinetic energy flux weight `\frac{1}{2} (v^-)^3`. -/
noncomputable def vNegHalfCubeVec (q : Fin PM.vMesh.numCells × Fin (k + 1)) : ℝ :=
  (1 / 2 : ℝ) * (vNegVec PM q) ^ 3
theorem vNegHalfCubeVec_def : vNegHalfCubeVec PM = fun q ↦ (1 / 2 : ℝ) * (vNegVec PM q) ^ 3 := by
  rfl
@[simp, grind =] theorem vNegHalfCubeVec_apply (q) :
    vNegHalfCubeVec PM q = (1 / 2 : ℝ) * (vNegVec PM q) ^ 3 := by rfl

theorem vPosVec_add_vNegVec (q) : vPosVec PM q + vNegVec PM q = vGridVec PM q := by
  simp only [vPosVec_apply, vNegVec_apply]
  rw [max_add_min, add_zero]

theorem vPosSqVec_add_vNegSqVec (q) : vPosSqVec PM q + vNegSqVec PM q = vGridSqVec PM q := by
  simp only [vPosSqVec_apply, vNegSqVec_apply, vPosVec_apply, vNegVec_apply, vGridSqVec_apply]
  rcases le_total 0 (vGridVec PM q) with h | h
  · rw [max_eq_left h, min_eq_right h]; ring
  · rw [max_eq_right h, min_eq_left h]; ring

theorem vPosHalfCubeVec_add_vNegHalfCubeVec (q) :
    vPosHalfCubeVec PM q + vNegHalfCubeVec PM q = (1 / 2 : ℝ) * (vGridVec PM q) ^ 3 := by
  simp only [vPosHalfCubeVec_apply, vNegHalfCubeVec_apply, vPosVec_apply, vNegVec_apply]
  rcases le_total 0 (vGridVec PM q) with h | h
  · rw [max_eq_left h, min_eq_right h]; ring
  · rw [max_eq_right h, min_eq_left h]; ring

/-- Positive KFVS mass flux `\mathbf{F}^{\rho,+}` (`\eqref{eq:Fpm}`). -/
noncomputable def kfvsFluxRhoPos
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  vInner PM (fun q ↦ F p q) (vPosVec PM)
theorem kfvsFluxRhoPos_def (F) :
    kfvsFluxRhoPos PM F = fun p ↦ vInner PM (fun q ↦ F p q) (vPosVec PM) := by rfl
@[simp, grind =] theorem kfvsFluxRhoPos_apply (F p) :
    kfvsFluxRhoPos PM F p = vInner PM (fun q ↦ F p q) (vPosVec PM) := by rfl

/-- Negative KFVS mass flux `\mathbf{F}^{\rho,-}` (`\eqref{eq:Fpm}`). -/
noncomputable def kfvsFluxRhoNeg
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  vInner PM (fun q ↦ F p q) (vNegVec PM)
theorem kfvsFluxRhoNeg_def (F) :
    kfvsFluxRhoNeg PM F = fun p ↦ vInner PM (fun q ↦ F p q) (vNegVec PM) := by rfl
@[simp, grind =] theorem kfvsFluxRhoNeg_apply (F p) :
    kfvsFluxRhoNeg PM F p = vInner PM (fun q ↦ F p q) (vNegVec PM) := by rfl

/-- Positive KFVS momentum flux `\mathbf{F}^{J,+}` (`\eqref{eq:Fpm}`). -/
noncomputable def kfvsFluxJPos
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  vInner PM (fun q ↦ F p q) (vPosSqVec PM)
theorem kfvsFluxJPos_def (F) :
    kfvsFluxJPos PM F = fun p ↦ vInner PM (fun q ↦ F p q) (vPosSqVec PM) := by rfl
@[simp, grind =] theorem kfvsFluxJPos_apply (F p) :
    kfvsFluxJPos PM F p = vInner PM (fun q ↦ F p q) (vPosSqVec PM) := by rfl

/-- Negative KFVS momentum flux `\mathbf{F}^{J,-}` (`\eqref{eq:Fpm}`). -/
noncomputable def kfvsFluxJNeg
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  vInner PM (fun q ↦ F p q) (vNegSqVec PM)
theorem kfvsFluxJNeg_def (F) :
    kfvsFluxJNeg PM F = fun p ↦ vInner PM (fun q ↦ F p q) (vNegSqVec PM) := by rfl
@[simp, grind =] theorem kfvsFluxJNeg_apply (F p) :
    kfvsFluxJNeg PM F p = vInner PM (fun q ↦ F p q) (vNegSqVec PM) := by rfl

/-- Positive KFVS energy flux `\mathbf{F}^{e,+}` (`\eqref{eq:Fpm}`). -/
noncomputable def kfvsFluxEPos
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  vInner PM (fun q ↦ F p q) (vPosHalfCubeVec PM)
theorem kfvsFluxEPos_def (F) :
    kfvsFluxEPos PM F = fun p ↦ vInner PM (fun q ↦ F p q) (vPosHalfCubeVec PM) := by rfl
@[simp, grind =] theorem kfvsFluxEPos_apply (F p) :
    kfvsFluxEPos PM F p = vInner PM (fun q ↦ F p q) (vPosHalfCubeVec PM) := by rfl

/-- Negative KFVS energy flux `\mathbf{F}^{e,-}` (`\eqref{eq:Fpm}`). -/
noncomputable def kfvsFluxENeg
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  vInner PM (fun q ↦ F p q) (vNegHalfCubeVec PM)
theorem kfvsFluxENeg_def (F) :
    kfvsFluxENeg PM F = fun p ↦ vInner PM (fun q ↦ F p q) (vNegHalfCubeVec PM) := by rfl
@[simp, grind =] theorem kfvsFluxENeg_apply (F p) :
    kfvsFluxENeg PM F p = vInner PM (fun q ↦ F p q) (vNegHalfCubeVec PM) := by rfl

/-- Consistency of KFVS flux splitting: `F^+ + F^-` equals the exact discrete macroscopic flux
`(J, \sigma, Q)`. -/
theorem kfvsFlux_add_eq_macroFlux
    (F : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) :
    kfvsFluxRhoPos PM F p + kfvsFluxRhoNeg PM F p = discreteJ PM F p ∧
    kfvsFluxJPos PM F p + kfvsFluxJNeg PM F p = vInner PM (fun q ↦ F p q) (vGridSqVec PM) ∧
    kfvsFluxEPos PM F p + kfvsFluxENeg PM F p =
      (1 / 2 : ℝ) * vInner PM (fun q ↦ F p q) (fun q ↦ (vGridVec PM q) ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [kfvsFluxRhoPos_apply, kfvsFluxRhoNeg_apply, discreteJ_apply, vInner_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      calc F p q * vPosVec PM q * omegaV PM q + F p q * vNegVec PM q * omegaV PM q
          = F p q * (vPosVec PM q + vNegVec PM q) * omegaV PM q := by ring
        _ = F p q * vGridVec PM q * omegaV PM q := by rw [vPosVec_add_vNegVec]
  · simp only [kfvsFluxJPos_apply, kfvsFluxJNeg_apply, vInner_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      calc F p q * vPosSqVec PM q * omegaV PM q + F p q * vNegSqVec PM q * omegaV PM q
          = F p q * (vPosSqVec PM q + vNegSqVec PM q) * omegaV PM q := by ring
        _ = F p q * vGridSqVec PM q * omegaV PM q := by rw [vPosSqVec_add_vNegSqVec]
  · simp only [kfvsFluxEPos_apply, kfvsFluxENeg_apply, vInner_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by
      calc F p q * vPosHalfCubeVec PM q * omegaV PM q +
            F p q * vNegHalfCubeVec PM q * omegaV PM q
          = F p q * (vPosHalfCubeVec PM q + vNegHalfCubeVec PM q) * omegaV PM q := by ring
        _ = (1 / 2 : ℝ) * (F p q * (vGridVec PM q) ^ 3 * omegaV PM q) := by
            rw [vPosHalfCubeVec_add_vNegHalfCubeVec]; ring

/-- Low-rank tensor evaluation of the KFVS fluxes (`\eqref{eq:Fpm}`). -/
theorem kfvsFlux_lowRank {r : ℕ} (C : Fin r → ℝ)
    (U1 : Fin r → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2 : Fin r → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) :
    let F := ∑ l : Fin r, C l • outerProd PM (U1 l) (U2 l)
    kfvsFluxRhoPos PM F p = ∑ l : Fin r, C l * vInner PM (U2 l) (vPosVec PM) * U1 l p ∧
    kfvsFluxRhoNeg PM F p = ∑ l : Fin r, C l * vInner PM (U2 l) (vNegVec PM) * U1 l p ∧
    kfvsFluxJPos PM F p = ∑ l : Fin r, C l * vInner PM (U2 l) (vPosSqVec PM) * U1 l p ∧
    kfvsFluxJNeg PM F p = ∑ l : Fin r, C l * vInner PM (U2 l) (vNegSqVec PM) * U1 l p ∧
    kfvsFluxEPos PM F p = ∑ l : Fin r, C l * vInner PM (U2 l) (vPosHalfCubeVec PM) * U1 l p ∧
    kfvsFluxENeg PM F p = ∑ l : Fin r, C l * vInner PM (U2 l) (vNegHalfCubeVec PM) * U1 l p := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [kfvsFluxRhoPos_apply, kfvsFluxRhoNeg_apply, kfvsFluxJPos_apply, kfvsFluxJNeg_apply,
      kfvsFluxEPos_apply, kfvsFluxENeg_apply, vInner_apply, Matrix.sum_apply, Matrix.smul_apply,
      outerProd_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Step 3 SSP2 nodal DG conservative update for `\rho^{n+1, M}` (`\eqref{eq:Uupdate_0}`). -/
noncomputable def macroStepRho (Δt : ℝ)
    (ρn2 ρn : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (Fn : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  (1 / 4 : ℝ) * ρn2 p + (3 / 4 : ℝ) * ρn p +
    (3 / 2 : ℝ) * Δt *
      (periodicNegDivPos PM.xMesh k (fun i ig ↦ kfvsFluxRhoPos PM Fn (i, ig)) p.1 p.2 +
       periodicNegDivNeg PM.xMesh k (fun i ig ↦ kfvsFluxRhoNeg PM Fn (i, ig)) p.1 p.2)

/-- Step 3 SSP2 nodal DG conservative update for `J^{n+1, M}` (`\eqref{eq:Uupdate_0}`). -/
noncomputable def macroStepJ (Δt : ℝ)
    (Jn2 Jn ρn En : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (Fn : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  (1 / 4 : ℝ) * Jn2 p + (3 / 4 : ℝ) * Jn p +
    (3 / 2 : ℝ) * Δt *
      (periodicNegDivPos PM.xMesh k (fun i ig ↦ kfvsFluxJPos PM Fn (i, ig)) p.1 p.2 +
       periodicNegDivNeg PM.xMesh k (fun i ig ↦ kfvsFluxJNeg PM Fn (i, ig)) p.1 p.2 +
       ρn p * En p)

/-- Step 3 SSP2 nodal DG conservative update for `e^{n+1, M}` (`\eqref{eq:Uupdate_0}`). -/
noncomputable def macroStepE (Δt : ℝ)
    (en2 en : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (Fn : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  (1 / 4 : ℝ) * en2 p + (3 / 4 : ℝ) * en p +
    (3 / 2 : ℝ) * Δt *
      (periodicNegDivPos PM.xMesh k (fun i ig ↦ kfvsFluxEPos PM Fn (i, ig)) p.1 p.2 +
       periodicNegDivNeg PM.xMesh k (fun i ig ↦ kfvsFluxENeg PM Fn (i, ig)) p.1 p.2)

/-- Step 3 kinetic energy density recovery
`\kappa^{n+1, M} = e^{n+1, M} - \frac{1}{2}|E^{n+1, M}|^2` (`\eqref{eq:kinetic_update}`). -/
noncomputable def macroStepKappa (Δt : ℝ)
    (en2 en En1 : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (Fn : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ)
    (p : Fin PM.xMesh.numCells × Fin (k + 1)) : ℝ :=
  macroStepE PM Δt en2 en Fn p - (1 / 2 : ℝ) * (En1 p) ^ 2

/-- Periodic 1D Local Discontinuous Galerkin (LDG) Poisson equations (`\eqref{poisson}`):
`E = -\partial_x \phi`, `\partial_x E = -\partial_x^2 \phi = \rho - \rho_0` using alternating
upwind fluxes. -/
def IsPeriodicLDGPoisson (M : GridPartition1D) (k : ℕ)
    (ρ : Fin M.numCells × Fin (k + 1) → ℝ) (ρ₀ : ℝ)
    (E φ : Fin M.numCells × Fin (k + 1) → ℝ) : Prop :=
  (∀ i ig, periodicNegDivNeg M k (fun i' ig' ↦ φ (i', ig')) i ig = E (i, ig)) ∧
  (∀ i ig, -periodicNegDivPos M k (fun i' ig' ↦ E (i', ig')) i ig = ρ (i, ig) - ρ₀)

/-- Solvability of the periodic 1D LDG Poisson system implies discrete charge neutrality
`\sum_{i, ig} \omega_{x, i, ig}(\rho_{i, ig} - \rho_0) = 0`. -/
theorem IsPeriodicLDGPoisson.charge_neutrality {M : GridPartition1D} {k : ℕ}
    {ρ E φ : Fin M.numCells × Fin (k + 1) → ℝ} {ρ₀ : ℝ}
    (h : IsPeriodicLDGPoisson M k ρ ρ₀ E φ) :
    ∑ i : Fin M.numCells, ∑ ig : Fin (k + 1), M.physWeight k i ig * (ρ (i, ig) - ρ₀) = 0 := by
  simp_rw [← h.2, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
  exact sum_periodicNegDivPos_eq_zero M k (fun i' ig' ↦ E (i', ig'))

/-- Periodic 1D LDG Poisson electric field has zero discrete mean `\sum \omega_x E = 0`. -/
theorem IsPeriodicLDGPoisson.zero_mean_field {M : GridPartition1D} {k : ℕ}
    {ρ E φ : Fin M.numCells × Fin (k + 1) → ℝ} {ρ₀ : ℝ}
    (h : IsPeriodicLDGPoisson M k ρ ρ₀ E φ) :
    ∑ i : Fin M.numCells, ∑ ig : Fin (k + 1), M.physWeight k i ig * E (i, ig) = 0 := by
  simp_rw [← h.1]
  exact sum_periodicNegDivNeg_eq_zero M k (fun i' ig' ↦ φ (i', ig'))

/-- Non-trivial 2-cell intended-domain witness for `IsPeriodicLDGPoisson` with non-zero
periodic field `E` and non-constant density `\rho`. -/
theorem isPeriodicLDGPoisson_witness :
    let xM : GridPartition1D := ⟨2, by omega, ![0, 1, 2], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num⟩
    let φ : Fin xM.numCells × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
    let E : Fin xM.numCells × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 2 else -2
    let ρ : Fin xM.numCells × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 9 else 1
    IsPeriodicLDGPoisson xM 0 ρ 5 E φ ∧ E (0, 0) ≠ 0 := by
  intro xM φ E ρ
  have hlag : lagrange1D 0 0 = 1 := by rw [lagrange1D_def, Lagrange.basis]; simp
  refine ⟨⟨fun i ig ↦ ?_, fun i ig ↦ ?_⟩, by simp [E]⟩
  · fin_cases i <;> fin_cases ig <;>
      simp [xM, periodicNegDivNeg_apply, upwindNegDivNeg_apply, nodalRes1D_apply,
        cellTraceLeft_apply, hlag, φ, E] <;> norm_num
  · fin_cases i <;> fin_cases ig <;>
      simp [xM, periodicNegDivPos_apply, upwindNegDivPos_apply, nodalRes1D_apply,
        cellTraceRight_apply, hlag, E, ρ] <;> norm_num

/-- Step 3 macroscopic density update preserves discrete charge neutrality against any uniform
background ion density `\rho_0`. -/
theorem macroStepRho_preserves_charge_neutrality (Δt ρ₀ : ℝ)
    {ρn2 ρn : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ}
    (hn2 : ∑ i : Fin PM.xMesh.numCells, ∑ ig : Fin (k + 1),
      PM.xMesh.physWeight k i ig * (ρn2 (i, ig) - ρ₀) = 0)
    (hn : ∑ i : Fin PM.xMesh.numCells, ∑ ig : Fin (k + 1),
      PM.xMesh.physWeight k i ig * (ρn (i, ig) - ρ₀) = 0)
    (Fn : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    ∑ i : Fin PM.xMesh.numCells, ∑ ig : Fin (k + 1),
      PM.xMesh.physWeight k i ig * (macroStepRho PM Δt ρn2 ρn Fn (i, ig) - ρ₀) = 0 := by
  have hflux := sum_periodicNegDiv_add_eq_zero PM.xMesh k
    (fun i ig ↦ kfvsFluxRhoPos PM Fn (i, ig)) (fun i ig ↦ kfvsFluxRhoNeg PM Fn (i, ig))
  have hterm (i : Fin PM.xMesh.numCells) (ig : Fin (k + 1)) :
      PM.xMesh.physWeight k i ig * (macroStepRho PM Δt ρn2 ρn Fn (i, ig) - ρ₀) =
        (1 / 4 : ℝ) * (PM.xMesh.physWeight k i ig * (ρn2 (i, ig) - ρ₀)) +
        (3 / 4 : ℝ) * (PM.xMesh.physWeight k i ig * (ρn (i, ig) - ρ₀)) +
        ((3 / 2 : ℝ) * Δt) * (PM.xMesh.physWeight k i ig *
          (periodicNegDivPos PM.xMesh k (fun i' ig' ↦ kfvsFluxRhoPos PM Fn (i', ig')) i ig +
           periodicNegDivNeg PM.xMesh k (fun i' ig' ↦ kfvsFluxRhoNeg PM Fn (i', ig')) i ig)) := by
    simp only [macroStepRho]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hn2, hn, hflux]; ring

/-- Step 4 full LoMaC low-rank DG update
`f^{n+1} = f_1^M + \mathcal{T}_{\varepsilon, \omega \star w_M}(f_2)` (`\eqref{eq: f_update}`). -/
noncomputable def lomacStep (wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) (ε Δt : ℝ)
    (ρn2 Jn2 en2 ρn Jn en En En1 : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (Fn2 Fn : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  let fStar := dg2dUpwindSspStep PM Δt En Fn2 Fn
  let f2 := lomacRemainderGeneral PM wM fStar
  let ρM := macroStepRho PM Δt ρn2 ρn Fn
  let JM := macroStepJ PM Δt Jn2 Jn ρn En Fn
  let κM := macroStepKappa PM Δt en2 en En1 Fn
  lomacMacroReconGeneral PM wM ρM JM κM + weightedSvdTrunc PM wM ε f2

/-- Local and global macroscopic mass, momentum, and energy conservation of the LoMaC low-rank
nodal DG algorithm (`Proposition`, `algorithm.tex:399-402`):
1. Pointwise at every spatial Gauss–Legendre node `p`, `f^{n+1}` reproduces the conservative
   macroscopic densities `(\rho^{n+1, M}, J^{n+1, M}, \kappa^{n+1, M}, e^{n+1, M})`.
2. On every spatial cell `i`, the cell-integrated mass, momentum, and total energy satisfy the
   exact conservative flux-difference updates.
3. Summed over all periodic spatial cells, total mass and total energy are conserved identically,
   and total momentum is conserved whenever the discrete electrostatic force vanishes. -/
theorem lomac_local_and_global_conservation
    {wM : Fin PM.vMesh.numCells × Fin (k + 1) → ℝ} (hwM : ∀ q, 0 < wM q)
    (h3 : 3 ≤ PM.vMesh.numCells * (k + 1)) (ε Δt : ℝ)
    (ρn2 Jn2 en2 ρn Jn en En En1 : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (Fn2 Fn : Matrix (Fin PM.xMesh.numCells × Fin (k + 1))
      (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ) :
    let fNext := lomacStep PM wM ε Δt ρn2 Jn2 en2 ρn Jn en En En1 Fn2 Fn
    (discreteRho PM fNext = macroStepRho PM Δt ρn2 ρn Fn ∧
     discreteJ PM fNext = macroStepJ PM Δt Jn2 Jn ρn En Fn ∧
     discreteKappa PM fNext = macroStepKappa PM Δt en2 en En1 Fn ∧
     discreteTotalEnergy PM fNext En1 = macroStepE PM Δt en2 en Fn) ∧
    (∀ i : Fin PM.xMesh.numCells,
      (∑ ig : Fin (k + 1), omegaX PM (i, ig) * discreteRho PM fNext (i, ig) =
        (1 / 4 : ℝ) * (∑ ig : Fin (k + 1), omegaX PM (i, ig) * ρn2 (i, ig)) +
        (3 / 4 : ℝ) * (∑ ig : Fin (k + 1), omegaX PM (i, ig) * ρn (i, ig)) -
        (3 / 2 : ℝ) * Δt *
          ((cellTraceRight k (fun ig ↦ kfvsFluxRhoPos PM Fn (i, ig)) +
            cellTraceLeft k (fun ig ↦ kfvsFluxRhoNeg PM Fn (i + 1, ig))) -
           (cellTraceRight k (fun ig ↦ kfvsFluxRhoPos PM Fn (i - 1, ig)) +
            cellTraceLeft k (fun ig ↦ kfvsFluxRhoNeg PM Fn (i, ig))))) ∧
      (∑ ig : Fin (k + 1), omegaX PM (i, ig) * discreteJ PM fNext (i, ig) =
        (1 / 4 : ℝ) * (∑ ig : Fin (k + 1), omegaX PM (i, ig) * Jn2 (i, ig)) +
        (3 / 4 : ℝ) * (∑ ig : Fin (k + 1), omegaX PM (i, ig) * Jn (i, ig)) -
        (3 / 2 : ℝ) * Δt *
          ((cellTraceRight k (fun ig ↦ kfvsFluxJPos PM Fn (i, ig)) +
            cellTraceLeft k (fun ig ↦ kfvsFluxJNeg PM Fn (i + 1, ig))) -
           (cellTraceRight k (fun ig ↦ kfvsFluxJPos PM Fn (i - 1, ig)) +
            cellTraceLeft k (fun ig ↦ kfvsFluxJNeg PM Fn (i, ig)))) +
        (3 / 2 : ℝ) * Δt * (∑ ig : Fin (k + 1), omegaX PM (i, ig) * (ρn (i, ig) * En (i, ig)))) ∧
      (∑ ig : Fin (k + 1), omegaX PM (i, ig) * discreteTotalEnergy PM fNext En1 (i, ig) =
        (1 / 4 : ℝ) * (∑ ig : Fin (k + 1), omegaX PM (i, ig) * en2 (i, ig)) +
        (3 / 4 : ℝ) * (∑ ig : Fin (k + 1), omegaX PM (i, ig) * en (i, ig)) -
        (3 / 2 : ℝ) * Δt *
          ((cellTraceRight k (fun ig ↦ kfvsFluxEPos PM Fn (i, ig)) +
            cellTraceLeft k (fun ig ↦ kfvsFluxENeg PM Fn (i + 1, ig))) -
           (cellTraceRight k (fun ig ↦ kfvsFluxEPos PM Fn (i - 1, ig)) +
            cellTraceLeft k (fun ig ↦ kfvsFluxENeg PM Fn (i, ig)))))) ∧
    ((∑ p, omegaX PM p * discreteRho PM fNext p =
        (1 / 4 : ℝ) * (∑ p, omegaX PM p * ρn2 p) + (3 / 4 : ℝ) * (∑ p, omegaX PM p * ρn p)) ∧
     (∑ p, omegaX PM p * discreteTotalEnergy PM fNext En1 p =
        (1 / 4 : ℝ) * (∑ p, omegaX PM p * en2 p) + (3 / 4 : ℝ) * (∑ p, omegaX PM p * en p)) ∧
     (∑ p, omegaX PM p * discreteJ PM fNext p =
        (1 / 4 : ℝ) * (∑ p, omegaX PM p * Jn2 p) + (3 / 4 : ℝ) * (∑ p, omegaX PM p * Jn p) +
        (3 / 2 : ℝ) * Δt * (∑ p, omegaX PM p * (ρn p * En p)))) := by
  dsimp only
  let fStar := dg2dUpwindSspStep PM Δt En Fn2 Fn
  let f2 := lomacRemainderGeneral PM wM fStar
  let ρM := macroStepRho PM Δt ρn2 ρn Fn
  let JM := macroStepJ PM Δt Jn2 Jn ρn En Fn
  let κM := macroStepKappa PM Δt en2 en En1 Fn
  have hf2_zero := (discreteMoments_lomacProjGeneral_and_remainder PM wM hwM h3 fStar).2.2.2
  have htrunc_zero := discreteMoments_weightedSvdTrunc_eq_zero PM wM hwM ε
    hf2_zero.1 hf2_zero.2.1 hf2_zero.2.2
  have hrecon := discreteMoments_lomacMacroReconGeneral PM wM hwM h3 ρM JM κM
  have hρ_eq : discreteRho PM
      (lomacStep PM wM ε Δt ρn2 Jn2 en2 ρn Jn en En En1 Fn2 Fn) = ρM := by
    ext p
    simp only [lomacStep, discreteRho_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    have h1 := congrFun hrecon.1 p
    have h2 := congrFun htrunc_zero.1 p
    simp only [discreteRho_apply, Pi.zero_apply] at h1 h2
    linarith
  have hJ_eq : discreteJ PM
      (lomacStep PM wM ε Δt ρn2 Jn2 en2 ρn Jn en En En1 Fn2 Fn) = JM := by
    ext p
    simp only [lomacStep, discreteJ_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    have h1 := congrFun hrecon.2.1 p
    have h2 := congrFun htrunc_zero.2.1 p
    simp only [discreteJ_apply, Pi.zero_apply] at h1 h2
    linarith
  have hκ_eq : discreteKappa PM
      (lomacStep PM wM ε Δt ρn2 Jn2 en2 ρn Jn en En En1 Fn2 Fn) = κM := by
    ext p
    simp only [lomacStep, discreteKappa_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    have h1 := congrFun hrecon.2.2 p
    have h2 := congrFun htrunc_zero.2.2 p
    simp only [discreteKappa_apply, Pi.zero_apply] at h1 h2
    rw [mul_add, h1, h2, add_zero]
  have he_eq : discreteTotalEnergy PM
      (lomacStep PM wM ε Δt ρn2 Jn2 en2 ρn Jn en En En1 Fn2 Fn) En1 =
      macroStepE PM Δt en2 en Fn := by
    ext p
    simp only [discreteTotalEnergy_apply, hκ_eq, κM, macroStepKappa]
    ring
  refine ⟨⟨hρ_eq, hJ_eq, hκ_eq, he_eq⟩, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · simp only [hρ_eq, ρM, macroStepRho, omegaX_apply, GridPartition1D.physWeight_apply]
      have hp := sum_weighted_upwindNegDivPos k (PM.xMesh.cellWidth_ne_zero i)
        (fun ig ↦ kfvsFluxRhoPos PM Fn (i - 1, ig)) (fun ig ↦ kfvsFluxRhoPos PM Fn (i, ig))
      have hm := sum_weighted_upwindNegDivNeg k (PM.xMesh.cellWidth_ne_zero i)
        (fun ig ↦ kfvsFluxRhoNeg PM Fn (i, ig)) (fun ig ↦ kfvsFluxRhoNeg PM Fn (i + 1, ig))
      simp only [periodicNegDivPos_apply, periodicNegDivNeg_apply]
      have hsum : ∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig *
          ((1 / 4 : ℝ) * ρn2 (i, ig) + (3 / 4 : ℝ) * ρn (i, ig) +
            (3 / 2 : ℝ) * Δt *
              (upwindNegDivPos k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxRhoPos PM Fn (i - 1, ig'))
                  (fun ig' ↦ kfvsFluxRhoPos PM Fn (i, ig')) ig +
               upwindNegDivNeg k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxRhoNeg PM Fn (i, ig'))
                  (fun ig' ↦ kfvsFluxRhoNeg PM Fn (i + 1, ig')) ig)) =
          (1 / 4 : ℝ) *
            (∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig * ρn2 (i, ig)) +
          (3 / 4 : ℝ) *
            (∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig * ρn (i, ig)) +
          (3 / 2 : ℝ) * Δt *
            ((∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig *
                upwindNegDivPos k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxRhoPos PM Fn (i - 1, ig'))
                  (fun ig' ↦ kfvsFluxRhoPos PM Fn (i, ig')) ig) +
             (∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig *
                upwindNegDivNeg k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxRhoNeg PM Fn (i, ig'))
                  (fun ig' ↦ kfvsFluxRhoNeg PM Fn (i + 1, ig')) ig)) := by
        simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, hp, hm]; ring
    · simp only [hJ_eq, JM, macroStepJ, omegaX_apply, GridPartition1D.physWeight_apply]
      have hp := sum_weighted_upwindNegDivPos k (PM.xMesh.cellWidth_ne_zero i)
        (fun ig ↦ kfvsFluxJPos PM Fn (i - 1, ig)) (fun ig ↦ kfvsFluxJPos PM Fn (i, ig))
      have hm := sum_weighted_upwindNegDivNeg k (PM.xMesh.cellWidth_ne_zero i)
        (fun ig ↦ kfvsFluxJNeg PM Fn (i, ig)) (fun ig ↦ kfvsFluxJNeg PM Fn (i + 1, ig))
      simp only [periodicNegDivPos_apply, periodicNegDivNeg_apply]
      have hsum : ∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig *
          ((1 / 4 : ℝ) * Jn2 (i, ig) + (3 / 4 : ℝ) * Jn (i, ig) +
            (3 / 2 : ℝ) * Δt *
              (upwindNegDivPos k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxJPos PM Fn (i - 1, ig'))
                  (fun ig' ↦ kfvsFluxJPos PM Fn (i, ig')) ig +
               upwindNegDivNeg k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxJNeg PM Fn (i, ig'))
                  (fun ig' ↦ kfvsFluxJNeg PM Fn (i + 1, ig')) ig +
               ρn (i, ig) * En (i, ig))) =
          (1 / 4 : ℝ) *
            (∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig * Jn2 (i, ig)) +
          (3 / 4 : ℝ) *
            (∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig * Jn (i, ig)) +
          (3 / 2 : ℝ) * Δt *
            ((∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig *
                upwindNegDivPos k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxJPos PM Fn (i - 1, ig'))
                  (fun ig' ↦ kfvsFluxJPos PM Fn (i, ig')) ig) +
             (∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig *
                upwindNegDivNeg k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxJNeg PM Fn (i, ig'))
                  (fun ig' ↦ kfvsFluxJNeg PM Fn (i + 1, ig')) ig)) +
          (3 / 2 : ℝ) * Δt *
            (∑ ig : Fin (k + 1),
              PM.xMesh.cellWidth i * refGLWeights k ig * (ρn (i, ig) * En (i, ig))) := by
        simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, hp, hm]; ring
    · simp only [he_eq, macroStepE, omegaX_apply, GridPartition1D.physWeight_apply]
      have hp := sum_weighted_upwindNegDivPos k (PM.xMesh.cellWidth_ne_zero i)
        (fun ig ↦ kfvsFluxEPos PM Fn (i - 1, ig)) (fun ig ↦ kfvsFluxEPos PM Fn (i, ig))
      have hm := sum_weighted_upwindNegDivNeg k (PM.xMesh.cellWidth_ne_zero i)
        (fun ig ↦ kfvsFluxENeg PM Fn (i, ig)) (fun ig ↦ kfvsFluxENeg PM Fn (i + 1, ig))
      simp only [periodicNegDivPos_apply, periodicNegDivNeg_apply]
      have hsum : ∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig *
          ((1 / 4 : ℝ) * en2 (i, ig) + (3 / 4 : ℝ) * en (i, ig) +
            (3 / 2 : ℝ) * Δt *
              (upwindNegDivPos k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxEPos PM Fn (i - 1, ig'))
                  (fun ig' ↦ kfvsFluxEPos PM Fn (i, ig')) ig +
               upwindNegDivNeg k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxENeg PM Fn (i, ig'))
                  (fun ig' ↦ kfvsFluxENeg PM Fn (i + 1, ig')) ig)) =
          (1 / 4 : ℝ) *
            (∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig * en2 (i, ig)) +
          (3 / 4 : ℝ) *
            (∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig * en (i, ig)) +
          (3 / 2 : ℝ) * Δt *
            ((∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig *
                upwindNegDivPos k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxEPos PM Fn (i - 1, ig'))
                  (fun ig' ↦ kfvsFluxEPos PM Fn (i, ig')) ig) +
             (∑ ig : Fin (k + 1), PM.xMesh.cellWidth i * refGLWeights k ig *
                upwindNegDivNeg k (PM.xMesh.cellWidth i)
                  (fun ig' ↦ kfvsFluxENeg PM Fn (i, ig'))
                  (fun ig' ↦ kfvsFluxENeg PM Fn (i + 1, ig')) ig)) := by
        simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, hp, hm]; ring
  · refine ⟨?_, ?_, ?_⟩
    · simp only [hρ_eq, ρM, Fintype.sum_prod_type]
      simp only [macroStepRho, omegaX_apply, mul_add, Finset.sum_add_distrib]
      have hflux := sum_periodicNegDiv_add_eq_zero PM.xMesh k
        (fun i ig ↦ kfvsFluxRhoPos PM Fn (i, ig)) (fun i ig ↦ kfvsFluxRhoNeg PM Fn (i, ig))
      have hmul :
          (∑ i : Fin PM.xMesh.numCells, ∑ ig : Fin (k + 1),
            PM.xMesh.physWeight k i ig * ((3 / 2 : ℝ) * Δt *
              periodicNegDivPos PM.xMesh k
                (fun i' ig' ↦ kfvsFluxRhoPos PM Fn (i', ig')) i ig)) +
          (∑ i : Fin PM.xMesh.numCells, ∑ ig : Fin (k + 1),
            PM.xMesh.physWeight k i ig * ((3 / 2 : ℝ) * Δt *
              periodicNegDivNeg PM.xMesh k
                (fun i' ig' ↦ kfvsFluxRhoNeg PM Fn (i', ig')) i ig)) =
          0 := by
        calc _ = ((3 / 2 : ℝ) * Δt) * ∑ i, ∑ ig, PM.xMesh.physWeight k i ig *
              (periodicNegDivPos PM.xMesh k
                  (fun i' ig' ↦ kfvsFluxRhoPos PM Fn (i', ig')) i ig +
               periodicNegDivNeg PM.xMesh k
                  (fun i' ig' ↦ kfvsFluxRhoNeg PM Fn (i', ig')) i ig) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hflux, mul_zero]
      rw [hmul, add_zero]
      congr 1
      · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [he_eq, Fintype.sum_prod_type, macroStepE, omegaX_apply, mul_add,
        Finset.sum_add_distrib]
      have hflux := sum_periodicNegDiv_add_eq_zero PM.xMesh k
        (fun i ig ↦ kfvsFluxEPos PM Fn (i, ig)) (fun i ig ↦ kfvsFluxENeg PM Fn (i, ig))
      have hmul :
          (∑ i : Fin PM.xMesh.numCells, ∑ ig : Fin (k + 1),
            PM.xMesh.physWeight k i ig * ((3 / 2 : ℝ) * Δt *
              periodicNegDivPos PM.xMesh k
                (fun i' ig' ↦ kfvsFluxEPos PM Fn (i', ig')) i ig)) +
          (∑ i : Fin PM.xMesh.numCells, ∑ ig : Fin (k + 1),
            PM.xMesh.physWeight k i ig * ((3 / 2 : ℝ) * Δt *
              periodicNegDivNeg PM.xMesh k
                (fun i' ig' ↦ kfvsFluxENeg PM Fn (i', ig')) i ig)) =
          0 := by
        calc _ = ((3 / 2 : ℝ) * Δt) * ∑ i, ∑ ig, PM.xMesh.physWeight k i ig *
              (periodicNegDivPos PM.xMesh k
                  (fun i' ig' ↦ kfvsFluxEPos PM Fn (i', ig')) i ig +
               periodicNegDivNeg PM.xMesh k
                  (fun i' ig' ↦ kfvsFluxENeg PM Fn (i', ig')) i ig) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hflux, mul_zero]
      rw [hmul, add_zero]
      congr 1
      · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [hJ_eq, JM, Fintype.sum_prod_type, macroStepJ, omegaX_apply, mul_add,
        Finset.sum_add_distrib]
      have hflux := sum_periodicNegDiv_add_eq_zero PM.xMesh k
        (fun i ig ↦ kfvsFluxJPos PM Fn (i, ig)) (fun i ig ↦ kfvsFluxJNeg PM Fn (i, ig))
      have hsplit :
          (∑ i : Fin PM.xMesh.numCells, ∑ ig : Fin (k + 1),
            PM.xMesh.physWeight k i ig * ((3 / 2 : ℝ) * Δt *
              periodicNegDivPos PM.xMesh k
                (fun i' ig' ↦ kfvsFluxJPos PM Fn (i', ig')) i ig)) +
          (∑ i : Fin PM.xMesh.numCells, ∑ ig : Fin (k + 1),
            PM.xMesh.physWeight k i ig * ((3 / 2 : ℝ) * Δt *
              periodicNegDivNeg PM.xMesh k
                (fun i' ig' ↦ kfvsFluxJNeg PM Fn (i', ig')) i ig)) =
          0 := by
        calc _ = ((3 / 2 : ℝ) * Δt) * ∑ i, ∑ ig, PM.xMesh.physWeight k i ig *
              (periodicNegDivPos PM.xMesh k
                  (fun i' ig' ↦ kfvsFluxJPos PM Fn (i', ig')) i ig +
               periodicNegDivNeg PM.xMesh k
                  (fun i' ig' ↦ kfvsFluxJNeg PM Fn (i', ig')) i ig) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hflux, mul_zero]
      rw [hsplit, zero_add]
      congr 1
      · congr 1
        · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Concrete non-degenerate intended-domain witness: on a `2 × 3` Cartesian mesh of polynomial
degree `k = 1` (`4 × 6` Gauss–Legendre nodes), positive Maxwellian weight `w_M(v) = \exp(-v^2/2)`,
strictly positive truncation threshold `\varepsilon = 10^{-3}`, time step `\Delta t = 1/10`, and
non-zero separable initial state `F_n`, all hypotheses of `lomac_local_and_global_conservation`
hold jointly and produce exact local moment matching and global mass and energy conservation. -/
theorem lomacStep_intended_domain_witness :
    let xM : GridPartition1D := ⟨2, by omega, ![0, 1, 2], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num⟩
    let vM : GridPartition1D := ⟨3, by omega, ![-3, -1, 1, 3], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num⟩
    let PM : PhaseMesh1D1V 1 := ⟨xM, vM⟩
    let wM := stdMaxwellianWeightVec PM
    let Fn : Matrix (Fin PM.xMesh.numCells × Fin 2) (Fin PM.vMesh.numCells × Fin 2) ℝ :=
      outerProd PM (fun p ↦ 1 + (1 / 10 : ℝ) * xGridVec PM p) (stdMaxwellianWeightVec PM)
    let En : Fin PM.xMesh.numCells × Fin 2 → ℝ := fun p ↦ (1 / 5 : ℝ) * (xGridVec PM p - 1)
    let fNext := lomacStep PM wM (1 / 1000 : ℝ) (1 / 10 : ℝ)
      (discreteRho PM Fn) (discreteJ PM Fn) (discreteTotalEnergy PM Fn En)
      (discreteRho PM Fn) (discreteJ PM Fn) (discreteTotalEnergy PM Fn En) En En Fn Fn
    (∀ q, 0 < wM q) ∧ 3 ≤ PM.vMesh.numCells * (1 + 1) ∧ Fn ≠ 0 ∧
    discreteRho PM fNext =
      macroStepRho PM (1 / 10 : ℝ) (discreteRho PM Fn) (discreteRho PM Fn) Fn ∧
    discreteJ PM fNext =
      macroStepJ PM (1 / 10 : ℝ) (discreteJ PM Fn) (discreteJ PM Fn)
        (discreteRho PM Fn) En Fn ∧
    discreteKappa PM fNext =
      macroStepKappa PM (1 / 10 : ℝ) (discreteTotalEnergy PM Fn En)
        (discreteTotalEnergy PM Fn En) En Fn ∧
    discreteTotalEnergy PM fNext En =
      macroStepE PM (1 / 10 : ℝ) (discreteTotalEnergy PM Fn En)
        (discreteTotalEnergy PM Fn En) Fn ∧
    ∑ p, omegaX PM p * discreteRho PM fNext p = ∑ p, omegaX PM p * discreteRho PM Fn p ∧
    ∑ p, omegaX PM p * discreteTotalEnergy PM fNext En p =
      ∑ p, omegaX PM p * discreteTotalEnergy PM Fn En p := by
  intro xM vM PM wM Fn En fNext
  have hwM : ∀ q, 0 < wM q := stdMaxwellianWeightVec_pos PM
  have h3 : 3 ≤ PM.vMesh.numCells * (1 + 1) := by simp [PM, vM]
  have hx0_mem := PM.xMesh.physNode_mem_Ioo 1 0 0
  have hx0_pos : 0 < xGridVec PM (0, 0) := by
    have hL : PM.xMesh.cellLeft 0 = 0 := by simp [PM, xM]
    have h0 : PM.xMesh.cellLeft 0 < PM.xMesh.physNode 1 0 0 := hx0_mem.1
    rw [xGridVec_apply]
    linarith
  have hFn_ne : Fn ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix _ _ ℝ ↦ M (0, 0) (0, 0)) h0
    simp only [Fn, outerProd_apply, Matrix.zero_apply] at h00
    have hfactor : 0 < 1 + (1 / 10 : ℝ) * xGridVec PM (0, 0) := by linarith
    have hw0 := hwM (0, 0)
    exact (mul_pos hfactor hw0).ne' h00
  have hcons := lomac_local_and_global_conservation PM hwM h3 (1 / 1000 : ℝ) (1 / 10 : ℝ)
    (discreteRho PM Fn) (discreteJ PM Fn) (discreteTotalEnergy PM Fn En)
    (discreteRho PM Fn) (discreteJ PM Fn) (discreteTotalEnergy PM Fn En) En En Fn Fn
  refine ⟨hwM, h3, hFn_ne, hcons.1.1, hcons.1.2.1, hcons.1.2.2.1, hcons.1.2.2.2, ?_, ?_⟩
  · have hglob := hcons.2.2.1
    linarith
  · have hglobE := hcons.2.2.2.1
    linarith

/-- Literal Step 1 low-rank formula (`\eqref{eq:lowrankmethod}` with `- (3/2) \Delta t`) using
the negative-derivative DG operators `D_x^\pm` referenced from `\eqref{eq: x-der-dg}`
(`algorithm.tex:322-331`). -/
noncomputable def erratum_literalLowRankStep1Update (Δt : ℝ)
    (E : Fin PM.xMesh.numCells × Fin (k + 1) → ℝ) {rn2 rn : ℕ}
    (Cn2 : Fin rn2 → ℝ) (U1n2 : Fin rn2 → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2n2 : Fin rn2 → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ)
    (Cn : Fin rn → ℝ) (U1n : Fin rn → Fin PM.xMesh.numCells × Fin (k + 1) → ℝ)
    (U2n : Fin rn → Fin PM.vMesh.numCells × Fin (k + 1) → ℝ) :
    Matrix (Fin PM.xMesh.numCells × Fin (k + 1)) (Fin PM.vMesh.numCells × Fin (k + 1)) ℝ :=
  (∑ l : Fin rn2, ((1 / 4 : ℝ) * Cn2 l) • outerProd PM (U1n2 l) (U2n2 l)) +
  (∑ l : Fin rn, (
    ((3 / 4 : ℝ) * Cn l) • outerProd PM (U1n l) (U2n l) -
    ((3 / 2 : ℝ) * Δt * Cn l) •
      (outerProd PM (fun p ↦ periodicNegDivPos PM.xMesh k (fun i ig ↦ U1n l (i, ig)) p.1 p.2)
        (fun q ↦ max (vGridVec PM q) 0 * U2n l q) +
       outerProd PM (fun p ↦ periodicNegDivNeg PM.xMesh k (fun i ig ↦ U1n l (i, ig)) p.1 p.2)
        (fun q ↦ min (vGridVec PM q) 0 * U2n l q)) -
    ((3 / 2 : ℝ) * Δt * Cn l) •
      (outerProd PM (fun p ↦ max (E p) 0 * U1n l p)
        (fun q ↦ periodicNegDivPos PM.vMesh k (fun j jg ↦ U2n l (j, jg)) q.1 q.2) +
       outerProd PM (fun p ↦ min (E p) 0 * U1n l p)
        (fun q ↦ periodicNegDivNeg PM.vMesh k (fun j jg ↦ U2n l (j, jg)) q.1 q.2))))

/-- Counterexample showing that pairing the literal `- (3/2) \Delta t` sign in
`\eqref{eq:lowrankmethod}` (`algorithm.tex:322-324`) with the negative-derivative operators
`D_x^\pm` defined in `\eqref{eq: x-der-dg}` (`algorithm.tex:116,331`) reverses the advection
direction: for `k = 0`, 2 periodic spatial cells on `[0, 2]`, symmetric velocity domain
`[-2, 2]` with `v = 1 > 0` at node `(1, 0)`, `E = 0`, `\Delta t = 1`, and step profile
`(1, 0)` on `x`, literal `\eqref{eq:lowrankmethod}` increases the cell-0 peak from `1` to
`5/2`, whereas the sign-consistent update `lowRankStep1Update` advects mass forward out of
cell `0` to `-1/2`. -/
theorem erratum_lowrankmethod_sign_counterexample :
    let xM : GridPartition1D := ⟨2, by omega, ![0, 1, 2], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num⟩
    let vM : GridPartition1D := ⟨2, by omega, ![-2, 0, 2], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num⟩
    let PM : PhaseMesh1D1V 0 := ⟨xM, vM⟩
    let U1 : Fin 1 → Fin PM.xMesh.numCells × Fin 1 → ℝ :=
      fun _ p ↦ if p.1 = 0 then 1 else 0
    let U2 : Fin 1 → Fin PM.vMesh.numCells × Fin 1 → ℝ :=
      fun _ q ↦ if q.1 = 1 then 1 else 0
    let C : Fin 1 → ℝ := fun _ ↦ 1
    let E : Fin PM.xMesh.numCells × Fin 1 → ℝ := fun _ ↦ 0
    PM.vMesh.iface 0 = -2 ∧ PM.vMesh.iface (Fin.last 2) = 2 ∧
    vGridVec PM (1, 0) = 1 ∧
    erratum_literalLowRankStep1Update PM 1 E C U1 U2 C U1 U2 (0, 0) (1, 0) = 5 / 2 ∧
    lowRankStep1Update PM 1 E C U1 U2 C U1 U2 (0, 0) (1, 0) = -1 / 2 ∧
    erratum_literalLowRankStep1Update PM 1 E C U1 U2 C U1 U2 (0, 0) (1, 0) ≠
      lowRankStep1Update PM 1 E C U1 U2 C U1 U2 (0, 0) (1, 0) := by
  intro xM vM PM U1 U2 C E
  have hlag : lagrange1D 0 0 = 1 := by rw [lagrange1D_def, Lagrange.basis]; simp
  have hv1 : vGridVec PM (1, 0) = 1 := by
    simp only [PM, vM, vGridVec_apply, GridPartition1D.physNode_apply,
      GridPartition1D.cellCenter_apply, GridPartition1D.cellWidth_apply, refGLNodes_apply,
      Quadrature.gaussLegendreUnitNodes_zero_zero]
    norm_num
  have hlit : erratum_literalLowRankStep1Update PM 1 E C U1 U2 C U1 U2 (0, 0) (1, 0) = 5 / 2 := by
    simp [erratum_literalLowRankStep1Update, outerProd_apply, PM, xM, vM, C, U1, U2, E, hlag,
      Quadrature.gaussLegendreUnitNodes_zero_zero]
    norm_num
  have hrep : lowRankStep1Update PM 1 E C U1 U2 C U1 U2 (0, 0) (1, 0) = -1 / 2 := by
    simp [lowRankStep1Update, outerProd_apply, PM, xM, vM, C, U1, U2, E, hlag,
      Quadrature.gaussLegendreUnitNodes_zero_zero]
    norm_num
  refine ⟨by simp [PM, vM], by simp [PM, vM], hv1, hlit, hrep, ?_⟩
  rw [hlit, hrep]
  norm_num

end Step3MacroscopicAndStep4LoMaC
end Papers.arxiv_2210_07208
