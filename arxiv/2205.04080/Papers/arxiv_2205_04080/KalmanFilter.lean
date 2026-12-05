module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04080.LinearQuantumSystem

/-!
# Quantum Filtering, Belavkin Stochastic Master Equation, and the Quantum Kalman Filter

Formalizes Subsections 5.1 and 5.2 of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems:
a tutorial"*, `arXiv:2205.04080v1`, under standard Lean axioms (the single-mode oscillator example
of Subsection 5.3 is formalized in `Papers.«arxiv-2205.04080».SingleModeKalmanFilter`).

## Main declarations
- `Papers.«arxiv-2205.04080».itoChannelDQ`, `Papers.«arxiv-2205.04080».itoChannelDP`,
  `Papers.«arxiv-2205.04080».itoOutputDQ`, `Papers.«arxiv-2205.04080».itoUnitInnovation`,
  `Papers.«arxiv-2205.04080».outputQuadrature_self_nondemolition`,
  `Papers.«arxiv-2205.04080».heisenberg_output_nondemolition`,
  `Papers.«arxiv-2205.04080».condExpectation`, `Papers.«arxiv-2205.04080».smeDiff`,
  `Papers.«arxiv-2205.04080».innovationIncr`, `Papers.«arxiv-2205.04080».belavkinFilterDiff`,
  `Papers.«arxiv-2205.04080».condExpectation_smeDiff_eq_belavkinFilterDiff`,
  `Papers.«arxiv-2205.04080».belavkin_filtering_trace_eq`,
  `Papers.«arxiv-2205.04080».expectation_smeDiff_eq_multiLindbladMaster`,
  `Papers.«arxiv-2205.04080».integral_sme_eq_multiLindbladMaster`.
- `Papers.«arxiv-2205.04080».quadrature_lindblad_drift_eq`, `Papers.«arxiv-2205.04080».kalmanGain`,
  `Papers.«arxiv-2205.04080».kalmanFilterMeanDrift`,
  `Papers.«arxiv-2205.04080».kalmanFilterMeanGain`,
  `Papers.«arxiv-2205.04080».kalmanFilterMeanDiff`,
  `Papers.«arxiv-2205.04080».belavkin_quadrature_gain_eq_kalmanC1_kalmanM`,
  `Papers.«arxiv-2205.04080».belavkinFilterDiff_quadrature_eq_kalmanFilterMeanDiff`,
  `Papers.«arxiv-2205.04080».kalmanRiccatiRHS`,
  `Papers.«arxiv-2205.04080».IsKalmanRiccatiSolution`,
  `Papers.«arxiv-2205.04080».errorCov_symmetrized_drift_eq_kalmanRiccatiRHS`,
  `Papers.«arxiv-2205.04080».hasDerivAt_symmetrized_errorCov_eq_kalmanRiccatiRHS`.

## Source correspondence
Subsection 5.1: `eq:U_t1_t2`–`eq:unconditioned_rho`, `eq:rho_c`, `eq:conditioned_rho`,
`eq:innovation_nv`, `dec19_1` (lines 1557–1674). Subsection 5.2: Theorem `thm:kalman filter`,
`eq:condi_cov_V`–`dec24-6`, `eq:filter_mean`, `eq:filter_var` (lines 1676–1897).

## Formalization notes
In `arXiv:2205.04080v1`, `eq:innovation_nv` (line 1617) omits the $\sqrt{2}$ normalization between
$d\mathbf{Q}_{\mathrm{out}}$ (quadratic variation $\frac{1}{2} I_m\,dt$, `itoOutputDQ_mul`) and
the unit-variance innovation $d\tilde{\nu} = \sqrt{2}\,d\nu_q$ (`itoUnitInnovation_mul`,
`paperInnovationIncr_ne_quadInnovationIncr`). Moreover, `dec19-17` (line 1795), `eq:filter_mean`
(line 1692), `eq:filter_var` (line 1705), and `dec24-4`–`dec24-6` (lines 1864–1895) omit
$\sqrt{2}$ in $\Lambda^\top + \Lambda^\dagger = \sqrt{2}\,\mathbb{C}_1^\top$ while $M =
\frac{1}{\sqrt{2}}\mathbb{B}[I_m; 0_m]$ carries $\frac{1}{\sqrt{2}}$. The unit-innovation gain is
$\sqrt{2}\,V_t\mathbb{C}_1^\top + M$ (`kalmanGain`, or $2\,V_t\mathbb{C}_1^\top + \sqrt{2}\,M$
against $d\nu_q$, `sqrt_two_smul_kalmanGain`), with Riccati nonlinear term
$-(\sqrt{2}\,V_t\mathbb{C}_1^\top + M)(\sqrt{2}\,V_t\mathbb{C}_1^\top + M)^\top$
(`kalmanRiccatiRHS`); see `Papers.«arxiv-2205.04080».SingleModeKalmanFilter` for the passive
vacuum cavity counterexample (`paperKalmanRiccatiRHS_vacuum_ne_zero`).
-/

@[expose] public section
namespace Papers.arxiv_2205_04080
open Matrix MeasureTheory
open scoped Matrix

/-! ### Subsection 5.1: Input Quadrature Calculus, Non-Demolition, and Belavkin Filtering -/

private lemma inv_sqrt_two_sq_complex :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
  exact_mod_cast (by rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)] :
    (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2)
/-- Local non-unital ring instance on `QuantumItoElem A κ`. -/
local instance instNonUnitalNonAssocRingQuantumItoElem {A κ : Type*} [Ring A] [Fintype κ] :
    NonUnitalNonAssocRing (QuantumItoElem A κ) :=
  { instAddCommGroupQuantumItoElem with
    left_distrib := fun _ _ _ ↦ by ext <;> simp [mul_add, Finset.sum_add_distrib]
    right_distrib := fun _ _ _ ↦ by ext <;> simp [add_mul, Finset.sum_add_distrib]
    zero_mul := zero_mul_ito, mul_zero := mul_zero_ito }

section ItoQuadratures
variable {A κ : Type*} [Ring A]
/-- Unit-variance Belavkin homodyne field increment. -/
def itoHomodyneDY [DecidableEq κ] (j : κ) : QuantumItoElem A κ :=
  itoChannelDB j + itoChannelDBStar j
variable [Algebra ℂ A]
private lemma ito_smul_mul [Fintype κ] (c : ℂ) (X Y : QuantumItoElem A κ) :
    (c • X) * Y = c • (X * Y) := by
  ext <;> simp [Algebra.smul_mul_assoc, Finset.smul_sum, Matrix.smul_mul]
private lemma ito_mul_smul [Fintype κ] (c : ℂ) (X Y : QuantumItoElem A κ) :
    X * (c • Y) = c • (X * Y) := by ext <;> simp [Algebra.mul_smul_comm, Finset.smul_sum]
private lemma ito_linear_pair_mul [Fintype κ] [DecidableEq κ] (a b c d : ℂ) (j k : κ) :
    (a • (itoChannelDB j : QuantumItoElem A κ) + b • itoChannelDBStar j) *
      (c • itoChannelDB k + d • itoChannelDBStar k) = if j = k then (a * d) • itoDt else 0 := by
  have hz := itoTable_zero_products (A := A) j k k k; rw [add_mul, mul_add, mul_add]
  simp only [ito_smul_mul, ito_mul_smul, hz.1, hz.2.2.1, hz.2.2.2.1, itoDB_mul_itoDBStar,
    smul_zero, zero_add, add_zero, smul_smul]; by_cases h : j = k <;> simp [h, mul_comm]
/-- Input amplitude quadrature Quantum Itô increment. -/
noncomputable def itoChannelDQ [DecidableEq κ] (j : κ) : QuantumItoElem A κ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (itoChannelDB j + itoChannelDBStar j)
/-- Input phase quadrature Quantum Itô increment. -/
noncomputable def itoChannelDP [DecidableEq κ] (j : κ) : QuantumItoElem A κ :=
  (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I)) • (itoChannelDB j - itoChannelDBStar j)
/-- Scaling relation $d\mathbf{Y}_{\mathrm{in},j} = \sqrt{2}\,d\mathbf{Q}_{\mathrm{in},j}$. -/
theorem itoHomodyneDY_eq_sqrt_two_smul_itoChannelDQ [DecidableEq κ] (j : κ) :
    (itoHomodyneDY j : QuantumItoElem A κ) = ((Real.sqrt 2 : ℝ) : ℂ) • itoChannelDQ j := by
  have hc : ((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  rw [itoChannelDQ, smul_smul, hc, one_smul, itoHomodyneDY]
@[simp, grind =] theorem itoHomodyneDY_mul [Fintype κ] [DecidableEq κ] (j k : κ) :
    (itoHomodyneDY j : QuantumItoElem A κ) * itoHomodyneDY k = if j = k then itoDt else 0 := by
  simpa [itoHomodyneDY] using ito_linear_pair_mul (A := A) 1 1 1 1 j k
@[simp, grind =] theorem itoChannelDQ_mul [Fintype κ] [DecidableEq κ] (j k : κ) :
    (itoChannelDQ j : QuantumItoElem A κ) * itoChannelDQ k =
      if j = k then ((1 / 2 : ℝ) : ℂ) • itoDt else 0 := by
  rw [itoChannelDQ, itoChannelDQ, smul_add, smul_add, ito_linear_pair_mul, inv_sqrt_two_sq_complex]
@[simp, grind =] theorem itoChannelDP_mul [Fintype κ] [DecidableEq κ] (j k : κ) :
    (itoChannelDP j : QuantumItoElem A κ) * itoChannelDP k =
      if j = k then ((1 / 2 : ℝ) : ℂ) • itoDt else 0 := by
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I)
  rw [itoChannelDP, itoChannelDP, sub_eq_add_neg, sub_eq_add_neg, smul_add, smul_add, smul_neg,
    smul_neg, ← neg_smul, ← neg_smul, ito_linear_pair_mul, show c * (-c) = ((1 / 2 : ℝ) : ℂ) by
      linear_combination inv_sqrt_two_sq_complex - (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2) * Complex.I_sq]
/-- Mutual commutativity $[d\mathbf{Q}_{\mathrm{in},j}, d\mathbf{Q}_{\mathrm{in},k}] = 0$. -/
theorem itoChannelDQ_comm [Fintype κ] [DecidableEq κ] (j k : κ) :
    Commute (itoChannelDQ (A := A) j) (itoChannelDQ k) := by
  rw [commute_iff_eq, itoChannelDQ_mul, itoChannelDQ_mul]; by_cases h : j = k <;> simp [h, eq_comm]
/-- Output amplitude quadrature increment
$d\mathbf{Q}_{\mathrm{out},k} = \frac{1}{\sqrt{2}}(L_k + L_k^\ast)\,dt +
d\mathbf{Q}_{\mathrm{in},k}$ for $S = I_\kappa$. -/
noncomputable def itoOutputDQ [DecidableEq κ] [Star A] (L : κ → A) (k : κ) :
    QuantumItoElem A κ :=
  itoLeftMul (((1 / Real.sqrt 2 : ℝ) : ℂ) • (L k + star (L k))) itoDt + itoChannelDQ k
/-- Repaired unit-variance homodyne innovation increment
$d\tilde{\nu}_k = \sqrt{2}\,d\mathbf{Q}_{\mathrm{out},k} - m_k\,dt$ (`eq:innovation_nv`). -/
noncomputable def itoUnitInnovation [DecidableEq κ] [Star A] (L : κ → A) (m : κ → ℝ) (k : κ) :
    QuantumItoElem A κ :=
  ((Real.sqrt 2 : ℝ) : ℂ) • itoOutputDQ L k - itoLeftMul ((m k : ℂ) • (1 : A)) itoDt
omit [Algebra ℂ A] in
private lemma itoLeftMul_itoDt_mul [Fintype κ] (c : A) (X : QuantumItoElem A κ) :
    itoLeftMul c itoDt * X = 0 := by
  ext <;> simp [itoLeftMul_def, itoDt_def, Matrix.mul_apply]
private lemma itoChannelDQ_mul_itoLeftMul_itoDt [Fintype κ] [DecidableEq κ] (k : κ) (c : A) :
    (itoChannelDQ k : QuantumItoElem A κ) * itoLeftMul c itoDt = 0 := by
  ext <;> simp [itoChannelDQ, itoChannelDB_def, itoChannelDBStar_def, itoLeftMul_def, itoDt_def,
    Matrix.mul_apply]
/-- Quadratic variation $d\mathbf{Q}_{\mathrm{out},j}\,d\mathbf{Q}_{\mathrm{out},k} =
\frac{1}{2}\delta_{jk}\,dt$. -/
@[simp, grind =] theorem itoOutputDQ_mul [Fintype κ] [DecidableEq κ] [Star A] (L : κ → A)
    (j k : κ) :
    (itoOutputDQ L j : QuantumItoElem A κ) * itoOutputDQ L k =
      if j = k then ((1 / 2 : ℝ) : ℂ) • itoDt else 0 := by
  rw [itoOutputDQ, itoOutputDQ, add_mul, itoLeftMul_itoDt_mul, zero_add, mul_add,
    itoChannelDQ_mul_itoLeftMul_itoDt, zero_add, itoChannelDQ_mul]
/-- Unit quadratic variation $d\tilde{\nu}_j\,d\tilde{\nu}_k = \delta_{jk}\,dt$ of the repaired
innovation increment (`eq:innovation_nv`). -/
@[simp, grind =] theorem itoUnitInnovation_mul [Fintype κ] [DecidableEq κ] [Star A] (L : κ → A)
    (m : κ → ℝ) (j k : κ) :
    (itoUnitInnovation L m j : QuantumItoElem A κ) * itoUnitInnovation L m k =
      if j = k then itoDt else 0 := by
  have hleft : ∀ c : A, ∀ X : QuantumItoElem A κ, itoLeftMul c itoDt * X = 0 :=
    itoLeftMul_itoDt_mul
  have hright : ∀ r : κ, ∀ c : A, (itoOutputDQ L r : QuantumItoElem A κ) * itoLeftMul c itoDt =
      0 := fun r c ↦ by
    rw [itoOutputDQ, add_mul, hleft, zero_add, itoChannelDQ_mul_itoLeftMul_itoDt]
  rw [itoUnitInnovation, itoUnitInnovation, sub_mul, mul_sub, mul_sub, hleft, hleft, sub_zero]
  simp only [ito_smul_mul, ito_mul_smul, hright, smul_zero, sub_zero, itoOutputDQ_mul]
  by_cases h : j = k
  · subst h; simp only [↓reduceIte, smul_smul]; rw [← mul_assoc]
    have hc : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by rw [Real.mul_self_sqrt (by norm_num)]; norm_num :
        Real.sqrt 2 * Real.sqrt 2 * (1 / 2 : ℝ) = 1)
    rw [hc, one_smul]
  · simp [h]
end ItoQuadratures

/-- Self-non-demolition of output quadratures under past-field cocycle invariance. -/
theorem outputQuadrature_self_nondemolition {B : Type*} [Ring B] [StarRing B] {U₁ U₂ Q₁ Q₂ : B}
    (hU₂ : U₂ * star U₂ = 1) (hQ : Commute Q₁ Q₂) (hpast : star U₂ * Q₁ * U₂ = star U₁ * Q₁ * U₁) :
    Commute (star U₁ * Q₁ * U₁) (star U₂ * Q₂ * U₂) := by
  have h (A₁ A₂ : B) : (star U₂ * A₁ * U₂) * (star U₂ * A₂ * U₂) = star U₂ * (A₁ * A₂) * U₂ := by
    simp only [mul_assoc]; rw [← mul_assoc U₂ (star U₂), hU₂, one_mul]
  rw [commute_iff_eq, ← hpast, h Q₁ Q₂, h Q₂ Q₁, hQ.eq]
/-- Non-demolition commutativity between Heisenberg system observables and past output fields. -/
theorem heisenberg_output_nondemolition {B : Type*} [Ring B] [StarRing B] {U₁ U₂ X₀ Q₁ : B}
    (hU₂ : U₂ * star U₂ = 1) (hXQ : Commute X₀ Q₁) (hpast : star U₂ * Q₁ * U₂ = star U₁ * Q₁ * U₁) :
    Commute (star U₂ * X₀ * U₂) (star U₁ * Q₁ * U₁) :=
  (outputQuadrature_self_nondemolition hU₂ hXQ.symm hpast).symm

section BelavkinSME
variable {m κ : Type*} [Fintype m] (L : κ → Matrix m m ℂ)
/-- SME homodyne innovation gain superoperator. -/
def smeGain (ρ : Matrix m m ℂ) (k : κ) : Matrix m m ℂ :=
  L k * ρ + ρ * (L k)ᴴ - (ρ * (L k + (L k)ᴴ)).trace • ρ
/-- Trace preservation $\mathrm{Tr}(\mathcal{G}_{L_k}(\rho)) = 0$ when $\mathrm{Tr}(\rho) = 1$. -/
theorem trace_smeGain_of_trace_one {ρ : Matrix m m ℂ} (hρ : ρ.trace = 1) (k : κ) :
    (smeGain L ρ k).trace = 0 := by
  rw [smeGain, trace_sub, trace_add, trace_smul, hρ, smul_eq_mul, mul_one, Matrix.mul_add,
    trace_add, trace_mul_comm (L k) ρ]; ring
/-- Innovation expectation identity for $\mathrm{Tr}(\mathcal{G}_{L_k}(\rho) X)$. -/
theorem trace_smeGain_mul (ρ X : Matrix m m ℂ) (k : κ) : (smeGain L ρ k * X).trace =
    (ρ * (X * L k + (L k)ᴴ * X)).trace - (ρ * (L k + (L k)ᴴ)).trace * (ρ * X).trace := by
  rw [smeGain, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, trace_sub, trace_add, trace_smul,
    Matrix.mul_assoc (L k) ρ X, trace_mul_comm (L k) (ρ * X), Matrix.mul_assoc ρ X (L k),
    Matrix.mul_assoc ρ (L k)ᴴ X, Matrix.mul_add ρ (X * L k), trace_add, smul_eq_mul]
variable [Fintype κ]
/-- Multi-channel Heisenberg Lindblad superoperator. -/
noncomputable def multiLindbladHeisenberg (H X : Matrix m m ℂ) : Matrix m m ℂ :=
  -Complex.I • (X * H - H * X) +
    (1 / 2 : ℂ) • ∑ k : κ, ((L k)ᴴ * (X * L k - L k * X) + ((L k)ᴴ * X - X * (L k)ᴴ) * L k)
/-- Multi-channel Schrödinger Lindblad master superoperator. -/
noncomputable def multiLindbladMaster (H ρ : Matrix m m ℂ) : Matrix m m ℂ :=
  -Complex.I • (H * ρ - ρ * H) +
    ∑ k : κ, (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ + ρ * ((L k)ᴴ * L k)))
@[simp, grind =] theorem multiLindbladHeisenberg_one [DecidableEq m] (H : Matrix m m ℂ) :
    multiLindbladHeisenberg L H 1 = 0 := by simp [multiLindbladHeisenberg]
/-- Trace duality between `multiLindbladMaster` and `multiLindbladHeisenberg`. -/
theorem trace_multiLindbladMaster_mul (H ρ X : Matrix m m ℂ) :
    (multiLindbladMaster L H ρ * X).trace = (ρ * multiLindbladHeisenberg L H X).trace := by
  have hk (k : κ) : ((L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ +
      ρ * ((L k)ᴴ * L k))) * X).trace = (1 / 2 : ℂ) * (ρ * ((L k)ᴴ * (X * L k - L k * X) +
        ((L k)ᴴ * X - X * (L k)ᴴ) * L k)).trace := by
    have hd := (trace_mul_lindbladHeisenberg (L k) 0 ρ X).symm
    rw [lindbladMaster_def, lindbladHeisenberg_def] at hd
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add, Matrix.mul_smul,
      trace_smul, smul_eq_mul] at hd; exact hd
  rw [multiLindbladMaster, multiLindbladHeisenberg, Matrix.add_mul, Matrix.mul_add, trace_add,
    trace_add, show (-Complex.I • (H * ρ - ρ * H) * X).trace =
      (ρ * (-Complex.I • (X * H - H * X))).trace by
        rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, Matrix.sub_mul,
          Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc H ρ X, trace_mul_comm H (ρ * X),
          Matrix.mul_assoc ρ X H, Matrix.mul_assoc ρ H X],
    Finset.sum_mul, trace_sum, Matrix.mul_smul ρ (1 / 2 : ℂ), trace_smul (1 / 2 : ℂ),
    Finset.mul_sum, trace_sum, smul_eq_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ hk k)
@[simp, grind =] theorem trace_multiLindbladMaster (H ρ : Matrix m m ℂ) :
    (multiLindbladMaster L H ρ).trace = 0 := by
  classical simpa using trace_multiLindbladMaster_mul L H ρ 1
/-- Belavkin quantum filtering trace identity relating the SME increment to Heisenberg drift. -/
theorem belavkin_filtering_trace_eq (H ρ X : Matrix m m ℂ) (dν : κ → ℂ) :
    ((multiLindbladMaster L H ρ + ∑ k : κ, dν k • smeGain L ρ k) * X).trace =
      (ρ * multiLindbladHeisenberg L H X).trace + ∑ k : κ, dν k *
        ((ρ * (X * L k + (L k)ᴴ * X)).trace - (ρ * (L k + (L k)ᴴ)).trace * (ρ * X).trace) := by
  rw [Matrix.add_mul, trace_add, trace_multiLindbladMaster_mul, Finset.sum_mul, trace_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_smeGain_mul])
open scoped Matrix.Norms.L2Operator in
private noncomputable def multiLindbladMasterCLM (H : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℂ] Matrix m m ℂ := LinearMap.toContinuousLinearMap
  { toFun := multiLindbladMaster L H
    map_add' := fun _ _ ↦ by
      simp only [multiLindbladMaster, Matrix.mul_add, Matrix.add_mul, smul_sub, smul_add]
      rw [add_add_add_comm, ← Finset.sum_add_distrib]
      exact congrArg₂ _ (by abel) (Finset.sum_congr rfl fun _ _ ↦ by abel)
    map_smul' := fun c _ ↦ by
      simp only [multiLindbladMaster, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add,
        smul_sub, Finset.smul_sum, smul_comm (1 / 2 : ℂ) c, smul_comm (-Complex.I) c] }
open scoped Matrix.Norms.L2Operator in
/-- Unconditioned master equation recovery under zero-mean martingale innovation increments. -/
theorem integral_sme_eq_multiLindbladMaster [DecidableEq m] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Matrix m m ℂ) {ρ_c : Ω → Matrix m m ℂ} {dν : Ω → κ → ℂ}
    (hρ : Integrable ρ_c μ) (hν_int : ∀ k, Integrable (fun ω ↦ dν ω k • smeGain L (ρ_c ω) k) μ)
    (hν_zero : ∀ k, ∫ ω, dν ω k • smeGain L (ρ_c ω) k ∂μ = 0) :
    ∫ ω, (multiLindbladMaster L H (ρ_c ω) + ∑ k : κ, dν ω k • smeGain L (ρ_c ω) k) ∂μ =
      multiLindbladMaster L H (∫ ω, ρ_c ω ∂μ) := by
  let g (k : κ) (ω : Ω) := dν ω k • smeGain L (ρ_c ω) k
  have hsum (s : Finset κ) :
      Integrable (fun ω ↦ ∑ k ∈ s, g k ω) μ ∧ ∫ ω, (∑ k ∈ s, g k ω) ∂μ = 0 := by
    classical induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]; exact ⟨(hν_int a).add ih.1,
        by rw [integral_add (hν_int a) ih.1, hν_zero a, ih.2, add_zero]⟩
  change ∫ ω, (multiLindbladMasterCLM L H (ρ_c ω) + ∑ k : κ, g k ω) ∂μ =
    multiLindbladMasterCLM L H (∫ ω, ρ_c ω ∂μ)
  rw [integral_add ((multiLindbladMasterCLM L H).integrable_comp hρ) (hsum Finset.univ).1,
    (hsum Finset.univ).2, add_zero]
  exact (multiLindbladMasterCLM L H).integral_comp_comm hρ
end BelavkinSME

section CondExpectation
variable {m : Type*} [Fintype m]
/-- Conditional expectation $\pi_t(\mathbf{X}) = \mathrm{Tr}(\rho_c(t)\mathbf{X})$ (`eq:rho_c`). -/
def condExpectation (ρ X : Matrix m m ℂ) : ℂ := (ρ * X).trace
theorem condExpectation_def (ρ X : Matrix m m ℂ) : condExpectation ρ X = (ρ * X).trace := rfl
@[simp, grind =] theorem condExpectation_one [DecidableEq m] {ρ : Matrix m m ℂ}
    (hρ : ρ.trace = 1) : condExpectation ρ 1 = 1 := by simpa [condExpectation] using hρ
/-- Conditional expectation $X \mapsto \mathrm{Tr}(\rho X)$ as a $\mathbb{C}$-linear map. -/
def condExpectationLinear (ρ : Matrix m m ℂ) : Matrix m m ℂ →ₗ[ℂ] ℂ where
  toFun := condExpectation ρ
  map_add' X Y := by simp [condExpectation, Matrix.mul_add]
  map_smul' c X := by simp [condExpectation, Matrix.mul_smul]
@[simp, grind =] theorem condExpectationLinear_apply (ρ X : Matrix m m ℂ) :
    condExpectationLinear ρ X = condExpectation ρ X := rfl
/-- For Hermitian $\rho$ and any $A$, $\mathrm{Tr}(\rho(A + A^\dagger))$ is real. -/
theorem condExpectation_add_conjTranspose_im_eq_zero {ρ : Matrix m m ℂ} (hρ : ρ.IsHermitian)
    (A : Matrix m m ℂ) : (condExpectation ρ (A + Aᴴ)).im = 0 := by
  have hst : star (condExpectation ρ (A + Aᴴ)) = condExpectation ρ (A + Aᴴ) := by
    rw [condExpectation, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_add,
      conjTranspose_conjTranspose, hρ.eq, add_comm, trace_mul_comm]
  have him := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im] at him; linarith
end CondExpectation

section BelavkinSMEDynamics
variable {m κ : Type*} [Fintype m] (L : κ → Matrix m m ℂ)
/-- Zero-mean quadrature innovation increment
$d\nu_{q,k} = d\mathbf{Q}_{\mathrm{out},k} - \frac{1}{\sqrt{2}}\mathrm{Re}\,\pi_t(L_k +
L_k^\dagger)\,dt$. -/
noncomputable def quadInnovationIncr (ρ : Matrix m m ℂ) (dQout : κ → ℝ) (dt : ℝ) (k : κ) : ℝ :=
  dQout k - (1 / Real.sqrt 2) * (condExpectation ρ (L k + (L k)ᴴ)).re * dt
/-- Repaired unit-variance Belavkin innovation increment
$d\tilde{\nu}_k = \sqrt{2}\,d\mathbf{Q}_{\mathrm{out},k} - \mathrm{Re}\,\pi_t(L_k +
L_k^\dagger)\,dt$ (`eq:innovation_nv`). -/
noncomputable def innovationIncr (ρ : Matrix m m ℂ) (dQout : κ → ℝ) (dt : ℝ) (k : κ) : ℝ :=
  Real.sqrt 2 * dQout k - (condExpectation ρ (L k + (L k)ᴴ)).re * dt
/-- Unnormalized innovation expression $d\mathbf{Q}_{\mathrm{out},k} - \mathrm{Re}\,\pi_t(L_k +
L_k^\dagger)\,dt$ written in Eq. `(eq:innovation_nv)`. -/
def paperInnovationIncr (ρ : Matrix m m ℂ) (dQout : κ → ℝ) (dt : ℝ) (k : κ) : ℝ :=
  dQout k - (condExpectation ρ (L k + (L k)ᴴ)).re * dt
/-- Scaling identity $d\tilde{\nu}_k = \sqrt{2}\,d\nu_{q,k}$. -/
theorem innovationIncr_eq_sqrt_two_mul_quadInnovationIncr (ρ : Matrix m m ℂ) (dQout : κ → ℝ)
    (dt : ℝ) (k : κ) :
    innovationIncr L ρ dQout dt k = Real.sqrt 2 * quadInnovationIncr L ρ dQout dt k := by
  have hc : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 :=
    mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [innovationIncr, quadInnovationIncr, mul_sub, ← mul_assoc, ← mul_assoc, hc, one_mul]
/-- Witness showing `paperInnovationIncr` differs from `quadInnovationIncr` whenever
$\mathrm{Re}\,\mathrm{Tr}(\rho(L_k + L_k^\dagger)) \neq 0$. -/
theorem paperInnovationIncr_ne_quadInnovationIncr :
    let L : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let ρ : Matrix (Fin 1) (Fin 1) ℂ := 1
    paperInnovationIncr L ρ (fun _ ↦ Real.sqrt 2) 1 0 ≠
      quadInnovationIncr L ρ (fun _ ↦ Real.sqrt 2) 1 0 := by
  intro L ρ h
  have hre : (condExpectation ρ (L 0 + (L 0)ᴴ)).re = 2 := by
    simp [condExpectation, L, ρ]; norm_num
  simp only [paperInnovationIncr, quadInnovationIncr, hre, mul_one] at h
  have h1 : (1 / Real.sqrt 2 : ℝ) * 2 = Real.sqrt 2 := by
    calc (1 / Real.sqrt 2 : ℝ) * 2 = (1 / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt 2) := by
          rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.sqrt 2 := by
          rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
  rw [h1] at h
  have hlt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith
variable [Fintype κ]
/-- Belavkin stochastic master equation differential `eq:conditioned_rho`:
$d\rho_c = \mathcal{L}^\star_{\mathbf{L},\mathbf{H}}(\rho_c)\,dt +
\sum_k \mathcal{G}_{L_k}(\rho_c)\,d\nu_k$. -/
noncomputable def smeDiff (H ρ : Matrix m m ℂ) (dt : ℝ) (dν : κ → ℝ) : Matrix m m ℂ :=
  (dt : ℂ) • multiLindbladMaster L H ρ + ∑ k : κ, (dν k : ℂ) • smeGain L ρ k
theorem smeDiff_def (H ρ : Matrix m m ℂ) (dt : ℝ) (dν : κ → ℝ) :
    smeDiff L H ρ dt dν = (dt : ℂ) • multiLindbladMaster L H ρ +
      ∑ k : κ, (dν k : ℂ) • smeGain L ρ k := rfl
/-- Trace preservation $\mathrm{Tr}(d\rho_c) = 0$ for `smeDiff` when $\mathrm{Tr}(\rho_c) = 1$. -/
theorem trace_smeDiff_of_trace_one (H : Matrix m m ℂ) {ρ : Matrix m m ℂ} (hρ : ρ.trace = 1)
    (dt : ℝ) (dν : κ → ℝ) : (smeDiff L H ρ dt dν).trace = 0 := by
  simp [smeDiff, trace_smeGain_of_trace_one L hρ]
/-- Hermiticity preservation of `smeDiff` when $H$ and $\rho$ are Hermitian. -/
theorem isHermitian_smeDiff {H ρ : Matrix m m ℂ} (hH : H.IsHermitian) (hρ : ρ.IsHermitian)
    (dt : ℝ) (dν : κ → ℝ) : (smeDiff L H ρ dt dν).IsHermitian := by
  change (smeDiff L H ρ dt dν)ᴴ = smeDiff L H ρ dt dν
  have hM : (multiLindbladMaster L H ρ)ᴴ = multiLindbladMaster L H ρ := by
    rw [multiLindbladMaster, conjTranspose_add, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_mul, conjTranspose_mul, hH.eq, hρ.eq]
    have hsum : (∑ k : κ, (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) •
        ((L k)ᴴ * L k * ρ + ρ * ((L k)ᴴ * L k))))ᴴ =
        ∑ k : κ, (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) •
          ((L k)ᴴ * L k * ρ + ρ * ((L k)ᴴ * L k))) := by
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hρ.eq, Matrix.mul_assoc (L k), conjTranspose_smul, conjTranspose_add, conjTranspose_mul,
        conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hρ.eq,
        show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp, add_comm (ρ * ((L k)ᴴ * L k))]
      simp [Matrix.mul_assoc]
    rw [hsum]; congr 1
    simp [sub_eq_add_neg]; abel
  have hG (k : κ) : (smeGain L ρ k)ᴴ = smeGain L ρ k := by
    have him := condExpectation_add_conjTranspose_im_eq_zero hρ (L k)
    have hst : star (ρ * (L k + (L k)ᴴ)).trace = (ρ * (L k + (L k)ᴴ)).trace := by
      apply Complex.ext
      · simp
      · simp only [Complex.star_def, Complex.conj_im]
        change -(condExpectation ρ (L k + (L k)ᴴ)).im = (condExpectation ρ (L k + (L k)ᴴ)).im
        linarith [him]
    rw [smeGain, conjTranspose_sub, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hρ.eq, conjTranspose_smul, hst, hρ.eq, add_comm (ρ * (L k)ᴴ)]
  rw [smeDiff, conjTranspose_add, conjTranspose_smul, conjTranspose_sum,
    Complex.star_def, Complex.conj_ofReal, hM]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hG k]
/-- Belavkin quantum filtering differential `dec19_1`:
$d\pi_t(\mathbf{X}) = \pi_t(\mathcal{L}_{\mathbf{L},\mathbf{H}}(\mathbf{X}))\,dt +
\sum_k [\pi_t(\mathbf{X}L_k + L_k^\dagger \mathbf{X}) -
\pi_t(L_k + L_k^\dagger)\pi_t(\mathbf{X})]\,d\nu_k$. -/
noncomputable def belavkinFilterDiff (H ρ X : Matrix m m ℂ) (dt : ℝ) (dν : κ → ℝ) : ℂ :=
  (dt : ℂ) * condExpectation ρ (multiLindbladHeisenberg L H X) +
    ∑ k : κ, (dν k : ℂ) * (condExpectation ρ (X * L k + (L k)ᴴ * X) -
      condExpectation ρ (L k + (L k)ᴴ) * condExpectation ρ X)
theorem belavkinFilterDiff_def (H ρ X : Matrix m m ℂ) (dt : ℝ) (dν : κ → ℝ) :
    belavkinFilterDiff L H ρ X dt dν =
      (dt : ℂ) * condExpectation ρ (multiLindbladHeisenberg L H X) +
        ∑ k : κ, (dν k : ℂ) * (condExpectation ρ (X * L k + (L k)ᴴ * X) -
          condExpectation ρ (L k + (L k)ᴴ) * condExpectation ρ X) := rfl
/-- Derivation of the Belavkin quantum filtering differential `dec19_1` from the conditional state
definition `eq:rho_c` and the SME differential `eq:conditioned_rho`. -/
theorem condExpectation_smeDiff_eq_belavkinFilterDiff (H ρ X : Matrix m m ℂ) (dt : ℝ)
    (dν : κ → ℝ) :
    condExpectation (smeDiff L H ρ dt dν) X = belavkinFilterDiff L H ρ X dt dν := by
  rw [condExpectation, smeDiff, Matrix.add_mul, trace_add, Matrix.smul_mul, trace_smul,
    smul_eq_mul, trace_multiLindbladMaster_mul, Finset.sum_mul, trace_sum, belavkinFilterDiff]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_smeGain_mul]; rfl
/-- Conditional expectation form of `dec19_1` for an abstract conditional expectation functional
`E_cond` satisfying `eq:rho_c` ($\mathrm{Tr}(\rho_c X) = E_{\mathrm{cond}}[X]$). -/
theorem condExpectation_smeDiff_eq_belavkinFilterDiff_of_eq (H ρ X : Matrix m m ℂ)
    (E_cond : Matrix m m ℂ → ℂ) (hE : ∀ Y, E_cond Y = condExpectation ρ Y) (dt : ℝ)
    (dν : κ → ℝ) :
    condExpectation (smeDiff L H ρ dt dν) X =
      (dt : ℂ) * E_cond (multiLindbladHeisenberg L H X) +
        ∑ k : κ, (dν k : ℂ) * (E_cond (X * L k + (L k)ᴴ * X) -
          E_cond (L k + (L k)ᴴ) * E_cond X) := by
  rw [condExpectation_smeDiff_eq_belavkinFilterDiff, belavkinFilterDiff]
  simp only [hE]
open scoped Matrix.Norms.L2Operator in
/-- Unconditioned Lindblad master differential `eq:unconditioned_rho` obtained by taking the
expectation of `smeDiff` under zero-mean martingale innovation increments. -/
theorem expectation_smeDiff_eq_multiLindbladMaster [DecidableEq m] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (H : Matrix m m ℂ) {ρ_c : Ω → Matrix m m ℂ}
    {dν : Ω → κ → ℝ} (dt : ℝ) (hρ : Integrable ρ_c μ)
    (hν_int : ∀ k, Integrable (fun ω ↦ (dν ω k : ℂ) • smeGain L (ρ_c ω) k) μ)
    (hν_zero : ∀ k, ∫ ω, (dν ω k : ℂ) • smeGain L (ρ_c ω) k ∂μ = 0) :
    ∫ ω, smeDiff L H (ρ_c ω) dt (dν ω) ∂μ =
      (dt : ℂ) • multiLindbladMaster L H (∫ ω, ρ_c ω ∂μ) := by
  have h1 := integral_sme_eq_multiLindbladMaster L μ H hρ hν_int hν_zero
  let f (ω : Ω) := multiLindbladMaster L H (ρ_c ω)
  let g (ω : Ω) := ∑ k : κ, (dν ω k : ℂ) • smeGain L (ρ_c ω) k
  have hf_int : Integrable f μ := (multiLindbladMasterCLM L H).integrable_comp hρ
  have hg_sum : ∀ s : Finset κ, Integrable (fun ω ↦ ∑ k ∈ s, (dν ω k : ℂ) • smeGain L (ρ_c ω) k)
      μ ∧ ∫ ω, (∑ k ∈ s, (dν ω k : ℂ) • smeGain L (ρ_c ω) k) ∂μ = 0 := by
    classical intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hν_int a).add ih.1,
        by rw [integral_add (hν_int a) ih.1, hν_zero a, ih.2, add_zero]⟩
  have hg_int : Integrable g μ := (hg_sum Finset.univ).1
  have hg_zero : ∫ ω, g ω ∂μ = 0 := (hg_sum Finset.univ).2
  have hf_smul : Integrable (fun ω ↦ (dt : ℂ) • f ω) μ := hf_int.smul (dt : ℂ)
  have hadd : ∫ ω, smeDiff L H (ρ_c ω) dt (dν ω) ∂μ =
      ∫ ω, ((dt : ℂ) • f ω + g ω) ∂μ := rfl
  rw [hadd, integral_add hf_smul hg_int, hg_zero, add_zero, integral_smul]
  rw [integral_add hf_int hg_int, hg_zero, add_zero] at h1
  rw [h1]
private lemma hasDerivAtFilter_matrix_iff {m n R : Type*} [AddCommGroup R] [Module ℝ R]
    [TopologicalSpace R] [ContinuousSMul ℝ R] {f : ℝ → Matrix m n R} {f' : Matrix m n R}
    {L : Filter (ℝ × ℝ)} :
    HasDerivAtFilter f f' L ↔ ∀ i j, HasDerivAtFilter (fun s ↦ f s i j) (f' i j) L := by
  change HasFDerivAtFilter (fun s ↦ (f s : m → n → R))
      (ContinuousLinearMap.toSpanSingleton ℝ (f' : m → n → R)) L ↔
    ∀ i j, HasFDerivAtFilter (fun s ↦ f s i j)
      (ContinuousLinearMap.toSpanSingleton ℝ (f' i j)) L
  simp only [hasFDerivAtFilter_iff_isLittleOTVS]
  exact Asymptotics.isLittleOTVS_pi.trans (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi)

/-- Trace invariance along any differentiable solution of the unconditioned Lindblad master
equation $\frac{d}{dt}\rho(t) = \mathcal{L}^\star_{\mathbf{L},\mathbf{H}}(\rho(t))$
(`eq:unconditioned_rho`). -/
theorem trace_const_of_hasDerivAt_multiLindbladMaster (H : Matrix m m ℂ)
    {ρ : ℝ → Matrix m m ℂ} (hρ : ∀ t ≥ 0, HasDerivAt ρ (multiLindbladMaster L H (ρ t)) t)
    {t : ℝ} (ht : 0 ≤ t) : (ρ t).trace = (ρ 0).trace := by
  have htr_deriv : ∀ x ≥ 0, HasDerivAt (fun s ↦ (ρ s).trace) 0 x := fun x hx ↦ by
    have hsum : HasDerivAt (fun s ↦ ∑ i : m, ρ s i i)
        (∑ i : m, multiLindbladMaster L H (ρ x) i i) x :=
      HasDerivAt.fun_sum fun i _ ↦ hasDerivAtFilter_matrix_iff.mp (hρ x hx) i i
    exact hsum.congr_deriv (trace_multiLindbladMaster L H (ρ x))
  have hcont : ContinuousOn (fun s ↦ (ρ s).trace) (Set.Icc 0 t) := fun x hx ↦
    (htr_deriv x hx.1).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont
    (fun x hx ↦ (htr_deriv x hx.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
end BelavkinSMEDynamics

/-! ### Subsection 5.2: Quantum Kalman Filter Mean, Covariance, and Riccati Equations -/

variable {ι κ μ : Type*}
/-- Top-half output block matrix $\mathbb{C}_1 = [I_\kappa \ \ 0_\kappa]\mathbb{C}$. -/
def kalmanC1 (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ) : Matrix κ (ι ⊕ ι) ℝ :=
  Matrix.of fun k j ↦ C (Sum.inl k) j
/-- Left-half scaled input block matrix $M = \frac{1}{\sqrt{2}}\mathbb{B}[I_\kappa; 0_\kappa]$. -/
noncomputable def kalmanM (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) : Matrix (ι ⊕ ι) κ ℝ :=
  (1 / Real.sqrt 2) • Matrix.of fun i k ↦ B i (Sum.inl k)
@[simp, grind =] theorem kalmanC1_apply (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ) (k : κ) (j : ι ⊕ ι) :
    kalmanC1 C k j = C (Sum.inl k) j := rfl
@[simp, grind =] theorem kalmanM_apply (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) (i : ι ⊕ ι) (k : κ) :
    kalmanM B i k = (1 / Real.sqrt 2) * B i (Sum.inl k) := rfl
section KalmanDefs
variable [Fintype ι]
/-- Repaired Kalman gain $\sqrt{2}\,V\mathbb{C}_1^\top + M$ for unit-variance $d\tilde{\nu}$. -/
noncomputable def kalmanGain (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ)
    (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) : Matrix (ι ⊕ ι) κ ℝ :=
  Real.sqrt 2 • (V * (kalmanC1 C)ᵀ) + kalmanM B
theorem kalmanGain_def (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ)
    (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) :
    kalmanGain V C B = Real.sqrt 2 • (V * (kalmanC1 C)ᵀ) + kalmanM B := rfl
/-- Quadrature-innovation gain scaling $2\,V\mathbb{C}_1^\top + \sqrt{2}\,M$. -/
theorem sqrt_two_smul_kalmanGain (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ)
    (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) :
    Real.sqrt 2 • kalmanGain V C B = (2 : ℝ) • (V * (kalmanC1 C)ᵀ) + Real.sqrt 2 • kalmanM B := by
  rw [kalmanGain, smul_add, smul_smul, Real.mul_self_sqrt (by norm_num)]
variable [Fintype κ]
/-- Repaired quantum Kalman filter differential Riccati right-hand side. -/
noncomputable def kalmanRiccatiRHS (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ)
    (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  A * V + V * Aᵀ + (1 / 2 : ℝ) • (B * Bᵀ) - kalmanGain V C B * (kalmanGain V C B)ᵀ
theorem kalmanRiccatiRHS_def (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ)
    (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    kalmanRiccatiRHS A B C V = A * V + V * Aᵀ + (1 / 2 : ℝ) • (B * Bᵀ) -
      kalmanGain V C B * (kalmanGain V C B)ᵀ := rfl
/-- Unscaled Riccati right-hand side omitting the $\sqrt{2}$ output quadrature factor. -/
noncomputable def paperKalmanRiccatiRHS (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := A * V + V * Aᵀ + (1 / 2 : ℝ) • (B * Bᵀ) -
  (V * (kalmanC1 C)ᵀ + kalmanM B) * (V * (kalmanC1 C)ᵀ + kalmanM B)ᵀ
theorem paperKalmanRiccatiRHS_def (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    paperKalmanRiccatiRHS A B C V = A * V + V * Aᵀ + (1 / 2 : ℝ) • (B * Bᵀ) -
      (V * (kalmanC1 C)ᵀ + kalmanM B) * (V * (kalmanC1 C)ᵀ + kalmanM B)ᵀ := rfl
end KalmanDefs

section KalmanMeanFilter
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
/-- Conditional mean Kalman filter drift $\mathbb{A}\pi_t(\mathbf{x}) + \mathbb{E}u$
(`eq:filter_mean`). -/
noncomputable def kalmanFilterMeanDrift (P : BosonicSLH ι κ μ) (u : μ ⊕ μ → ℂ)
    (mean : ι ⊕ ι → ℂ) : ι ⊕ ι → ℂ :=
  quadA P *ᵥ mean + quadE P *ᵥ u
theorem kalmanFilterMeanDrift_def (P : BosonicSLH ι κ μ) (u : μ ⊕ μ → ℂ)
    (mean : ι ⊕ ι → ℂ) :
    kalmanFilterMeanDrift P u mean = quadA P *ᵥ mean + quadE P *ᵥ u := rfl
/-- Repaired quantum Kalman filter gain matrix $\sqrt{2}\,V\mathbb{C}_1^\top + M$ for a
`BosonicSLH` system (`eq:filter_mean`). -/
noncomputable def kalmanFilterMeanGain (P : BosonicSLH ι κ μ)
    (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) κ ℝ :=
  kalmanGain V ((quadC P).map Complex.re) ((quadB P).map Complex.re)
theorem kalmanFilterMeanGain_def (P : BosonicSLH ι κ μ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    kalmanFilterMeanGain P V =
      kalmanGain V ((quadC P).map Complex.re) ((quadB P).map Complex.re) := rfl
/-- Time-dependent quantum Kalman filter conditional mean increment (`eq:filter_mean`) driven by
unit-variance innovation $d\tilde{\nu}$. -/
noncomputable def kalmanFilterMeanDiff (P : BosonicSLH ι κ μ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (mean : ι ⊕ ι → ℂ) (u : μ ⊕ μ → ℂ) (dt : ℝ) (dν : κ → ℝ) : ι ⊕ ι → ℂ :=
  (dt : ℂ) • kalmanFilterMeanDrift P u mean +
    (kalmanFilterMeanGain P V).map Complex.ofReal *ᵥ (fun k ↦ (dν k : ℂ))
theorem kalmanFilterMeanDiff_def (P : BosonicSLH ι κ μ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (mean : ι ⊕ ι → ℂ) (u : μ ⊕ μ → ℂ) (dt : ℝ) (dν : κ → ℝ) :
    kalmanFilterMeanDiff P V mean u dt dν = (dt : ℂ) • kalmanFilterMeanDrift P u mean +
      (kalmanFilterMeanGain P V).map Complex.ofReal *ᵥ (fun k ↦ (dν k : ℂ)) := rfl
/-- Rewriting `kalmanFilterMeanDiff` against the quadrature innovation $d\nu_q =
d\tilde{\nu}/\sqrt{2}$, showing the gain $(2\,V\mathbb{C}_1^\top + \sqrt{2}\,M)$. -/
theorem kalmanFilterMeanDiff_quadInnovation (P : BosonicSLH ι κ μ)
    (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (mean : ι ⊕ ι → ℂ) (u : μ ⊕ μ → ℂ) (dt : ℝ)
    (dνq : κ → ℝ) :
    kalmanFilterMeanDiff P V mean u dt (fun k ↦ Real.sqrt 2 * dνq k) =
      (dt : ℂ) • kalmanFilterMeanDrift P u mean +
        (((2 : ℝ) • (V * (kalmanC1 ((quadC P).map Complex.re))ᵀ) +
          Real.sqrt 2 • kalmanM ((quadB P).map Complex.re)).map Complex.ofReal) *ᵥ
          (fun k ↦ (dνq k : ℂ)) := by
  rw [kalmanFilterMeanDiff, kalmanFilterMeanGain, ← sqrt_two_smul_kalmanGain]
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- At zero innovation ($d\tilde{\nu} = 0$), `kalmanFilterMeanDiff` reduces to the deterministic
drift $(\mathbb{A}\pi_t(\mathbf{x}) + \mathbb{E}u)\,dt$. -/
theorem kalmanFilterMeanDiff_zero_innov (P : BosonicSLH ι κ μ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (mean : ι ⊕ ι → ℂ) (u : μ ⊕ μ → ℂ) (dt : ℝ) :
    kalmanFilterMeanDiff P V mean u dt 0 = (dt : ℂ) • kalmanFilterMeanDrift P u mean := by
  simp [kalmanFilterMeanDiff, show (fun _ : κ ↦ (0 : ℂ)) = 0 from rfl]
end KalmanMeanFilter

section QuadratureSystemIdentities
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
private lemma ofReal_re_of_conjMat {m n : Type*} {M : Matrix m n ℂ} (hM : conjMat M = M)
    (i : m) (j : n) : ((M i j).re : ℂ) = M i j := by
  have hij : star (M i j) = M i j := by simpa using congr_fun (congr_fun hM i) j
  have him : (M i j).im = 0 := by have h := congrArg Complex.im hij; simp at h; linarith
  apply Complex.ext <;> simp [him]
private lemma conjTranspose_quadratureUnitary_jSymp_mul :
    (quadratureUnitary κ)ᴴ * jSymp κ * quadratureUnitary κ = -Complex.I • jDiag κ := by
  rw [← conjTranspose_jSymp_quadratureUnitary]; simp [smul_smul]
variable (P : BosonicSLH ι κ μ)
private lemma conjMat_quadC : conjMat (quadC P) = quadC P :=
  (isDoubledUp_iff_conjMat_quadrature (sysC P)).mp (isDoubledUp_sysC P)
private lemma conjMat_quadB : conjMat (quadB P) = quadB P :=
  (isDoubledUp_iff_conjMat_quadrature (sysB P)).mp (isDoubledUp_sysB P)
private lemma conjMat_quadA : conjMat (quadA P) = quadA P :=
  (isDoubledUp_iff_conjMat_quadrature (sysA P)).mp (isDoubledUp_sysA P)
private lemma quadH_transpose : (quadH P)ᵀ = quadH P := by
  have hc : conjMat (quadH P) = quadH P :=
    (isDoubledUp_iff_conjMat_quadrature (omegaMat P)).mp (isDoubledUp_omegaMat P)
  have hh : (quadH P)ᴴ = quadH P := by
    change (quadratureUnitary ι * omegaMat P * (quadratureUnitary ι)ᴴ)ᴴ =
      quadratureUnitary ι * omegaMat P * (quadratureUnitary ι)ᴴ
    simp [conjTranspose_mul, (omegaMat_isHermitian P).eq, Matrix.mul_assoc]
  rw [← conjMat_conjTranspose, hh, hc]
private lemma conjTranspose_quadC_eq :
    (quadC P)ᴴ = fromCols (quadLambda P)ᴴ (quadLambda P)ᵀ * (quadratureUnitary κ)ᴴ := by
  rw [quadC_eq_quadratureUnitary_mul_fromRows_quadLambda, conjTranspose_mul]
  congr 1; ext i (k | k) <;> simp [conjTranspose_apply, conjMat_apply]
/-- Exact relation $\mathbb{C}_1 = \frac{1}{\sqrt{2}}(\Lambda + \Lambda^\#)$. -/
theorem map_ofReal_kalmanC1_quadC :
    (kalmanC1 ((quadC P).map Complex.re)).map Complex.ofReal =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (quadLambda P + conjMat (quadLambda P)) := by
  ext k j; simp only [Matrix.map_apply, kalmanC1_apply, ofReal_re_of_conjMat (conjMat_quadC P)]
  rw [quadC_eq_quadratureUnitary_mul_fromRows_quadLambda, quadratureUnitary_def]
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]; ring
/-- Transpose relation $\Lambda^\top + \Lambda^\dagger = \sqrt{2}\,\mathbb{C}_1^\top$. -/
theorem quadLambda_transpose_add_conjTranspose : (quadLambda P)ᵀ + (quadLambda P)ᴴ =
    ((Real.sqrt 2 : ℝ) : ℂ) • ((kalmanC1 ((quadC P).map Complex.re))ᵀ).map Complex.ofReal := by
  ext i k; have h := congr_fun (congr_fun (map_ofReal_kalmanC1_quadC P) k) i
  have hc : ((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  simpa [conjMat_apply, conjTranspose_apply, smul_add, ← mul_assoc, hc] using
    congrArg (((Real.sqrt 2 : ℝ) : ℂ) * ·) h.symm
/-- Block decomposition of $\mathbb{B} V_\kappa$ when $S = I_\kappa$. -/
theorem quadB_mul_quadratureUnitary (hS : P.S = 1) :
    quadB P * quadratureUnitary κ = fromCols (-Complex.I • (jSymp ι * (quadLambda P)ᴴ))
        (Complex.I • (jSymp ι * (quadLambda P)ᵀ)) := by
  have hD : quadD P = 1 := by
    change quadratureUnitary κ * sysD P * (quadratureUnitary κ)ᴴ = 1
    rw [sysD_def, hS, doubledUp_one, Matrix.mul_one, quadratureUnitary_mul_conjTranspose]
  calc quadB P * quadratureUnitary κ
    _ = jSymp ι * fromCols (quadLambda P)ᴴ (quadLambda P)ᵀ *
          ((quadratureUnitary κ)ᴴ * jSymp κ * quadratureUnitary κ) := by
      rw [quadB_eq, hD, Matrix.mul_one, sharpAdjoint_def, conjTranspose_quadC_eq]
      simp only [Matrix.mul_assoc, Matrix.neg_mul, neg_neg]
    _ = _ := by
      rw [conjTranspose_quadratureUnitary_jSymp_mul]; ext i (k | k) <;>
        simp [jDiag_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;> ring
/-- Identity $M = \frac{\imath}{2}\mathbb{J}_\iota(\Lambda^\top - \Lambda^\dagger)$ for $S = 1$. -/
theorem map_ofReal_kalmanM_quadB (hS : P.S = 1) :
    (kalmanM ((quadB P).map Complex.re)).map Complex.ofReal =
      (Complex.I / 2) • (jSymp ι * ((quadLambda P)ᵀ - (quadLambda P)ᴴ)) := by
  have hB : quadB P = fromCols (-Complex.I • (jSymp ι * (quadLambda P)ᴴ))
      (Complex.I • (jSymp ι * (quadLambda P)ᵀ)) * (quadratureUnitary κ)ᴴ := by
    rw [← quadB_mul_quadratureUnitary P hS, Matrix.mul_assoc,
      quadratureUnitary_mul_conjTranspose, Matrix.mul_one]
  ext i k; simp only [Matrix.map_apply, kalmanM_apply, Complex.ofReal_mul,
    ofReal_re_of_conjMat (conjMat_quadB P)]
  rw [hB, quadratureUnitary_conjTranspose, Matrix.mul_smul]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    fromCols_apply_inl, fromCols_apply_inr, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.mul_sub, smul_eq_mul, ← mul_assoc, inv_sqrt_two_sq_complex]; push_cast; ring
/-- Decomposition of $\mathbb{B}\mathbb{B}^\top$ in terms of $\Lambda$ when $S = I_\kappa$. -/
theorem quadB_mul_transpose_quadB (hS : P.S = 1) :
    quadB P * (quadB P)ᵀ = jSymp ι * (quadLambda P)ᴴ * quadLambda P * (jSymp ι)ᵀ +
      jSymp ι * (quadLambda P)ᵀ * conjMat (quadLambda P) * (jSymp ι)ᵀ := by
  have hBtr : (quadB P)ᵀ = (quadB P)ᴴ := by rw [← conjMat_transpose_eq_conjTranspose, conjMat_quadB]
  rw [hBtr, show quadB P * (quadB P)ᴴ =
      (quadB P * quadratureUnitary κ) * (quadB P * quadratureUnitary κ)ᴴ by
        simp [conjTranspose_mul, Matrix.mul_assoc], quadB_mul_quadratureUnitary P hS]
  let L₁ := -Complex.I • (jSymp ι * (quadLambda P)ᴴ)
  let L₂ := Complex.I • (jSymp ι * (quadLambda P)ᵀ)
  have hΛ : ((quadLambda P)ᵀ)ᴴ = conjMat (quadLambda P) := by ext k i; simp [conjMat_apply]
  rw [show (fromCols L₁ L₂)ᴴ = fromRows L₁ᴴ L₂ᴴ by ext (k | k) i <;> rfl, fromCols_mul_fromRows]
  simp [L₁, L₂, conjTranspose_smul, conjTranspose_mul, hΛ, jSymp_conjTranspose, jSymp_transpose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
/-- Symplectic quadratic product $\mathbb{C}^\sharp \mathbb{C}$ in terms of $\Lambda$. -/
theorem sharpAdjoint_quadC_mul_quadC : sharpAdjoint (quadC P) * quadC P = Complex.I •
    (jSymp ι * ((quadLambda P)ᴴ * quadLambda P - (quadLambda P)ᵀ * conjMat (quadLambda P))) := by
  let Λ := quadLambda P
  have hmid : fromCols Λᴴ Λᵀ * jDiag κ = fromCols Λᴴ (-Λᵀ) := by
    ext i (k | k) <;> simp [jDiag_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  calc sharpAdjoint (quadC P) * quadC P
    _ = -jSymp ι * (fromCols Λᴴ Λᵀ * ((quadratureUnitary κ)ᴴ * jSymp κ * quadratureUnitary κ) *
          fromRows Λ (conjMat Λ)) := by
      rw [sharpAdjoint_def, conjTranspose_quadC_eq,
        quadC_eq_quadratureUnitary_mul_fromRows_quadLambda]; simp only [Λ, Matrix.mul_assoc]
    _ = _ := by
      rw [conjTranspose_quadratureUnitary_jSymp_mul, Matrix.mul_smul, Matrix.smul_mul, hmid,
        fromCols_mul_fromRows]; ext i j; simp [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_sub]; ring
end QuadratureSystemIdentities

section CondCovBasic
variable {A : Type*} [Ring A] [Algebra ℂ A]
/-- Symmetrized conditional covariance matrix. -/
noncomputable def condCovMat (π : A →ₗ[ℂ] ℂ) (x : ι ⊕ ι → A) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.of fun i j ↦ (1 / 2 : ℂ) * π ((x i - π (x i) • (1 : A)) * (x j - π (x j) • (1 : A)) +
    (x j - π (x j) • (1 : A)) * (x i - π (x i) • (1 : A)))
@[simp, grind =] theorem condCovMat_transpose (π : A →ₗ[ℂ] ℂ) (x : ι ⊕ ι → A) :
    (condCovMat π x)ᵀ = condCovMat π x := by ext i j; simp [condCovMat, add_comm]
/-- Symmetrized covariance decomposition via second moments and canonical commutators. -/
theorem condCovMat_eq_secondMoment_sub [DecidableEq ι] {π : A →ₗ[ℂ] ℂ} (hπ : π 1 = 1)
    {x : ι ⊕ ι → A} (hx_ccr : ∀ i j, x i * x j - x j * x i = (Complex.I * jSymp ι i j) • (1 : A)) :
    condCovMat π x = Matrix.of (fun i j ↦ π (x i * x j)) - (Complex.I / 2) • jSymp ι -
      Matrix.of (fun i j ↦ π (x i) * π (x j)) := by
  ext i j; have hexp (a b : ι ⊕ ι) : π ((x a - π (x a) • (1 : A)) * (x b - π (x b) • (1 : A))) =
      π (x a * x b) - π (x a) * π (x b) := by
    rw [show (x a - π (x a) • (1 : A)) * (x b - π (x b) • (1 : A)) =
        x a * x b - π (x b) • x a - π (x a) • x b + (π (x a) * π (x b)) • (1 : A) by
      simp only [sub_mul, mul_sub, smul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        one_mul, mul_one]; rw [smul_smul, mul_comm (π (x b)) (π (x a))]; abel]
    simp [map_sub, map_smul, hπ]; ring
  simp only [condCovMat, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add,
    hexp i j, hexp j i, show x j * x i = x i * x j - (Complex.I * jSymp ι i j) • (1 : A) from
      eq_sub_iff_add_eq.mpr (by rw [← hx_ccr i j]; abel), map_sub, map_smul, hπ, mul_one]; ring
/-- Unsymmetrized estimation-error second-moment matrix $\pi((x - \pi(x))(x - \pi(x))^\top)$. -/
noncomputable def errorCovUnordered (π : A →ₗ[ℂ] ℂ) (x : ι ⊕ ι → A) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.of fun i j ↦ π ((x i - π (x i) • (1 : A)) * (x j - π (x j) • (1 : A)))
/-- Equivalence of `condCovMat` (`eq:condi_cov_V`) with symmetrizing `errorCovUnordered`. -/
theorem condCovMat_eq_symmetrized (π : A →ₗ[ℂ] ℂ) (x : ι ⊕ ι → A) :
    condCovMat π x = (1 / 2 : ℂ) • (errorCovUnordered π x + (errorCovUnordered π x)ᵀ) := by
  ext i j; simp [condCovMat, errorCovUnordered, map_add]
/-- For any $\ast$-preserving state $\pi$ and self-adjoint quadrature operators $x_i^\ast = x_i$,
the symmetrized conditional covariance `condCovMat π x` is entrywise real. -/
theorem condCovMat_eq_map_ofReal_re [StarRing A] [StarModule ℂ A] {π : A →ₗ[ℂ] ℂ}
    (hπ_star : ∀ a, π (star a) = star (π a)) {x : ι ⊕ ι → A} (hx_star : ∀ i, star (x i) = x i) :
    ((condCovMat π x).map Complex.re).map Complex.ofReal = condCovMat π x := by
  have hx_pi : ∀ i, star (π (x i)) = π (x i) := fun i ↦ by rw [← hπ_star, hx_star i]
  have hdev : ∀ i, star (x i - π (x i) • (1 : A)) = x i - π (x i) • (1 : A) := fun i ↦ by
    simp [star_sub, star_smul, hx_star i, hx_pi i]
  ext i j
  have hreal : star (condCovMat π x i j) = condCovMat π x i j := by
    have hstar : star ((x i - π (x i) • (1 : A)) * (x j - π (x j) • (1 : A)) +
        (x j - π (x j) • (1 : A)) * (x i - π (x i) • (1 : A))) =
        (x i - π (x i) • (1 : A)) * (x j - π (x j) • (1 : A)) +
        (x j - π (x j) • (1 : A)) * (x i - π (x i) • (1 : A)) := by
      simp [star_add, star_mul, hdev, add_comm]
    simp only [condCovMat, Matrix.of_apply, star_mul, show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp,
      ← hπ_star, hstar, mul_comm]
  have him : (condCovMat π x i j).im = 0 := by
    have h := congrArg Complex.im hreal
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  exact Complex.ext rfl him.symm
/-- Real-part matrix `(condCovMat π x).map Complex.re` is symmetric (`eq:condi_cov_V`). -/
theorem condCovMat_re_isSymm (π : A →ₗ[ℂ] ℂ) (x : ι ⊕ ι → A) :
    ((condCovMat π x).map Complex.re).IsSymm := by
  ext i j; simp [condCovMat, add_comm]
end CondCovBasic

section QuadratureKalmanDerivation
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
omit [StarRing A] [StarModule ℂ A] in
private lemma comm_quadrature_sum_smul {x : ι ⊕ ι → A}
    (hx_ccr : ∀ i j, x i * x j - x j * x i = (Complex.I * jSymp ι i j) • (1 : A))
    (c : ι ⊕ ι → ℂ) (i : ι ⊕ ι) : x i * (∑ j, c j • x j) - (∑ j, c j • x j) * x i =
      (Complex.I * ∑ j, jSymp ι i j * c j) • (1 : A) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, hx_ccr i j, smul_smul]
    congr 1; ring
variable (P : BosonicSLH ι κ μ)
/-- Linear quadrature coupling operator $L_k = \sum_j \Lambda_{kj} x_j$. -/
noncomputable def quadCouplingOp (x : ι ⊕ ι → A) (k : κ) : A := ∑ j, quadLambda P k j • x j
/-- Quadratic-plus-drive Hamiltonian operator in quadrature coordinates. -/
noncomputable def quadHamiltonianOp (x : ι ⊕ ι → A) (u : μ ⊕ μ → ℂ) : A :=
  (1 / 2 : ℂ) • quadForm x (quadH P) x + (∑ j, ∑ l, (quadK P j l * u l) • x j) +
    ∑ l, ∑ j, ((quadK P)ᴴ l j * u l) • x j
/-- Abstract Heisenberg Lindblad generator for quadrature operators in `A`. -/
noncomputable def quadLindbladHeisenberg (x : ι ⊕ ι → A) (u : μ ⊕ μ → ℂ) (X : A) : A :=
  -Complex.I • (X * quadHamiltonianOp P x u - quadHamiltonianOp P x u * X) + (1 / 2 : ℂ) • ∑ k : κ,
    (star (quadCouplingOp P x k) * (X * quadCouplingOp P x k - quadCouplingOp P x k * X) +
      (star (quadCouplingOp P x k) * X - X * star (quadCouplingOp P x k)) * quadCouplingOp P x k)
private lemma star_quadCouplingOp_eq {x : ι ⊕ ι → A} (hx_star : ∀ j, star (x j) = x j) (k : κ) :
    star (quadCouplingOp P x k) = ∑ j : ι ⊕ ι, (quadLambda P)ᴴ j k • x j := by
  simp [quadCouplingOp, star_sum, star_smul, hx_star, conjTranspose_apply]
variable {x : ι ⊕ ι → A} (hx_star : ∀ j, star (x j) = x j)
  (hx_ccr : ∀ i j, x i * x j - x j * x i = (Complex.I * jSymp ι i j) • (1 : A))
include hx_star hx_ccr
/-- Adjoint coupling commutation identity for $L_k^\ast x_i$. -/
theorem star_quadCouplingOp_mul_quadrature (k : κ) (i : ι ⊕ ι) :
    star (quadCouplingOp P x k) * x i = x i * star (quadCouplingOp P x k) -
      (Complex.I * (jSymp ι * (quadLambda P)ᴴ) i k) • (1 : A) := by
  have hc := comm_quadrature_sum_smul hx_ccr (fun j ↦ (quadLambda P)ᴴ j k) i
  rw [← star_quadCouplingOp_eq P hx_star k, ← Matrix.mul_apply] at hc
  exact eq_sub_iff_add_eq.mpr (by rw [← hc]; abel)
/-- Position- and momentum-block adjoint coupling commutation identities. -/
theorem star_quadCouplingOp_mul_inl_and_inr (k : κ) (r : ι) :
    (star (quadCouplingOp P x k) * x (Sum.inl r) = x (Sum.inl r) * star (quadCouplingOp P x k) -
      (Complex.I * (quadLambda P)ᴴ (Sum.inr r) k) • (1 : A)) ∧
    star (quadCouplingOp P x k) * x (Sum.inr r) = x (Sum.inr r) * star (quadCouplingOp P x k) +
      (Complex.I * (quadLambda P)ᴴ (Sum.inl r) k) • (1 : A) := by
  refine ⟨by rw [star_quadCouplingOp_mul_quadrature P hx_star hx_ccr]; congr 2
             simp [jSymp_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply], ?_⟩
  rw [star_quadCouplingOp_mul_quadrature P hx_star hx_ccr,
    show (jSymp ι * (quadLambda P)ᴴ) (Sum.inr r) k = -(quadLambda P)ᴴ (Sum.inl r) k by
      simp [jSymp_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply],
    mul_neg, neg_smul, sub_neg_eq_add]
/-- Operator-level Heisenberg Lindblad drift $(\mathbb{A}\mathbf{x})_i + (\mathbb{E}u)_i$. -/
theorem quadrature_lindblad_drift_eq (u : μ ⊕ μ → ℂ) (i : ι ⊕ ι) :
    quadLindbladHeisenberg P x u (x i) =
      (∑ j : ι ⊕ ι, quadA P i j • x j) + ∑ l : μ ⊕ μ, (quadE P i l * u l) • (1 : A) := by
  dsimp only [quadLindbladHeisenberg]; let Λ := quadLambda P; let J := jSymp ι
  have hQ := commutator_quadForm_eq x x x (quadH P) (Complex.I • J) (Complex.I • J)
    hx_ccr hx_ccr i; rw [quadH_transpose] at hQ
  have hH_quad : -Complex.I • (x i * ((1 / 2 : ℂ) • quadForm x (quadH P) x) -
      ((1 / 2 : ℂ) • quadForm x (quadH P) x) * x i) = ∑ j, (J * quadH P) i j • x j := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, hQ, ← two_smul ℂ, smul_smul,
      smul_smul, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_smul]; congr 1
    linear_combination -((J * quadH P) i j) * Complex.I_sq
  have hlin (M : Matrix (ι ⊕ ι) (μ ⊕ μ) ℂ) :
      -Complex.I • (x i * (∑ j, ∑ l, (M j l * u l) • x j) -
        (∑ j, ∑ l, (M j l * u l) • x j) * x i) = ∑ l, ((J * M) i l * u l) • (1 : A) := by
    simp_rw [← Finset.sum_smul, comm_quadrature_sum_smul hx_ccr, smul_smul]
    rw [show -Complex.I * (Complex.I * ∑ j, J i j * ∑ l, M j l * u l) = ∑ l, (J * M) i l * u l by
      simp_rw [Finset.mul_sum, ← mul_assoc, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      linear_combination -(J i j * M j l * u l) * Complex.I_sq, Finset.sum_smul]
  have hH_all : -Complex.I • (x i * quadHamiltonianOp P x u - quadHamiltonianOp P x u * x i) =
      (∑ j, (J * quadH P) i j • x j) + ∑ l, (quadE P i l * u l) • (1 : A) := by
    rw [quadHamiltonianOp, show (∑ l, ∑ j, ((quadK P)ᴴ l j * u l) • x j) =
      ∑ j, ∑ l, (conjMat (quadK P) j l * u l) • x j from Finset.sum_comm,
      show ∀ a b c : A, x i * (a + b + c) - (a + b + c) * x i =
        (x i * a - a * x i) + (x i * b - b * x i) + (x i * c - c * x i) by intros; noncomm_ring,
      smul_add, smul_add, hH_quad, hlin (quadK P), hlin (conjMat (quadK P)), add_assoc,
      ← Finset.sum_add_distrib, quadE_eq, Matrix.mul_add]
    exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by rw [← add_smul, Matrix.add_apply, add_mul])
  have hterm (k : κ) :
      star (quadCouplingOp P x k) * (x i * quadCouplingOp P x k - quadCouplingOp P x k * x i) +
        (star (quadCouplingOp P x k) * x i - x i * star (quadCouplingOp P x k)) *
          quadCouplingOp P x k =
      ∑ j, (Complex.I * ((J * Λᵀ) i k * conjMat Λ k j - (J * Λᴴ) i k * Λ k j)) • x j := by
    rw [show x i * quadCouplingOp P x k - quadCouplingOp P x k * x i =
        (Complex.I * (J * Λᵀ) i k) • (1 : A) by
          simpa [quadCouplingOp, Matrix.mul_apply, J, Λ] using
            comm_quadrature_sum_smul hx_ccr (fun r ↦ Λ k r) i,
      show star (quadCouplingOp P x k) * x i - x i * star (quadCouplingOp P x k) =
        (-(Complex.I * (J * Λᴴ) i k)) • (1 : A) by
          rw [star_quadCouplingOp_mul_quadrature P hx_star hx_ccr k i, neg_smul]; abel,
      Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul,
      show star (quadCouplingOp P x k) = ∑ j, conjMat Λ k j • x j by
        simp [quadCouplingOp, star_sum, star_smul, hx_star, Λ],
      quadCouplingOp, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
  have hdiss : (1 / 2 : ℂ) • ∑ k : κ, ∑ j,
        (Complex.I * ((J * Λᵀ) i k * conjMat Λ k j - (J * Λᴴ) i k * Λ k j)) • x j =
      ∑ j, (-((1 / 2 : ℂ) • (sharpAdjoint (quadC P) * quadC P)) i j) • x j := by
    rw [Finset.sum_comm, Finset.smul_sum, sharpAdjoint_quadC_mul_quadC]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_smul, smul_smul]; congr 1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.sub_apply,
      Matrix.mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib, J, Λ]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hterm]; rw [hH_all, hdiss, add_right_comm, ← Finset.sum_add_distrib, quadA_eq]
  exact congrArg₂ _ (Finset.sum_congr rfl fun j _ ↦ by
    rw [← add_smul, Matrix.sub_apply, sub_eq_add_neg]) rfl
/-- Conditional expectation form of the quadrature Heisenberg Lindblad drift. -/
theorem expectation_quadrature_lindblad_drift_eq (u : μ ⊕ μ → ℂ) {π : A →ₗ[ℂ] ℂ} (hπ : π 1 = 1)
    (i : ι ⊕ ι) : π (quadLindbladHeisenberg P x u (x i)) =
      (quadA P *ᵥ fun j ↦ π (x j)) i + (quadE P *ᵥ u) i := by
  rw [quadrature_lindblad_drift_eq P hx_star hx_ccr u i, map_add, map_sum, map_sum]
  simp [mulVec, dotProduct, map_smul, hπ]
/-- Belavkin innovation gain matrix in terms of `quadLambda`. -/
theorem belavkin_quadrature_gain_eq_lambda {π : A →ₗ[ℂ] ℂ} (hπ : π 1 = 1) :
    Matrix.of (fun i k ↦ π (x i * quadCouplingOp P x k + star (quadCouplingOp P x k) * x i) -
        π (quadCouplingOp P x k + star (quadCouplingOp P x k)) * π (x i)) =
      condCovMat π x * ((quadLambda P)ᵀ + (quadLambda P)ᴴ) +
        (Complex.I / 2) • (jSymp ι * ((quadLambda P)ᵀ - (quadLambda P)ᴴ)) := by
  let Λ := quadLambda P; rw [condCovMat_eq_secondMoment_sub hπ hx_ccr]; ext i k
  have h12 : π (x i * quadCouplingOp P x k + star (quadCouplingOp P x k) * x i) =
      (Matrix.of (fun a j ↦ π (x a * x j)) * (Λᵀ + Λᴴ)) i k - Complex.I * (jSymp ι * Λᴴ) i k := by
    rw [map_add, show π (x i * quadCouplingOp P x k) = ∑ j, π (x i * x j) * Λᵀ j k by
        rw [quadCouplingOp, Finset.mul_sum, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Algebra.mul_smul_comm, map_smul]; simp [Matrix.transpose_apply, mul_comm, Λ],
      star_quadCouplingOp_mul_quadrature P hx_star hx_ccr k i, map_sub, map_smul, hπ, smul_eq_mul,
      mul_one, star_quadCouplingOp_eq P hx_star k, Finset.mul_sum, map_sum,
      show ∑ j, π (x i * (Λᴴ j k • x j)) = ∑ j, π (x i * x j) * Λᴴ j k from
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, mul_comm]]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, mul_add,
      Finset.sum_add_distrib]; ring
  have hsec : π (quadCouplingOp P x k + star (quadCouplingOp P x k)) * π (x i) =
      (Matrix.of (fun a j ↦ π (x a) * π (x j)) * (Λᵀ + Λᴴ)) i k := by
    rw [map_add, star_quadCouplingOp_eq P hx_star k, quadCouplingOp, map_sum, map_sum,
      ← Finset.sum_add_distrib, Finset.sum_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, Matrix.transpose_apply, Λ]; ring
  simp only [Matrix.of_apply, h12, hsec, Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_add, Matrix.mul_sub, smul_eq_mul, Λ]; ring
/-- Repaired Belavkin Kalman gain $\sqrt{2}\,V_t \mathbb{C}_1^\top + M$ when $S = I_\kappa$. -/
theorem belavkin_quadrature_gain_eq_kalmanC1_kalmanM (hS : P.S = 1) {π : A →ₗ[ℂ] ℂ} (hπ : π 1 = 1) :
    Matrix.of (fun i k ↦ π (x i * quadCouplingOp P x k + star (quadCouplingOp P x k) * x i) -
        π (quadCouplingOp P x k + star (quadCouplingOp P x k)) * π (x i)) =
      ((Real.sqrt 2 : ℝ) : ℂ) •
          (condCovMat π x * ((kalmanC1 ((quadC P).map Complex.re))ᵀ).map Complex.ofReal) +
        (kalmanM ((quadB P).map Complex.re)).map Complex.ofReal := by
  rw [belavkin_quadrature_gain_eq_lambda P hx_star hx_ccr hπ,
    quadLambda_transpose_add_conjTranspose P, map_ofReal_kalmanM_quadB P hS, Matrix.mul_smul]
/-- Time-dependent Belavkin Kalman gain identity `dec19-14`/`dec19-17` evaluated along a trajectory
of conditional expectation functionals $\pi_t$ with real covariance matrix $V_t$. -/
theorem belavkin_quadrature_gain_eq_kalmanFilterMeanGain_time (hS : P.S = 1)
    (π : ℝ → A →ₗ[ℂ] ℂ) (hπ : ∀ t : ℝ, π t 1 = 1) (V : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (hV : ∀ t : ℝ, (V t).map Complex.ofReal = condCovMat (π t) x) (t : ℝ) :
    Matrix.of (fun i k ↦ π t (x i * quadCouplingOp P x k + star (quadCouplingOp P x k) * x i) -
        π t (quadCouplingOp P x k + star (quadCouplingOp P x k)) * π t (x i)) =
      (kalmanFilterMeanGain P (V t)).map Complex.ofReal := by
  rw [belavkin_quadrature_gain_eq_kalmanC1_kalmanM P hx_star hx_ccr hS (hπ t), ← hV t]
  ext i k
  simp [kalmanFilterMeanGain, kalmanGain, Matrix.mul_apply]; ring
/-- Quantum Kalman filter conditional mean differential `eq:filter_mean` derived from the
Belavkin quantum filtering equation `dec19_1` for any `BosonicSLH` system with $S = I_\kappa$. -/
theorem belavkinFilterDiff_quadrature_eq_kalmanFilterMeanDiff (hS : P.S = 1)
    (π : ℝ → A →ₗ[ℂ] ℂ) (hπ : ∀ t : ℝ, π t 1 = 1) (V : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (hV : ∀ t : ℝ, (V t).map Complex.ofReal = condCovMat (π t) x) (u : ℝ → μ ⊕ μ → ℂ)
    (t dt : ℝ) (dν : κ → ℝ) (i : ι ⊕ ι) :
    (dt : ℂ) * π t (quadLindbladHeisenberg P x (u t) (x i)) +
      ∑ k : κ, (dν k : ℂ) * (π t (x i * quadCouplingOp P x k + star (quadCouplingOp P x k) * x i) -
        π t (quadCouplingOp P x k + star (quadCouplingOp P x k)) * π t (x i)) =
      kalmanFilterMeanDiff P (V t) (fun j ↦ π t (x j)) (u t) dt dν i := by
  have hgain :=
    belavkin_quadrature_gain_eq_kalmanFilterMeanGain_time P hx_star hx_ccr hS π hπ V hV t
  rw [expectation_quadrature_lindblad_drift_eq P hx_star hx_ccr (u t) (hπ t) i,
    kalmanFilterMeanDiff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, kalmanFilterMeanDrift,
    Matrix.mulVec]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congr_fun (congr_fun hgain i) k
  simp only [Matrix.of_apply] at hk
  rw [hk, mul_comm]
end QuadratureKalmanDerivation

section ItoCovarianceAndRiccati
variable {A : Type*} [Ring A] [Algebra ℂ A]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
/-- Stacked input quadrature Quantum Itô increment vector $d\mathcal{U}$. -/
noncomputable def itoInputQuadVec (r : κ ⊕ κ) : QuantumItoElem A κ :=
  Sum.elim itoChannelDQ itoChannelDP r
variable (P : BosonicSLH ι κ μ)
/-- System state input noise Quantum Itô increment $(\mathbb{B}\,d\mathcal{U})_i$. -/
noncomputable def itoSysNoise (i : ι ⊕ ι) : QuantumItoElem A κ :=
  ∑ r : κ ⊕ κ, quadB P i r • (itoInputQuadVec r : QuantumItoElem A κ)
private lemma itoSysNoise_eq_db_dbstar (hS : P.S = 1) (i : ι ⊕ ι) :
    (itoSysNoise P i : QuantumItoElem A κ) = ∑ m : κ,
      ((-Complex.I * (jSymp ι * (quadLambda P)ᴴ) i m) • (itoChannelDB m : QuantumItoElem A κ) +
        (Complex.I * (jSymp ι * (quadLambda P)ᵀ) i m) • itoChannelDBStar m) := by
  let el := (Sum.elim itoChannelDB itoChannelDBStar : κ ⊕ κ → QuantumItoElem A κ)
  have hu (r : κ ⊕ κ) : (itoInputQuadVec r : QuantumItoElem A κ) =
      ∑ s : κ ⊕ κ, quadratureUnitary κ r s • el s := by
    rcases r with j | j <;> simp [itoInputQuadVec, itoChannelDQ, itoChannelDP,
      quadratureUnitary_def, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg, smul_add, el]
  rw [itoSysNoise]; simp_rw [hu, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  rw [show (∑ s, ∑ r, (quadB P i r * quadratureUnitary κ r s) • el s) =
      ∑ s, (quadB P * quadratureUnitary κ) i s • el s from
    Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.sum_smul, Matrix.mul_apply],
    quadB_mul_quadratureUnitary P hS, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp [neg_mul, el]
/-- Quantum Itô cross-products and quadratic variation for $\mathbb{B}\,d\mathcal{U}$ ($S = 1$). -/
theorem itoSysNoise_products (hS : P.S = 1) (i j : ι ⊕ ι) (k : κ) :
    ((itoSysNoise P i : QuantumItoElem A κ) * itoHomodyneDY k =
      (-Complex.I * (jSymp ι * (quadLambda P)ᴴ) i k) • itoDt) ∧
    ((itoHomodyneDY k : QuantumItoElem A κ) * itoSysNoise P j =
      (Complex.I * (quadLambda P * (jSymp ι)ᵀ) k j) • itoDt) ∧
    (itoSysNoise P i : QuantumItoElem A κ) * itoSysNoise P j =
      ((jSymp ι * (quadLambda P)ᴴ * quadLambda P * (jSymp ι)ᵀ) i j) • itoDt := by
  have htr (m : κ) : (jSymp ι * (quadLambda P)ᵀ) j m = (quadLambda P * (jSymp ι)ᵀ) m j := by
    rw [← transpose_apply (jSymp ι * (quadLambda P)ᵀ) m j, transpose_mul, transpose_transpose]
  have hDY : (itoHomodyneDY k : QuantumItoElem A κ) =
      (1 : ℂ) • itoChannelDB k + (1 : ℂ) • itoChannelDBStar k := by simp [itoHomodyneDY]
  refine ⟨by rw [itoSysNoise_eq_db_dbstar P hS i, hDY, Finset.sum_mul]
             simp_rw [ito_linear_pair_mul]; simp,
    by rw [hDY, itoSysNoise_eq_db_dbstar P hS j, Finset.mul_sum]
       simp_rw [ito_linear_pair_mul]; simp [htr k], ?_⟩
  rw [itoSysNoise_eq_db_dbstar P hS i, itoSysNoise_eq_db_dbstar P hS j, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ito_linear_pair_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_smul]
  congr 1; rw [Matrix.mul_assoc (jSymp ι * (quadLambda P)ᴴ) (quadLambda P) (jSymp ι)ᵀ,
    Matrix.mul_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [htr m]
  linear_combination -((jSymp ι * (quadLambda P)ᴴ) i m *
    (quadLambda P * (jSymp ι)ᵀ) m j) * Complex.I_sq
/-- Unsymmetrized estimation-error second-moment derivative matrix for gain $K$. -/
noncomputable def errorSecondMomentDrift (K : Matrix (ι ⊕ ι) κ ℝ) (Se : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  let C₁ := (kalmanC1 ((quadC P).map Complex.re)).map Complex.ofReal; let Kc := K.map Complex.ofReal
  quadA P * Se - ((Real.sqrt 2 : ℝ) : ℂ) • (Kc * C₁ * Se) +
    Se * (quadA P)ᵀ - ((Real.sqrt 2 : ℝ) : ℂ) • (Se * C₁ᵀ * Kcᵀ) +
    jSymp ι * (quadLambda P)ᴴ * quadLambda P * (jSymp ι)ᵀ + Kc * Kcᵀ +
    Complex.I • (jSymp ι * (quadLambda P)ᴴ * Kcᵀ) - Complex.I • (Kc * quadLambda P * (jSymp ι)ᵀ)
/-- Symmetrizing `errorSecondMomentDrift` at `kalmanGain` yields `kalmanRiccatiRHS`. -/
theorem errorCov_symmetrized_drift_eq_kalmanRiccatiRHS (hS : P.S = 1)
    {V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hV : Vᵀ = V) {Se : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (hSe : (1 / 2 : ℂ) • (Se + Seᵀ) = V.map Complex.ofReal) :
    let Ar := (quadA P).map Complex.re; let Br := (quadB P).map Complex.re
    let Cr := (quadC P).map Complex.re; let K := kalmanGain V Cr Br
    (1 / 2 : ℂ) • (errorSecondMomentDrift P K Se + (errorSecondMomentDrift P K Se)ᵀ) =
      (kalmanRiccatiRHS Ar Br Cr V).map Complex.ofReal := by
  intro Ar Br Cr K; let C₁ := (kalmanC1 Cr).map Complex.ofReal; let Kc := K.map Complex.ofReal
  let Mc := (kalmanM Br).map Complex.ofReal; let Vc := V.map Complex.ofReal
  let Λ := quadLambda P; let J := jSymp ι
  have hVc_tr : Vcᵀ = Vc := by change (Vᵀ).map Complex.ofReal = V.map Complex.ofReal; rw [hV]
  have hKc : Kc = ((Real.sqrt 2 : ℝ) : ℂ) • (Vc * C₁ᵀ) + Mc := by
    ext; simp [Kc, K, kalmanGain, Vc, C₁, Mc, Matrix.mul_apply]; ring
  have hKc_tr : Kcᵀ = ((Real.sqrt 2 : ℝ) : ℂ) • (C₁ * Vc) + Mcᵀ := by
    simpa [transpose_add, transpose_smul, transpose_mul, hVc_tr] using congrArg transpose hKc
  have hcross₁ : (Complex.I / 2) • (J * (Λᴴ - Λᵀ) * Kcᵀ) = -(Mc * Kcᵀ) := by
    rw [show Λᴴ - Λᵀ = -(Λᵀ - Λᴴ) by abel, Matrix.mul_neg, Matrix.neg_mul, smul_neg,
      ← Matrix.smul_mul, ← map_ofReal_kalmanM_quadB P hS]
  have hcross₂ : (Complex.I / 2) • (Kc * (conjMat Λ - Λ) * Jᵀ) = -(Kc * Mcᵀ) := by
    simpa [transpose_smul, transpose_mul, Matrix.mul_assoc,
      show (Λᴴ - Λᵀ)ᵀ = conjMat Λ - Λ by ext; simp [conjMat_apply]] using congrArg transpose hcross₁
  have hL_sym (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : (1 / 2 : ℂ) • (X * Se + X * Seᵀ) = X * Vc := by
    rw [← Matrix.mul_add, ← Matrix.mul_smul, hSe]
  have hR_sym (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : (1 / 2 : ℂ) • (Se * X + Seᵀ * X) = Vc * X := by
    rw [← Matrix.add_mul, ← Matrix.smul_mul, hSe]
  have hL : ((Real.sqrt 2 : ℝ) : ℂ) • (Kc * C₁ * Vc) + Kc * Mcᵀ = Kc * Kcᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.mul_add, ← hKc_tr]
  have hR : ((Real.sqrt 2 : ℝ) : ℂ) • (Vc * C₁ᵀ * Kcᵀ) + Mc * Kcᵀ = Kc * Kcᵀ := by
    rw [← Matrix.smul_mul, ← Matrix.add_mul, ← hKc]
  have hRHS : (kalmanRiccatiRHS Ar Br Cr V).map Complex.ofReal =
      quadA P * Vc + Vc * (quadA P)ᵀ + (1 / 2 : ℂ) • (quadB P * (quadB P)ᵀ) - Kc * Kcᵀ := by
    ext i j; simp [kalmanRiccatiRHS, Matrix.mul_apply, Kc, Vc, Ar, Br,
      ofReal_re_of_conjMat (conjMat_quadA P), ofReal_re_of_conjMat (conjMat_quadB P)]; ring
  rw [hRHS, quadB_mul_transpose_quadB P hS]; dsimp only [errorSecondMomentDrift]
  simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, transpose_transpose,
    show Λᴴᵀ = conjMat Λ by ext; simp [conjMat_apply], Matrix.mul_assoc, Λ]
  ext i j; let ev {M N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (h : M = N) := congr_fun (congr_fun h i) j
  have hs₁ := ev (hL_sym (quadA P)); have hs₂ := ev (hR_sym (quadA P)ᵀ)
  have hs₃ := ev (hL_sym (Kc * C₁)); have hs₄ := ev (hR_sym (C₁ᵀ * Kcᵀ))
  have hc₁ := ev hcross₁; have hc₂ := ev hcross₂; have h₁ := ev hL; have h₂ := ev hR
  simp only [ev, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, smul_eq_mul, Λ, J]
    at hs₁ hs₂ hs₃ hs₄ hc₁ hc₂ h₁ h₂ ⊢
  linear_combination hs₁ + hs₂ - ((Real.sqrt 2 : ℝ) : ℂ) * hs₃ - ((Real.sqrt 2 : ℝ) : ℂ) * hs₄ +
    hc₁ + hc₂ - h₁ - h₂
end ItoCovarianceAndRiccati

section TimeDependentKalmanFilter

/-- Symmetry preservation of `kalmanRiccatiRHS` when $V^\top = V$. -/
theorem kalmanRiccatiRHS_isSymm [Fintype ι] [Fintype κ] (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ)
    {V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hV : Vᵀ = V) :
    (kalmanRiccatiRHS A B C V)ᵀ = kalmanRiccatiRHS A B C V := by
  simp only [kalmanRiccatiRHS, transpose_sub, transpose_add, transpose_smul, transpose_mul,
    transpose_transpose, hV]
  rw [add_comm (V * Aᵀ) (A * V)]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Time-dependent quantum Kalman filter differential Riccati equation (`eq:filter_var`) on
$[0, \infty)$ for a `BosonicSLH` system. -/
def IsKalmanRiccatiSolution (P : BosonicSLH ι κ μ)
    (V : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Prop :=
  let Ar := (quadA P).map Complex.re
  let Br := (quadB P).map Complex.re
  let Cr := (quadC P).map Complex.re
  (∀ t ≥ 0, (V t)ᵀ = V t) ∧
    ∀ t ≥ 0, HasDerivAt V (kalmanRiccatiRHS Ar Br Cr (V t)) t

/-- Any constant symmetric zero of `kalmanRiccatiRHS` yields a stationary solution of the quantum
Kalman filter Riccati equation (`IsKalmanRiccatiSolution`). -/
theorem isKalmanRiccatiSolution_of_const_eq_zero (P : BosonicSLH ι κ μ)
    {V₀ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hV₀ : V₀ᵀ = V₀)
    (hR : kalmanRiccatiRHS ((quadA P).map Complex.re) ((quadB P).map Complex.re)
      ((quadC P).map Complex.re) V₀ = 0) :
    IsKalmanRiccatiSolution P (fun _ ↦ V₀) := by
  refine ⟨fun _ _ ↦ hV₀, fun t _ ↦ ?_⟩
  rw [hR]
  exact hasDerivAtFilter_matrix_iff.mpr fun i j ↦ hasDerivAt_const t (V₀ i j)

/-- Step 2 expansion (`dec24-6`) obtained by symmetrizing `errorSecondMomentDrift` at an arbitrary
gain matrix $K$, matching Eq. `(dec24-6)` with the repaired $\sqrt{2}$ factor on
$\sqrt{2}\,K\mathbb{C}_1 V_t$ and $\sqrt{2}\,V_t \mathbb{C}_1^\top K^\top$. -/
theorem symmetrized_errorSecondMomentDrift_eq_dec24_6 (P : BosonicSLH ι κ μ)
    (K : Matrix (ι ⊕ ι) κ ℝ) {V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hV : Vᵀ = V)
    {Se : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hSe : (1 / 2 : ℂ) • (Se + Seᵀ) = V.map Complex.ofReal) :
    let C₁ := (kalmanC1 ((quadC P).map Complex.re)).map Complex.ofReal
    let Kc := K.map Complex.ofReal
    let Vc := V.map Complex.ofReal
    let Λ := quadLambda P
    let J := jSymp ι
    (1 / 2 : ℂ) • (errorSecondMomentDrift P K Se + (errorSecondMomentDrift P K Se)ᵀ) =
      quadA P * Vc + Vc * (quadA P)ᵀ +
        (1 / 2 : ℂ) • (J * Λᴴ * Λ * Jᵀ + J * Λᵀ * conjMat Λ * Jᵀ) + Kc * Kcᵀ -
        ((Real.sqrt 2 : ℝ) : ℂ) • (Kc * C₁ * Vc) -
        ((Real.sqrt 2 : ℝ) : ℂ) • (Vc * C₁ᵀ * Kcᵀ) +
        (Complex.I / 2) • (J * (Λᴴ - Λᵀ) * Kcᵀ) +
        (Complex.I / 2) • (Kc * (conjMat Λ - Λ) * Jᵀ) := by
  intro C₁ Kc Vc Λ J
  have hVc_tr : Vcᵀ = Vc := by change (Vᵀ).map Complex.ofReal = V.map Complex.ofReal; rw [hV]
  have hL (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : (1 / 2 : ℂ) • (X * Se + X * Seᵀ) = X * Vc := by
    rw [← Matrix.mul_add, ← Matrix.mul_smul, hSe]
  have hR (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : (1 / 2 : ℂ) • (Se * X + Seᵀ * X) = Vc * X := by
    rw [← Matrix.add_mul, ← Matrix.smul_mul, hSe]
  dsimp only [errorSecondMomentDrift]
  simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, transpose_transpose,
    show Λᴴᵀ = conjMat Λ by ext; simp [conjMat_apply], Matrix.mul_assoc, Λ]
  ext i j
  let ev {M N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (h : M = N) := congr_fun (congr_fun h i) j
  have hs₁ := ev (hL (quadA P)); have hs₂ := ev (hR (quadA P)ᵀ)
  have hs₃ := ev (hL (Kc * C₁)); have hs₄ := ev (hR (C₁ᵀ * Kcᵀ))
  simp only [ev, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, smul_eq_mul, J] at hs₁ hs₂ hs₃ hs₄ ⊢
  linear_combination hs₁ + hs₂ - ((Real.sqrt 2 : ℝ) : ℂ) * hs₃ - ((Real.sqrt 2 : ℝ) : ℂ) * hs₄

private lemma symm_re_of_eq_map_ofReal {n : Type*} {S : Matrix n n ℂ} {V : Matrix n n ℝ}
    (h : (1 / 2 : ℂ) • (S + Sᵀ) = V.map Complex.ofReal) :
    Vᵀ = V ∧ ((1 / 2 : ℂ) • (S + Sᵀ)).map Complex.re = V := by
  have htr : ((1 / 2 : ℂ) • (S + Sᵀ))ᵀ = (1 / 2 : ℂ) • (S + Sᵀ) := by
    simp [transpose_smul, transpose_add, add_comm]
  have hVtr : Vᵀ = V := by
    ext i j; refine Complex.ofReal_injective ?_
    have hmap : (V.map Complex.ofReal)ᵀ = V.map Complex.ofReal := by
      rw [← h, htr]
    simpa [transpose_apply] using congr_fun (congr_fun hmap i) j
  refine ⟨hVtr, ?_⟩
  ext i j
  have hij := congrArg Complex.re (congr_fun (congr_fun h i) j)
  simpa [Matrix.map_apply, mul_add] using hij

/-- Continuous-time covariance Riccati theorem (`thm:kalman filter`, `eq:filter_var`, `dec24-6`):
if the complex estimation-error second-moment matrix $S_e(t)$ satisfies the ODE
`errorSecondMomentDrift` with `kalmanGain` and symmetrizes to $V(t) = \frac{1}{2}(S_e(t) +
S_e(t)^\top)$ for $S = I_\kappa$, then $V$ solves the differential Riccati equation
`IsKalmanRiccatiSolution P V`. -/
theorem hasDerivAt_symmetrized_errorCov_eq_kalmanRiccatiRHS (P : BosonicSLH ι κ μ) (hS : P.S = 1)
    {Se : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} {V : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hSe_eq : ∀ t : ℝ, (1 / 2 : ℂ) • (Se t + (Se t)ᵀ) = (V t).map Complex.ofReal)
    (hSe_deriv : ∀ t ≥ 0, HasDerivAt Se
      (errorSecondMomentDrift P
        (kalmanGain (V t) ((quadC P).map Complex.re) ((quadB P).map Complex.re)) (Se t)) t) :
    IsKalmanRiccatiSolution P V := by
  have hV_symm : ∀ t, (V t)ᵀ = V t := fun t ↦ (symm_re_of_eq_map_ofReal (hSe_eq t)).1
  have hV_eq (s : ℝ) (i j : ι ⊕ ι) : V s i j = (1 / 2 : ℝ) * ((Se s i j).re + (Se s j i).re) := by
    have h := congr_fun (congr_fun (symm_re_of_eq_map_ofReal (hSe_eq s)).2 i) j
    simpa [Matrix.map_apply, mul_add] using h.symm
  refine ⟨fun t _ ↦ hV_symm t, fun t ht ↦ hasDerivAtFilter_matrix_iff.mpr fun i j ↦ ?_⟩
  have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAtFilter_matrix_iff.mp (hSe_deriv t ht) i j)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAtFilter_matrix_iff.mp (hSe_deriv t ht) j i)
  have hd : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ((Se s i j).re + (Se s j i).re))
      ((1 / 2 : ℝ) * ((errorSecondMomentDrift P
        (kalmanGain (V t) ((quadC P).map Complex.re) ((quadB P).map Complex.re)) (Se t) i j).re +
        (errorSecondMomentDrift P
          (kalmanGain (V t) ((quadC P).map Complex.re) ((quadB P).map Complex.re))
          (Se t) j i).re)) t := (h1.add h2).const_mul (1 / 2 : ℝ)
  have hR := errorCov_symmetrized_drift_eq_kalmanRiccatiRHS P hS (hV_symm t) (hSe_eq t)
  have hRij := congrArg Complex.re (congr_fun (congr_fun hR i) j)
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul,
    Complex.ofReal_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, Complex.re_ofReal_mul,
    Complex.add_re] at hRij
  rw [show (fun s ↦ V s i j) = fun s ↦ (1 / 2 : ℝ) * ((Se s i j).re + (Se s j i).re) from
    funext fun s ↦ hV_eq s i j]
  exact hd.congr_deriv hRij

/-- Nonnegative-time `HasDerivWithinAt` version of
`hasDerivAt_symmetrized_errorCov_eq_kalmanRiccatiRHS` assuming `hSe_eq` only on $t \ge 0$. -/
theorem hasDerivWithinAt_symmetrized_errorCov_eq_kalmanRiccatiRHS (P : BosonicSLH ι κ μ)
    (hS : P.S = 1) {Se : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} {V : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hSe_eq : ∀ t ≥ 0, (1 / 2 : ℂ) • (Se t + (Se t)ᵀ) = (V t).map Complex.ofReal)
    (hSe_deriv : ∀ t ≥ 0, HasDerivAt Se
      (errorSecondMomentDrift P
        (kalmanGain (V t) ((quadC P).map Complex.re) ((quadB P).map Complex.re)) (Se t)) t) :
    (∀ t ≥ 0, (V t)ᵀ = V t) ∧ ∀ t ≥ 0, HasDerivWithinAt V (kalmanRiccatiRHS
      ((quadA P).map Complex.re) ((quadB P).map Complex.re) ((quadC P).map Complex.re) (V t))
      (Set.Ici 0) t := by
  have hV_symm : ∀ t ≥ 0, (V t)ᵀ = V t := fun t ht ↦ (symm_re_of_eq_map_ofReal (hSe_eq t ht)).1
  have hV_eq (s : ℝ) (hs : 0 ≤ s) (i j : ι ⊕ ι) :
      V s i j = (1 / 2 : ℝ) * ((Se s i j).re + (Se s j i).re) := by
    have h := congr_fun (congr_fun (symm_re_of_eq_map_ofReal (hSe_eq s hs)).2 i) j
    simpa [Matrix.map_apply, mul_add] using h.symm
  refine ⟨hV_symm, fun t ht ↦ hasDerivAtFilter_matrix_iff.mpr fun i j ↦ ?_⟩
  have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (HasDerivAt.hasDerivWithinAt (hasDerivAtFilter_matrix_iff.mp (hSe_deriv t ht) i j)
      (s := Set.Ici 0))
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (HasDerivAt.hasDerivWithinAt (hasDerivAtFilter_matrix_iff.mp (hSe_deriv t ht) j i)
      (s := Set.Ici 0))
  have hd := (h1.add h2).const_mul (1 / 2 : ℝ)
  have hR := errorCov_symmetrized_drift_eq_kalmanRiccatiRHS P hS (hV_symm t ht) (hSe_eq t ht)
  have hRij := congrArg Complex.re (congr_fun (congr_fun hR i) j)
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul,
    Complex.ofReal_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, Complex.re_ofReal_mul,
    Complex.add_re] at hRij
  exact (hd.congr (fun s hs ↦ hV_eq s hs i j) (hV_eq t ht i j)).congr_deriv hRij

/-- Conditional covariance ODE (`eq:condi_cov_V` $\to$ `dec24-6` $\to$ `eq:filter_var`): if the
conditional expectation functionals $\pi_t$ satisfy `condCovMat (π t) x = (V t).map Complex.ofReal`
and the unordered error second moment `errorCovUnordered (π t) x` evolves by
`errorSecondMomentDrift`, then `V` solves `IsKalmanRiccatiSolution P V`. -/
theorem hasDerivAt_condCovMat_eq_kalmanRiccatiRHS {A : Type*} [Ring A] [Algebra ℂ A]
    (P : BosonicSLH ι κ μ) (hS : P.S = 1) (π : ℝ → A →ₗ[ℂ] ℂ) (x : ι ⊕ ι → A)
    {V : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hV : ∀ t : ℝ, condCovMat (π t) x = (V t).map Complex.ofReal)
    (hderiv : ∀ t ≥ 0, HasDerivAt (fun s ↦ errorCovUnordered (π s) x)
      (errorSecondMomentDrift P
        (kalmanGain (V t) ((quadC P).map Complex.re) ((quadB P).map Complex.re))
        (errorCovUnordered (π t) x)) t) :
    IsKalmanRiccatiSolution P V :=
  hasDerivAt_symmetrized_errorCov_eq_kalmanRiccatiRHS P hS
    (fun t ↦ by rw [← condCovMat_eq_symmetrized, hV t]) hderiv

end TimeDependentKalmanFilter
end Papers.arxiv_2205_04080
