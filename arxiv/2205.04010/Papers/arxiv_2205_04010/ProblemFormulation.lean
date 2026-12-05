module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihang Lu, Fan Liu, Lajos Hanzo, "The
   Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction",
   arXiv:2205.04010 (v1), https://arxiv.org/abs/2205.04010, DOI:
   https://doi.org/10.1109/TVT.2022.3210307. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04010.SignalModel
import Mathlib.Analysis.Matrix.Order
import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# ISAC Power Allocation Problem Formulation and Extremal Bounds

This module formalizes Section III-A and the Sensing-Centric / Communication-Centric extremal
benchmarks of Section IV in Shihang Lu, Fan Liu, and Lajos Hanzo,
*The Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction*
(`arXiv:2205.04010v1`):
1. Estimated sensing covariance $\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p})$ and
   $\mathrm{SCNR}_{\mathrm{est}}(\mathbf{p})$ from Eq. (12);
2. Power-budget tightness at optimality (`(P1)` $\leftrightarrow$ `(P2)` $\leftrightarrow$ `(P3)`),
   proving that surplus power strictly improves both sensing SCNR and communication rate;
3. Sensing-Centric (`SC`) design: $\mathbf{p}^{\mathrm{SC}} = (P_T, 0, \dots, 0)$ achieves the
   maximum feasible SCNR threshold $\Gamma_T = P_T \gamma_0$;
4. Communication-Centric (`CC`) design: Cauchy–Schwarz upper bound
   $\sum_{k=0}^{K-1} \sqrt{p_k} x_k \le \sqrt{P_T \sum_{k=0}^{K-1} x_k^2}$ and exact attainment.

## Main declarations
- `estClutterCov`, `estimatedScnr`: estimated clutter covariance and $\mathrm{SCNR}_{\mathrm{est}}$.
- `commAmplitudeObj`, `commRateObj`: communication amplitude and rate objectives.
- `IsFeasibleP1`, `IsFeasibleP3`: inequality- and equality-budget power allocation constraints.
- `exists_tight_power_budget`, `isMaxOn_P3_iff_rateObj`: equivalence of `(P1)` and `(P3)`.
- `scAllocation`, `estimatedScnr_le_maxThreshold`, `nonempty_feasibleP3_iff`: SC bound.
- `ccAllocation`, `commAmplitudeObj_le_ccBound`, `commAmplitudeObj_ccAllocation`: CC bound.

## Source correspondence
- `arXiv:2205.04010v1`, Section II-C (Eq. (12)), Section III-A (Eqs. (16)–(17), (19)),
  and Section IV (lines 580–588).
-/

public section

namespace Papers.arxiv_2205_04010

open scoped Matrix ComplexOrder MatrixOrder

/-! ### 1. Estimated SCNR and Problem Formulations `(P1)` and `(P3)` -/

/-- Estimated clutter covariance matrix
$\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}) = \sum_{k=1}^{K-1} p_k \gamma_k
\mathbf{b}(\theta_k)\mathbf{b}^H(\theta_k)$ from Eq. (12). -/
noncomputable def estClutterCov (N_R : ℕ) {K : ℕ} [NeZero K] (p γ θ : Fin K → ℝ) :
    Matrix (Fin N_R) (Fin N_R) ℂ :=
  ∑ k ∈ Finset.univ.erase (0 : Fin K),
    ((p k * γ k : ℝ) : ℂ) •
      Matrix.vecMulVec (rxSteeringVec N_R (θ k)) (star (rxSteeringVec N_R (θ k)))

/-- Unfolding lemma for `estClutterCov`. -/
lemma estClutterCov_def (N_R : ℕ) {K : ℕ} [NeZero K] (p γ θ : Fin K → ℝ) :
    estClutterCov N_R p γ θ =
      ∑ k ∈ Finset.univ.erase (0 : Fin K),
        ((p k * γ k : ℝ) : ℂ) •
          Matrix.vecMulVec (rxSteeringVec N_R (θ k)) (star (rxSteeringVec N_R (θ k))) := by
  unfold estClutterCov
  rfl

/-- Estimated sensing SCNR
$\mathrm{SCNR}_{\mathrm{est}}(\mathbf{p}) = p_0 \gamma_0 \,
\mathrm{re}(\mathbf{b}^H(\theta_0)[\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}) +
\mathbf{I}_{N_R}]^{-1}\mathbf{b}(\theta_0))$ from Eq. (12). -/
noncomputable def estimatedScnr (N_R : ℕ) {K : ℕ} [NeZero K] (p γ θ : Fin K → ℝ) : ℝ :=
  p 0 * γ 0 *
    (star (rxSteeringVec N_R (θ 0)) ⬝ᵥ
      ((estClutterCov N_R p γ θ + 1)⁻¹ *ᵥ rxSteeringVec N_R (θ 0))).re

/-- Unfolding lemma for `estimatedScnr`. -/
lemma estimatedScnr_def (N_R : ℕ) {K : ℕ} [NeZero K] (p γ θ : Fin K → ℝ) :
    estimatedScnr N_R p γ θ =
      p 0 * γ 0 *
        (star (rxSteeringVec N_R (θ 0)) ⬝ᵥ
          ((estClutterCov N_R p γ θ + 1)⁻¹ *ᵥ rxSteeringVec N_R (θ 0))).re := by
  unfold estimatedScnr
  rfl

private lemma posSemidef_rankOne_steering (N_R : ℕ) {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) :
    ((c : ℂ) • Matrix.vecMulVec (rxSteeringVec N_R θ) (star (rxSteeringVec N_R θ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_vecMulVec, star_star]
  · have hmul :
        Matrix.vecMulVec (rxSteeringVec N_R θ) (star (rxSteeringVec N_R θ)) *ᵥ x =
          (star (rxSteeringVec N_R θ) ⬝ᵥ x) • rxSteeringVec N_R θ := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hconj :
        star x ⬝ᵥ rxSteeringVec N_R θ = starRingEnd ℂ (star (rxSteeringVec N_R θ) ⬝ᵥ x) := by
      simp [dotProduct, Pi.star_apply, mul_comm]
    rw [Matrix.smul_mulVec, dotProduct_smul, hmul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hconj, Complex.mul_conj, ← Complex.ofReal_mul]
    exact RCLike.ofReal_nonneg.mpr (mul_nonneg hc (Complex.normSq_nonneg _))

/-- Positive semidefiniteness of $\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p})$
for $p_k \ge 0$ and $\gamma_k \ge 0$. -/
lemma estClutterCov_posSemidef (N_R : ℕ) {K : ℕ} [NeZero K] {p γ : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hγ : ∀ k, 0 ≤ γ k) (θ : Fin K → ℝ) :
    (estClutterCov N_R p γ θ).PosSemidef := by
  rw [estClutterCov_def]
  refine Finset.sum_induction _ (fun M : Matrix (Fin N_R) (Fin N_R) ℂ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun k _ ↦ ?_
  exact posSemidef_rankOne_steering N_R (mul_nonneg (hp k) (hγ k)) (θ k)

/-- Positive definiteness of $\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}) + \mathbf{I}_{N_R}$. -/
lemma estClutterCov_add_one_posDef (N_R : ℕ) {K : ℕ} [NeZero K] {p γ : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hγ : ∀ k, 0 ≤ γ k) (θ : Fin K → ℝ) :
    (estClutterCov N_R p γ θ + 1).PosDef := by
  rw [add_comm]
  exact Matrix.PosDef.one.add_posSemidef (estClutterCov_posSemidef N_R hp hγ θ)

/-- Strict positivity of $\mathrm{re}(\mathbf{b}^H(\theta_0)
[\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}) + \mathbf{I}_{N_R}]^{-1}\mathbf{b}(\theta_0))$
for $N_R > 0$. -/
lemma quadForm_inv_estClutterCov_pos {N_R K : ℕ} [NeZero K] (hN : 0 < N_R)
    {p γ : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (hγ : ∀ k, 0 ≤ γ k) (θ : Fin K → ℝ) :
    0 < (star (rxSteeringVec N_R (θ 0)) ⬝ᵥ
      ((estClutterCov N_R p γ θ + 1)⁻¹ *ᵥ rxSteeringVec N_R (θ 0))).re :=
  quadForm_posDef_pos (estClutterCov_add_one_posDef N_R hp hγ θ).inv
    (rxSteeringVec_ne_zero hN (θ 0))

/-- Upper bound $\mathrm{re}(\mathbf{b}^H(\theta_0)
[\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}) + \mathbf{I}_{N_R}]^{-1}\mathbf{b}(\theta_0))
\le 1$ derived from Loewner antitonicity of matrix inversion. -/
lemma quadForm_inv_estClutterCov_le_one {N_R K : ℕ} [NeZero K] (hN : 0 < N_R)
    {p γ : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (hγ : ∀ k, 0 ≤ γ k) (θ : Fin K → ℝ) :
    (star (rxSteeringVec N_R (θ 0)) ⬝ᵥ
      ((estClutterCov N_R p γ θ + 1)⁻¹ *ᵥ rxSteeringVec N_R (θ 0))).re ≤ 1 := by
  set cov := estClutterCov N_R p γ θ
  set b₀ := rxSteeringVec N_R (θ 0)
  have hcov : cov.PosSemidef := estClutterCov_posSemidef N_R hp hγ θ
  have h1le : (1 : Matrix (Fin N_R) (Fin N_R) ℂ) ≤ cov + 1 := by
    rw [Matrix.le_iff]
    simpa [add_comm] using hcov
  have hinv_le : (cov + 1)⁻¹ ≤ (1 : Matrix (Fin N_R) (Fin N_R) ℂ) := by
    simpa using Matrix.PosDef.inv_le_inv Matrix.PosDef.one h1le
  have hdiff : ((1 : Matrix (Fin N_R) (Fin N_R) ℂ) - (cov + 1)⁻¹).PosSemidef :=
    Matrix.le_iff.mp hinv_le
  have hnonneg :
      0 ≤ (star b₀ ⬝ᵥ (((1 : Matrix (Fin N_R) (Fin N_R) ℂ) - (cov + 1)⁻¹) *ᵥ b₀)).re := by
    have hq := hdiff.dotProduct_mulVec_nonneg b₀
    exact (RCLike.nonneg_iff.mp hq).1
  have hsub :
      (star b₀ ⬝ᵥ (((1 : Matrix (Fin N_R) (Fin N_R) ℂ) - (cov + 1)⁻¹) *ᵥ b₀)).re =
        1 - (star b₀ ⬝ᵥ ((cov + 1)⁻¹ *ᵥ b₀)).re := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
      rxSteeringVec_dot_self hN (θ 0), Complex.one_re]
  linarith

/-- Communication coherent amplitude objective $\sum_{k=0}^{K-1} \sqrt{p_k} x_k$ from Eq. (19). -/
noncomputable def commAmplitudeObj {K : ℕ} (x p : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.sqrt (p k) * x k

/-- Unfolding lemma for `commAmplitudeObj`. -/
lemma commAmplitudeObj_def {K : ℕ} (x p : Fin K → ℝ) :
    commAmplitudeObj x p = ∑ k : Fin K, Real.sqrt (p k) * x k := by
  unfold commAmplitudeObj
  rfl

/-- Achievable communication rate objective
$\log_2\!\left(1 + \frac{(\sum_{k=0}^{K-1}\sqrt{p_k} x_k)^2}{\sigma_c^2}\right)$
from Eq. (16a). -/
noncomputable def commRateObj (σ_c_sq : ℝ) {K : ℕ} (x p : Fin K → ℝ) : ℝ :=
  Real.log (1 + (commAmplitudeObj x p) ^ 2 / σ_c_sq) / Real.log 2

/-- Unfolding lemma for `commRateObj`. -/
lemma commRateObj_def (σ_c_sq : ℝ) {K : ℕ} (x p : Fin K → ℝ) :
    commRateObj σ_c_sq x p = Real.log (1 + (commAmplitudeObj x p) ^ 2 / σ_c_sq) / Real.log 2 := by
  unfold commRateObj
  rfl

/-- Feasible set for problem `(P1)` with inequality power budget $\sum_{k=0}^{K-1} p_k \le P_T$
(Eqs. (16a)–(16c)). -/
def IsFeasibleP1 (N_R : ℕ) {K : ℕ} [NeZero K] (γ θ : Fin K → ℝ) (P_T Γ : ℝ)
    (p : Fin K → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ (∑ k : Fin K, p k ≤ P_T) ∧ (Γ ≤ estimatedScnr N_R p γ θ)

/-- Unfolding lemma for `IsFeasibleP1`. -/
@[simp]
lemma isFeasibleP1_iff (N_R : ℕ) {K : ℕ} [NeZero K] (γ θ : Fin K → ℝ) (P_T Γ : ℝ)
    (p : Fin K → ℝ) :
    IsFeasibleP1 N_R γ θ P_T Γ p ↔
      (∀ k, 0 ≤ p k) ∧ (∑ k : Fin K, p k ≤ P_T) ∧ (Γ ≤ estimatedScnr N_R p γ θ) := by
  unfold IsFeasibleP1
  rfl

/-- Feasible set for problems `(P2)` and `(P3)` with equality power budget
$\sum_{k=0}^{K-1} p_k = P_T$ (Eqs. (17b)–(17c), (19)). -/
def IsFeasibleP3 (N_R : ℕ) {K : ℕ} [NeZero K] (γ θ : Fin K → ℝ) (P_T Γ : ℝ)
    (p : Fin K → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ (∑ k : Fin K, p k = P_T) ∧ (Γ ≤ estimatedScnr N_R p γ θ)

/-- Unfolding lemma for `IsFeasibleP3`. -/
@[simp]
lemma isFeasibleP3_iff (N_R : ℕ) {K : ℕ} [NeZero K] (γ θ : Fin K → ℝ) (P_T Γ : ℝ)
    (p : Fin K → ℝ) :
    IsFeasibleP3 N_R γ θ P_T Γ p ↔
      (∀ k, 0 ≤ p k) ∧ (∑ k : Fin K, p k = P_T) ∧ (Γ ≤ estimatedScnr N_R p γ θ) := by
  unfold IsFeasibleP3
  rfl

/-- Every `(P3)`-feasible power allocation is `(P1)`-feasible. -/
lemma IsFeasibleP3.toP1 {N_R K : ℕ} [NeZero K] {γ θ : Fin K → ℝ} {P_T Γ : ℝ} {p : Fin K → ℝ}
    (hp : IsFeasibleP3 N_R γ θ P_T Γ p) : IsFeasibleP1 N_R γ θ P_T Γ p :=
  ⟨hp.1, hp.2.1.le, hp.2.2⟩

/-! ### 2. Power-Budget Tightness and Equivalence of `(P1)` and `(P3)` -/

/-- Shifting unused transmit power $P_T - \sum_{k=0}^{K-1} p_k > 0$ onto the LoS path $k = 0$
produces a `(P3)`-feasible allocation that strictly improves both the communication amplitude
objective and the communication rate objective (Section III-A). -/
theorem exists_tight_power_budget {N_R K : ℕ} [NeZero K] (hN : 0 < N_R)
    {γ θ x : Fin K → ℝ} (hγ0 : 0 < γ 0) (hγ : ∀ k, 0 ≤ γ k)
    (hx0 : 0 < x 0) (hx : ∀ k, 0 ≤ x k) {σ_c_sq P_T Γ : ℝ} (hσc : 0 < σ_c_sq)
    {p : Fin K → ℝ} (hp : IsFeasibleP1 N_R γ θ P_T Γ p)
    (hlt : ∑ k : Fin K, p k < P_T) :
    ∃ p' : Fin K → ℝ, IsFeasibleP3 N_R γ θ P_T Γ p' ∧
      commAmplitudeObj x p < commAmplitudeObj x p' ∧
      commRateObj σ_c_sq x p < commRateObj σ_c_sq x p' := by
  set δ : ℝ := P_T - ∑ k : Fin K, p k
  have hδ : 0 < δ := sub_pos.mpr hlt
  let p' : Fin K → ℝ := fun k ↦ if k = 0 then p 0 + δ else p k
  have hp'_nonneg : ∀ k, 0 ≤ p' k := by
    intro k
    dsimp [p']
    split_ifs
    · linarith [hp.1 0]
    · exact hp.1 k
  have hp'_sum : ∑ k : Fin K, p' k = P_T := by
    have herase : ∑ k ∈ Finset.univ.erase (0 : Fin K), p' k =
        ∑ k ∈ Finset.univ.erase (0 : Fin K), p k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      simp [p', hk0]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin K)), herase]
    dsimp [p', δ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin K))]
    ring
  have hcov_eq : estClutterCov N_R p' γ θ = estClutterCov N_R p γ θ := by
    rw [estClutterCov_def, estClutterCov_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    simp [p', hk0]
  have hscnr_lt : estimatedScnr N_R p γ θ < estimatedScnr N_R p' γ θ := by
    rw [estimatedScnr_def, estimatedScnr_def, hcov_eq]
    have hq_pos := quadForm_inv_estClutterCov_pos hN hp.1 hγ θ
    have hp0_lt : p 0 < p' 0 := by simp [p', hδ]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hp0_lt hγ0) hq_pos
  have hamp_lt : commAmplitudeObj x p < commAmplitudeObj x p' := by
    rw [commAmplitudeObj_def, commAmplitudeObj_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin K)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin K))]
    have herase : ∑ k ∈ Finset.univ.erase (0 : Fin K), Real.sqrt (p' k) * x k =
        ∑ k ∈ Finset.univ.erase (0 : Fin K), Real.sqrt (p k) * x k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      simp [p', hk0]
    rw [herase]
    have hsqrt_lt : Real.sqrt (p 0) < Real.sqrt (p' 0) := by
      have hp0' : p' 0 = p 0 + δ := by simp [p']
      rw [hp0']
      exact Real.sqrt_lt_sqrt (hp.1 0) (by linarith)
    linarith [mul_lt_mul_of_pos_right hsqrt_lt hx0]
  have hamp_nonneg : 0 ≤ commAmplitudeObj x p :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hx k)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrate_lt : commRateObj σ_c_sq x p < commRateObj σ_c_sq x p' := by
    rw [commRateObj_def, commRateObj_def, div_lt_div_iff_of_pos_right hlog2_pos]
    refine Real.log_lt_log (by positivity) ?_
    have hsq : (commAmplitudeObj x p) ^ 2 < (commAmplitudeObj x p') ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_nonneg hamp_nonneg, abs_of_nonneg (hamp_nonneg.trans hamp_lt.le)]
        exact hamp_lt)
    linarith [div_lt_div_of_pos_right hsq hσc]
  exact ⟨p', ⟨hp'_nonneg, hp'_sum, hp.2.2.trans hscnr_lt.le⟩, hamp_lt, hrate_lt⟩

/-- Strict monotonicity of the rate objective with respect to the amplitude objective
for non-negative amplitudes and $\sigma_c^2 > 0$ (`(P1)`/`(P2)` $\leftrightarrow$ `(P3)`). -/
lemma commRateObj_le_iff {σ_c_sq : ℝ} (hσc : 0 < σ_c_sq) {K : ℕ} {x p₁ p₂ : Fin K → ℝ}
    (hx : ∀ k, 0 ≤ x k) :
    commRateObj σ_c_sq x p₁ ≤ commRateObj σ_c_sq x p₂ ↔
      commAmplitudeObj x p₁ ≤ commAmplitudeObj x p₂ := by
  have ha₁ : 0 ≤ commAmplitudeObj x p₁ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hx k)
  have ha₂ : 0 ≤ commAmplitudeObj x p₂ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hx k)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [commRateObj_def, commRateObj_def, div_le_div_iff_of_pos_right hlog2_pos,
    Real.log_le_log_iff (by positivity) (by positivity),
    add_le_add_iff_left, div_le_div_iff_of_pos_right hσc]
  constructor
  · intro hsq
    nlinarith
  · intro hle
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg ha₁, abs_of_nonneg ha₂])

/-! ### 3. Sensing-Centric (`SC`) and Communication-Centric (`CC`) Extremal Benchmarks -/

/-- Sensing-centric power allocation $\mathbf{p}^{\mathrm{SC}} = (P_T, 0, \dots, 0)$ assigning
the entire power budget to the LoS path (Section IV). -/
def scAllocation (K : ℕ) [NeZero K] (P_T : ℝ) : Fin K → ℝ :=
  fun k ↦ if k = 0 then P_T else 0

/-- Evaluation of `scAllocation` at the LoS path `0`. -/
@[simp]
lemma scAllocation_zero (K : ℕ) [NeZero K] (P_T : ℝ) :
    scAllocation K P_T 0 = P_T := by
  unfold scAllocation
  simp

/-- Evaluation of `scAllocation` at an NLoS path `k ≠ 0`. -/
@[simp]
lemma scAllocation_of_ne_zero (K : ℕ) [NeZero K] (P_T : ℝ) {k : Fin K} (hk : k ≠ 0) :
    scAllocation K P_T k = 0 := by
  unfold scAllocation
  simp [hk]

/-- Estimated SCNR achieved by the Sensing-Centric design equals $\Gamma_T = P_T \gamma_0$
(Section IV, line 580). -/
theorem estimatedScnr_scAllocation {N_R K : ℕ} [NeZero K] (hN : 0 < N_R)
    (γ θ : Fin K → ℝ) (P_T : ℝ) :
    estimatedScnr N_R (scAllocation K P_T) γ θ = P_T * γ 0 := by
  have hcov : estClutterCov N_R (scAllocation K P_T) γ θ = 0 := by
    rw [estClutterCov_def]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    simp [hk0]
  rw [estimatedScnr_def, scAllocation_zero, hcov, zero_add, inv_one, Matrix.one_mulVec,
    rxSteeringVec_dot_self hN (θ 0), Complex.one_re, mul_one]

/-- Maximum SCNR upper bound: every non-negative allocation with $\sum_{k=0}^{K-1} p_k \le P_T$
satisfies $\mathrm{SCNR}_{\mathrm{est}}(\mathbf{p}) \le \Gamma_T = P_T \gamma_0$. -/
theorem estimatedScnr_le_maxThreshold {N_R K : ℕ} [NeZero K] (hN : 0 < N_R)
    {p γ : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (hγ0 : 0 ≤ γ 0) (hγ : ∀ k, 0 ≤ γ k)
    (θ : Fin K → ℝ) {P_T : ℝ} (hsum : ∑ k : Fin K, p k ≤ P_T) :
    estimatedScnr N_R p γ θ ≤ P_T * γ 0 := by
  have hp0 : p 0 ≤ P_T :=
    (Finset.single_le_sum (fun k _ ↦ hp k) (Finset.mem_univ (0 : Fin K))).trans hsum
  have hq_nonneg := (quadForm_inv_estClutterCov_pos hN hp hγ θ).le
  have hq_le := quadForm_inv_estClutterCov_le_one hN hp hγ θ
  rw [estimatedScnr_def]
  calc
    p 0 * γ 0 *
        (star (rxSteeringVec N_R (θ 0)) ⬝ᵥ
          ((estClutterCov N_R p γ θ + 1)⁻¹ *ᵥ rxSteeringVec N_R (θ 0))).re
      ≤ (p 0 * γ 0) * 1 :=
        mul_le_mul_of_nonneg_left hq_le (mul_nonneg (hp 0) hγ0)
    _ = p 0 * γ 0 := mul_one _
    _ ≤ P_T * γ 0 := mul_le_mul_of_nonneg_right hp0 hγ0

/-- Exact feasibility characterization for `(P3)`: when $N_R > 0$, $\gamma_0 > 0$,
$\gamma_k \ge 0$, and $P_T \ge 0$, problem `(P3)` is feasible if and only if
$\Gamma \le \Gamma_T = P_T \gamma_0$. -/
theorem nonempty_feasibleP3_iff {N_R K : ℕ} [NeZero K] (hN : 0 < N_R)
    {γ θ : Fin K → ℝ} (hγ0 : 0 < γ 0) (hγ : ∀ k, 0 ≤ γ k) {P_T Γ : ℝ} (hPT : 0 ≤ P_T) :
    (∃ p : Fin K → ℝ, IsFeasibleP3 N_R γ θ P_T Γ p) ↔ Γ ≤ P_T * γ 0 := by
  constructor
  · rintro ⟨p, hp⟩
    exact hp.2.2.trans (estimatedScnr_le_maxThreshold hN hp.1 hγ0.le hγ θ hp.2.1.le)
  · intro hΓ
    refine ⟨scAllocation K P_T, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = 0 <;> simp [hk, hPT]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin K)), scAllocation_zero]
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin K), scAllocation K P_T k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ scAllocation_of_ne_zero K P_T (Finset.mem_erase.mp hk).1
      rw [hrest, add_zero]
    · rwa [estimatedScnr_scAllocation hN γ θ P_T]

/-- Communication-centric (CC) power allocation
$p_k^{\mathrm{CC}} = \frac{P_T x_k^2}{\sum_{j=0}^{K-1} x_j^2}$ maximizing communication rate
without sensing constraints (Section IV, line 586). -/
noncomputable def ccAllocation {K : ℕ} (x : Fin K → ℝ) (P_T : ℝ) : Fin K → ℝ :=
  fun k ↦ P_T * (x k) ^ 2 / ∑ j : Fin K, (x j) ^ 2

/-- Unfolding lemma for `ccAllocation`. -/
lemma ccAllocation_apply {K : ℕ} (x : Fin K → ℝ) (P_T : ℝ) (k : Fin K) :
    ccAllocation x P_T k = P_T * (x k) ^ 2 / ∑ j : Fin K, (x j) ^ 2 := by
  unfold ccAllocation
  rfl

/-- Cauchy–Schwarz upper bound on the communication amplitude objective over the power simplex
(Section IV, line 586): $(\sum_{k=0}^{K-1}\sqrt{p_k} x_k)^2 \le P_T \sum_{k=0}^{K-1} x_k^2$. -/
theorem commAmplitudeObj_sq_le_ccBound {K : ℕ} {x p : Fin K → ℝ}
    (hp : ∀ k, 0 ≤ p k) {P_T : ℝ} (hsum : ∑ k : Fin K, p k ≤ P_T) :
    (commAmplitudeObj x p) ^ 2 ≤ P_T * ∑ k : Fin K, (x k) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun k ↦ Real.sqrt (p k)) x
  have hsq_p : ∑ k : Fin K, (Real.sqrt (p k)) ^ 2 = ∑ k : Fin K, p k :=
    Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hp k)
  rw [commAmplitudeObj_def]
  calc
    (∑ k : Fin K, Real.sqrt (p k) * x k) ^ 2
      ≤ (∑ k : Fin K, (Real.sqrt (p k)) ^ 2) * ∑ k : Fin K, (x k) ^ 2 := hcs
    _ = (∑ k : Fin K, p k) * ∑ k : Fin K, (x k) ^ 2 := by rw [hsq_p]
    _ ≤ P_T * ∑ k : Fin K, (x k) ^ 2 :=
        mul_le_mul_of_nonneg_right hsum (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- The Communication-Centric allocation $\mathbf{p}^{\mathrm{CC}}$ lies on the power simplex
and attains the Cauchy–Schwarz upper bound $\sqrt{P_T \sum_{k=0}^{K-1} x_k^2}$. -/
theorem commAmplitudeObj_ccAllocation {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hx_sum : 0 < ∑ k : Fin K, (x k) ^ 2) {P_T : ℝ} (hPT : 0 ≤ P_T) :
    (∀ k, 0 ≤ ccAllocation x P_T k) ∧
    (∑ k : Fin K, ccAllocation x P_T k = P_T) ∧
    commAmplitudeObj x (ccAllocation x P_T) = Real.sqrt (P_T * ∑ k : Fin K, (x k) ^ 2) := by
  set S : ℝ := ∑ j : Fin K, (x j) ^ 2
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [ccAllocation_apply]
    exact div_nonneg (mul_nonneg hPT (sq_nonneg _)) hx_sum.le
  · simp only [ccAllocation_apply, ← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ P_T hx_sum.ne'
  · rw [commAmplitudeObj_def]
    have hterm : ∀ k : Fin K,
        Real.sqrt (ccAllocation x P_T k) * x k =
          Real.sqrt (P_T / S) * (x k) ^ 2 := by
      intro k
      rw [ccAllocation_apply, show P_T * (x k) ^ 2 / S = (P_T / S) * (x k) ^ 2 by ring,
        Real.sqrt_mul (div_nonneg hPT hx_sum.le), Real.sqrt_sq (hx k)]
      ring
    simp only [hterm, ← Finset.mul_sum]
    change Real.sqrt (P_T / S) * S = Real.sqrt (P_T * S)
    rw [Real.sqrt_div hPT, div_mul_eq_mul_div,
      div_eq_iff (Real.sqrt_ne_zero'.mpr hx_sum), Real.sqrt_mul hPT, mul_assoc,
      Real.mul_self_sqrt hx_sum.le]

end Papers.arxiv_2205_04010
