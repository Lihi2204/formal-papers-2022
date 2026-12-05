module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, and Bruno Clerckx,
"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces",
arXiv:2211.06117 (v1), https://arxiv.org/abs/2211.06117. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06117.SisoOptimization
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Single-User MIMO and MISO Closed-Form and Alternating BD-RIS Optimization

This module formalizes Section V of Matteo Nerini, Shanpu Shen, and Bruno Clerckx, *"Closed-Form
Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces"* (`arXiv:2211.06117v1`):

* Single-user MIMO effective channel `H_RT + H_RI * Θ * H_IT`, single-stream received power
  `P_R^MIMO = P_T * ‖g (H_RT + H_RI Θ H_IT) w‖ ^ 2`, and equivalence of beamforming optimization
  for fixed `Θ` with the squared Euclidean operator norm `P_T * ‖H_RT + H_RI Θ H_IT‖ ^ 2`.
* Subsection V-A: without direct link (`H_RT = 0`) and with fully connected BD-RIS, the global
  upper bound `P_T * ‖H_RI‖ ^ 2 * ‖H_IT‖ ^ 2` (`\label{eq:PR-MIMO-UB}`) and its exact tightness
  via dominant singular vectors `(v_RI, u_IT)` fed into Algorithm 1 (`alg1Scattering`), including
  the MISO (`N_R = 1`) specialization.
* Subsection V-B: Algorithm 2 (`\label{alg:theta-mimo}`) alternating optimization over `(w, g, Θ)`
  for group-connected and fully-connected BD-RIS with direct link, formalizing both
  initializations (`\label{eq:PR-LB-dir}`, `\label{eq:PR-LB-refl}`), monotonicity of the
  objective sequence, global upper bound `P_T * (‖H_RT‖ + ‖H_RI‖ * ‖H_IT‖) ^ 2`, convergence,
  and finite-step `ε`-stopping termination.

## Main declarations

* `Papers.arxiv_2211_06117.mimoChannel`, `Papers.arxiv_2211_06117.mimoReceivedPower`:
  single-stream SU-MIMO channel and received power.
* `Papers.arxiv_2211_06117.mimoDominantRightSV`,
  `Papers.arxiv_2211_06117.mimoDominantLeftSV`: unit dominant right and left singular vectors
  attaining `‖A‖`.
* `Papers.arxiv_2211_06117.mimoReceivedPower_le_opNorm_sq`,
  `Papers.arxiv_2211_06117.mimoReceivedPower_dominantBeamformers`: reduction of beamforming
  maximization to `P_T * ‖H_RT + H_RI Θ H_IT‖ ^ 2`.
* `Papers.arxiv_2211_06117.mimoNoDirectOptimalScattering`,
  `Papers.arxiv_2211_06117.mimoNoDirectReceivedPower_le_upperBound`,
  `Papers.arxiv_2211_06117.misoNoDirectReceivedPower_le_upperBound`,
  `Papers.arxiv_2211_06117.mimoNoDirectReceivedPower_optimal`: tight global upper bound
  `P_T * ‖H_RI‖ ^ 2 * ‖H_IT‖ ^ 2` and achievement without direct link (including MISO).
* `Papers.arxiv_2211_06117.alg2InitialBeamformers`, `Papers.arxiv_2211_06117.alg2ThetaUpdate`,
  `Papers.arxiv_2211_06117.alg2Step`, `Papers.arxiv_2211_06117.alg2StateSeq`,
  `Papers.arxiv_2211_06117.alg2ThetaSeq`, `Papers.arxiv_2211_06117.alg2PowerSeq`,
  `Papers.arxiv_2211_06117.alg2PowerSeq_monotone`,
  `Papers.arxiv_2211_06117.alg2PowerSeq_le_bound`,
  `Papers.arxiv_2211_06117.tendsto_alg2PowerSeq`,
  `Papers.arxiv_2211_06117.exists_alg2_fractional_eps_termination`: Algorithm 2 alternating
  optimization state, first-iteration lower bounds, monotonicity, convergence, and fractional
  increase stopping criterion.

## Source correspondence

* `\label{eq:PR-MIMO}`: `mimoChannel`, `mimoReceivedPower`, `mimoReceivedPower_le_opNorm_sq`,
  `mimoReceivedPower_dominantBeamformers`.
* `\label{eq:PR-MIMO-UB}`, `\label{eq:opt-cond-u}`, `\label{eq:rho-MIMO}`:
  `mimoNoDirectOptimalScattering`, `mimoNoDirectReceivedPower_le_upperBound`,
  `misoNoDirectReceivedPower_le_upperBound`, `mimoNoDirectReceivedPower_optimal`,
  `l2_opNorm_unit_row`, `misoNoDirectOptimalScattering_power`.
* `\label{subsec:su-mimo-general}`, `\label{alg:theta-mimo}`, `\label{eq:PR-LB-dir}`,
  `\label{eq:PR-LB-refl}`: `alg2DirectLowerBound`, `alg2ReflInitPower`,
  `alg2InitialBeamformers`, `alg2ThetaUpdate`, `alg2Step`, `alg2StateSeq`, `alg2ThetaSeq`,
  `alg2PowerSeq`, `alg2DirectThetaUpdate_power`, `alg2ReflThetaUpdate_power`,
  `alg2ReflInitPower_eq`, `alg2PowerSeq_monotone`, `alg2PowerSeq_le_bound`,
  `tendsto_alg2PowerSeq`, `exists_alg2_eps_termination`, `exists_alg2_fractional_eps_termination`.

## Formalization notes

Note that `\label{eq:PR-LB-refl}` is established verbatim in `alg2ReflInitPower_eq`.
-/

public section

namespace Papers.arxiv_2211_06117

open Complex Matrix
open scoped Matrix.Norms.L2Operator

/-! ### SU-MIMO Channel Model, Singular Vectors, and Operator-Norm Reduction -/

section MimoModel

variable {nR nI nT : Type*}

/-- Effective MIMO channel `H_RT + H_RI * Θ * H_IT`. -/
def mimoChannel [Fintype nI] (HRT : Matrix nR nT ℂ) (HRI : Matrix nR nI ℂ)
    (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ) : Matrix nR nT ℂ :=
  HRT + HRI * Θ * HIT

theorem mimoChannel_def [Fintype nI] (HRT : Matrix nR nT ℂ) (HRI : Matrix nR nI ℂ)
    (HIT : Matrix nI nT ℂ) (Θ : Matrix nI nI ℂ) :
    mimoChannel HRT HRI HIT Θ = HRT + HRI * Θ * HIT := by
  rfl

/-- Single-stream SU-MIMO received signal power `PT * ‖g ⬝ᵥ (H *ᵥ w)‖ ^ 2`, where `g : nR → ℂ`
represents the row combining weights and `w : nT → ℂ` represents the precoding vector. -/
noncomputable def mimoReceivedPower [Fintype nR] [Fintype nT] (PT : ℝ) (H : Matrix nR nT ℂ)
    (g : nR → ℂ) (w : nT → ℂ) : ℝ :=
  PT * ‖g ⬝ᵥ (H *ᵥ w)‖ ^ 2

theorem mimoReceivedPower_def [Fintype nR] [Fintype nT] (PT : ℝ) (H : Matrix nR nT ℂ)
    (g : nR → ℂ) (w : nT → ℂ) :
    mimoReceivedPower PT H g w = PT * ‖g ⬝ᵥ (H *ᵥ w)‖ ^ 2 := by
  rfl

theorem mimoReceivedPower_nonneg [Fintype nR] [Fintype nT] {PT : ℝ} (hPT : 0 ≤ PT)
    (H : Matrix nR nT ℂ) (g : nR → ℂ) (w : nT → ℂ) :
    0 ≤ mimoReceivedPower PT H g w :=
  mul_nonneg hPT (sq_nonneg _)

/-- For any unit vectors `‖g‖₂ = 1` and `‖w‖₂ = 1`, `‖g ⬝ᵥ (H *ᵥ w)‖ ≤ ‖H‖` in the spectral
(`l2_opNorm`) norm. -/
theorem norm_dotProduct_mulVec_le_l2_opNorm [Fintype nR] [Fintype nT] [DecidableEq nT]
    (H : Matrix nR nT ℂ) {g : nR → ℂ} {w : nT → ℂ} (hg : ‖WithLp.toLp 2 g‖ = 1)
    (hw : ‖WithLp.toLp 2 w‖ = 1) :
    ‖g ⬝ᵥ (H *ᵥ w)‖ ≤ ‖H‖ := by
  have hinner : g ⬝ᵥ (H *ᵥ w) =
      @inner ℂ _ _ (WithLp.toLp 2 (star g)) (WithLp.toLp 2 (H *ᵥ w)) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner]
  refine (norm_inner_le_norm (WithLp.toLp 2 (star g)) (WithLp.toLp 2 (H *ᵥ w))).trans ?_
  rw [norm_toLp_star, hg, one_mul]
  have hmul : ‖WithLp.toLp 2 (H *ᵥ w)‖ ≤ ‖H‖ * ‖WithLp.toLp 2 w‖ :=
    H.l2_opNorm_mulVec (WithLp.toLp 2 w)
  rw [hw, mul_one] at hmul
  exact hmul

/-- For `0 ≤ PT` and unit beamformers `‖g‖₂ = 1`, `‖w‖₂ = 1`, the SU-MIMO received signal power
is bounded above by `PT * ‖H‖ ^ 2`. -/
theorem mimoReceivedPower_le_opNorm_sq [Fintype nR] [Fintype nT] [DecidableEq nT] {PT : ℝ}
    (hPT : 0 ≤ PT) (H : Matrix nR nT ℂ) {g : nR → ℂ} {w : nT → ℂ}
    (hg : ‖WithLp.toLp 2 g‖ = 1) (hw : ‖WithLp.toLp 2 w‖ = 1) :
    mimoReceivedPower PT H g w ≤ PT * ‖H‖ ^ 2 := by
  rw [mimoReceivedPower_def]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_dotProduct_mulVec_le_l2_opNorm H hg hw) 2) hPT

private noncomputable def dominantRightSVData [Fintype nR] [Fintype nT] [DecidableEq nT]
    [Nonempty nT] (A : Matrix nR nT ℂ) :
    { v : EuclideanSpace ℂ nT //
      ‖v‖ = 1 ∧ (Aᴴ * A).toEuclideanLin v = ((‖A‖ ^ 2 : ℝ) : ℂ) • v ∧
      ‖A.toEuclideanLin v‖ = ‖A‖ } :=
  ⟨Classical.choose A.exists_unit_eigenvector_conjTranspose_mul_self,
    Classical.choose_spec A.exists_unit_eigenvector_conjTranspose_mul_self⟩

/-- Unit dominant right singular vector `v_max(A)` of a matrix `A` with nonempty column index,
chosen as a unit eigenvector of `Aᴴ * A` attaining `‖A v‖₂ = ‖A‖`. -/
noncomputable def mimoDominantRightSV [Fintype nR] [Fintype nT] [DecidableEq nT]
    [Nonempty nT] (A : Matrix nR nT ℂ) : nT → ℂ :=
  (dominantRightSVData A).1.ofLp

/-- Unit dominant left singular vector `u_max(A)` of `A` satisfying `A *ᵥ v_max(A) = ‖A‖ • u_max(A)`
and `Aᴴ *ᵥ u_max(A) = ‖A‖ • v_max(A)` (using an arbitrary unit vector when `A = 0`). -/
noncomputable def mimoDominantLeftSV [Fintype nR] [Fintype nT] [DecidableEq nT]
    [Nonempty nR] [Nonempty nT] (A : Matrix nR nT ℂ) : nR → ℂ :=
  if A = 0 then (EuclideanSpace.basisFun nR ℂ (Classical.arbitrary nR)).ofLp
  else ((‖A‖⁻¹ : ℝ) : ℂ) • (A *ᵥ mimoDominantRightSV A)

theorem norm_toLp_mimoDominantRightSV [Fintype nR] [Fintype nT] [DecidableEq nT] [Nonempty nT]
    (A : Matrix nR nT ℂ) :
    ‖WithLp.toLp 2 (mimoDominantRightSV A)‖ = 1 :=
  (dominantRightSVData A).2.1

theorem norm_toLp_mulVec_mimoDominantRightSV [Fintype nR] [Fintype nT] [DecidableEq nT]
    [Nonempty nT] (A : Matrix nR nT ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ mimoDominantRightSV A)‖ = ‖A‖ :=
  (dominantRightSVData A).2.2.2

theorem norm_toLp_mimoDominantLeftSV [Fintype nR] [Fintype nT] [DecidableEq nT]
    [Nonempty nR] [Nonempty nT] (A : Matrix nR nT ℂ) :
    ‖WithLp.toLp 2 (mimoDominantLeftSV A)‖ = 1 := by
  dsimp only [mimoDominantLeftSV]
  split_ifs with hA
  · exact (EuclideanSpace.basisFun nR ℂ).norm_eq_one _
  · have hnormA : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
    have hsmul : WithLp.toLp 2 (((‖A‖⁻¹ : ℝ) : ℂ) • (A *ᵥ mimoDominantRightSV A)) =
        ((‖A‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (A *ᵥ mimoDominantRightSV A) := rfl
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      norm_toLp_mulVec_mimoDominantRightSV A, inv_mul_cancel₀ hnormA]

theorem mulVec_mimoDominantRightSV [Fintype nR] [Fintype nT] [DecidableEq nT]
    [Nonempty nR] [Nonempty nT] (A : Matrix nR nT ℂ) :
    A *ᵥ mimoDominantRightSV A = ((‖A‖ : ℝ) : ℂ) • mimoDominantLeftSV A := by
  dsimp only [mimoDominantLeftSV]
  split_ifs with hA
  · subst hA; simp
  · have hnormA : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnormA, Complex.ofReal_one, one_smul]

theorem conjTranspose_mulVec_mimoDominantLeftSV [Fintype nR] [Fintype nT]
    [DecidableEq nT] [Nonempty nR] [Nonempty nT] (A : Matrix nR nT ℂ) :
    Aᴴ *ᵥ mimoDominantLeftSV A = ((‖A‖ : ℝ) : ℂ) • mimoDominantRightSV A := by
  dsimp only [mimoDominantLeftSV]
  split_ifs with hA
  · subst hA
    simp only [conjTranspose_zero, zero_mulVec, norm_zero, Complex.ofReal_zero, zero_smul]
  · have hnormA : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
    have heig : (Aᴴ * A) *ᵥ mimoDominantRightSV A =
        ((‖A‖ ^ 2 : ℝ) : ℂ) • mimoDominantRightSV A :=
      congrArg WithLp.ofLp (dominantRightSVData A).2.2.1
    rw [mulVec_smul, mulVec_mulVec, heig, smul_smul, ← Complex.ofReal_mul]
    congr 1
    have hmul : ‖A‖⁻¹ * ‖A‖ ^ 2 = ‖A‖ := by field_simp [hnormA]
    rw [hmul]

/-- For unit combiner `g = star (mimoDominantLeftSV H)` (`u_max(H)^H`) and precoder
`w = mimoDominantRightSV H` (`v_max(H)`), the SU-MIMO received power exactly achieves
`PT * ‖H‖ ^ 2`. -/
theorem mimoReceivedPower_dominantBeamformers [Fintype nR] [Fintype nT]
    [DecidableEq nT] [Nonempty nR] [Nonempty nT] (PT : ℝ) (H : Matrix nR nT ℂ) :
    mimoReceivedPower PT H (star (mimoDominantLeftSV H)) (mimoDominantRightSV H) =
      PT * ‖H‖ ^ 2 := by
  rw [mimoReceivedPower_def, mulVec_mimoDominantRightSV H, dotProduct_smul, smul_eq_mul]
  have hnorm_sq : ((‖WithLp.toLp 2 (mimoDominantLeftSV H)‖ ^ 2 : ℝ) : ℂ) =
      star (mimoDominantLeftSV H) ⬝ᵥ mimoDominantLeftSV H := by
    rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((‖mimoDominantLeftSV H i‖ ^ 2 : ℝ) : ℂ) =
      star (mimoDominantLeftSV H i) * mimoDominantLeftSV H i
    rw [mul_comm (star _), RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hnorm_sq, norm_toLp_mimoDominantLeftSV H, one_pow, Complex.ofReal_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg H)]

end MimoModel

/-! ### Subsection V-A: Fully Connected SU-MIMO Without Direct Link -/

section MimoNoDirect

variable {nR nI nT : Type*} [Fintype nR] [Fintype nI] [Fintype nT]
  [DecidableEq nI] [DecidableEq nT]

/-- Closed-form optimal fully-connected scattering matrix for SU-MIMO without direct link
(`H_RT = 0`), obtained by applying Algorithm 1 (`alg1Scattering`) to
`star (mimoDominantRightSV HRI)` (`v_RI^H`) and `mimoDominantLeftSV HIT` (`u_IT`). -/
noncomputable def mimoNoDirectOptimalScattering [Nonempty nI] [Nonempty nT]
    (HRI : Matrix nR nI ℂ) (HIT : Matrix nI nT ℂ) : Matrix nI nI ℂ :=
  alg1Scattering (star (mimoDominantRightSV HRI)) (mimoDominantLeftSV HIT)

theorem mimoNoDirectOptimalScattering_def [Nonempty nI] [Nonempty nT]
    (HRI : Matrix nR nI ℂ) (HIT : Matrix nI nT ℂ) :
    mimoNoDirectOptimalScattering HRI HIT =
      alg1Scattering (star (mimoDominantRightSV HRI)) (mimoDominantLeftSV HIT) := by
  rfl

/-- `mimoNoDirectOptimalScattering HRI HIT` is complex symmetric and unitary. -/
theorem isFullyConnectedScattering_mimoNoDirectOptimalScattering [Nonempty nI] [Nonempty nT]
    (HRI : Matrix nR nI ℂ) (HIT : Matrix nI nT ℂ) :
    IsFullyConnectedScattering (mimoNoDirectOptimalScattering HRI HIT) :=
  isFullyConnectedScattering_alg1Scattering _ _

private lemma l2_opNorm_le_one_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Θ : Matrix n n ℂ} (hΘ : Θ ∈ unitaryGroup n ℂ) : ‖Θ‖ ≤ 1 := by
  have hunit : Θᴴ * Θ = 1 := mem_unitaryGroup_iff'.mp hΘ
  have hsq : ‖Θ‖ * ‖Θ‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self Θ, hunit]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg Θ]

/-- Upper bound `\label{eq:PR-MIMO-UB}`: for any unitary scattering matrix `Θ` and unit
beamformers `g, w` (and `0 ≤ PT`), the SU-MIMO received power without direct link is at most
`PT * ‖HRI‖ ^ 2 * ‖HIT‖ ^ 2`. -/
theorem mimoNoDirectReceivedPower_le_upperBound {PT : ℝ} (hPT : 0 ≤ PT)
    (HRI : Matrix nR nI ℂ) (HIT : Matrix nI nT ℂ) {Θ : Matrix nI nI ℂ}
    (hΘ : IsFullyConnectedScattering Θ) {g : nR → ℂ} {w : nT → ℂ}
    (hg : ‖WithLp.toLp 2 g‖ = 1) (hw : ‖WithLp.toLp 2 w‖ = 1) :
    mimoReceivedPower PT (mimoChannel 0 HRI HIT Θ) g w ≤ PT * ‖HRI‖ ^ 2 * ‖HIT‖ ^ 2 := by
  rw [mimoChannel_def, zero_add]
  have h1 := mimoReceivedPower_le_opNorm_sq hPT (HRI * Θ * HIT) hg hw
  rw [isFullyConnectedScattering_iff] at hΘ
  have hΘ_norm : ‖Θ‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup hΘ.2
  have hnorm_le : ‖HRI * Θ * HIT‖ ≤ ‖HRI‖ * ‖HIT‖ :=
    (Matrix.l2_opNorm_mul (HRI * Θ) HIT).trans
      (mul_le_mul_of_nonneg_right
        ((Matrix.l2_opNorm_mul HRI Θ).trans
          ((mul_le_mul_of_nonneg_left hΘ_norm (norm_nonneg HRI)).trans_eq (mul_one _)))
        (norm_nonneg HIT))
  have hpow : ‖HRI * Θ * HIT‖ ^ 2 ≤ (‖HRI‖ * ‖HIT‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  refine h1.trans ((mul_le_mul_of_nonneg_left hpow hPT).trans_eq ?_)
  ring

private lemma alg1Scattering_unit_aligns {n : Type*} [Fintype n] (v u : n → ℂ)
    (hv : ‖WithLp.toLp 2 v‖ = 1) (hu : ‖WithLp.toLp 2 u‖ = 1) :
    alg1Scattering (star v) u *ᵥ u = v := by
  let y : n → ℂ := alg1Scattering (star v) u *ᵥ u
  have heq : ‖WithLp.toLp 2 (star v)‖ = 1 := by rw [norm_toLp_star, hv]
  have hdot : @inner ℂ _ _ (WithLp.toLp 2 v) (WithLp.toLp 2 y) = 1 := by
    have hinner : @inner ℂ _ _ (WithLp.toLp 2 v) (WithLp.toLp 2 y) =
        star v ⬝ᵥ y := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner]
    dsimp only [y]
    rw [dotProduct_alg1Scattering_mulVec, heq, hu, mul_one, Complex.ofReal_one]
  have hy_norm : ‖WithLp.toLp 2 y‖ = 1 := by
    let Θ := alg1Scattering (star v) u
    classical
    have hΘ : Θ ∈ unitaryGroup n ℂ :=
      ((isFullyConnectedScattering_iff _).mp (isFullyConnectedScattering_alg1Scattering _ _)).2
    rw [← hu]
    exact norm_toLp_mulVec_of_mem_unitaryGroup hΘ u
  have hdiff_sq : ‖WithLp.toLp 2 y - WithLp.toLp 2 v‖ ^ 2 = 0 := by
    have hinner_diff : ‖WithLp.toLp 2 y - WithLp.toLp 2 v‖ ^ 2 =
        ‖WithLp.toLp 2 y‖ ^ 2 -
          2 * Complex.re (@inner ℂ _ _ (WithLp.toLp 2 v) (WithLp.toLp 2 y)) +
          ‖WithLp.toLp 2 v‖ ^ 2 := by
      have hre_symm :
          (@inner ℂ _ _ (WithLp.toLp 2 y) (WithLp.toLp 2 v)).re =
            (@inner ℂ _ _ (WithLp.toLp 2 v) (WithLp.toLp 2 y)).re := by
        rw [← inner_conj_symm (WithLp.toLp 2 y) (WithLp.toLp 2 v), Complex.conj_re]
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
      linarith
    rw [hinner_diff, hy_norm, hv, hdot]
    norm_num
  have hzero : WithLp.toLp 2 y - WithLp.toLp 2 v = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  exact congrArg WithLp.ofLp (sub_eq_zero.mp hzero)

/-- Exact optimality (`\label{eq:opt-cond-u}` & tightness of `\label{eq:PR-MIMO-UB}`):
`mimoNoDirectOptimalScattering HRI HIT` maps `u_IT` to `v_RI`, gives `‖HRI Θ HIT‖ = ‖HRI‖ * ‖HIT‖`,
and with `g = star (mimoDominantLeftSV HRI)` and `w = mimoDominantRightSV HIT` achieves the global
upper bound `PT * ‖HRI‖ ^ 2 * ‖HIT‖ ^ 2`. -/
theorem mimoNoDirectOptimalScattering_mulVec [Nonempty nI] [Nonempty nT]
    (HRI : Matrix nR nI ℂ) (HIT : Matrix nI nT ℂ) :
    mimoNoDirectOptimalScattering HRI HIT *ᵥ mimoDominantLeftSV HIT =
      mimoDominantRightSV HRI := by
  classical
  rw [mimoNoDirectOptimalScattering_def]
  exact alg1Scattering_unit_aligns (mimoDominantRightSV HRI) (mimoDominantLeftSV HIT)
    (norm_toLp_mimoDominantRightSV HRI) (norm_toLp_mimoDominantLeftSV HIT)

theorem mimoNoDirectReceivedPower_optimal [Nonempty nR] [Nonempty nI]
    [Nonempty nT] (PT : ℝ) (HRI : Matrix nR nI ℂ) (HIT : Matrix nI nT ℂ) :
    mimoReceivedPower PT (mimoChannel 0 HRI HIT (mimoNoDirectOptimalScattering HRI HIT))
        (star (mimoDominantLeftSV HRI)) (mimoDominantRightSV HIT) =
      PT * ‖HRI‖ ^ 2 * ‖HIT‖ ^ 2 := by
  rw [mimoReceivedPower_def, mimoChannel_def, zero_add, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, mulVec_mimoDominantRightSV HIT, mulVec_smul,
    mimoNoDirectOptimalScattering_mulVec HRI HIT, mulVec_smul, mulVec_mimoDominantRightSV HRI,
    smul_smul, dotProduct_smul, smul_eq_mul]
  have hnorm_sq : ((‖WithLp.toLp 2 (mimoDominantLeftSV HRI)‖ ^ 2 : ℝ) : ℂ) =
      star (mimoDominantLeftSV HRI) ⬝ᵥ mimoDominantLeftSV HRI := by
    rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((‖mimoDominantLeftSV HRI i‖ ^ 2 : ℝ) : ℂ) =
      star (mimoDominantLeftSV HRI i) * mimoDominantLeftSV HRI i
    rw [mul_comm (star _), RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hnorm_sq, norm_toLp_mimoDominantLeftSV HRI, one_pow, Complex.ofReal_one, mul_one,
    norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg HRI),
    Real.norm_of_nonneg (norm_nonneg HIT)]
  ring

theorem l2_opNorm_mimoNoDirectOptimal [Nonempty nR] [Nonempty nI] [Nonempty nT]
    (HRI : Matrix nR nI ℂ) (HIT : Matrix nI nT ℂ) :
    ‖HRI * mimoNoDirectOptimalScattering HRI HIT * HIT‖ = ‖HRI‖ * ‖HIT‖ := by
  classical
  apply le_antisymm
  · have hΘ : IsFullyConnectedScattering (mimoNoDirectOptimalScattering HRI HIT) :=
      isFullyConnectedScattering_mimoNoDirectOptimalScattering HRI HIT
    rw [isFullyConnectedScattering_iff] at hΘ
    have hΘ_norm : ‖mimoNoDirectOptimalScattering HRI HIT‖ ≤ 1 :=
      l2_opNorm_le_one_of_mem_unitaryGroup hΘ.2
    exact (Matrix.l2_opNorm_mul _ HIT).trans
      (mul_le_mul_of_nonneg_right
        ((Matrix.l2_opNorm_mul HRI _).trans
          ((mul_le_mul_of_nonneg_left hΘ_norm (norm_nonneg _)).trans_eq (mul_one _)))
        (norm_nonneg _))
  · have h1 := mimoNoDirectReceivedPower_optimal 1 HRI HIT
    have h2 := mimoReceivedPower_le_opNorm_sq (PT := 1) zero_le_one
      (mimoChannel 0 HRI HIT (mimoNoDirectOptimalScattering HRI HIT))
      (g := star (mimoDominantLeftSV HRI)) (w := mimoDominantRightSV HIT)
      (by rw [norm_toLp_star, norm_toLp_mimoDominantLeftSV]) (norm_toLp_mimoDominantRightSV HIT)
    rw [h1, mimoChannel_def, zero_add] at h2
    simp only [one_mul] at h2
    have hsq : (‖HRI‖ * ‖HIT‖) ^ 2 ≤ ‖HRI * mimoNoDirectOptimalScattering HRI HIT * HIT‖ ^ 2 := by
      nlinarith
    exact (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _) two_ne_zero).mp hsq

end MimoNoDirect

/-- Spectral (`l2_opNorm`) norm of a `1 × N_I` row matrix `Matrix.of fun _ : Unit ↦ hRI` equals
the Euclidean norm `‖WithLp.toLp 2 hRI‖`, bridging MISO received power directly to
`mimoNoDirectReceivedPower_le_upperBound`. -/
theorem l2_opNorm_unit_row {nI : Type*} [Fintype nI] [DecidableEq nI] (hRI : nI → ℂ) :
    ‖Matrix.of (fun (_ : Unit) j ↦ hRI j)‖ = ‖WithLp.toLp 2 hRI‖ := by
  let HRI : Matrix Unit nI ℂ := Matrix.of fun _ j ↦ hRI j
  have hnorm_row : ∀ x : nI → ℂ, ‖WithLp.toLp 2 (HRI *ᵥ x)‖ = ‖hRI ⬝ᵥ x‖ := by
    intro x
    have hsq : ‖WithLp.toLp 2 (HRI *ᵥ x)‖ ^ 2 = ‖hRI ⬝ᵥ x‖ ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, HRI, mulVec, dotProduct]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    change ‖WithLp.toLp 2 (HRI *ᵥ v.ofLp)‖ ≤ ‖WithLp.toLp 2 hRI‖ * ‖v‖
    rw [hnorm_row]
    have hinner : hRI ⬝ᵥ v.ofLp = @inner ℂ _ _ (WithLp.toLp 2 (star hRI)) v := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner]
    refine (norm_inner_le_norm (WithLp.toLp 2 (star hRI)) v).trans ?_
    rw [norm_toLp_star]
  · by_cases h0 : hRI = 0
    · subst h0
      have hH0 : HRI = 0 := by ext ⟨⟩ j; rfl
      change ‖WithLp.toLp 2 (0 : nI → ℂ)‖ ≤ ‖HRI‖
      rw [hH0]
      simp
    · have hpos : 0 < ‖WithLp.toLp 2 hRI‖ :=
        norm_pos_iff.mpr fun h ↦ h0 (congrArg WithLp.ofLp h)
      have hmul := HRI.l2_opNorm_mulVec (WithLp.toLp 2 (star hRI))
      change ‖WithLp.toLp 2 (HRI *ᵥ star hRI)‖ ≤ ‖HRI‖ * ‖WithLp.toLp 2 (star hRI)‖ at hmul
      rw [hnorm_row, norm_toLp_star] at hmul
      have hdot : hRI ⬝ᵥ star hRI = ((‖WithLp.toLp 2 hRI‖ ^ 2 : ℝ) : ℂ) := by
        rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change hRI i * star (hRI i) = ((‖hRI i‖ ^ 2 : ℝ) : ℂ)
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hdot, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq] at hmul
      exact le_of_mul_le_mul_right hmul hpos

/-- MISO specialization (`nR = Unit`) of `\label{eq:PR-MIMO-UB}` (`main.tex` L790): for `0 ≤ PT`,
any fully-connected scattering matrix `Θ`, unit combiner `g : Unit → ℂ` (`‖g‖₂ = 1`, e.g.,
`fun _ ↦ 1`), and unit precoder `‖w‖₂ = 1`, the MISO received power without direct link is
bounded above by `PT * ‖hRI‖₂ ^ 2 * ‖HIT‖ ^ 2`. -/
theorem misoNoDirectReceivedPower_le_upperBound {nI nT : Type*} [Fintype nI] [Fintype nT]
    [DecidableEq nI] [DecidableEq nT] {PT : ℝ} (hPT : 0 ≤ PT) (hRI : nI → ℂ)
    (HIT : Matrix nI nT ℂ) {Θ : Matrix nI nI ℂ} (hΘ : IsFullyConnectedScattering Θ)
    {g : Unit → ℂ} (hg : ‖WithLp.toLp 2 g‖ = 1) {w : nT → ℂ} (hw : ‖WithLp.toLp 2 w‖ = 1) :
    let HRI : Matrix Unit nI ℂ := Matrix.of fun _ j ↦ hRI j
    mimoReceivedPower PT (mimoChannel 0 HRI HIT Θ) g w ≤
      PT * ‖WithLp.toLp 2 hRI‖ ^ 2 * ‖HIT‖ ^ 2 := by
  intro HRI
  have h := mimoNoDirectReceivedPower_le_upperBound hPT HRI HIT hΘ hg hw
  rwa [l2_opNorm_unit_row hRI] at h

/-- MISO specialization (`nR = Unit`): `mimoNoDirectOptimalScattering HRI HIT` reduces directly to
`alg1Scattering` applied to `h_RI = (fun i ↦ HRI () i)` and `u_IT = mimoDominantLeftSV HIT`. -/
theorem misoNoDirectOptimalScattering_power {nI nT : Type*} [Fintype nI] [Fintype nT]
    [DecidableEq nT] [Nonempty nI] [Nonempty nT] (PT : ℝ) (hRI : nI → ℂ)
    (HIT : Matrix nI nT ℂ) :
    let HRI : Matrix Unit nI ℂ := Matrix.of fun _ j ↦ hRI j
    mimoReceivedPower PT (mimoChannel 0 HRI HIT (alg1Scattering hRI (mimoDominantLeftSV HIT)))
        (fun _ ↦ 1) (mimoDominantRightSV HIT) =
      PT * ‖WithLp.toLp 2 hRI‖ ^ 2 * ‖HIT‖ ^ 2 := by
  intro HRI
  rw [mimoReceivedPower_def, mimoChannel_def, zero_add, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, mulVec_mimoDominantRightSV HIT, mulVec_smul]
  have hdot : (fun _ : Unit ↦ (1 : ℂ)) ⬝ᵥ
        (HRI *ᵥ (((‖HIT‖ : ℝ) : ℂ) • (alg1Scattering hRI (mimoDominantLeftSV HIT) *ᵥ
          mimoDominantLeftSV HIT))) =
      ((‖HIT‖ : ℝ) : ℂ) *
        (hRI ⬝ᵥ (alg1Scattering hRI (mimoDominantLeftSV HIT) *ᵥ mimoDominantLeftSV HIT)) := by
    simp [dotProduct, mulVec, HRI, Finset.mul_sum, mul_left_comm]
  rw [hdot, dotProduct_alg1Scattering_mulVec, norm_toLp_mimoDominantLeftSV HIT, mul_one,
    ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg HIT) (norm_nonneg _))]
  ring

/-! ### Subsection V-B: Algorithm 2 Alternating Optimization With Direct Link -/

section AlgorithmTwo

variable {nR g m nT : Type*}

/-- Effective SISO direct channel `h_RT^eff = g ⬝ᵥ (H_RT *ᵥ w)` for fixed `(g, w)`. -/
def alg2EffectiveDirect [Fintype nR] [Fintype nT] (HRT : Matrix nR nT ℂ) (gVec : nR → ℂ)
    (wVec : nT → ℂ) : ℂ :=
  gVec ⬝ᵥ (HRT *ᵥ wVec)

/-- Effective SISO RIS-to-receiver channel `h_RI^eff = g ᵥ* H_RI` for fixed `g`. -/
def alg2EffectiveRI [Fintype nR] (HRI : Matrix nR (m × g) ℂ) (gVec : nR → ℂ) : m × g → ℂ :=
  gVec ᵥ* HRI

/-- Effective SISO transmitter-to-RIS channel `h_IT^eff = H_IT *ᵥ w` for fixed `w`. -/
def alg2EffectiveIT [Fintype nT] (HIT : Matrix (m × g) nT ℂ) (wVec : nT → ℂ) : m × g → ℂ :=
  HIT *ᵥ wVec

/-- Optimal group-connected scattering matrix update in Algorithm 2 for fixed `(g, w)`. -/
noncomputable def alg2ThetaUpdate [Fintype nR] [DecidableEq g] [Fintype m] [Fintype nT]
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ)
    (gVec : nR → ℂ) (wVec : nT → ℂ) : Matrix (m × g) (m × g) ℂ :=
  groupConnectedOptimalScattering (alg2EffectiveDirect HRT gVec wVec)
    (alg2EffectiveRI HRI gVec) (alg2EffectiveIT HIT wVec)

theorem alg2ThetaUpdate_isGroupConnected [Fintype nR] [DecidableEq g] [Fintype m] [DecidableEq m]
    [Fintype nT] (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ)
    (HIT : Matrix (m × g) nT ℂ) (gVec : nR → ℂ) (wVec : nT → ℂ) :
    IsGroupConnectedScattering (alg2ThetaUpdate HRT HRI HIT gVec wVec) :=
  isGroupConnectedScattering_groupConnectedOptimalScattering _ _ _

/-- Received power evaluation under beamformers `(g, w)` and scattering matrix `Θ` expressed in
terms of the effective SISO channel. -/
theorem mimoReceivedPower_eq_sisoReceivedPower [Fintype nR] [Fintype g] [Fintype m] [Fintype nT]
    (PT : ℝ) (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ)
    (Θ : Matrix (m × g) (m × g) ℂ) (gVec : nR → ℂ) (wVec : nT → ℂ) :
    mimoReceivedPower PT (mimoChannel HRT HRI HIT Θ) gVec wVec =
      sisoReceivedPower PT (alg2EffectiveDirect HRT gVec wVec)
        (alg2EffectiveRI HRI gVec) (alg2EffectiveIT HIT wVec) Θ := by
  rw [mimoReceivedPower_def, sisoReceivedPower_def, sisoChannel_def, mimoChannel_def,
    alg2EffectiveDirect, alg2EffectiveRI, alg2EffectiveIT]
  congr 2
  rw [add_mulVec, dotProduct_add, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, dotProduct_mulVec]

section Convergence

variable [Fintype nR] [Fintype g] [DecidableEq g] [Fintype m] [Fintype nT]
  [DecidableEq nT] [Nonempty nR] [Nonempty nT]

/-- Direct-channel initialization lower bound `\label{eq:PR-LB-dir}` achieved after the first
`Θ`-update with `w = v_RT`, `g = u_RT^H`. -/
noncomputable def alg2DirectLowerBound (PT : ℝ) (HRT : Matrix nR nT ℂ)
    (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) : ℝ :=
  PT * (‖HRT‖ + groupConnectedChannelGain
    (alg2EffectiveRI HRI (star (mimoDominantLeftSV HRT)))
    (alg2EffectiveIT HIT (mimoDominantRightSV HRT))) ^ 2

omit [DecidableEq g] in
theorem alg2DirectLowerBound_def (PT : ℝ) (HRT : Matrix nR nT ℂ)
    (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) :
    alg2DirectLowerBound PT HRT HRI HIT =
      PT * (‖HRT‖ + groupConnectedChannelGain
        (alg2EffectiveRI HRI (star (mimoDominantLeftSV HRT)))
        (alg2EffectiveIT HIT (mimoDominantRightSV HRT))) ^ 2 := by
  rfl

/-- Reflected-channel initialization power achieved after the first `Θ`-update with
`w = v_IT`, `g = u_RI^H`. -/
noncomputable def alg2ReflInitPower [DecidableEq m] [Nonempty g] [Nonempty m] (PT : ℝ)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) : ℝ :=
  PT * (‖alg2EffectiveDirect HRT (star (mimoDominantLeftSV HRI)) (mimoDominantRightSV HIT)‖ +
    groupConnectedChannelGain
      (alg2EffectiveRI HRI (star (mimoDominantLeftSV HRI)))
      (alg2EffectiveIT HIT (mimoDominantRightSV HIT))) ^ 2

theorem alg2DirectThetaUpdate_power (PT : ℝ) (HRT : Matrix nR nT ℂ)
    (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) :
    mimoReceivedPower PT
        (mimoChannel HRT HRI HIT
          (alg2ThetaUpdate HRT HRI HIT (star (mimoDominantLeftSV HRT))
            (mimoDominantRightSV HRT)))
        (star (mimoDominantLeftSV HRT)) (mimoDominantRightSV HRT) =
      alg2DirectLowerBound PT HRT HRI HIT := by
  rw [mimoReceivedPower_eq_sisoReceivedPower, alg2ThetaUpdate,
    sisoReceivedPower_groupConnectedOptimalScattering, alg2DirectLowerBound, alg2EffectiveDirect]
  congr 2
  have h1 :
      star (mimoDominantLeftSV HRT) ⬝ᵥ (HRT *ᵥ mimoDominantRightSV HRT) = ((‖HRT‖ : ℝ) : ℂ) := by
    rw [mulVec_mimoDominantRightSV HRT, dotProduct_smul, smul_eq_mul]
    have hnorm_sq : ((‖WithLp.toLp 2 (mimoDominantLeftSV HRT)‖ ^ 2 : ℝ) : ℂ) =
        star (mimoDominantLeftSV HRT) ⬝ᵥ mimoDominantLeftSV HRT := by
      rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((‖mimoDominantLeftSV HRT i‖ ^ 2 : ℝ) : ℂ) =
        star (mimoDominantLeftSV HRT i) * mimoDominantLeftSV HRT i
      rw [mul_comm (star _), RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hnorm_sq, norm_toLp_mimoDominantLeftSV HRT, one_pow, Complex.ofReal_one, mul_one]
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg HRT)]

theorem alg2ReflThetaUpdate_power [DecidableEq m] [Nonempty g] [Nonempty m] (PT : ℝ)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) :
    mimoReceivedPower PT
        (mimoChannel HRT HRI HIT
          (alg2ThetaUpdate HRT HRI HIT (star (mimoDominantLeftSV HRI))
            (mimoDominantRightSV HIT)))
        (star (mimoDominantLeftSV HRI)) (mimoDominantRightSV HIT) =
      alg2ReflInitPower PT HRT HRI HIT := by
  rw [mimoReceivedPower_eq_sisoReceivedPower, alg2ThetaUpdate,
    sisoReceivedPower_groupConnectedOptimalScattering, alg2ReflInitPower]

/-- Relation connecting `alg2ReflInitPower` to `\label{eq:PR-LB-refl}`: `g_RI = u_RI^H * H_RI`
equals `‖H_RI‖ • v_RI^H` and `h_IT = H_IT * v_IT` equals `‖H_IT‖ • u_IT`, so the reflected
initialization power equals
`PT * (‖u_RI^H * H_RT * v_IT‖ + ‖H_RI‖ * ‖H_IT‖ * ∑ k, ‖v_RI,k^H‖ * ‖u_IT,k‖) ^ 2`. -/
theorem alg2ReflInitPower_eq [DecidableEq m] [Nonempty g] [Nonempty m] (PT : ℝ)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) :
    alg2ReflInitPower PT HRT HRI HIT =
      PT * (‖alg2EffectiveDirect HRT (star (mimoDominantLeftSV HRI)) (mimoDominantRightSV HIT)‖ +
        ‖HRI‖ * ‖HIT‖ *
          groupConnectedChannelGain (star (mimoDominantRightSV HRI))
            (mimoDominantLeftSV HIT)) ^ 2 := by
  rw [alg2ReflInitPower]
  congr 2
  have hRI_eq : alg2EffectiveRI HRI (star (mimoDominantLeftSV HRI)) =
      ((‖HRI‖ : ℝ) : ℂ) • star (mimoDominantRightSV HRI) := by
    ext p
    have hconj := congrFun (conjTranspose_mulVec_mimoDominantLeftSV HRI) p
    have hstar : (star (mimoDominantLeftSV HRI) ᵥ* HRI) p =
        star ((HRIᴴ *ᵥ mimoDominantLeftSV HRI) p) := by
      simp only [vecMul, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm]
      rfl
    rw [alg2EffectiveRI, hstar, hconj, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    rfl
  have hIT_eq : alg2EffectiveIT HIT (mimoDominantRightSV HIT) =
      ((‖HIT‖ : ℝ) : ℂ) • mimoDominantLeftSV HIT := by
    rw [alg2EffectiveIT, mulVec_mimoDominantRightSV HIT]
  rw [hRI_eq, hIT_eq, groupConnectedChannelGain_def, groupConnectedChannelGain_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Pi.smul_apply, smul_eq_mul]
  have hnorm1 :
      ‖WithLp.toLp 2 (fun i ↦ ((‖HRI‖ : ℝ) : ℂ) * star (mimoDominantRightSV HRI) (i, k))‖ =
      ‖HRI‖ * ‖WithLp.toLp 2 (fun i ↦ star (mimoDominantRightSV HRI) (i, k))‖ := by
    have hsmul :
        WithLp.toLp 2 (fun i ↦ ((‖HRI‖ : ℝ) : ℂ) * star (mimoDominantRightSV HRI) (i, k)) =
          ((‖HRI‖ : ℝ) : ℂ) • WithLp.toLp 2 (fun i ↦ star (mimoDominantRightSV HRI) (i, k)) := rfl
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg HRI)]
  have hnorm2 :
      ‖WithLp.toLp 2 (fun i ↦ ((‖HIT‖ : ℝ) : ℂ) * mimoDominantLeftSV HIT (i, k))‖ =
      ‖HIT‖ * ‖WithLp.toLp 2 (fun i ↦ mimoDominantLeftSV HIT (i, k))‖ := by
    have hsmul : WithLp.toLp 2 (fun i ↦ ((‖HIT‖ : ℝ) : ℂ) * mimoDominantLeftSV HIT (i, k)) =
        ((‖HIT‖ : ℝ) : ℂ) • WithLp.toLp 2 (fun i ↦ mimoDominantLeftSV HIT (i, k)) := rfl
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg HIT)]
  rw [hnorm1, hnorm2]
  ring

/-- Initial beamformer pair `(g₀, w₀)` for Algorithm 2 comparing the direct and reflected
first-iteration bounds. -/
noncomputable def alg2InitialBeamformers [DecidableEq m] [Nonempty g] [Nonempty m] (PT : ℝ)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) :
    (nR → ℂ) × (nT → ℂ) :=
  if alg2DirectLowerBound PT HRT HRI HIT ≥ alg2ReflInitPower PT HRT HRI HIT then
    (star (mimoDominantLeftSV HRT), mimoDominantRightSV HRT)
  else
    (star (mimoDominantLeftSV HRI), mimoDominantRightSV HIT)

/-- One full iteration of Algorithm 2: given `(gVec, wVec)`, update `Θ` optimally via
`alg2ThetaUpdate`, then update `(gVec', wVec')` to the dominant singular vectors of
`HRT + HRI * Θ * HIT`. -/
noncomputable def alg2Step (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ)
    (HIT : Matrix (m × g) nT ℂ) (st : (nR → ℂ) × (nT → ℂ)) :
    ((nR → ℂ) × (nT → ℂ)) × Matrix (m × g) (m × g) ℂ :=
  let Θ := alg2ThetaUpdate HRT HRI HIT st.1 st.2
  let H := mimoChannel HRT HRI HIT Θ
  ((star (mimoDominantLeftSV H), mimoDominantRightSV H), Θ)

/-- Trajectory of Algorithm 2 beamformers indexed by iteration `k : ℕ`, starting at
`alg2InitialBeamformers`. -/
noncomputable def alg2StateSeq [DecidableEq m] [Nonempty g] [Nonempty m] (PT : ℝ)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) :
    ℕ → ((nR → ℂ) × (nT → ℂ))
  | 0 => alg2InitialBeamformers PT HRT HRI HIT
  | k + 1 => (alg2Step HRT HRI HIT (alg2StateSeq PT HRT HRI HIT k)).1

/-- Scattering matrix produced at iteration `k` of Algorithm 2. -/
noncomputable def alg2ThetaSeq [DecidableEq m] [Nonempty g] [Nonempty m] (PT : ℝ)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) (k : ℕ) :
    Matrix (m × g) (m × g) ℂ :=
  (alg2Step HRT HRI HIT (alg2StateSeq PT HRT HRI HIT k)).2

/-- Received power at the end of iteration `k` (after both the `Θ`-update and `(g, w)`-update). -/
noncomputable def alg2PowerSeq [DecidableEq m] [Nonempty g] [Nonempty m] (PT : ℝ)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) (k : ℕ) : ℝ :=
  mimoReceivedPower PT
    (mimoChannel HRT HRI HIT (alg2ThetaSeq PT HRT HRI HIT k))
    (alg2StateSeq PT HRT HRI HIT (k + 1)).1
    (alg2StateSeq PT HRT HRI HIT (k + 1)).2

theorem alg2StateSeq_unit [DecidableEq m] [Nonempty g] [Nonempty m] (PT : ℝ)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) (k : ℕ) :
    ‖WithLp.toLp 2 (alg2StateSeq PT HRT HRI HIT k).1‖ = 1 ∧
      ‖WithLp.toLp 2 (alg2StateSeq PT HRT HRI HIT k).2‖ = 1 := by
  cases k with
  | zero =>
    dsimp [alg2StateSeq, alg2InitialBeamformers]
    split_ifs
    · exact ⟨by rw [norm_toLp_star, norm_toLp_mimoDominantLeftSV], norm_toLp_mimoDominantRightSV _⟩
    · exact ⟨by rw [norm_toLp_star, norm_toLp_mimoDominantLeftSV], norm_toLp_mimoDominantRightSV _⟩
  | succ k =>
    dsimp [alg2StateSeq, alg2Step]
    exact ⟨by rw [norm_toLp_star, norm_toLp_mimoDominantLeftSV], norm_toLp_mimoDominantRightSV _⟩

theorem alg2ThetaSeq_isGroupConnected [DecidableEq m] [Nonempty g] [Nonempty m] (PT : ℝ)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) (k : ℕ) :
    IsGroupConnectedScattering (alg2ThetaSeq PT HRT HRI HIT k) :=
  alg2ThetaUpdate_isGroupConnected _ _ _ _ _

/-- At every iteration `k`, `alg2PowerSeq k` equals `PT * ‖mimoChannel HRT HRI HIT Θ_k‖ ^ 2`. -/
theorem alg2PowerSeq_eq_opNorm_sq [DecidableEq m] [Nonempty g] [Nonempty m] (PT : ℝ)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) (k : ℕ) :
    alg2PowerSeq PT HRT HRI HIT k =
      PT * ‖mimoChannel HRT HRI HIT (alg2ThetaSeq PT HRT HRI HIT k)‖ ^ 2 := by
  rw [alg2PowerSeq]
  exact mimoReceivedPower_dominantBeamformers PT _

/-- Monotonicity of Algorithm 2: for `0 ≤ PT`, the objective sequence `alg2PowerSeq` is
non-decreasing (`Monotone`), because the `Θ`-update globally maximizes over group-connected matrices
for fixed `(g, w)` and the singular-vector update globally maximizes over unit beamformers. -/
theorem alg2PowerSeq_monotone [DecidableEq m] [Nonempty g] [Nonempty m] {PT : ℝ} (hPT : 0 ≤ PT)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) :
    Monotone (alg2PowerSeq PT HRT HRI HIT) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  let st := alg2StateSeq PT HRT HRI HIT (k + 1)
  have hunit := alg2StateSeq_unit PT HRT HRI HIT (k + 1)
  have h1 : alg2PowerSeq PT HRT HRI HIT k ≤
      mimoReceivedPower PT (mimoChannel HRT HRI HIT (alg2ThetaSeq PT HRT HRI HIT (k + 1)))
        st.1 st.2 := by
    have hprev := alg2ThetaSeq_isGroupConnected PT HRT HRI HIT k
    rw [alg2PowerSeq, mimoReceivedPower_eq_sisoReceivedPower,
      mimoReceivedPower_eq_sisoReceivedPower]
    have hub := sisoReceivedPower_le_groupConnectedBound hPT (alg2EffectiveDirect HRT st.1 st.2)
      (alg2EffectiveRI HRI st.1) (alg2EffectiveIT HIT st.2) hprev
    have hopt : sisoReceivedPower PT (alg2EffectiveDirect HRT st.1 st.2)
        (alg2EffectiveRI HRI st.1) (alg2EffectiveIT HIT st.2)
        (alg2ThetaSeq PT HRT HRI HIT (k + 1)) =
        PT * (‖alg2EffectiveDirect HRT st.1 st.2‖ +
          groupConnectedChannelGain (alg2EffectiveRI HRI st.1)
            (alg2EffectiveIT HIT st.2)) ^ 2 := by
      rw [alg2ThetaSeq, alg2Step, alg2ThetaUpdate]
      exact sisoReceivedPower_groupConnectedOptimalScattering _ _ _ _
    exact hub.trans_eq hopt.symm
  have h2 : mimoReceivedPower PT
        (mimoChannel HRT HRI HIT (alg2ThetaSeq PT HRT HRI HIT (k + 1))) st.1 st.2 ≤
      alg2PowerSeq PT HRT HRI HIT (k + 1) := by
    rw [alg2PowerSeq_eq_opNorm_sq]
    exact mimoReceivedPower_le_opNorm_sq hPT _ hunit.1 hunit.2
  exact h1.trans h2

/-- First-iteration lower bound:
`max (alg2DirectLowerBound, alg2ReflInitPower) ≤ alg2PowerSeq 0`. -/
theorem max_lowerBound_le_alg2PowerSeq_zero [DecidableEq m] [Nonempty g] [Nonempty m] {PT : ℝ}
    (hPT : 0 ≤ PT) (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ)
    (HIT : Matrix (m × g) nT ℂ) :
    max (alg2DirectLowerBound PT HRT HRI HIT) (alg2ReflInitPower PT HRT HRI HIT) ≤
      alg2PowerSeq PT HRT HRI HIT 0 := by
  have hΘ : alg2ThetaSeq PT HRT HRI HIT 0 =
      alg2ThetaUpdate HRT HRI HIT (alg2InitialBeamformers PT HRT HRI HIT).1
        (alg2InitialBeamformers PT HRT HRI HIT).2 := rfl
  have hinit_power :
      mimoReceivedPower PT (mimoChannel HRT HRI HIT (alg2ThetaSeq PT HRT HRI HIT 0))
          (alg2InitialBeamformers PT HRT HRI HIT).1
          (alg2InitialBeamformers PT HRT HRI HIT).2 =
        max (alg2DirectLowerBound PT HRT HRI HIT) (alg2ReflInitPower PT HRT HRI HIT) := by
    rw [hΘ]
    dsimp only [alg2InitialBeamformers]
    split_ifs with hcmp
    · rw [alg2DirectThetaUpdate_power, max_eq_left hcmp]
    · rw [alg2ReflThetaUpdate_power, max_eq_right (le_of_not_ge hcmp)]
  have hstep_le :
      mimoReceivedPower PT (mimoChannel HRT HRI HIT (alg2ThetaSeq PT HRT HRI HIT 0))
          (alg2InitialBeamformers PT HRT HRI HIT).1
          (alg2InitialBeamformers PT HRT HRI HIT).2 ≤
        alg2PowerSeq PT HRT HRI HIT 0 := by
    rw [alg2PowerSeq_eq_opNorm_sq]
    have h0 := alg2StateSeq_unit PT HRT HRI HIT 0
    exact mimoReceivedPower_le_opNorm_sq hPT _ h0.1 h0.2
  exact hinit_power.symm.trans_le hstep_le

/-- Global upper bound on Algorithm 2: for every iteration `k` (and `0 ≤ PT`),
`alg2PowerSeq k ≤ PT * (‖HRT‖ + ‖HRI‖ * ‖HIT‖) ^ 2`. -/
theorem alg2PowerSeq_le_bound [DecidableEq m] [Nonempty g] [Nonempty m] {PT : ℝ} (hPT : 0 ≤ PT)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) (k : ℕ) :
    alg2PowerSeq PT HRT HRI HIT k ≤ PT * (‖HRT‖ + ‖HRI‖ * ‖HIT‖) ^ 2 := by
  rw [alg2PowerSeq_eq_opNorm_sq]
  have hΘ := (alg2ThetaSeq_isGroupConnected PT HRT HRI HIT k).isFullyConnectedScattering
  rw [isFullyConnectedScattering_iff] at hΘ
  have hΘ_norm : ‖alg2ThetaSeq PT HRT HRI HIT k‖ ≤ 1 :=
    l2_opNorm_le_one_of_mem_unitaryGroup hΘ.2
  have hmul : ‖HRI * alg2ThetaSeq PT HRT HRI HIT k * HIT‖ ≤ ‖HRI‖ * ‖HIT‖ :=
    (Matrix.l2_opNorm_mul _ HIT).trans
      (mul_le_mul_of_nonneg_right
        ((Matrix.l2_opNorm_mul HRI _).trans
          ((mul_le_mul_of_nonneg_left hΘ_norm (norm_nonneg _)).trans_eq (mul_one _)))
        (norm_nonneg _))
  have hchan_norm : ‖mimoChannel HRT HRI HIT (alg2ThetaSeq PT HRT HRI HIT k)‖ ≤
      ‖HRT‖ + ‖HRI‖ * ‖HIT‖ := by
    rw [mimoChannel_def]
    exact (norm_add_le HRT _).trans (add_le_add_right hmul _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hchan_norm 2) hPT

/-- Convergence of Algorithm 2: since `alg2PowerSeq` is monotone and bounded above by
`PT * (‖HRT‖ + ‖HRI‖ * ‖HIT‖) ^ 2`, it converges to its supremum
`L ≤ PT * (‖HRT‖ + ‖HRI‖ * ‖HIT‖) ^ 2`. -/
theorem tendsto_alg2PowerSeq [DecidableEq m] [Nonempty g] [Nonempty m] {PT : ℝ} (hPT : 0 ≤ PT)
    (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ) (HIT : Matrix (m × g) nT ℂ) :
    ∃ L : ℝ,
      Filter.Tendsto (alg2PowerSeq PT HRT HRI HIT) Filter.atTop (nhds L) ∧
        max (alg2DirectLowerBound PT HRT HRI HIT) (alg2ReflInitPower PT HRT HRI HIT) ≤ L ∧
        L ≤ PT * (‖HRT‖ + ‖HRI‖ * ‖HIT‖) ^ 2 := by
  have hbdd : BddAbove (Set.range (alg2PowerSeq PT HRT HRI HIT)) :=
    ⟨PT * (‖HRT‖ + ‖HRI‖ * ‖HIT‖) ^ 2,
      by rintro _ ⟨k, rfl⟩; exact alg2PowerSeq_le_bound hPT _ _ _ k⟩
  have hmono := alg2PowerSeq_monotone hPT HRT HRI HIT
  refine ⟨⨆ k, alg2PowerSeq PT HRT HRI HIT k, tendsto_atTop_ciSup hmono hbdd, ?_, ?_⟩
  · exact (max_lowerBound_le_alg2PowerSeq_zero hPT HRT HRI HIT).trans (le_ciSup hbdd 0)
  · exact ciSup_le fun k ↦ alg2PowerSeq_le_bound hPT HRT HRI HIT k

/-- Additive finite stopping guarantee for Algorithm 2: for any tolerance `0 < ε`, the absolute
increment `alg2PowerSeq (k + 1) - alg2PowerSeq k` eventually becomes smaller than `ε`. -/
theorem exists_alg2_eps_termination [DecidableEq m] [Nonempty g] [Nonempty m] {PT : ℝ}
    (hPT : 0 ≤ PT) (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ)
    (HIT : Matrix (m × g) nT ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, alg2PowerSeq PT HRT HRI HIT (k + 1) - alg2PowerSeq PT HRT HRI HIT k < ε := by
  obtain ⟨L, htend, _, _⟩ := tendsto_alg2PowerSeq hPT HRT HRI HIT
  have hdiff : Filter.Tendsto
      (fun k ↦ alg2PowerSeq PT HRT HRI HIT (k + 1) - alg2PowerSeq PT HRT HRI HIT k)
      Filter.atTop (nhds (L - L)) :=
    (htend.comp (Filter.tendsto_add_atTop_nat 1)).sub htend
  rw [sub_self] at hdiff
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hdiff).2 ε hε).exists
  exact ⟨k, hk⟩

/-- Fractional-increase stopping guarantee for Algorithm 2 (`\label{alg:theta-mimo}`): whenever the
initial iteration achieves strictly positive received power `0 < alg2PowerSeq 0` (and `0 ≤ PT`),
every iterate satisfies `0 < alg2PowerSeq k` and for any tolerance `0 < ε` the fractional increase
`(alg2PowerSeq (k + 1) - alg2PowerSeq k) / alg2PowerSeq k` falls below `ε` in finitely many
iterations. -/
theorem exists_alg2_fractional_eps_termination [DecidableEq m] [Nonempty g] [Nonempty m] {PT : ℝ}
    (hPT : 0 ≤ PT) (HRT : Matrix nR nT ℂ) (HRI : Matrix nR (m × g) ℂ)
    (HIT : Matrix (m × g) nT ℂ) (hpos : 0 < alg2PowerSeq PT HRT HRI HIT 0) {ε : ℝ}
    (hε : 0 < ε) :
    (∀ k : ℕ, 0 < alg2PowerSeq PT HRT HRI HIT k) ∧
      ∃ k : ℕ,
        (alg2PowerSeq PT HRT HRI HIT (k + 1) - alg2PowerSeq PT HRT HRI HIT k) /
          alg2PowerSeq PT HRT HRI HIT k < ε := by
  have hmono := alg2PowerSeq_monotone hPT HRT HRI HIT
  have hpos_all : ∀ k : ℕ, 0 < alg2PowerSeq PT HRT HRI HIT k :=
    fun k ↦ hpos.trans_le (hmono (Nat.zero_le k))
  refine ⟨hpos_all, ?_⟩
  obtain ⟨k, hk⟩ := exists_alg2_eps_termination hPT HRT HRI HIT (mul_pos hε hpos)
  refine ⟨k, (div_lt_iff₀ (hpos_all k)).mpr ?_⟩
  exact hk.trans_le (mul_le_mul_of_nonneg_left (hmono (Nat.zero_le k)) hε.le)

end Convergence

end AlgorithmTwo

end Papers.arxiv_2211_06117
