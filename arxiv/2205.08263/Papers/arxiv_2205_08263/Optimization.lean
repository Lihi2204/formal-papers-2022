module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Kariminezhad, Soheil Gherekhloo,
Aydin Sezgin, "Contact-less Material Probing with Distributed Sensors: Joint Sensing and
Communication Optimization", arXiv:2205.08263 (v1), https://arxiv.org/abs/2205.08263.
Original paper copyright (c) 2022 Ali Kariminezhad, Soheil Gherekhloo, Aydin Sezgin,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Optimization.GeometricProgramming.Condensation
public import Mathlib.Analysis.Complex.Arg
public import Papers.arxiv_2205_08263.Receivers
import Mathlib.Tactic.FinCases

/-!
# Contact-less Material Probing with Distributed Sensors: Joint MRC Optimization and Lemma 1

Formalization of Section V-A (`\label{Sec:optimizationProblem}`, Problem (24) `\eqref{A1}`,
`\eqref{A11}`–`\eqref{A13}`, `\eqref{INSR}`, and Lemma 1 `\label{Lemma_1}`) and Appendix A
(`\label{App_1}`, Eqs. (30), (37)–(39), `\eqref{Lemma1A}`) of Ali Kariminezhad, Soheil Gherekhloo,
and Aydin Sezgin, *Contact-less Material Probing with Distributed Sensors: Joint Sensing and
Communication Optimization* (`arXiv:2205.08263v1`) in `namespace Papers.arxiv_2205_08263`.

## Main declarations

- **Joint Power-and-Amplification Parameterization and Problem (24) (Subsection V-A,
  `\eqref{A1}`, `\eqref{A11}`–`\eqref{A13}`, `\eqref{INSR}`)**:
  - `jointParam`, `txPowerOf`, `sensorAmpOf`, `isPositiveVec_jointParam_iff`,
    `isPositiveVec_sum_iff`.
  - `totalPowerCost`, `jointTotalPowerCost`, `isPosynomialFun_jointTotalPowerCost`.
  - `linearIncidentPower`, `mrcSinr`, `IsMrcJointFeasible`.
  - `sinr_le_iff_invSinr_le_one`, `mrcSinr_ge_iff_invSinr_le_one` (Eq. (29), `\eqref{INSR}`).
  - `isPosynomialFun_linearIncidentPower`, `isPosynomialFun_mrcFcNoisePower`,
    `isPosynomialFun_mrcSensorNoisePower`, `isPosynomialFun_mrcDesiredPower`.
- **Lemma 1 and Appendix A (`\label{App_1}`, Eqs. (30), (37)–(39),
  `\eqref{Lemma1A}`)**:
  - `mrcCrossCoeff`, `mrcInterferenceGamma`, `mrcInterferenceGamma_eq_double_sum`,
    `mrcInterferenceGamma_eq_diag_add_offDiag`, `mrcCrossCoeff_add_swap` (`\eqref{Lemma1A}`),
    `mrcInterferencePower_eq_sum_mrcCrossCoeff`.
  - `isSignomialFun_mrcInterferenceGamma`, `isSignomialFun_mrcInterferencePower`.
  - `SatisfiesPhasePosynomialCond`, `satisfiesPhasePosynomialCond_iff_arg_mem_interval`,
    `isPosynomialFun_mrcInterferencePower_of_satisfiesPhasePosynomialCond`,
    `not_isPosynomialFun_mrcInterferencePower_witness`.

## Source correspondence

- Subsection V-A, Eqs. (24)–(29) (`\eqref{A1}`,
  `\eqref{A11}`–`\eqref{A13}`, `\eqref{des}`–`\eqref{nfc}`, `\eqref{INSR}`):
  `jointParam`, `totalPowerCost`, `mrcSinr`, `IsMrcJointFeasible`,
  `mrcSinr_ge_iff_invSinr_le_one`, `isPosynomialFun_mrcDesiredPower`,
  `isPosynomialFun_mrcSensorNoisePower`, `isPosynomialFun_mrcFcNoisePower`.
- Subsection V-A, Lemma 1 and Appendix A, Eqs. (30),
  (37)–(39) (`\eqref{Lemma1A}`): `mrcCrossCoeff`, `mrcInterferenceGamma`,
  `mrcInterferenceGamma_eq_double_sum`, `mrcInterferenceGamma_eq_diag_add_offDiag`,
  `isSignomialFun_mrcInterferencePower`, `SatisfiesPhasePosynomialCond`,
  `satisfiesPhasePosynomialCond_iff_arg_mem_interval`,
  `isPosynomialFun_mrcInterferencePower_of_satisfiesPhasePosynomialCond`,
  `not_isPosynomialFun_mrcInterferencePower_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_08263

open Filter Finset Matrix Set
open scoped InnerProductSpace

private theorem mul_star_self_complex (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  norm_cast

/-! ### 1. Joint Parameterization and Problem (24) (`\eqref{A1}`, `\eqref{INSR}`) -/

/-- Combined optimization parameter vector $x = (p, \alpha) : \mathrm{Fin}\,N_t \oplus
\mathrm{Fin}\,K \to \mathbb{R}$ stacking transmit powers $p$ and sensor amplifications $\alpha$
(Section V-A, Eq. (24), `\eqref{A1}` of `arXiv:2205.08263v1`). -/
def jointParam {N_t K : ℕ} (p : Fin N_t → ℝ) (α : Fin K → ℝ) : Fin N_t ⊕ Fin K → ℝ :=
  Sum.elim p α

/-- Definitional expansion of `jointParam`. -/
theorem jointParam_def {N_t K : ℕ} (p : Fin N_t → ℝ) (α : Fin K → ℝ) :
    jointParam p α = Sum.elim p α := rfl

/-- Evaluation of `jointParam` on a transmit power index `Sum.inl j`. -/
@[simp, grind =]
theorem jointParam_inl {N_t K : ℕ} (p : Fin N_t → ℝ) (α : Fin K → ℝ) (j : Fin N_t) :
    jointParam p α (Sum.inl j) = p j := rfl

/-- Evaluation of `jointParam` on a sensor amplification index `Sum.inr k`. -/
@[simp, grind =]
theorem jointParam_inr {N_t K : ℕ} (p : Fin N_t → ℝ) (α : Fin K → ℝ) (k : Fin K) :
    jointParam p α (Sum.inr k) = α k := rfl

/-- Transmit power projection $p_j = x(\mathrm{inl}\,j)$ from $x : \mathrm{Fin}\,N_t \oplus
\mathrm{Fin}\,K \to \mathbb{R}$. -/
def txPowerOf {N_t K : ℕ} (x : Fin N_t ⊕ Fin K → ℝ) (j : Fin N_t) : ℝ :=
  x (Sum.inl j)

/-- Definitional expansion of `txPowerOf`. -/
theorem txPowerOf_def {N_t K : ℕ} (x : Fin N_t ⊕ Fin K → ℝ) :
    txPowerOf x = fun j ↦ x (Sum.inl j) := rfl

/-- Pointwise evaluation of `txPowerOf`. -/
@[simp, grind =]
theorem txPowerOf_apply {N_t K : ℕ} (x : Fin N_t ⊕ Fin K → ℝ) (j : Fin N_t) :
    txPowerOf x j = x (Sum.inl j) := rfl

/-- Sensor amplification projection $\alpha_k = x(\mathrm{inr}\,k)$ from
$x : \mathrm{Fin}\,N_t \oplus \mathrm{Fin}\,K \to \mathbb{R}$. -/
def sensorAmpOf {N_t K : ℕ} (x : Fin N_t ⊕ Fin K → ℝ) (k : Fin K) : ℝ :=
  x (Sum.inr k)

/-- Definitional expansion of `sensorAmpOf`. -/
theorem sensorAmpOf_def {N_t K : ℕ} (x : Fin N_t ⊕ Fin K → ℝ) :
    sensorAmpOf x = fun k ↦ x (Sum.inr k) := rfl

/-- Pointwise evaluation of `sensorAmpOf`. -/
@[simp, grind =]
theorem sensorAmpOf_apply {N_t K : ℕ} (x : Fin N_t ⊕ Fin K → ℝ) (k : Fin K) :
    sensorAmpOf x k = x (Sum.inr k) := rfl

/-- Projecting the transmit power block from `jointParam p α` recovers `p`. -/
@[simp, grind =]
theorem txPowerOf_jointParam {N_t K : ℕ} (p : Fin N_t → ℝ) (α : Fin K → ℝ) :
    txPowerOf (jointParam p α) = p := rfl

/-- Projecting the sensor amplification block from `jointParam p α` recovers `α`. -/
@[simp, grind =]
theorem sensorAmpOf_jointParam {N_t K : ℕ} (p : Fin N_t → ℝ) (α : Fin K → ℝ) :
    sensorAmpOf (jointParam p α) = α := rfl

/-- Recombining `txPowerOf x` and `sensorAmpOf x` via `jointParam` recovers `x`. -/
@[simp, grind =]
theorem jointParam_txPowerOf_sensorAmpOf {N_t K : ℕ} (x : Fin N_t ⊕ Fin K → ℝ) :
    jointParam (txPowerOf x) (sensorAmpOf x) = x := by
  ext (j | k) <;> rfl

/-- Strict positivity of `jointParam p α` is equivalent to coordinatewise positivity of `p` and
`α`. -/
@[simp, grind =]
theorem isPositiveVec_jointParam_iff {N_t K : ℕ} {p : Fin N_t → ℝ} {α : Fin K → ℝ} :
    Optimization.IsPositiveVec (jointParam p α) ↔ (∀ j, 0 < p j) ∧ (∀ k, 0 < α k) := by
  rw [Optimization.isPositiveVec_iff, Sum.forall]; rfl

/-- Strict positivity of `x : Fin N_t ⊕ Fin K → ℝ` in terms of `txPowerOf x` and `sensorAmpOf x`. -/
theorem isPositiveVec_sum_iff {N_t K : ℕ} {x : Fin N_t ⊕ Fin K → ℝ} :
    Optimization.IsPositiveVec x ↔
      (∀ j, 0 < txPowerOf x j) ∧ (∀ k, 0 < sensorAmpOf x k) := by
  rw [Optimization.isPositiveVec_iff, Sum.forall]; rfl

/-- Each transmit power coordinate projection `x ↦ txPowerOf x j` is a generalized monomial. -/
theorem isMonomialFun_txPowerOf {N_t K : ℕ} (j : Fin N_t) :
    Optimization.IsMonomialFun (fun x : Fin N_t ⊕ Fin K → ℝ ↦ txPowerOf x j) :=
  Optimization.isMonomialFun_coord (Sum.inl j)

/-- Each sensor amplification coordinate projection `x ↦ sensorAmpOf x k` is a generalized
monomial. -/
theorem isMonomialFun_sensorAmpOf {N_t K : ℕ} (k : Fin K) :
    Optimization.IsMonomialFun (fun x : Fin N_t ⊕ Fin K → ℝ ↦ sensorAmpOf x k) :=
  Optimization.isMonomialFun_coord (Sum.inr k)

/-- Each transmit power coordinate projection `x ↦ txPowerOf x j` is a posynomial. -/
theorem isPosynomialFun_txPowerOf {N_t K : ℕ} (j : Fin N_t) :
    Optimization.IsPosynomialFun (fun x : Fin N_t ⊕ Fin K → ℝ ↦ txPowerOf x j) :=
  Optimization.isPosynomialFun_coord (Sum.inl j)

/-- Each sensor amplification coordinate projection `x ↦ sensorAmpOf x k` is a posynomial. -/
theorem isPosynomialFun_sensorAmpOf {N_t K : ℕ} (k : Fin K) :
    Optimization.IsPosynomialFun (fun x : Fin N_t ⊕ Fin K → ℝ ↦ sensorAmpOf x k) :=
  Optimization.isPosynomialFun_coord (Sum.inr k)

/-- Total transmit-power-plus-sensor-amplification objective
$E(p, \alpha) = \sum_{j=1}^{N^t} p_j + \sum_{k=1}^K \alpha_k$ minimized in Problem (24)
(`\eqref{A1}`) and tracked as $E^{(q)}$ in Algorithms 1 and 2 (`\label{alg:MRC}`,
`\label{alg:MMSE}` of `arXiv:2205.08263v1`). -/
def totalPowerCost {N_t K : ℕ} (p : Fin N_t → ℝ) (α : Fin K → ℝ) : ℝ :=
  (∑ j : Fin N_t, p j) + (∑ k : Fin K, α k)

/-- Definitional expansion of `totalPowerCost`. -/
theorem totalPowerCost_def {N_t K : ℕ} (p : Fin N_t → ℝ) (α : Fin K → ℝ) :
    totalPowerCost p α = (∑ j : Fin N_t, p j) + (∑ k : Fin K, α k) := rfl

/-- Joint-vector form `jointTotalPowerCost x = totalPowerCost (txPowerOf x) (sensorAmpOf x)`. -/
def jointTotalPowerCost {N_t K : ℕ} (x : Fin N_t ⊕ Fin K → ℝ) : ℝ :=
  totalPowerCost (txPowerOf x) (sensorAmpOf x)

/-- Definitional expansion of `jointTotalPowerCost`. -/
theorem jointTotalPowerCost_def {N_t K : ℕ} (x : Fin N_t ⊕ Fin K → ℝ) :
    jointTotalPowerCost x = totalPowerCost (txPowerOf x) (sensorAmpOf x) := rfl

/-- Evaluation of `jointTotalPowerCost` on `jointParam p α`. -/
@[simp, grind =]
theorem jointTotalPowerCost_jointParam {N_t K : ℕ} (p : Fin N_t → ℝ) (α : Fin K → ℝ) :
    jointTotalPowerCost (jointParam p α) = totalPowerCost p α := rfl

/-- `jointTotalPowerCost x` equals the sum of all coordinates of `x` over `Fin N_t ⊕ Fin K`. -/
theorem jointTotalPowerCost_eq_sum {N_t K : ℕ} (x : Fin N_t ⊕ Fin K → ℝ) :
    jointTotalPowerCost x = ∑ idx : Fin N_t ⊕ Fin K, x idx := by
  rw [jointTotalPowerCost_def, totalPowerCost_def, Fintype.sum_sum_type]; rfl

/-- Nonnegativity of `totalPowerCost` for nonnegative `p` and `α`. -/
theorem totalPowerCost_nonneg {N_t K : ℕ} {p : Fin N_t → ℝ} {α : Fin K → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hα : ∀ k, 0 ≤ α k) : 0 ≤ totalPowerCost p α :=
  add_nonneg (Finset.sum_nonneg fun j _ ↦ hp j) (Finset.sum_nonneg fun k _ ↦ hα k)

/-- Nonnegativity of `jointTotalPowerCost` on the strictly positive orthant. -/
theorem jointTotalPowerCost_nonneg {N_t K : ℕ} {x : Fin N_t ⊕ Fin K → ℝ}
    (hx : Optimization.IsPositiveVec x) : 0 ≤ jointTotalPowerCost x :=
  totalPowerCost_nonneg (fun j ↦ hx.nonneg (Sum.inl j)) (fun k ↦ hx.nonneg (Sum.inr k))

/-- `jointTotalPowerCost` is a posynomial on `StrictPosOrthant (Fin N_t ⊕ Fin K)`. -/
theorem isPosynomialFun_jointTotalPowerCost {N_t K : ℕ} :
    Optimization.IsPosynomialFun (jointTotalPowerCost (N_t := N_t) (K := K)) :=
  (Optimization.IsPosynomialFun.sum Finset.univ fun idx _ ↦
    Optimization.isPosynomialFun_coord idx).congr fun x _ ↦ (jointTotalPowerCost_eq_sum x).symm

/-- Linear incident power model $\delta_i(p) = \sum_{m=1}^{N^t} G_{i, m} p_m$ at object $i \in
\mathcal{N}$ (Eqs. (11)–(12), `\eqref{pPrime1}`–`\eqref{pPrime2}` of `arXiv:2205.08263v1`). -/
def linearIncidentPower {N N_t : ℕ} (G : Fin N → Fin N_t → ℝ) (p : Fin N_t → ℝ) (i : Fin N) : ℝ :=
  ∑ m : Fin N_t, G i m * p m

/-- Definitional expansion of `linearIncidentPower`. -/
theorem linearIncidentPower_def {N N_t : ℕ} (G : Fin N → Fin N_t → ℝ) (p : Fin N_t → ℝ) :
    linearIncidentPower G p = fun i ↦ ∑ m : Fin N_t, G i m * p m := rfl

/-- Pointwise evaluation of `linearIncidentPower`. -/
@[simp, grind =]
theorem linearIncidentPower_apply {N N_t : ℕ} (G : Fin N → Fin N_t → ℝ) (p : Fin N_t → ℝ)
    (i : Fin N) : linearIncidentPower G p i = ∑ m : Fin N_t, G i m * p m := rfl

/-- `paperIncidentPower` (Eqs. (11)–(12)) is an instance of `linearIncidentPower` with gain matrix
`paperPowerGain`. -/
theorem paperIncidentPower_eq_linearIncidentPower {M M' N_t N_c : ℕ}
    (ν : Fin (N_t + N_c) → ℝ) (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M'))
    (p : Fin N_t → ℝ) :
    paperIncidentPower ν a p = linearIncidentPower (paperPowerGain ν a) p := by
  ext j; exact paperIncidentPower_eq_sum_paperPowerGain ν a p j

/-- `mrtIncidentPower` is an instance of `linearIncidentPower` with gain matrix
$G_{j, i} = |\langle \mathbf{a}_j, \mathbf{u}_i\rangle|^2$. -/
theorem mrtIncidentPower_eq_linearIncidentPower {M M' N_t N_c : ℕ}
    (a : Fin (N_t + N_c) → EuclideanSpace ℂ (Fin M × Fin M')) (p : Fin N_t → ℝ) :
    mrtIncidentPower a p =
      linearIncidentPower (fun j i ↦ ‖⟪a j, mrtBeamVec (a (Fin.castAdd N_c i))⟫_ℂ‖ ^ 2) p := by
  ext j; rw [mrtIncidentPower_def, linearIncidentPower_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Nonnegativity of `linearIncidentPower` when $G_{i, m} \ge 0$ and $p_m \ge 0$. -/
theorem linearIncidentPower_nonneg {N N_t : ℕ} {G : Fin N → Fin N_t → ℝ} {i : Fin N}
    (hG : ∀ m, 0 ≤ G i m) {p : Fin N_t → ℝ} (hp : ∀ m, 0 ≤ p m) :
    0 ≤ linearIncidentPower G p i :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hG m) (hp m)

/-- Strict positivity of `linearIncidentPower G p i` when $G_{i, m} \ge 0$, $p_m > 0$, and some
beam $m_0$ has $G_{i, m_0} > 0$. -/
theorem linearIncidentPower_pos {N N_t : ℕ} {G : Fin N → Fin N_t → ℝ} {i : Fin N}
    (hG : ∀ m, 0 ≤ G i m) {m₀ : Fin N_t} (hGm₀ : 0 < G i m₀)
    {p : Fin N_t → ℝ} (hp : ∀ m, 0 < p m) : 0 < linearIncidentPower G p i :=
  lt_of_lt_of_le (mul_pos hGm₀ (hp m₀))
    (Finset.single_le_sum (fun m _ ↦ mul_nonneg (hG m) (hp m).le) (Finset.mem_univ m₀))

/-- When $G_{i, m} \ge 0$, `x ↦ linearIncidentPower G (txPowerOf x) i` is a posynomial. -/
theorem isPosynomialFun_linearIncidentPower {N N_t K : ℕ} {G : Fin N → Fin N_t → ℝ} {i : Fin N}
    (hG : ∀ m, 0 ≤ G i m) :
    Optimization.IsPosynomialFun
      (fun x : Fin N_t ⊕ Fin K → ℝ ↦ linearIncidentPower G (txPowerOf x) i) :=
  Optimization.IsPosynomialFun.sum Finset.univ fun m _ ↦
    (isPosynomialFun_txPowerOf m).smul_nonneg (hG m)

/-- Closed-form Maximum-Ratio Combining (MRC) SINR
$\rho_j^{(\mathrm{MR})} = \frac{\Sigma_{j_{\mathrm{des}}}}{\Sigma_{j_{\mathrm{int}}} +
\Sigma_{j_{n_{\mathrm{s}}}} + \Sigma_{j_{n_{\mathrm{fc}}}}}$ for object $j$ (Section V-A,
Eqs. (24)–(28), `\eqref{des}`–`\eqref{nfc}` of `arXiv:2205.08263v1`). -/
noncomputable def mrcSinr {K R N : ℕ} (δ Q : Fin N → ℝ) (α σ_sq_s : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) : ℝ :=
  mrcDesiredPower (δ j) (Q j) α (g j) f /
    (mrcInterferencePower δ Q α g f j + mrcSensorNoisePower α σ_sq_s (g j) f +
      mrcFcNoisePower σ_fc_sq α (g j) f)

/-- Definitional expansion of `mrcSinr`. -/
theorem mrcSinr_def {K R N : ℕ} (δ Q : Fin N → ℝ) (α σ_sq_s : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) :
    mrcSinr δ Q α σ_sq_s g f σ_fc_sq j =
      mrcDesiredPower (δ j) (Q j) α (g j) f /
        (mrcInterferencePower δ Q α g f j + mrcSensorNoisePower α σ_sq_s (g j) f +
          mrcFcNoisePower σ_fc_sq α (g j) f) := rfl

/-- Under $\alpha_k \ge 0$, `objectSinr` evaluated at `mrcCombiner` coincides with `mrcSinr`. -/
theorem objectSinr_mrcCombiner_eq_mrcSinr {K R N : ℕ} (δ Q : Fin N → ℝ)
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) (σ_sq_s : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq : ℝ) (j : Fin N) :
    objectSinr δ Q (fun i ↦ vmaciChannelVec α (g i) f) α σ_sq_s f σ_fc_sq j
        (mrcCombiner α (g j) f) =
      mrcSinr δ Q α σ_sq_s g f σ_fc_sq j :=
  objectSinr_mrcCombiner_eq δ Q hα σ_sq_s g f σ_fc_sq j

/-- Feasibility predicate for the joint MRC optimization problem Problem (24) (`\eqref{A1}`,
`\eqref{A11}`–`\eqref{A13}`, `\eqref{INSR}` of `arXiv:2205.08263v1`), with $N_t$ target objects
(`Fin.castAdd N_c j`) and $N_c$ clutter objects (`Fin.natAdd N_t c`): SINR demands $\psi_j$ are
enforced strictly on target objects $j \in \mathcal{N}^t$ while all $N_t + N_c$ objects contribute
interference inside `mrcSinr`. -/
def IsMrcJointFeasible {K R N_t N_c : ℕ}
    (G : Fin (N_t + N_c) → Fin N_t → ℝ) (Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ)
    (σ_sq_s : Fin K → ℝ) (g : Fin (N_t + N_c) → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq P_max α_max : ℝ) (p : Fin N_t → ℝ) (α : Fin K → ℝ) : Prop :=
  (∀ m : Fin N_t, 0 < p m) ∧ (∀ k : Fin K, 0 < α k) ∧
    (∀ j : Fin N_t,
      ψ j ≤ mrcSinr (linearIncidentPower G p) Q α σ_sq_s g f σ_fc_sq (Fin.castAdd N_c j)) ∧
    (∑ m : Fin N_t, p m ≤ P_max) ∧ (∀ k : Fin K, α k ≤ α_max)

/-- Definitional expansion of `IsMrcJointFeasible`. -/
theorem isMrcJointFeasible_def {K R N_t N_c : ℕ}
    (G : Fin (N_t + N_c) → Fin N_t → ℝ) (Q : Fin (N_t + N_c) → ℝ) (ψ : Fin N_t → ℝ)
    (σ_sq_s : Fin K → ℝ) (g : Fin (N_t + N_c) → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq P_max α_max : ℝ) (p : Fin N_t → ℝ) (α : Fin K → ℝ) :
    IsMrcJointFeasible G Q ψ σ_sq_s g f σ_fc_sq P_max α_max p α =
      ((∀ m : Fin N_t, 0 < p m) ∧ (∀ k : Fin K, 0 < α k) ∧
        (∀ j : Fin N_t,
          ψ j ≤ mrcSinr (linearIncidentPower G p) Q α σ_sq_s g f σ_fc_sq (Fin.castAdd N_c j)) ∧
        (∑ m : Fin N_t, p m ≤ P_max) ∧ (∀ k : Fin K, α k ≤ α_max)) := rfl

/-- Equivalence between the SINR constraint $\psi_j \le \frac{\Sigma_{\mathrm{des}}}
{\Sigma_{\mathrm{int}} + \Sigma_{n_{\mathrm{s}}} + \Sigma_{n_{\mathrm{fc}}}}$ (`\eqref{A11}`) and
the inverse-SINR inequality $\frac{\psi_j(\Sigma_{\mathrm{int}} + \Sigma_{n_{\mathrm{s}}} +
\Sigma_{n_{\mathrm{fc}}})}{\Sigma_{\mathrm{des}}} \le 1$ (Eq. (29), `\eqref{INSR}`). -/
theorem sinr_le_iff_invSinr_le_one {ψ s_des s_int s_ns s_nfc : ℝ}
    (hdes : 0 < s_des) (hden : 0 < s_int + s_ns + s_nfc) :
    ψ ≤ s_des / (s_int + s_ns + s_nfc) ↔ ψ * (s_int + s_ns + s_nfc) / s_des ≤ 1 := by
  rw [le_div_iff₀ hden, div_le_iff₀ hdes, one_mul]

/-- Equivalence between the MRC SINR constraint $\psi_j \le \rho_j^{(\mathrm{MR})}$ (`\eqref{A11}`)
and the inverse-SINR inequality (Eq. (29), `\eqref{INSR}` of `arXiv:2205.08263v1`). -/
theorem mrcSinr_ge_iff_invSinr_le_one {K R N : ℕ}
    (δ Q : Fin N → ℝ) (α σ_sq_s : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R))
    (σ_fc_sq ψ_j : ℝ) (j : Fin N)
    (hdes : 0 < mrcDesiredPower (δ j) (Q j) α (g j) f)
    (hden : 0 < mrcInterferencePower δ Q α g f j + mrcSensorNoisePower α σ_sq_s (g j) f +
      mrcFcNoisePower σ_fc_sq α (g j) f) :
    ψ_j ≤ mrcSinr δ Q α σ_sq_s g f σ_fc_sq j ↔
      ψ_j * (mrcInterferencePower δ Q α g f j + mrcSensorNoisePower α σ_sq_s (g j) f +
        mrcFcNoisePower σ_fc_sq α (g j) f) /
        mrcDesiredPower (δ j) (Q j) α (g j) f ≤ 1 := by
  rw [mrcSinr_def]; exact sinr_le_iff_invSinr_le_one hdes hden

/-- The weighted sensor channel gain sum $\sum_{k=1}^K \alpha_k |g_{j k}|^2 \|\mathbf{f}_k\|_2^2$
is a posynomial on `StrictPosOrthant (Fin N_t ⊕ Fin K)`. -/
theorem isPosynomialFun_mrcChannelGainSum {K R N_t : ℕ}
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    Optimization.IsPosynomialFun
      (fun x : Fin N_t ⊕ Fin K → ℝ ↦ ∑ k : Fin K, sensorAmpOf x k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2) := by
  refine Optimization.IsPosynomialFun.sum Finset.univ fun k _ ↦ ?_
  exact ((isPosynomialFun_sensorAmpOf k).smul_nonneg
    (α := ‖g_j k‖ ^ 2 * ‖f k‖ ^ 2) (by positivity)).congr fun x _ ↦ by ring

/-- When $\sigma_{\mathrm{fc}}^2 \ge 0$, the MRC fusion-center thermal noise power
$\Sigma_{j_{n_{\mathrm{fc}}}}$ (Eq. (28), `\eqref{nfc}`) is a posynomial in $(p, \alpha)$. -/
theorem isPosynomialFun_mrcFcNoisePower {K R N_t : ℕ} {σ_fc_sq : ℝ} (hfc : 0 ≤ σ_fc_sq)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    Optimization.IsPosynomialFun
      (fun x : Fin N_t ⊕ Fin K → ℝ ↦ mrcFcNoisePower σ_fc_sq (sensorAmpOf x) g_j f) :=
  ((isPosynomialFun_mrcChannelGainSum (N_t := N_t) g_j f).smul_nonneg hfc).congr fun x _ ↦
    (mrcFcNoisePower_def σ_fc_sq (sensorAmpOf x) g_j f).symm

/-- When $\sigma_{n_k}^2 \ge 0$, the MRC amplified sensor noise power
$\Sigma_{j_{n_{\mathrm{s}}}}$ (Eq. (27), `\eqref{ns}`) is a posynomial in $(p, \alpha)$. -/
theorem isPosynomialFun_mrcSensorNoisePower {K R N_t : ℕ} {σ_sq_s : Fin K → ℝ}
    (hσ : ∀ k, 0 ≤ σ_sq_s k) (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    Optimization.IsPosynomialFun
      (fun x : Fin N_t ⊕ Fin K → ℝ ↦ mrcSensorNoisePower (sensorAmpOf x) σ_sq_s g_j f) := by
  refine (Optimization.IsPosynomialFun.sum Finset.univ fun k _ ↦
    ((isPosynomialFun_sensorAmpOf k).pow 2).smul_nonneg
      (α := σ_sq_s k * ‖g_j k‖ ^ 2 * ‖f k‖ ^ 4)
      (by have := hσ k; positivity)).congr fun x _ ↦ ?_
  rw [mrcSensorNoisePower_def]; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- When $G_{j, m} \ge 0$ and $Q_j \ge 0$, the MRC desired signal power $\Sigma_{j_{\mathrm{des}}}$
(Eq. (25), `\eqref{des}`) under $\delta_j(p) = \sum_{m=1}^{N^t} G_{j, m} p_m$ is a posynomial in
$(p, \alpha)$. -/
theorem isPosynomialFun_mrcDesiredPower {K R N N_t : ℕ}
    {G : Fin N → Fin N_t → ℝ} {j : Fin N} (hG : ∀ m, 0 ≤ G j m) {Q_j : ℝ} (hQ : 0 ≤ Q_j)
    (g_j : Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) :
    Optimization.IsPosynomialFun
      (fun x : Fin N_t ⊕ Fin K → ℝ ↦
        mrcDesiredPower (linearIncidentPower G (txPowerOf x) j) Q_j (sensorAmpOf x) g_j f) := by
  refine (((isPosynomialFun_linearIncidentPower hG).smul_nonneg hQ).mul
    ((isPosynomialFun_mrcChannelGainSum (N_t := N_t) g_j f).pow 2)).congr fun x _ ↦ ?_
  rw [mrcDesiredPower_def]; ring

/-! ### 2. Lemma 1 and Appendix A (`\label{App_1}`, Eqs. (30), (37)–(39)) -/

/-- Cross-sensor correlation coefficient
$C_{j, i, k, l} = \|\mathbf{f}_k\|_2^2 \|\mathbf{f}_l\|_2^2 \mathrm{Re}(g_{j k} g_{i k}^*
g_{j l}^* g_{i l})$ (Appendix A, Eqs. (37)–(38), `\eqref{Lemma1A}` of `arXiv:2205.08263v1`). -/
noncomputable def mrcCrossCoeff {K R N : ℕ} (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j i : Fin N) (k l : Fin K) : ℝ :=
  ‖f k‖ ^ 2 * ‖f l‖ ^ 2 * (g j k * star (g i k) * star (g j l) * g i l).re

/-- Definitional expansion of `mrcCrossCoeff`. -/
theorem mrcCrossCoeff_def {K R N : ℕ} (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j i : Fin N) (k l : Fin K) :
    mrcCrossCoeff g f j i k l =
      ‖f k‖ ^ 2 * ‖f l‖ ^ 2 * (g j k * star (g i k) * star (g j l) * g i l).re := rfl

/-- Symmetry of `mrcCrossCoeff` under exchanging sensor indices $k$ and $l$. -/
theorem mrcCrossCoeff_symm {K R N : ℕ} (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j i : Fin N) (k l : Fin K) :
    mrcCrossCoeff g f j i l k = mrcCrossCoeff g f j i k l := by
  rw [mrcCrossCoeff_def, mrcCrossCoeff_def]
  have hconj : star (g j k * star (g i k) * star (g j l) * g i l) =
      g j l * star (g i l) * star (g j k) * g i k := by
    simp only [star_mul, star_star]; ring
  have hre : (g j l * star (g i l) * star (g j k) * g i k).re =
      (g j k * star (g i k) * star (g j l) * g i l).re := by
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [hre]; ring

/-- Diagonal evaluation ($k = l$) of `mrcCrossCoeff`:
$C_{j, i, k, k} = \|\mathbf{f}_k\|_2^4 |g_{j k}|^2 |g_{i k}|^2$ (Appendix A, line 532). -/
theorem mrcCrossCoeff_self {K R N : ℕ} (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j i : Fin N) (k : Fin K) :
    mrcCrossCoeff g f j i k k = ‖f k‖ ^ 4 * ‖g j k‖ ^ 2 * ‖g i k‖ ^ 2 := by
  rw [mrcCrossCoeff_def]
  have hprod : g j k * star (g i k) * star (g j k) * g i k =
      ((‖g j k‖ ^ 2 * ‖g i k‖ ^ 2 : ℝ) : ℂ) := by
    calc
      g j k * star (g i k) * star (g j k) * g i k
        = (g j k * star (g j k)) * (g i k * star (g i k)) := by ring
      _ = ((‖g j k‖ ^ 2 * ‖g i k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_star_self_complex, mul_star_self_complex]; push_cast; ring
  rw [hprod, Complex.ofReal_re]; ring

/-- Every diagonal coefficient `mrcCrossCoeff g f j i k k` is nonnegative. -/
theorem mrcCrossCoeff_self_nonneg {K R N : ℕ} (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j i : Fin N) (k : Fin K) :
    0 ≤ mrcCrossCoeff g f j i k k := by
  rw [mrcCrossCoeff_self]; positivity

/-- Off-diagonal conjugate-pair identity of Appendix A, Eq. (38) (`\eqref{Lemma1A}`). -/
theorem mrcCrossCoeff_add_swap {K R N : ℕ} (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (α : Fin K → ℝ) (j i : Fin N) (k l : Fin K) :
    (α k : ℂ) * (α l : ℂ) * (‖f k‖ ^ 2 : ℂ) * (‖f l‖ ^ 2 : ℂ) *
        (g j k * star (g i k) * star (g j l) * g i l +
          star (g j k) * g i k * g j l * star (g i l)) =
      ((2 * α k * α l * mrcCrossCoeff g f j i k l : ℝ) : ℂ) := by
  set z : ℂ := g j k * star (g i k) * star (g j l) * g i l
  have hstar : star (g j k) * g i k * g j l * star (g i l) = star z := by
    simp only [z, star_mul, star_star]; ring
  have hadd : z + star z = ((2 * z.re : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
  rw [hstar, hadd, mrcCrossCoeff_def]; push_cast; ring

/-- Inner quadratic form
$\Gamma_{j, i}(\boldsymbol{\alpha}) =
\left|\sum_{k=1}^K \alpha_k g_{j k} g_{i k}^* \|\mathbf{f}_k\|_2^2\right|^2$
of the MRC interference expression (Appendix A, Eq. (37) of `arXiv:2205.08263v1`). -/
noncomputable def mrcInterferenceGamma {K R N : ℕ} (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j i : Fin N) (α : Fin K → ℝ) : ℝ :=
  ‖∑ k : Fin K, (α k : ℂ) * g j k * star (g i k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2

/-- Definitional expansion of `mrcInterferenceGamma`. -/
theorem mrcInterferenceGamma_def {K R N : ℕ} (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j i : Fin N) (α : Fin K → ℝ) :
    mrcInterferenceGamma g f j i α =
      ‖∑ k : Fin K, (α k : ℂ) * g j k * star (g i k) * (‖f k‖ ^ 2 : ℂ)‖ ^ 2 := rfl

/-- Representation of `mrcInterferencePower` in terms of `mrcInterferenceGamma` (Eq. (37)). -/
theorem mrcInterferencePower_eq_sum_gamma {K R N : ℕ} (δ Q : Fin N → ℝ) (α : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N) :
    mrcInterferencePower δ Q α g f j =
      ∑ i ∈ Finset.univ.erase j, δ i * Q i * mrcInterferenceGamma g f j i α := by
  rw [mrcInterferencePower_def]; rfl

/-- **Appendix A Double-Sum Expansion of $\Gamma_{j, i}(\boldsymbol{\alpha})$** (Eqs. (37)–(38) of
`arXiv:2205.08263v1`). -/
theorem mrcInterferenceGamma_eq_double_sum {K R N : ℕ} (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j i : Fin N) (α : Fin K → ℝ) :
    mrcInterferenceGamma g f j i α =
      ∑ k : Fin K, ∑ l : Fin K, α k * α l * mrcCrossCoeff g f j i k l := by
  rw [mrcInterferenceGamma_def]
  set S : ℂ := ∑ k : Fin K, (α k : ℂ) * g j k * star (g i k) * (‖f k‖ ^ 2 : ℂ)
  have hnorm : ‖S‖ ^ 2 = (S * star S).re := by
    rw [mul_star_self_complex S, Complex.ofReal_re]
  rw [hnorm]
  have hprod : S * star S =
      ∑ k : Fin K, ∑ l : Fin K,
        ((α k * α l * ‖f k‖ ^ 2 * ‖f l‖ ^ 2 : ℝ) : ℂ) *
          (g j k * star (g i k) * star (g j l) * g i l) := by
    simp only [S, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [star_mul, star_star]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_pow]
    push_cast; ring
  rw [hprod, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mrcCrossCoeff_def]
  ring

/-- Decomposition of $\Gamma_{j, i}(\boldsymbol{\alpha})$ into diagonal ($k = l$) and off-diagonal
($k \neq l$) terms (Appendix A, lines 532–538). -/
theorem mrcInterferenceGamma_eq_diag_add_offDiag {K R N : ℕ} (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j i : Fin N) (α : Fin K → ℝ) :
    mrcInterferenceGamma g f j i α =
      (∑ k : Fin K, α k ^ 2 * ‖f k‖ ^ 4 * ‖g j k‖ ^ 2 * ‖g i k‖ ^ 2) +
        ∑ k : Fin K, ∑ l ∈ Finset.univ.erase k, α k * α l * mrcCrossCoeff g f j i k l := by
  rw [mrcInterferenceGamma_eq_double_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), mrcCrossCoeff_self]; ring

/-- Full Appendix A expansion of `mrcInterferencePower` into $K^2$ cross-sensor terms per
interferer $i \neq j$. -/
theorem mrcInterferencePower_eq_sum_mrcCrossCoeff {K R N : ℕ} (δ Q : Fin N → ℝ) (α : Fin K → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N) :
    mrcInterferencePower δ Q α g f j =
      ∑ i ∈ Finset.univ.erase j,
        δ i * Q i * ∑ k : Fin K, ∑ l : Fin K, α k * α l * mrcCrossCoeff g f j i k l := by
  rw [mrcInterferencePower_eq_sum_gamma]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [mrcInterferenceGamma_eq_double_sum]

/-- `x ↦ mrcInterferenceGamma g f j i (sensorAmpOf x)` is a signomial on
`StrictPosOrthant (Fin N_t ⊕ Fin K)`. -/
theorem isSignomialFun_mrcInterferenceGamma {K R N N_t : ℕ} (g : Fin N → Fin K → ℂ)
    (f : Fin K → EuclideanSpace ℂ (Fin R)) (j i : Fin N) :
    Optimization.IsSignomialFun
      (fun x : Fin N_t ⊕ Fin K → ℝ ↦ mrcInterferenceGamma g f j i (sensorAmpOf x)) := by
  refine (Optimization.IsSignomialFun.sum Finset.univ fun k _ ↦
    Optimization.IsSignomialFun.sum Finset.univ fun l _ ↦
      (((isMonomialFun_sensorAmpOf k).isSignomialFun.mul
        (isMonomialFun_sensorAmpOf l).isSignomialFun).smul
          (mrcCrossCoeff g f j i k l))).congr fun x _ ↦ ?_
  rw [mrcInterferenceGamma_eq_double_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Lemma 1, Part 1** (`\label{Lemma_1}`, Appendix A `\label{App_1}` of `arXiv:2205.08263v1`):
under any linear incident power model $\delta_i(p) = \sum_{m=1}^{N^t} G_{i, m} p_m$, the MRC
interference power $\Sigma_{j_{\mathrm{int}}}$ is a signomial function in $(p, \alpha)$. -/
theorem isSignomialFun_mrcInterferencePower {K R N N_t : ℕ}
    (G : Fin N → Fin N_t → ℝ) (Q : Fin N → ℝ)
    (g : Fin N → Fin K → ℂ) (f : Fin K → EuclideanSpace ℂ (Fin R)) (j : Fin N) :
    Optimization.IsSignomialFun
      (fun x : Fin N_t ⊕ Fin K → ℝ ↦
        mrcInterferencePower
          (fun i ↦ ∑ m : Fin N_t, G i m * txPowerOf x m) Q (sensorAmpOf x) g f j) := by
  have hsum : Optimization.IsSignomialFun
      (fun x : Fin N_t ⊕ Fin K → ℝ ↦
        ∑ i ∈ Finset.univ.erase j,
          (Q i * ∑ m : Fin N_t, G i m * txPowerOf x m) *
            mrcInterferenceGamma g f j i (sensorAmpOf x)) :=
    Optimization.IsSignomialFun.sum (Finset.univ.erase j) fun i _ ↦
      ((Optimization.IsSignomialFun.sum Finset.univ fun m _ ↦
        (isMonomialFun_txPowerOf m).isSignomialFun.smul (G i m)).smul (Q i)).mul
          (isSignomialFun_mrcInterferenceGamma g f j i)
  refine hsum.congr fun x _ ↦ ?_
  rw [mrcInterferencePower_eq_sum_gamma]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Phase condition of Lemma 1 (Eq. (30) and Appendix A, Eq. (39) of `arXiv:2205.08263v1`):
$\mathrm{Re}(g_{j k} g_{j l}^* g_{i k}^* g_{i l}) \ge 0$ for all $i \neq j$ and $k, l \in
\mathcal{K}$. -/
def SatisfiesPhasePosynomialCond {K N : ℕ} (g : Fin N → Fin K → ℂ) (j : Fin N) : Prop :=
  ∀ i ≠ j, ∀ k l : Fin K, 0 ≤ (g j k * star (g j l) * star (g i k) * g i l).re

/-- Definitional expansion of `SatisfiesPhasePosynomialCond`. -/
theorem satisfiesPhasePosynomialCond_def {K N : ℕ} (g : Fin N → Fin K → ℂ) (j : Fin N) :
    SatisfiesPhasePosynomialCond g j =
      (∀ i ≠ j, ∀ k l : Fin K, 0 ≤ (g j k * star (g j l) * star (g i k) * g i l).re) := rfl

/-- Characterization of `SatisfiesPhasePosynomialCond`. -/
@[grind =]
theorem satisfiesPhasePosynomialCond_iff {K N : ℕ} {g : Fin N → Fin K → ℂ} {j : Fin N} :
    SatisfiesPhasePosynomialCond g j ↔
      ∀ i ≠ j, ∀ k l : Fin K, 0 ≤ (g j k * star (g j l) * star (g i k) * g i l).re := Iff.rfl

/-- `SatisfiesPhasePosynomialCond g j` is equivalent to requiring nonnegativity for distinct sensors
$k \neq l$ (matching Lemma 1 in `arXiv:2205.08263v1`). -/
theorem satisfiesPhasePosynomialCond_iff_ne {K N : ℕ} (g : Fin N → Fin K → ℂ) (j : Fin N) :
    SatisfiesPhasePosynomialCond g j ↔
      ∀ i ≠ j, ∀ k l : Fin K, k ≠ l → 0 ≤ (g j k * star (g j l) * star (g i k) * g i l).re := by
  refine ⟨fun h i hij k l _ ↦ h i hij k l, fun h i hij k l ↦ ?_⟩
  by_cases hkl : k = l
  · subst hkl
    have hdiag : g j k * star (g j k) * star (g i k) * g i k =
        ((‖g j k‖ ^ 2 * ‖g i k‖ ^ 2 : ℝ) : ℂ) := by
      calc
        g j k * star (g j k) * star (g i k) * g i k
          = (g j k * star (g j k)) * (g i k * star (g i k)) := by ring
        _ = ((‖g j k‖ ^ 2 * ‖g i k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_star_self_complex, mul_star_self_complex]; push_cast; ring
    rw [hdiag, Complex.ofReal_re]; positivity
  · exact h i hij k l hkl

/-- For any complex number $z \in \mathbb{C}$, $\mathrm{Re}(z) \ge 0 \iff \cos(\mathrm{arg}\,z)
\ge 0$. -/
theorem complex_re_nonneg_iff_cos_arg_nonneg (z : ℂ) :
    0 ≤ z.re ↔ 0 ≤ Real.cos z.arg := by
  by_cases hz : z = 0
  · subst hz; simp [Complex.arg_zero]
  · have hre : z.re = ‖z‖ * Real.cos z.arg := by
      rw [Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    rw [hre]; exact mul_nonneg_iff_of_pos_left (norm_pos_iff.mpr hz)

/-- For any complex number $z \in \mathbb{C}$, $\mathrm{Re}(z) \ge 0 \iff \mathrm{arg}\,z \in
[-\pi / 2, \pi / 2]$. -/
theorem complex_re_nonneg_iff_arg_mem_Icc (z : ℂ) :
    0 ≤ z.re ↔ -Real.pi / 2 ≤ z.arg ∧ z.arg ≤ Real.pi / 2 := by
  rw [complex_re_nonneg_iff_cos_arg_nonneg]
  refine ⟨fun hcos ↦ ?_, fun ⟨h1, h2⟩ ↦ Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩⟩
  have hgt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have hle : z.arg ≤ Real.pi := Complex.arg_le_pi z
  constructor
  · by_contra! hlt
    have hcos_neg : Real.cos (-z.arg) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos])
    rw [Real.cos_neg] at hcos_neg; linarith
  · by_contra! hgt2
    have hcos_neg : Real.cos z.arg < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt2 (by linarith [Real.pi_pos])
    linarith

/-- For any complex number $z \in \mathbb{C}$, $\mathrm{Re}(z) \ge 0$ if and only if there exists
$\psi \in \mathbb{Z}$ such that $2 \psi \pi - \frac{\pi}{2} \le \mathrm{arg}\,z \le
2 \psi \pi + \frac{\pi}{2}$ (Eq. (30) and Appendix A, Eq. (39) of `arXiv:2205.08263v1`). -/
theorem complex_re_nonneg_iff_exists_int_arg_interval (z : ℂ) :
    0 ≤ z.re ↔
      ∃ ψ : ℤ,
        2 * (ψ : ℝ) * Real.pi - Real.pi / 2 ≤ z.arg ∧
          z.arg ≤ 2 * (ψ : ℝ) * Real.pi + Real.pi / 2 := by
  refine ⟨fun hre ↦ ?_, fun ⟨ψ, h1, h2⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := (complex_re_nonneg_iff_arg_mem_Icc z).mp hre
    exact ⟨0, by linarith, by linarith⟩
  · rw [complex_re_nonneg_iff_cos_arg_nonneg]
    have hshift : Real.cos z.arg = Real.cos (z.arg - 2 * (ψ : ℝ) * Real.pi) := by
      have harg : z.arg = (z.arg - 2 * (ψ : ℝ) * Real.pi) + (ψ : ℝ) * (2 * Real.pi) := by ring
      conv_lhs => rw [harg, Real.cos_add_int_mul_two_pi]
    rw [hshift]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

/-- Equivalence between `SatisfiesPhasePosynomialCond g j` and the phase-angle interval condition
$2 \psi \pi - \frac{\pi}{2} \le \measuredangle(g_{j k} g_{j l}^* g_{i k}^* g_{i l}) \le
2 \psi \pi + \frac{\pi}{2}$ of Lemma 1 (Eq. (30) and Appendix A, Eq. (39) of
`arXiv:2205.08263v1`). -/
theorem satisfiesPhasePosynomialCond_iff_arg_mem_interval {K N : ℕ}
    (g : Fin N → Fin K → ℂ) (j : Fin N) :
    SatisfiesPhasePosynomialCond g j ↔
      ∀ i ≠ j, ∀ k l : Fin K,
        ∃ ψ : ℤ,
          2 * (ψ : ℝ) * Real.pi - Real.pi / 2 ≤
              (g j k * star (g j l) * star (g i k) * g i l).arg ∧
            (g j k * star (g j l) * star (g i k) * g i l).arg ≤
              2 * (ψ : ℝ) * Real.pi + Real.pi / 2 := by
  simp only [SatisfiesPhasePosynomialCond, complex_re_nonneg_iff_exists_int_arg_interval]

/-- Under `SatisfiesPhasePosynomialCond g j`, every cross-sensor coefficient
`mrcCrossCoeff g f j i k l` with $i \neq j$ is nonnegative. -/
theorem mrcCrossCoeff_nonneg_of_satisfiesPhasePosynomialCond {K R N : ℕ}
    {g : Fin N → Fin K → ℂ} (f : Fin K → EuclideanSpace ℂ (Fin R))
    {j : Fin N} (hphase : SatisfiesPhasePosynomialCond g j)
    {i : Fin N} (hij : i ≠ j) (k l : Fin K) :
    0 ≤ mrcCrossCoeff g f j i k l := by
  rw [mrcCrossCoeff_def]
  have hcomm : g j k * star (g i k) * star (g j l) * g i l =
      g j k * star (g j l) * star (g i k) * g i l := by ring
  rw [hcomm]; exact mul_nonneg (by positivity) (hphase i hij k l)

/-- **Lemma 1, Part 2** (`\label{Lemma_1}`, Appendix A `\label{App_1}` of `arXiv:2205.08263v1`):
if `SatisfiesPhasePosynomialCond g j` holds (Eq. (30) / Eq. (39)) and $G_{i, m} \ge 0$,
$Q_i \ge 0$, then $\Sigma_{j_{\mathrm{int}}}$ is a posynomial in $(p, \alpha)$. -/
theorem isPosynomialFun_mrcInterferencePower_of_satisfiesPhasePosynomialCond {K R N N_t : ℕ}
    {G : Fin N → Fin N_t → ℝ} (hG : ∀ i m, 0 ≤ G i m) {Q : Fin N → ℝ} (hQ : ∀ i, 0 ≤ Q i)
    {g : Fin N → Fin K → ℂ} (f : Fin K → EuclideanSpace ℂ (Fin R))
    {j : Fin N} (hphase : SatisfiesPhasePosynomialCond g j) :
    Optimization.IsPosynomialFun
      (fun x : Fin N_t ⊕ Fin K → ℝ ↦
        mrcInterferencePower
          (fun i ↦ ∑ m : Fin N_t, G i m * txPowerOf x m) Q (sensorAmpOf x) g f j) := by
  refine (Optimization.IsPosynomialFun.sum (Finset.univ.erase j) fun i hi ↦
    ((isPosynomialFun_linearIncidentPower (hG i)).smul_nonneg (hQ i)).mul
      (Optimization.IsPosynomialFun.sum Finset.univ fun k _ ↦
        Optimization.IsPosynomialFun.sum Finset.univ fun l _ ↦
          ((isPosynomialFun_sensorAmpOf k).mul (isPosynomialFun_sensorAmpOf l)).smul_nonneg
            (mrcCrossCoeff_nonneg_of_satisfiesPhasePosynomialCond f hphase
              (Finset.ne_of_mem_erase hi) k l))).congr fun x _ ↦ ?_
  rw [mrcInterferencePower_eq_sum_mrcCrossCoeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [linearIncidentPower_apply]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Concrete Non-Posynomiality Witness for Lemma 1**: for $N^t = 1, N = 2, K = 2, R = 1$ with
$G_{i, m} = 1, Q_i = 1, \|\mathbf{f}_k\|_2 = 1$ and $g_{0, 0} = 1, g_{0, 1} = 1, g_{1, 0} = 1,
g_{1, 1} = -1$, $\Sigma_{0_{\mathrm{int}}}(p, \alpha) = p_0 (\alpha_0 - \alpha_1)^2$ vanishes at
$(1, 1, 1)$ and equals $1 \neq 0$ at $(1, 2, 1)$, so it is a signomial that is not a posynomial. -/
theorem not_isPosynomialFun_mrcInterferencePower_witness :
    let G : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let Q : Fin 2 → ℝ := fun _ ↦ 1
    let f : Fin 2 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let g : Fin 2 → Fin 2 → ℂ := fun i k ↦ if i = 1 ∧ k = 1 then -1 else 1
    let F : (Fin 1 ⊕ Fin 2 → ℝ) → ℝ :=
      fun x ↦ mrcInterferencePower
        (fun i ↦ ∑ m : Fin 1, G i m * txPowerOf x m) Q (sensorAmpOf x) g f 0
    Optimization.IsSignomialFun F ∧
      ¬ SatisfiesPhasePosynomialCond g 0 ∧
      ¬ Optimization.IsPosynomialFun F := by
  intro G Q f g F
  have hsig : Optimization.IsSignomialFun F := isSignomialFun_mrcInterferencePower G Q g f 0
  have hnot_phase : ¬ SatisfiesPhasePosynomialCond g 0 := by
    intro hphase
    have h01 := hphase 1 (by decide) 0 1
    have hval : (g 0 0 * star (g 0 1) * star (g 1 0) * g 1 1).re = -1 := by
      change ((1 : ℂ) * star (1 : ℂ) * star (1 : ℂ) * (-1 : ℂ)).re = -1; norm_num
    linarith
  have hfk (k : Fin 2) : (‖f k‖ ^ 2 : ℂ) = 1 := by
    have hsq : ‖f k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      change ‖(1 : ℂ)‖ ^ 2 = 1; norm_num
    exact_mod_cast hsq
  have hF_eval (p₀ α₀ α₁ : ℝ) :
      F (jointParam (fun _ : Fin 1 ↦ p₀) ![α₀, α₁]) = p₀ * (α₀ - α₁) ^ 2 := by
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    simp only [F, mrcInterferencePower_def, herase, Finset.sum_singleton, Fin.sum_univ_one,
      Fin.sum_univ_two, G, Q, txPowerOf_jointParam, sensorAmpOf_jointParam,
      Matrix.cons_val_zero, Matrix.cons_val_one, hfk, mul_one, one_mul]
    have hg00 : g 0 0 = 1 := rfl
    have hg01 : g 0 1 = 1 := rfl
    have hg10 : g 1 0 = 1 := rfl
    have hg11 : g 1 1 = -1 := rfl
    rw [hg00, hg01, hg10, hg11]
    have hinner : (α₀ : ℂ) * 1 * star (1 : ℂ) + (α₁ : ℂ) * 1 * star (-1 : ℂ) =
        ((α₀ - α₁ : ℝ) : ℂ) := by
      simp only [star_one, star_neg]; push_cast; ring
    rw [hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let x₀ : Fin 1 ⊕ Fin 2 → ℝ := jointParam (fun _ ↦ 1) ![1, 1]
  let x₁ : Fin 1 ⊕ Fin 2 → ℝ := jointParam (fun _ ↦ 1) ![2, 1]
  have hx₀ : Optimization.IsPositiveVec x₀ := by
    rw [isPositiveVec_jointParam_iff]
    refine ⟨fun _ ↦ one_pos, fun k ↦ ?_⟩; fin_cases k <;> norm_num
  have hx₁ : Optimization.IsPositiveVec x₁ := by
    rw [isPositiveVec_jointParam_iff]
    refine ⟨fun _ ↦ one_pos, fun k ↦ ?_⟩; fin_cases k <;> norm_num
  have hFx₀ : F x₀ = 0 := by dsimp [x₀]; rw [hF_eval 1 1 1]; norm_num
  have hFx₁ : F x₁ ≠ 0 := by dsimp [x₁]; rw [hF_eval 1 2 1]; norm_num
  exact ⟨hsig, hnot_phase,
    Optimization.not_isPosynomialFun_of_eq_zero_of_ne_zero hx₀ hx₁ hFx₀ hFx₁⟩

/-- **Concrete Positive Witness for Lemma 1 Phase Condition**: for $N = 2, K = 2$ with complex
channels $g_0 = (1, i)$ and $g_1 = (2, 3i)$, every four-channel product
$g_{j k} g_{j l}^* g_{i k}^* g_{i l}$ has nonnegative real part ($4, 6,$ or $9$), so
`SatisfiesPhasePosynomialCond g j` holds for both $j \in \{0, 1\}$. -/
theorem exists_satisfiesPhasePosynomialCond_witness :
    let g : Fin 2 → Fin 2 → ℂ := ![![1, Complex.I], ![2, 3 * Complex.I]]
    ∀ j : Fin 2, SatisfiesPhasePosynomialCond g j := by
  intro g j i hij k l
  have h00 : g 0 0 = 1 := rfl
  have h01 : g 0 1 = Complex.I := rfl
  have h10 : g 1 0 = 2 := rfl
  have h11 : g 1 1 = 3 * Complex.I := rfl
  fin_cases j <;> fin_cases i
  · exact absurd rfl hij
  · fin_cases k <;> fin_cases l <;> simp [h00, h01, h10, h11, Complex.conj_I]
  · fin_cases k <;> fin_cases l <;> simp [h00, h01, h10, h11, Complex.conj_I]
  · exact absurd rfl hij

end Papers.arxiv_2205_08263
