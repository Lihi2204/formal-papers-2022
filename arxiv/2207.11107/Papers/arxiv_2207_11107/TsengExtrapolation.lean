module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buris Tongnoi, "Tseng's Algorithm with
   Extrapolation from the Past Endowed with Variable Metrics and Error Terms",
   arXiv:2207.11107 (v1), https://arxiv.org/abs/2207.11107. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.VariableMetricFejer
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import TauCeti.Topology.Algebra.Module.WeakSpace

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Variable-Metric Tseng's Algorithm with Extrapolation from the Past and Error Terms

Formalization of the general extrapolated Tseng scheme and Section 3 of Buris Tongnoi,
*Tseng's Algorithm with Extrapolation from the Past Endowed with Variable Metrics and Error Terms*
(`arXiv:2207.11107v1`), proved under standard Lean axioms on canonical Hilbert-space monotone
operator and variable-metric carriers from `PaperLib`.

## Source correspondence

Anchored to `arXiv_Upload_var_metric_Tseng.tex`:
- Section 1, `\label{Tseng_Algor}` and Eq. (12) (`Tseng-General`, lines 126–146):
  `tsengGeneralY`, `tsengGeneralNextX`, `tsengClassicalStep`, `tsengGeneralNextX_self`,
  `tsengGeneralY_extrapolation_succ`.
- Section 3, Eq. (13) (`\label{set_para1}`, lines 312–320):
  `tsengEPState`, `tsengEPX`, `tsengEPPPrev`, `tsengEPY`, `tsengEPP`, `tsengEPQ`,
  `tsengEP_resolvent_eq`, `tsengEPP_eq_resolvent_gamma`, `tsengEPX_succ_eq`.
- Section 3, Theorem 10 (`\label{Thm_TengEP_variable_Error}`, lines 306–327
  and proof lines 357–855): `tsengEP_convergence_of_opNorm_le`, `tsengEP_convergence`.
- Section 3, Remark 11 (`\label{Alg to OGDA}`, lines 329–353):
  `tsengEPP_zero_ac`, `tsengEPX_succ_zero_ac`, `resolvent_smul_id_image_one`,
  `tsengEPP_zero_id_succ`, `tsengEPP_ogda_const_succ`,
  `tsengEP_errorFree_convergence_of_opNorm_le`, `tsengEP_errorFree_convergence`,
  `tsengEP_errorFree_const_convergence_of_opNorm_le`, `tsengEP_errorFree_const_convergence`.
- Intended-domain non-vacuity witness on a non-cocoercive skew-symmetric monotone operator,
  set-valued normal cone, time-varying metrics, and nonzero summable errors:
  `tsengSkewRot`, `tsengEP_noncocoercive_witness`.

## Formalization Notes

- Section 3, Remark 11(iii) (`\label{Alg to OGDA}`, line 349): the source asserts error-free
  convergence under $0 < \gamma_n < (2\mu\beta)^{-1}$ and $\liminf_n \gamma_n > 0$. Lean's
  `tsengEP_errorFree_convergence*` theorems require a uniform strict ceiling
  $\gamma_n \le \lambda < (2\mu\beta)^{-1}$ (or constant $0 < \gamma < (2\mu\beta)^{-1}$);
  `tsengEP_remark11_iii_counterexample` (`StepSizeSharpness.lean`) proves that the un-uniformized
  bound fails even on $\mathbb{R}^2$ (`README.md#formalization-notes` §3).
-/

@[expose] public section

namespace Papers.arxiv_2207_11107

open Bornology ContinuousLinearMap Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### General Extrapolated Tseng Step -/

section GeneralTseng
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Backward-forward intermediate point $y = J_{\gamma A}(x - \gamma B(z))$ of the general
extrapolated Tseng update. -/
noncomputable def tsengGeneralY (A : H → Set H) (B : H → H) (γ : ℝ) (x z : H) : H :=
  resolvent A γ (x - γ • B z)

/-- Definitional unfolding of `tsengGeneralY`. -/
theorem tsengGeneralY_def (A : H → Set H) (B : H → H) (γ : ℝ) :
    tsengGeneralY A B γ = fun x z ↦ resolvent A γ (x - γ • B z) := rfl

/-- Pointwise evaluation of `tsengGeneralY`. -/
@[simp, grind =] theorem tsengGeneralY_apply (A : H → Set H) (B : H → H) (γ : ℝ) (x z : H) :
    tsengGeneralY A B γ x z = resolvent A γ (x - γ • B z) := rfl

/-- Next iterate $x_+ = y + \gamma(B(z) - B(y))$ of the general extrapolated Tseng update, where
$y = J_{\gamma A}(x - \gamma B(z))$. -/
noncomputable def tsengGeneralNextX (A : H → Set H) (B : H → H) (γ : ℝ) (x z : H) : H :=
  let y := tsengGeneralY A B γ x z
  y + γ • (B z - B y)

/-- Definitional unfolding of `tsengGeneralNextX`. -/
theorem tsengGeneralNextX_def (A : H → Set H) (B : H → H) (γ : ℝ) :
    tsengGeneralNextX A B γ =
      fun x z ↦ tsengGeneralY A B γ x z + γ • (B z - B (tsengGeneralY A B γ x z)) := rfl

/-- Pointwise evaluation of `tsengGeneralNextX`. -/
@[simp, grind =] theorem tsengGeneralNextX_apply (A : H → Set H) (B : H → H) (γ : ℝ) (x z : H) :
    tsengGeneralNextX A B γ x z =
      resolvent A γ (x - γ • B z) + γ • (B z - B (resolvent A γ (x - γ • B z))) := rfl

/-- Representation of `tsengGeneralNextX` directly in terms of `tsengGeneralY`. -/
theorem tsengGeneralNextX_eq_add (A : H → Set H) (B : H → H) (γ : ℝ) (x z : H) :
    tsengGeneralNextX A B γ x z =
      tsengGeneralY A B γ x z + γ • (B z - B (tsengGeneralY A B γ x z)) := rfl

/-- Classical forward-backward-forward Tseng update (`z = x` specialization):
$x_+ = J_{\gamma A}(x - \gamma B x) + \gamma (B x - B(J_{\gamma A}(x - \gamma B x)))$. -/
noncomputable def tsengClassicalStep (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) : H :=
  tsengGeneralNextX A B γ x x

/-- Definitional unfolding of `tsengClassicalStep`. -/
theorem tsengClassicalStep_def (A : H → Set H) (B : H → H) (γ : ℝ) :
    tsengClassicalStep A B γ = fun x ↦ tsengGeneralNextX A B γ x x := rfl

/-- Pointwise evaluation of `tsengClassicalStep`. -/
@[simp, grind =] theorem tsengClassicalStep_apply (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) :
    tsengClassicalStep A B γ x =
      resolvent A γ (x - γ • B x) + γ • (B x - B (resolvent A γ (x - γ • B x))) := rfl

/-- Setting the anchor point $z = x$ in `tsengGeneralNextX` recovers `tsengClassicalStep`. -/
theorem tsengGeneralNextX_self (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) :
    tsengGeneralNextX A B γ x x = tsengClassicalStep A B γ x := rfl

/-- Extrapolation-from-the-past (`z = y_prev`) specialization: substituting
$x_+ = y + \gamma(B(y_{\mathrm{prev}}) - B(y))$ into the next `tsengGeneralY` evaluation yields
the Malitsky–Tam / optimistic gradient descent-ascent (OGDA) update
$y_+ = J_{\gamma A}(y - 2\gamma B(y) + \gamma B(y_{\mathrm{prev}}))$. -/
theorem tsengGeneralY_extrapolation_succ (A : H → Set H) (B : H → H) (γ : ℝ) (x y_prev : H) :
    tsengGeneralY A B γ (tsengGeneralNextX A B γ x y_prev) (tsengGeneralY A B γ x y_prev) =
      resolvent A γ (tsengGeneralY A B γ x y_prev -
        (2 * γ) • B (tsengGeneralY A B γ x y_prev) + γ • B y_prev) := by
  simp only [tsengGeneralY_apply, tsengGeneralNextX_apply]
  congr 1; rw [smul_sub, two_mul, add_smul]; abel

end GeneralTseng

/-! ### Variable-Metric Tseng's Algorithm with Extrapolation and Error Terms -/

section AlgorithmDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coupled state $(x_n, p_{n-1}) \in H \times H$ of the variable-metric Tseng algorithm with
extrapolation from the past and error terms, initialized at
$(x_0, p_{-1}) = (x_0, p_{\mathrm{init}})$. -/
noncomputable def tsengEPState (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) : ℕ → H × H
  | 0 => (x₀, p_init)
  | n + 1 =>
    let xp := tsengEPState A B U γ a b c x₀ p_init n
    let y := xp.1 - γ n • U n (B xp.2 + a n)
    let p := resolvent (fun z ↦ (γ n • U n) '' A z) 1 y + b n
    let q := p - γ n • U n (B p + c n)
    (xp.1 - y + q, p)

/-- Definitional unfolding of `tsengEPState`. -/
theorem tsengEPState_def (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) :
    ∀ n : ℕ, tsengEPState A B U γ a b c x₀ p_init n =
      match n with
      | 0 => (x₀, p_init)
      | m + 1 =>
        let xp := tsengEPState A B U γ a b c x₀ p_init m
        let y := xp.1 - γ m • U m (B xp.2 + a m)
        let p := resolvent (fun z ↦ (γ m • U m) '' A z) 1 y + b m
        let q := p - γ m • U m (B p + c m)
        (xp.1 - y + q, p)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state `tsengEPState ... 0 = (x₀, p_init)`. -/
@[simp, grind =] theorem tsengEPState_zero (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) :
    tsengEPState A B U γ a b c x₀ p_init 0 = (x₀, p_init) := rfl

/-- Primary iterate sequence $(x_n)_{n \in \mathbb{N}}$ of the variable-metric extrapolated Tseng
algorithm with error terms. -/
noncomputable def tsengEPX (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) : H :=
  (tsengEPState A B U γ a b c x₀ p_init n).1

/-- Definitional unfolding of `tsengEPX`. -/
theorem tsengEPX_def (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) :
    tsengEPX A B U γ a b c x₀ p_init = fun n ↦ (tsengEPState A B U γ a b c x₀ p_init n).1 := rfl

/-- Lagged resolvent iterate $p_{n-1}$ (equal to $p_{\mathrm{init}}$ at $n = 0$ and $p_m$ at
$n = m + 1$). -/
noncomputable def tsengEPPPrev (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) : H :=
  (tsengEPState A B U γ a b c x₀ p_init n).2

/-- Definitional unfolding of `tsengEPPPrev`. -/
theorem tsengEPPPrev_def (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) :
    tsengEPPPrev A B U γ a b c x₀ p_init =
      fun n ↦ (tsengEPState A B U γ a b c x₀ p_init n).2 := rfl

/-- Extrapolated forward iterate $y_n = x_n - \gamma_n U_n (B(p_{n-1}) + a_n)$. -/
noncomputable def tsengEPY (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) : H :=
  tsengEPX A B U γ a b c x₀ p_init n -
    γ n • U n (B (tsengEPPPrev A B U γ a b c x₀ p_init n) + a n)

/-- Definitional unfolding of `tsengEPY`. -/
theorem tsengEPY_def (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) :
    tsengEPY A B U γ a b c x₀ p_init = fun n ↦
      tsengEPX A B U γ a b c x₀ p_init n -
        γ n • U n (B (tsengEPPPrev A B U γ a b c x₀ p_init n) + a n) := rfl

/-- Pointwise formula for `tsengEPY`. -/
@[simp, grind =] theorem tsengEPY_apply (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) :
    tsengEPY A B U γ a b c x₀ p_init n =
      tsengEPX A B U γ a b c x₀ p_init n -
        γ n • U n (B (tsengEPPPrev A B U γ a b c x₀ p_init n) + a n) := rfl

/-- Inexact preconditioned resolvent iterate $p_n = J_{\gamma_n U_n A}(y_n) + b_n$. -/
noncomputable def tsengEPP (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) : H :=
  resolvent (fun z ↦ (γ n • U n) '' A z) 1 (tsengEPY A B U γ a b c x₀ p_init n) + b n

/-- Definitional unfolding of `tsengEPP`. -/
theorem tsengEPP_def (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) :
    tsengEPP A B U γ a b c x₀ p_init = fun n ↦
      resolvent (fun z ↦ (γ n • U n) '' A z) 1 (tsengEPY A B U γ a b c x₀ p_init n) + b n := rfl

/-- Pointwise formula for `tsengEPP`. -/
@[simp, grind =] theorem tsengEPP_apply (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) :
    tsengEPP A B U γ a b c x₀ p_init n =
      resolvent (fun z ↦ (γ n • U n) '' A z) 1 (tsengEPY A B U γ a b c x₀ p_init n) + b n := rfl

/-- Second forward iterate $q_n = p_n - \gamma_n U_n (B(p_n) + c_n)$. -/
noncomputable def tsengEPQ (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) : H :=
  tsengEPP A B U γ a b c x₀ p_init n -
    γ n • U n (B (tsengEPP A B U γ a b c x₀ p_init n) + c n)

/-- Definitional unfolding of `tsengEPQ`. -/
theorem tsengEPQ_def (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) :
    tsengEPQ A B U γ a b c x₀ p_init = fun n ↦
      tsengEPP A B U γ a b c x₀ p_init n -
        γ n • U n (B (tsengEPP A B U γ a b c x₀ p_init n) + c n) := rfl

/-- Pointwise formula for `tsengEPQ`. -/
@[simp, grind =] theorem tsengEPQ_apply (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) :
    tsengEPQ A B U γ a b c x₀ p_init n =
      tsengEPP A B U γ a b c x₀ p_init n -
        γ n • U n (B (tsengEPP A B U γ a b c x₀ p_init n) + c n) := rfl

/-- Initial value `tsengEPX ... 0 = x₀`. -/
@[simp, grind =] theorem tsengEPX_zero (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) :
    tsengEPX A B U γ a b c x₀ p_init 0 = x₀ := rfl

/-- Initial lagged iterate `tsengEPPPrev ... 0 = p_init`. -/
@[simp, grind =] theorem tsengEPPPrev_zero (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) :
    tsengEPPPrev A B U γ a b c x₀ p_init 0 = p_init := rfl

/-- Lagged iterate shift `tsengEPPPrev ... (n + 1) = tsengEPP ... n`. -/
@[simp, grind =] theorem tsengEPPPrev_succ (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) :
    tsengEPPPrev A B U γ a b c x₀ p_init (n + 1) = tsengEPP A B U γ a b c x₀ p_init n := rfl

/-- Step equation $x_{n+1} = x_n - y_n + q_n$ for `tsengEPX`. -/
@[simp, grind =] theorem tsengEPX_succ (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) :
    tsengEPX A B U γ a b c x₀ p_init (n + 1) =
      tsengEPX A B U γ a b c x₀ p_init n - tsengEPY A B U γ a b c x₀ p_init n +
        tsengEPQ A B U γ a b c x₀ p_init n := rfl

/-- Expanded update formula
$x_{n+1} = p_n + \gamma_n U_n ((B(p_{n-1}) + a_n) - (B(p_n) + c_n))$. -/
theorem tsengEPX_succ_eq (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) :
    tsengEPX A B U γ a b c x₀ p_init (n + 1) =
      tsengEPP A B U γ a b c x₀ p_init n +
        γ n • U n ((B (tsengEPPPrev A B U γ a b c x₀ p_init n) + a n) -
          (B (tsengEPP A B U γ a b c x₀ p_init n) + c n)) := by
  rw [tsengEPX_succ, tsengEPY_apply, tsengEPQ_apply, map_sub, smul_sub]; abel

/-- Scaling equivalence $J_{(\gamma_n U_n) A}(y) = J_{\gamma_n (U_n A)}(y)$ for $\gamma_n > 0$
and $U_n \in \mathcal{P}_\alpha(H)$ ($\alpha > 0$) on a complete real Hilbert space. -/
theorem tsengEP_resolvent_eq [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {α : ℝ} (hα : 0 < α) {U : H →L[ℝ] H} (hU : InPosSelfAdjointCone α U)
    {γ : ℝ} (hγ : 0 < γ) (y : H) :
    resolvent (fun z ↦ (γ • U) '' A z) 1 y = resolvent (fun z ↦ U '' A z) γ y :=
  resolvent_smul_image_one_eq ⟨U, α, hα, hU⟩ hA hγ y

/-- Representation of `tsengEPP` via `resolvent (fun z ↦ U n '' A z) (γ n)` when $\gamma_n > 0$. -/
theorem tsengEPP_eq_resolvent_gamma [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {α : ℝ} (hα : 0 < α) {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (B : H → H) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) :
    tsengEPP A B U γ a b c x₀ p_init n =
      resolvent (fun z ↦ U n '' A z) (γ n) (tsengEPY A B U γ a b c x₀ p_init n) + b n := by
  rw [tsengEPP_apply, tsengEP_resolvent_eq hA hα (hU n) (hγ n)]

end AlgorithmDefs

/-! ### Convergence Proof Infrastructure -/

section ProofInfrastructure

section NormAndScalarHelpers
variable {E : Type*} [NormedAddCommGroup E]

private lemma lipschitzWith_of_norm_sub_le {β : ℝ} (hβ : 0 ≤ β) {B : E → E}
    (hB : ∀ x y : E, ‖B x - B y‖ ≤ β * ‖x - y‖) : LipschitzWith (Real.toNNReal β) B := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simpa only [dist_eq_norm, Real.coe_toNNReal β hβ] using hB x y

private lemma summable_sq_of_nonneg {s : ℕ → ℝ} (hs_nn : ∀ n, 0 ≤ s n) (hs_sum : Summable s) :
    Summable (fun n ↦ s n ^ 2) :=
  Summable.of_nonneg_of_le (fun n ↦ sq_nonneg (s n))
    (fun n ↦ sq (s n) ▸ mul_le_mul_of_nonneg_right (hs_sum.le_tsum n fun k _ ↦ hs_nn k) (hs_nn n))
    (hs_sum.mul_left (∑' k, s k))

private lemma summable_mul_of_nonneg {s t : ℕ → ℝ} (hs_nn : ∀ n, 0 ≤ s n) (hs_sum : Summable s)
    (ht_nn : ∀ n, 0 ≤ t n) (ht_sum : Summable t) : Summable (fun n ↦ s n * t n) :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hs_nn n) (ht_nn n))
    (fun n ↦ mul_le_mul_of_nonneg_right (hs_sum.le_tsum n fun k _ ↦ hs_nn k) (ht_nn n))
    (ht_sum.mul_left (∑' k, s k))

private lemma exists_eventually_ge_of_liminf_pos {γ : ℕ → ℝ} {lam : ℝ}
    (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam) (hlim : 0 < Filter.liminf γ atTop) :
    atTop.IsBoundedUnder (· ≥ ·) γ ∧ atTop.IsCoboundedUnder (· ≥ ·) γ ∧
      ∃ c > 0, ∀ᶠ n in atTop, c ≤ γ n := by
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) γ := isBoundedUnder_of ⟨0, fun n ↦ (hγ_pos n).le⟩
  have hcobdd : atTop.IsCoboundedUnder (· ≥ ·) γ :=
    (isBoundedUnder_of ⟨lam, hγ_le⟩ : atTop.IsBoundedUnder (· ≤ ·) γ).isCoboundedUnder_flip
  exact ⟨hbdd, hcobdd, Filter.liminf γ atTop / 2, half_pos hlim,
    (Filter.eventually_lt_of_lt_liminf (half_lt_self hlim) hbdd).mono fun _ hn ↦ hn.le⟩

private lemma tendsto_zero_of_summable_norm_sq {v : ℕ → E}
    (hsum : Summable (fun n ↦ ‖v n‖ ^ 2)) : Tendsto v atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  rw [Function.comp_def] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt)

private lemma add_sq_le_two (u v : ℝ) : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  nlinarith [sq_nonneg (u - v)]

private lemma norm_sub_sq_ge_half_sub_norm_sq (x p q : E) :
    -‖x - q‖ ^ 2 ≤ ‖x - p‖ ^ 2 - (1 / 2 : ℝ) * ‖p - q‖ ^ 2 := by
  have htri : ‖p - q‖ ≤ ‖x - p‖ + ‖x - q‖ := by
    have h1 := norm_sub_le (x - q) (x - p)
    rwa [sub_sub_sub_cancel_left, add_comm] at h1
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (add_sq_le_two _ _)
  linarith

private lemma norm_add_three_sq_le (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by linarith [norm_add_le (u + v) w, norm_add_le u v]
  have hsq : (‖u‖ + ‖v‖ + ‖w‖) ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq

end NormAndScalarHelpers

section CompleteSpaceHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma posConeInv_smul_ne_zero {c : ℝ} (hc : c ≠ 0) (U : H →L[ℝ] H) :
    posConeInv (c • U) = c⁻¹ • posConeInv U := by
  let uc : (H →L[ℝ] H)ˣ :=
    ⟨c • ContinuousLinearMap.id ℝ H, c⁻¹ • ContinuousLinearMap.id ℝ H,
      by ext x; simp [smul_smul, hc], by ext x; simp [smul_smul, hc]⟩
  have hmul : c • U = (uc : H →L[ℝ] H) * U := by ext x; simp [uc, ContinuousLinearMap.mul_def]
  rw [posConeInv_def, posConeInv_def, hmul, Ring.inverse_mul (.inl uc.isUnit), Ring.inverse_unit]
  ext x; simp [uc, ContinuousLinearMap.mul_def]

private noncomputable def shadowY (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) : H :=
  tsengEPX A B U γ a b c x₀ p_init n -
    γ n • U n (B (tsengEPPPrev A B U γ a b c x₀ p_init n))

private noncomputable def shadowP (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) : H :=
  resolvent (fun z ↦ (γ n • U n) '' A z) 1 (shadowY A B U γ a b c x₀ p_init n)

private noncomputable def shadowQ (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) : H :=
  let pT := shadowP A B U γ a b c x₀ p_init n
  pT - γ n • U n (B pT)

private noncomputable def shadowXNext (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) : H :=
  tsengEPX A B U γ a b c x₀ p_init n - shadowY A B U γ a b c x₀ p_init n +
    shadowQ A B U γ a b c x₀ p_init n

private noncomputable def shadowErr (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) : H :=
  shadowXNext A B U γ a b c x₀ p_init n - tsengEPX A B U γ a b c x₀ p_init (n + 1)

private lemma shadowXNext_eq (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (a b c : ℕ → H) (x₀ p_init : H) (n : ℕ) :
    shadowXNext A B U γ a b c x₀ p_init n =
      shadowP A B U γ a b c x₀ p_init n +
        γ n • U n (B (tsengEPPPrev A B U γ a b c x₀ p_init n) -
          B (shadowP A B U γ a b c x₀ p_init n)) := by
  dsimp only [shadowXNext, shadowY, shadowQ]; rw [map_sub, smul_sub]; abel

variable [CompleteSpace H]

private lemma metricNorm_posConeInv_resolvent_sub_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) {U : H →L[ℝ] H} (hU : InPosSelfAdjointCone α U)
    (x y : H) :
    metricNorm (posConeInv U)
        (resolvent (fun z ↦ (γ • U) '' A z) 1 x - resolvent (fun z ↦ (γ • U) '' A z) 1 y) ≤
      metricNorm (posConeInv U) (x - y) := by
  let γU : PosSelfAdjointOp H := ⟨γ • U, γ * α, mul_pos hγ hα, hU.smul hγ.le⟩
  have hle := metricNorm_resolvent_image_sub_le γU hA x y
  change metricNorm (posConeInv (γ • U)) _ ≤ metricNorm (posConeInv (γ • U)) _ at hle
  rw [posConeInv_smul_ne_zero hγ.ne' U] at hle
  have hscale : ∀ v : H,
      metricNorm (γ⁻¹ • posConeInv U) v = Real.sqrt γ⁻¹ * metricNorm (posConeInv U) v := fun v ↦ by
    rw [metricNorm_def, metricNorm_def, smul_apply, real_inner_smul_right,
      Real.sqrt_mul (inv_nonneg.mpr hγ.le)]
  rw [hscale, hscale] at hle
  exact le_of_mul_le_mul_left hle (Real.sqrt_pos.mpr (inv_pos.mpr hγ))

private lemma sub_resolvent_smul_image_mem {A : H → Set H} (hA : IsMaximalMonotone A)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) {U : H →L[ℝ] H} (hU : InPosSelfAdjointCone α U) (y : H) :
    γ⁻¹ • posConeInv U (y - resolvent (fun z ↦ (γ • U) '' A z) 1 y) ∈
      A (resolvent (fun z ↦ (γ • U) '' A z) 1 y) := by
  let γU : PosSelfAdjointOp H := ⟨γ • U, γ * α, mul_pos hγ hα, hU.smul hγ.le⟩
  set p : H := resolvent (fun z ↦ (γ • U) '' A z) 1 y
  have hmem : p ∈ opInv (opAdd (ofFun (posConeInv γU.op)) A) (posConeInv γU.op y) := by
    rw [opInv_opAdd_posConeInv_eq_singleton_resolvent γU hA y]; rfl
  rcases hmem with ⟨_, rfl, u, hu, hsum⟩
  have hU_eq : p + γ • U u = y := by
    have h1 := congrArg γU.op hsum
    rw [map_add, apply_posConeInv γU.α_pos γU.inCone p,
      apply_posConeInv γU.α_pos γU.inCone y] at h1
    simpa only [γU, smul_apply] using h1
  have hy_sub : y - p = γ • U u := (eq_sub_iff_add_eq'.mpr hU_eq).symm
  rw [hy_sub, map_smul, posConeInv_apply_apply hα hU u, inv_smul_smul₀ hγ.ne']
  exact hu

private lemma shadow_step_metricNorm_sq_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} (hB_mono : IsMonotoneOperator B) {β : ℝ}
    (hB_lip : ∀ u v : H, ‖B u - B v‖ ≤ β * ‖u - v‖) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n)) (hU_norm : ∀ n, ‖U n‖ ≤ μ)
    {γ : ℕ → ℝ} (hγ_pos : ∀ n, 0 < γ n) (a b c : ℕ → H) (x₀ p_init : H)
    {x_star : H} (hx_star : x_star ∈ zeroSet (opAdd A (ofFun B))) (n : ℕ) :
    metricNorm (posConeInv (U n)) (shadowXNext A B U γ a b c x₀ p_init n - x_star) ^ 2 ≤
      metricNorm (posConeInv (U n)) (tsengEPX A B U γ a b c x₀ p_init n - x_star) ^ 2 -
        μ⁻¹ * ‖tsengEPX A B U γ a b c x₀ p_init n - shadowP A B U γ a b c x₀ p_init n‖ ^ 2 +
        (γ n) ^ 2 * β ^ 2 * μ *
          ‖tsengEPPPrev A B U γ a b c x₀ p_init n - shadowP A B U γ a b c x₀ p_init n‖ ^ 2 := by
  set x := tsengEPX A B U γ a b c x₀ p_init n
  set p_prev := tsengEPPPrev A B U γ a b c x₀ p_init n
  set yT := shadowY A B U γ a b c x₀ p_init n
  set pT := shadowP A B U γ a b c x₀ p_init n
  set W : H →L[ℝ] H := posConeInv (U n)
  have hUn := hU n; have hγn := hγ_pos n
  have hU_le_μ : LoewnerLE (U n) (μ • ContinuousLinearMap.id ℝ H) := fun v ↦ by
    have h1 := loewnerLE_opNorm_smul_id (U n) v
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_right (hU_norm n) (sq_nonneg ‖v‖))
  have hW_cone : InPosSelfAdjointCone μ⁻¹ W := inPosSelfAdjointCone_posConeInv hα hμ hUn hU_le_μ
  have hW_met : IsMetricOperator W μ⁻¹ (max μ⁻¹ ‖W‖) :=
    hW_cone.isMetricOperator (inv_pos.mpr hμ) (le_refl ‖W‖)
  obtain ⟨v_star, hv_star, _, rfl, hv_eq⟩ := hx_star
  have hnegB_mem : -B x_star ∈ A x_star := eq_neg_of_add_eq_zero_left hv_eq ▸ hv_star
  have hpT_mem : (γ n)⁻¹ • W (yT - pT) ∈ A pT := sub_resolvent_smul_image_mem hA hα hγn hUn yT
  have hA_ineq : ⟪pT - x_star, W (pT - yT - γ n • U n (B x_star))⟫_ℝ ≤ 0 := by
    have hmul := mul_nonneg hγn.le (hA.isSetMonotone hpT_mem hnegB_mem)
    have hvec : -W (pT - yT - γ n • U n (B x_star)) =
        γ n • ((γ n)⁻¹ • W (yT - pT) - -B x_star) := by
      rw [map_sub, map_sub, map_smul, posConeInv_apply_apply hα hUn (B x_star),
        sub_neg_eq_add, smul_add, smul_inv_smul₀ hγn.ne', map_sub]; abel
    rw [← real_inner_smul_right, ← hvec, inner_neg_right] at hmul; linarith
  have hB_ineq : ⟪pT - x_star, W (γ n • U n (B x_star) - γ n • U n (B pT))⟫_ℝ ≤ 0 := by
    have hm := mul_nonneg hγn.le (hB_mono pT x_star)
    have hvec : W (γ n • U n (B x_star) - γ n • U n (B pT)) = -(γ n • (B pT - B x_star)) := by
      rw [map_sub, map_smul, map_smul, posConeInv_apply_apply hα hUn,
        posConeInv_apply_apply hα hUn, ← smul_sub, ← neg_sub, smul_neg]
    rw [hvec, inner_neg_right, real_inner_smul_right, real_inner_comm]; linarith
  have hsum_ineq : ⟪pT - x_star, W (pT - yT - γ n • U n (B pT))⟫_ℝ ≤ 0 := by
    have hadd := add_nonpos hA_ineq hB_ineq
    rwa [← inner_add_right, ← map_add, sub_add_sub_cancel] at hadd
  have hcross : 2 * ⟪pT - x_star, W (γ n • U n (B p_prev - B pT))⟫_ℝ ≤
      metricNorm W (x - x_star) ^ 2 - metricNorm W (pT - x_star) ^ 2 -
        metricNorm W (x - pT) ^ 2 := by
    have hsplit : γ n • U n (B p_prev - B pT) = (pT - yT - γ n • U n (B pT)) + (x - pT) := by
      change γ n • U n (B p_prev - B pT) =
        (pT - (x - γ n • U n (B p_prev)) - γ n • U n (B pT)) + (x - pT)
      rw [map_sub, smul_sub]; abel
    have hpol : metricNorm W (x - x_star) ^ 2 =
        metricNorm W (pT - x_star) ^ 2 + 2 * ⟪pT - x_star, W (x - pT)⟫_ℝ +
          metricNorm W (x - pT) ^ 2 := by
      have h1 := metricNorm_add_sq hW_met (pT - x_star) (x - pT)
      rwa [sub_add_sub_cancel'] at h1
    rw [hsplit, map_add, inner_add_right]; linarith
  have hxT_exp : metricNorm W (shadowXNext A B U γ a b c x₀ p_init n - x_star) ^ 2 =
      metricNorm W (pT - x_star) ^ 2 + 2 * ⟪pT - x_star, W (γ n • U n (B p_prev - B pT))⟫_ℝ +
        metricNorm W (γ n • U n (B p_prev - B pT)) ^ 2 := by
    have h1 : shadowXNext A B U γ a b c x₀ p_init n - x_star =
        (pT - x_star) + γ n • U n (B p_prev - B pT) := by
      rw [shadowXNext_eq]; dsimp only [pT, p_prev]; abel
    rw [h1, metricNorm_add_sq hW_met]
  have hlip_term : metricNorm W (γ n • U n (B p_prev - B pT)) ^ 2 ≤
      (γ n) ^ 2 * β ^ 2 * μ * ‖p_prev - pT‖ ^ 2 := by
    set d : H := B p_prev - B pT
    have hd_lip : ‖d‖ ^ 2 ≤ (β * ‖p_prev - pT‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg d) (hB_lip p_prev pT) 2
    rw [metricNorm_smul, mul_pow, sq_abs, metricNorm_posConeInv_apply hα hUn d,
      metricNorm_sq (hUn.isMetricOperator hα (hU_norm n)), real_inner_comm]
    have hUd : ⟪U n d, d⟫_ℝ ≤ μ * ‖d‖ ^ 2 := by
      simpa only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq] using hU_le_μ d
    calc (γ n) ^ 2 * ⟪U n d, d⟫_ℝ
        ≤ (γ n) ^ 2 * (μ * (β * ‖p_prev - pT‖) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (hUd.trans (mul_le_mul_of_nonneg_left hd_lip hμ.le)) (sq_nonneg _)
      _ = (γ n) ^ 2 * β ^ 2 * μ * ‖p_prev - pT‖ ^ 2 := by ring
  have hcoerc : μ⁻¹ * ‖x - pT‖ ^ 2 ≤ metricNorm W (x - pT) ^ 2 := by
    rw [metricNorm_sq hW_met, real_inner_comm]; exact hW_cone.2 (x - pT)
  linarith

private lemma shadow_perturbation_summable {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {α β μ lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ)
    (hB_lip : ∀ u v : H, ‖B u - B v‖ ≤ β * ‖u - v‖)
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n)) (hU_norm : ∀ n, ‖U n‖ ≤ μ)
    {γ : ℕ → ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam) (hlam_mb : lam * μ * β ≤ 1)
    {a b c : ℕ → H} (ha : Summable (fun n ↦ ‖a n‖)) (hb : Summable (fun n ↦ ‖b n‖))
    (hc : Summable (fun n ↦ ‖c n‖)) (x₀ p_init : H) :
    Summable (fun n ↦ ‖tsengEPP A B U γ a b c x₀ p_init n - shadowP A B U γ a b c x₀ p_init n‖) ∧
      Summable (fun n ↦ metricNorm (posConeInv (U n)) (shadowErr A B U γ a b c x₀ p_init n)) ∧
      Summable (fun n ↦ ‖shadowErr A B U γ a b c x₀ p_init n‖) ∧
      Summable (fun n ↦
        metricNorm (posConeInv (U (n + 1))) (shadowErr A B U γ a b c x₀ p_init n)) := by
  have hμ_inv : 0 < μ⁻¹ := inv_pos.mpr hμ
  have hW_cone : ∀ n, InPosSelfAdjointCone μ⁻¹ (posConeInv (U n)) := fun n ↦
    inPosSelfAdjointCone_posConeInv hα hμ (hU n) fun v ↦ by
      have h1 := loewnerLE_opNorm_smul_id (U n) v
      simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_right (hU_norm n) (sq_nonneg ‖v‖))
  have hW_met : ∀ n, IsMetricOperator (posConeInv (U n)) μ⁻¹ (max μ⁻¹ α⁻¹) := fun n ↦
    (hW_cone n).isMetricOperator hμ_inv (opNorm_posConeInv_le hα (hU n))
  have hU_met : ∀ n, IsMetricOperator (U n) α (max α μ) := fun n ↦
    (hU n).isMetricOperator hα (hU_norm n)
  let y := tsengEPY A B U γ a b c x₀ p_init; let p := tsengEPP A B U γ a b c x₀ p_init
  let q := tsengEPQ A B U γ a b c x₀ p_init; let yT := shadowY A B U γ a b c x₀ p_init
  let pT := shadowP A B U γ a b c x₀ p_init; let qT := shadowQ A B U γ a b c x₀ p_init
  let e := shadowErr A B U γ a b c x₀ p_init
  have hy_diff : ∀ n, metricNorm (posConeInv (U n)) (y n - yT n) ≤
      lam * metricNorm (U n) (a n) := fun n ↦ by
    have hsub : y n - yT n = -(γ n • U n (a n)) := by
      dsimp only [y, yT, shadowY]; rw [tsengEPY_apply, map_add, smul_add]; abel
    rw [hsub, metricNorm_neg, metricNorm_smul, abs_of_pos (hγ_pos n),
      metricNorm_posConeInv_apply hα (hU n)]
    exact mul_le_mul_of_nonneg_right (hγ_le n) (metricNorm_nonneg _ _)
  have hp_diff : ∀ n, metricNorm (posConeInv (U n)) (p n - pT n) ≤
      metricNorm (posConeInv (U n)) (b n) + lam * metricNorm (U n) (a n) := fun n ↦ by
    have hsub : p n - pT n =
        (resolvent (fun z ↦ (γ n • U n) '' A z) 1 (y n) -
          resolvent (fun z ↦ (γ n • U n) '' A z) 1 (yT n)) + b n := by
      dsimp only [p, pT, shadowP]; rw [tsengEPP_apply]; abel
    rw [hsub]
    linarith [metricNorm_add_le (hW_met n)
        (resolvent (fun z ↦ (γ n • U n) '' A z) 1 (y n) -
          resolvent (fun z ↦ (γ n • U n) '' A z) 1 (yT n)) (b n),
      metricNorm_posConeInv_resolvent_sub_le hA hα (hγ_pos n) (hU n) (y n) (yT n), hy_diff n]
  have hB_diff : ∀ n, metricNorm (posConeInv (U n)) (γ n • U n (B (pT n) - B (p n))) ≤
      metricNorm (posConeInv (U n)) (p n - pT n) := fun n ↦ by
    set d : H := B (pT n) - B (p n)
    have h1 : metricNorm (posConeInv (U n)) (γ n • U n d) ^ 2 ≤
        metricNorm (posConeInv (U n)) (p n - pT n) ^ 2 := by
      rw [metricNorm_smul, mul_pow, sq_abs, metricNorm_posConeInv_apply hα (hU n) d,
        metricNorm_sq (hU_met n), real_inner_comm]
      have hUd : ⟪U n d, d⟫_ℝ ≤ μ * ‖d‖ ^ 2 := by
        have h0 := loewnerLE_opNorm_smul_id (U n) d
        simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
          real_inner_self_eq_norm_sq] at h0
        exact h0.trans (mul_le_mul_of_nonneg_right (hU_norm n) (sq_nonneg ‖d‖))
      have hd_lip : ‖d‖ ^ 2 ≤ β ^ 2 * ‖p n - pT n‖ ^ 2 := by
        have hl := hB_lip (pT n) (p n); rw [norm_sub_rev (pT n) (p n)] at hl
        exact (pow_le_pow_left₀ (norm_nonneg d) hl 2).trans_eq (mul_pow _ _ _)
      have hcoerc : ‖p n - pT n‖ ^ 2 ≤
          μ * metricNorm (posConeInv (U n)) (p n - pT n) ^ 2 := by
        have hc_in := (hW_cone n).2 (p n - pT n)
        rw [← real_inner_comm, ← metricNorm_sq (hW_met n)] at hc_in
        exact (inv_mul_le_iff₀ hμ).mp hc_in
      have hcoef : (γ n) ^ 2 * μ ^ 2 * β ^ 2 ≤ 1 := by
        have hγ_mb : γ n * μ * β ≤ 1 :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hγ_le n) hμ.le) hβ.le).trans hlam_mb
        nlinarith [mul_nonneg (mul_nonneg (hγ_pos n).le hμ.le) hβ.le]
      calc (γ n) ^ 2 * ⟪U n d, d⟫_ℝ
          ≤ (γ n) ^ 2 * (μ * (β ^ 2 * (μ * metricNorm (posConeInv (U n)) (p n - pT n) ^ 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact hUd.trans (mul_le_mul_of_nonneg_left
              (hd_lip.trans (mul_le_mul_of_nonneg_left hcoerc (sq_nonneg β))) hμ.le)
        _ = ((γ n) ^ 2 * μ ^ 2 * β ^ 2) *
              metricNorm (posConeInv (U n)) (p n - pT n) ^ 2 := by ring
        _ ≤ metricNorm (posConeInv (U n)) (p n - pT n) ^ 2 :=
            (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans_eq (one_mul _)
    exact (sq_le_sq₀ (metricNorm_nonneg _ _) (metricNorm_nonneg _ _)).mp h1
  have he_W : ∀ n, metricNorm (posConeInv (U n)) (e n) ≤
      3 * lam * metricNorm (U n) (a n) + 2 * metricNorm (posConeInv (U n)) (b n) +
        lam * metricNorm (U n) (c n) := fun n ↦ by
    have hq_sub : q n - qT n =
        (p n - pT n) + γ n • U n (B (pT n) - B (p n)) + -(γ n • U n (c n)) := by
      dsimp only [q, qT, shadowQ, pT]; rw [tsengEPQ_apply, map_add, map_sub, smul_add, smul_sub]
      abel
    have hq_diff : metricNorm (posConeInv (U n)) (q n - qT n) ≤
        2 * (metricNorm (posConeInv (U n)) (b n) + lam * metricNorm (U n) (a n)) +
          lam * metricNorm (U n) (c n) := by
      rw [hq_sub]
      have htri1 := metricNorm_add_le (hW_met n)
        ((p n - pT n) + γ n • U n (B (pT n) - B (p n))) (-(γ n • U n (c n)))
      have htri2 := metricNorm_add_le (hW_met n) (p n - pT n) (γ n • U n (B (pT n) - B (p n)))
      have hc_t : metricNorm (posConeInv (U n)) (-(γ n • U n (c n))) ≤
          lam * metricNorm (U n) (c n) := by
        rw [metricNorm_neg, metricNorm_smul, abs_of_pos (hγ_pos n),
          metricNorm_posConeInv_apply hα (hU n)]
        exact mul_le_mul_of_nonneg_right (hγ_le n) (metricNorm_nonneg _ _)
      linarith [hB_diff n, hp_diff n]
    have he_sub : e n = (y n - yT n) + -(q n - qT n) := by
      dsimp only [e, shadowErr, shadowXNext, y, q, yT, qT]; rw [tsengEPX_succ]; abel
    rw [he_sub]
    have htri := metricNorm_add_le (hW_met n) (y n - yT n) (-(q n - qT n))
    rw [metricNorm_neg] at htri; linarith [hy_diff n]
  have ha_U : Summable (fun n ↦ metricNorm (U n) (a n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ metricNorm_nonneg _ _)
      (fun n ↦ metricNorm_le_sqrt_upper_mul_norm (hU_met n) (a n))
      (ha.mul_left (Real.sqrt (max α μ)))
  have hc_U : Summable (fun n ↦ metricNorm (U n) (c n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ metricNorm_nonneg _ _)
      (fun n ↦ metricNorm_le_sqrt_upper_mul_norm (hU_met n) (c n))
      (hc.mul_left (Real.sqrt (max α μ)))
  have hb_W : Summable (fun n ↦ metricNorm (posConeInv (U n)) (b n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ metricNorm_nonneg _ _)
      (fun n ↦ metricNorm_le_sqrt_upper_mul_norm (hW_met n) (b n))
      (hb.mul_left (Real.sqrt (max μ⁻¹ α⁻¹)))
  have hp_W : Summable (fun n ↦ metricNorm (posConeInv (U n)) (p n - pT n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ metricNorm_nonneg _ _) hp_diff
      (hb_W.add (ha_U.mul_left lam))
  have hp_nrm : Summable (fun n ↦ ‖p n - pT n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (le_div_iff₀' (Real.sqrt_pos.mpr hμ_inv)).mpr
        (sqrt_lower_mul_norm_le_metricNorm (hW_met n) (p n - pT n)))
      (hp_W.div_const (Real.sqrt μ⁻¹))
  have he_W_sum : Summable (fun n ↦ metricNorm (posConeInv (U n)) (e n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ metricNorm_nonneg _ _) he_W
      (((ha_U.mul_left (3 * lam)).add (hb_W.mul_left 2)).add (hc_U.mul_left lam))
  have he_nrm : Summable (fun n ↦ ‖e n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (le_div_iff₀' (Real.sqrt_pos.mpr hμ_inv)).mpr
        (sqrt_lower_mul_norm_le_metricNorm (hW_met n) (e n)))
      (he_W_sum.div_const (Real.sqrt μ⁻¹))
  have he_Wsucc : Summable (fun n ↦ metricNorm (posConeInv (U (n + 1))) (e n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ metricNorm_nonneg _ _)
      (fun n ↦ metricNorm_le_sqrt_upper_mul_norm (hW_met (n + 1)) (e n))
      (he_nrm.mul_left (Real.sqrt (max μ⁻¹ α⁻¹)))
  exact ⟨hp_nrm, he_W_sum, he_nrm, he_Wsucc⟩

private theorem tsengEP_core_convergence {A : H → Set H} (hA : IsMaximalMonotone A)
    {α β μ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ) {B : H → H} (hB_mono : IsMonotoneOperator B)
    (hB_lip : ∀ x y : H, ‖B x - B y‖ ≤ β * ‖x - y‖)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {η : ℕ → ℝ} (hη_nn : ∀ n, 0 ≤ η n) (hη_sum : Summable η)
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n)) (hU_norm : ∀ n, ‖U n‖ ≤ μ)
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η n) • U (n + 1)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hγ_liminf : 0 < Filter.liminf γ atTop)
    {a b c : ℕ → H} (ha : Summable (fun n ↦ ‖a n‖)) (hb : Summable (fun n ↦ ‖b n‖))
    (hc : Summable (fun n ↦ ‖c n‖)) {κ : ℝ} (hκ_ge_one : 1 ≤ κ)
    (hstep_gap : (1 + κ) * lam ^ 2 * μ * β ^ 2 < 1 / (2 * μ))
    (h_err_split : (κ = 4) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ κ = 1)) (x₀ p_init : H) :
    (Summable (fun n ↦ ‖tsengEPX A B U γ a b c x₀ p_init n -
        tsengEPP A B U γ a b c x₀ p_init n‖ ^ 2) ∧
      Summable (fun n ↦ ‖tsengEPY A B U γ a b c x₀ p_init n -
        tsengEPQ A B U γ a b c x₀ p_init n‖ ^ 2)) ∧
      ∃ x_bar ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun n ↦ toWeakSpace ℝ H (tsengEPX A B U γ a b c x₀ p_init n)) atTop
          (𝓝 (toWeakSpace ℝ H x_bar)) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (tsengEPP A B U γ a b c x₀ p_init n)) atTop
          (𝓝 (toWeakSpace ℝ H x_bar)) := by
  let x := tsengEPX A B U γ a b c x₀ p_init; let y := tsengEPY A B U γ a b c x₀ p_init
  let p := tsengEPP A B U γ a b c x₀ p_init; let q := tsengEPQ A B U γ a b c x₀ p_init
  let pPrev := tsengEPPPrev A B U γ a b c x₀ p_init
  let pT := shadowP A B U γ a b c x₀ p_init
  let xTNext := shadowXNext A B U γ a b c x₀ p_init
  let e := shadowErr A B U γ a b c x₀ p_init
  let W : ℕ → H →L[ℝ] H := fun n ↦ posConeInv (U n)
  obtain ⟨hW_cone, hW_norm, hW_step, W_inf, hW_inf, hW_lim⟩ :=
    exists_posConeInv_tendsto_of_bounds hα hμ hη_nn hη_sum hU hU_norm hU_step
  have hμ_inv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ
  have hW_met : ∀ n, IsMetricOperator (W n) μ⁻¹ (max μ⁻¹ α⁻¹) := fun n ↦
    (hW_cone n).isMetricOperator hμ_inv_pos (hW_norm n)
  have hlam_pos : 0 < lam := (hγ_pos 0).trans_le (hγ_le 0)
  have hlam_μβ_le_one : lam * μ * β ≤ 1 := by
    have h0 := mul_lt_mul_of_pos_left hstep_gap hμ
    have h1 : μ * (1 / (2 * μ)) = 1 / 2 := by field_simp [hμ.ne']
    have h2 : 2 * (lam * μ * β) ^ 2 ≤ μ * ((1 + κ) * lam ^ 2 * μ * β ^ 2) := by
      calc 2 * (lam * μ * β) ^ 2 ≤ (1 + κ) * (lam * μ * β) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = μ * ((1 + κ) * lam ^ 2 * μ * β ^ 2) := by ring
    have h3 : (lam * μ * β - 1) ^ 2 = (lam * μ * β) ^ 2 - 2 * (lam * μ * β) + 1 := by ring
    linarith [sq_nonneg (lam * μ * β - 1)]
  obtain ⟨hp_norm_sum, he_W_sum, he_norm_sum, he_Wsucc_sum⟩ :=
    shadow_perturbation_summable hA hα hβ hμ hB_lip hU hU_norm hγ_pos hγ_le hlam_μβ_le_one
      ha hb hc x₀ p_init
  have hx_succ_sub_p : ∀ m, ‖x (m + 1) - p m‖ ≤
      γ m * μ * β * ‖pPrev m - p m‖ + γ m * μ * (‖a m‖ + ‖c m‖) := fun m ↦ by
    have hid : x (m + 1) - p m =
        γ m • U m (B (pPrev m) - B (p m)) + γ m • U m (a m - c m) := by
      dsimp only [x, p, pPrev]; rw [tsengEPX_succ_eq]
      have h1 : (B (tsengEPPPrev A B U γ a b c x₀ p_init m) + a m) -
          (B (tsengEPP A B U γ a b c x₀ p_init m) + c m) =
          (B (tsengEPPPrev A B U γ a b c x₀ p_init m) -
            B (tsengEPP A B U γ a b c x₀ p_init m)) + (a m - c m) := by abel
      rw [h1, map_add, smul_add]; abel
    rw [hid]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hγ_pos m).le]
      exact (mul_le_mul_of_nonneg_left (((U m).le_opNorm _).trans
        (mul_le_mul (hU_norm m) (hB_lip (pPrev m) (p m)) (norm_nonneg _) hμ.le))
        (hγ_pos m).le).trans_eq (by ring)
    · rw [norm_smul, Real.norm_of_nonneg (hγ_pos m).le]
      exact (mul_le_mul_of_nonneg_left (((U m).le_opNorm _).trans
        (mul_le_mul (hU_norm m) (norm_sub_le (a m) (c m)) (norm_nonneg _) hμ.le))
        (hγ_pos m).le).trans_eq (by ring)
  let R : ℕ → ℝ := fun m ↦
    4 * lam ^ 2 * μ * β ^ 2 * ‖p m - pT m‖ ^ 2 + 2 * lam ^ 2 * μ * (‖a m‖ + ‖c m‖) ^ 2
  have hR_nn : ∀ m, 0 ≤ R m := fun m ↦ by dsimp only [R]; positivity
  have hR_sum : Summable R :=
    ((summable_sq_of_nonneg (fun _ ↦ norm_nonneg _) hp_norm_sum).mul_left
      (4 * lam ^ 2 * μ * β ^ 2)).add
      ((summable_sq_of_nonneg (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
        (ha.add hc)).mul_left (2 * lam ^ 2 * μ))
  have hstep_sq_split : ∀ m, μ⁻¹ * ‖x (m + 1) - pPrev (m + 1)‖ ^ 2 ≤
      κ * (γ m) ^ 2 * μ * β ^ 2 * ‖pPrev m - pT m‖ ^ 2 + R m := fun m ↦ by
    rw [show pPrev (m + 1) = p m from tsengEPPPrev_succ A B U γ a b c x₀ p_init m]
    rcases h_err_split with rfl | ⟨ha0, hb0, hc0, rfl⟩
    · have hsq1 := (pow_le_pow_left₀ (norm_nonneg _) (hx_succ_sub_p m) 2).trans (add_sq_le_two _ _)
      have htri_p : ‖pPrev m - p m‖ ^ 2 ≤ 2 * ‖pPrev m - pT m‖ ^ 2 + 2 * ‖p m - pT m‖ ^ 2 := by
        have ht : ‖pPrev m - p m‖ ≤ ‖pPrev m - pT m‖ + ‖p m - pT m‖ := by
          have h1 := norm_sub_le (pPrev m - pT m) (p m - pT m)
          rwa [sub_sub_sub_cancel_right] at h1
        exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (add_sq_le_two _ _)
      have hγ2 : (γ m) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ (hγ_pos m).le (hγ_le m) 2
      calc μ⁻¹ * ‖x (m + 1) - p m‖ ^ 2
          ≤ μ⁻¹ * (2 * (γ m * μ * β) ^ 2 * (2 * ‖pPrev m - pT m‖ ^ 2 + 2 * ‖p m - pT m‖ ^ 2) +
              2 * (γ m * μ * (‖a m‖ + ‖c m‖)) ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (γ m * μ * β)]) hμ_inv_pos.le
        _ = 4 * (γ m) ^ 2 * μ * β ^ 2 * ‖pPrev m - pT m‖ ^ 2 +
            4 * (γ m) ^ 2 * μ * β ^ 2 * ‖p m - pT m‖ ^ 2 +
            2 * (γ m) ^ 2 * μ * (‖a m‖ + ‖c m‖) ^ 2 := by field_simp [hμ.ne']; ring
        _ ≤ 4 * (γ m) ^ 2 * μ * β ^ 2 * ‖pPrev m - pT m‖ ^ 2 + R m := by
            dsimp only [R]
            have h1 : 4 * (γ m) ^ 2 * μ * β ^ 2 * ‖p m - pT m‖ ^ 2 ≤
                4 * lam ^ 2 * μ * β ^ 2 * ‖p m - pT m‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ2 (by norm_num)) hμ.le)
                (sq_nonneg β)) (sq_nonneg _)
            have h2 : 2 * (γ m) ^ 2 * μ * (‖a m‖ + ‖c m‖) ^ 2 ≤
                2 * lam ^ 2 * μ * (‖a m‖ + ‖c m‖) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hγ2 (by norm_num)) hμ.le) (sq_nonneg _)
            linarith
    · subst ha0; subst hb0; subst hc0
      have hp_eq : p m = pT m := by
        dsimp only [p, pT, shadowP, shadowY]
        rw [tsengEPP_apply, tsengEPY_apply, Pi.zero_apply, add_zero, add_zero]
      have hstep0 := hx_succ_sub_p m
      simp only [Pi.zero_apply, norm_zero, add_zero, mul_zero, hp_eq] at hstep0
      have hsq0 := pow_le_pow_left₀ (norm_nonneg _) hstep0 2
      rw [hp_eq]
      calc μ⁻¹ * ‖x (m + 1) - pT m‖ ^ 2
          ≤ μ⁻¹ * (γ m * μ * β * ‖pPrev m - pT m‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq0 hμ_inv_pos.le
        _ = 1 * (γ m) ^ 2 * μ * β ^ 2 * ‖pPrev m - pT m‖ ^ 2 := by field_simp [hμ.ne']
        _ ≤ 1 * (γ m) ^ 2 * μ * β ^ 2 * ‖pPrev m - pT m‖ ^ 2 + R m :=
            le_add_of_nonneg_right (hR_nn m)
  set δ : ℝ := 1 / (2 * μ) - (1 + κ) * lam ^ 2 * μ * β ^ 2
  have hδ_pos : 0 < δ := sub_pos.mpr hstep_gap
  let M_seq : ℕ → ℝ := fun n ↦ 1 / (2 * μ) - (γ n) ^ 2 * β ^ 2 * μ
  have hM_gap : ∀ n, δ ≤ M_seq n - κ * (γ n) ^ 2 * μ * β ^ 2 := fun n ↦ by
    have hγ2 : (γ n) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ (hγ_pos n).le (hγ_le n) 2
    have hmul : (1 + κ) * (γ n) ^ 2 * μ * β ^ 2 ≤ (1 + κ) * lam ^ 2 * μ * β ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hγ2 (by linarith)) hμ.le) (sq_nonneg β)
    dsimp only [δ, M_seq]; linarith
  have hM_pos : ∀ n, 0 < M_seq n := fun n ↦ by
    linarith [hM_gap n, show 0 ≤ κ * (γ n) ^ 2 * μ * β ^ 2 by positivity]
  let ηTilde : ℕ → ℝ := fun n ↦ η n + metricNorm (W n) (e n) + η n * metricNorm (W n) (e n)
  have hηT_nn : ∀ n, 0 ≤ ηTilde n := fun n ↦
    add_nonneg (add_nonneg (hη_nn n) (metricNorm_nonneg _ _))
      (mul_nonneg (hη_nn n) (metricNorm_nonneg _ _))
  have hηT_succ_sum : Summable (fun m ↦ ηTilde (m + 1)) :=
    ((hη_sum.add he_W_sum).add (summable_mul_of_nonneg hη_nn hη_sum
      (fun _ ↦ metricNorm_nonneg _ _) he_W_sum)).comp_injective Nat.succ_injective
  let E_lyap : ℕ → ℝ := fun m ↦
    (1 + ηTilde (m + 1)) * R m +
      (1 + η (m + 1)) * (metricNorm (W (m + 1)) (e (m + 1)) +
        metricNorm (W (m + 1)) (e (m + 1)) ^ 2)
  have hE_lyap_nn : ∀ m, 0 ≤ E_lyap m := fun m ↦
    add_nonneg (mul_nonneg (by linarith [hηT_nn (m + 1)]) (hR_nn m))
      (mul_nonneg (by linarith [hη_nn (m + 1)])
        (add_nonneg (metricNorm_nonneg _ _) (sq_nonneg _)))
  have hE_lyap_sum : Summable E_lyap := by
    have h1 : Summable (fun m ↦ (1 + ηTilde (m + 1)) * R m) := by
      have heq : (fun m ↦ (1 + ηTilde (m + 1)) * R m) =
          fun m ↦ R m + ηTilde (m + 1) * R m := funext fun m ↦ by ring
      rw [heq]
      exact hR_sum.add (summable_mul_of_nonneg (fun m ↦ hηT_nn (m + 1)) hηT_succ_sum hR_nn hR_sum)
    have he1_sum := he_W_sum.comp_injective Nat.succ_injective
    have he_combo := he1_sum.add (summable_sq_of_nonneg (fun _ ↦ metricNorm_nonneg _ _) he1_sum)
    have h2 : Summable (fun m ↦ (1 + η (m + 1)) *
        (metricNorm (W (m + 1)) (e (m + 1)) + metricNorm (W (m + 1)) (e (m + 1)) ^ 2)) := by
      have heq : (fun m ↦ (1 + η (m + 1)) *
          (metricNorm (W (m + 1)) (e (m + 1)) + metricNorm (W (m + 1)) (e (m + 1)) ^ 2)) =
          fun m ↦ (metricNorm (W (m + 1)) (e (m + 1)) +
            metricNorm (W (m + 1)) (e (m + 1)) ^ 2) +
            η (m + 1) * (metricNorm (W (m + 1)) (e (m + 1)) +
              metricNorm (W (m + 1)) (e (m + 1)) ^ 2) := funext fun m ↦ by ring
      rw [heq]
      exact he_combo.add (summable_mul_of_nonneg (fun m ↦ hη_nn (m + 1))
        (hη_sum.comp_injective Nat.succ_injective)
        (fun _ ↦ add_nonneg (metricNorm_nonneg _ _) (sq_nonneg _)) he_combo)
    exact h1.add h2
  have hW_step_sq : ∀ k (v : H),
      metricNorm (W (k + 1)) v ^ 2 ≤ (1 + η k) * metricNorm (W k) v ^ 2 := fun k v ↦ by
    rw [metricNorm_sq (hW_met (k + 1)), metricNorm_sq (hW_met k),
      real_inner_comm _ v, real_inner_comm _ v]
    simpa only [smul_apply, real_inner_smul_left] using hW_step k v
  have hLyap_for_zero : ∀ {z : H}, z ∈ zeroSet (opAdd A (ofFun B)) →
      BddAbove (Set.range fun m ↦
        metricNorm (W (m + 1)) (x (m + 1) - z) ^ 2 + M_seq m * ‖pPrev m - pT m‖ ^ 2) ∧
        Summable (fun m ↦ δ * ‖pPrev m - pT m‖ ^ 2) := by
    intro z hz
    let D' : ℕ → ℝ := fun m ↦
      metricNorm (W (m + 1)) (x (m + 1) - z) ^ 2 + M_seq m * ‖pPrev m - pT m‖ ^ 2
    have hD'_nn : ∀ m, 0 ≤ D' m := fun m ↦
      add_nonneg (sq_nonneg _) (mul_nonneg (hM_pos m).le (sq_nonneg _))
    have hD'_rec : ∀ m,
        D' (m + 1) ≤ (1 + ηTilde (m + 1)) * D' m - δ * ‖pPrev m - pT m‖ ^ 2 + E_lyap m := by
      intro m; set k := m + 1
      have hsh := shadow_step_metricNorm_sq_le hA hB_mono hB_lip hα hμ hU hU_norm hγ_pos
        a b c x₀ p_init hz k
      change metricNorm (W k) (xTNext k - z) ^ 2 ≤
        metricNorm (W k) (x k - z) ^ 2 - μ⁻¹ * ‖x k - pT k‖ ^ 2 +
          (γ k) ^ 2 * β ^ 2 * μ * ‖pPrev k - pT k‖ ^ 2 at hsh
      have hpara : -(μ⁻¹ * ‖x k - pT k‖ ^ 2) ≤
          μ⁻¹ * ‖x k - pPrev k‖ ^ 2 - (1 / (2 * μ)) * ‖pPrev k - pT k‖ ^ 2 := by
        have hp0 := mul_le_mul_of_nonneg_left
          (norm_sub_sq_ge_half_sub_norm_sq (x k) (pPrev k) (pT k)) hμ_inv_pos.le
        have hp1 : μ⁻¹ * (‖x k - pPrev k‖ ^ 2 - (1 / 2 : ℝ) * ‖pPrev k - pT k‖ ^ 2) =
            μ⁻¹ * ‖x k - pPrev k‖ ^ 2 - (1 / (2 * μ)) * ‖pPrev k - pT k‖ ^ 2 := by ring
        have hp2 : μ⁻¹ * -‖x k - pT k‖ ^ 2 = -(μ⁻¹ * ‖x k - pT k‖ ^ 2) := by ring
        linarith
      have htel1 : metricNorm (W k) (xTNext k - z) ^ 2 + M_seq k * ‖pPrev k - pT k‖ ^ 2 ≤
          metricNorm (W k) (x k - z) ^ 2 + μ⁻¹ * ‖x k - pPrev k‖ ^ 2 := by
        dsimp only [M_seq]; linarith
      set A_m : ℝ := metricNorm (W k) (x k - z) ^ 2 +
        κ * (γ m) ^ 2 * μ * β ^ 2 * ‖pPrev m - pT m‖ ^ 2
      have hzn_M : metricNorm (W k) (xTNext k - z) ^ 2 + M_seq k * ‖pPrev k - pT k‖ ^ 2 ≤
          A_m + R m := by linarith [hstep_sq_split m]
      have hzn_le : metricNorm (W k) (xTNext k - z) ^ 2 ≤ A_m + R m := by
        linarith [mul_nonneg (hM_pos k).le (sq_nonneg ‖pPrev k - pT k‖)]
      have hstep_W := hW_step_sq k (x (k + 1) - z)
      have hx_sub_z : x (k + 1) - z = (xTNext k - z) - e k := by
        dsimp only [e, shadowErr, xTNext, x]; abel
      have hpol_e : metricNorm (W k) (x (k + 1) - z) ^ 2 =
          metricNorm (W k) (xTNext k - z) ^ 2 - 2 * ⟪xTNext k - z, W k (e k)⟫_ℝ +
            metricNorm (W k) (e k) ^ 2 := by rw [hx_sub_z, metricNorm_sub_sq (hW_met k)]
      have hcs_e : -2 * ⟪xTNext k - z, W k (e k)⟫_ℝ ≤
          (A_m + R m + 1) * metricNorm (W k) (e k) := by
        have habs := abs_inner_metric_le (hW_met k) (xTNext k - z) (e k)
        have h1 : -2 * ⟪xTNext k - z, W k (e k)⟫_ℝ ≤
            (2 * metricNorm (W k) (xTNext k - z)) * metricNorm (W k) (e k) := by
          linarith [neg_abs_le ⟪xTNext k - z, W k (e k)⟫_ℝ]
        have h2 : 2 * metricNorm (W k) (xTNext k - z) ≤
            metricNorm (W k) (xTNext k - z) ^ 2 + 1 := by
          nlinarith [sq_nonneg (metricNorm (W k) (xTNext k - z) - 1)]
        exact h1.trans ((mul_le_mul_of_nonneg_right h2 (metricNorm_nonneg _ _)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (metricNorm_nonneg _ _)))
      have hD_step1 : D' (m + 1) ≤ (1 + ηTilde k) * A_m + E_lyap m := by
        have h1η_nn : 0 ≤ 1 + η k := by linarith [hη_nn k]
        have hcomb : (1 + η k) * metricNorm (W k) (x (k + 1) - z) ^ 2 +
            M_seq k * ‖pPrev k - pT k‖ ^ 2 ≤
            (A_m + R m) + η k * (A_m + R m) +
              (1 + η k) * ((A_m + R m + 1) * metricNorm (W k) (e k)) +
              (1 + η k) * metricNorm (W k) (e k) ^ 2 := by
          rw [hpol_e]
          linarith [mul_le_mul_of_nonneg_left hcs_e h1η_nn,
            mul_le_mul_of_nonneg_left hzn_le (hη_nn k)]
        have halg : (A_m + R m) + η k * (A_m + R m) +
            (1 + η k) * ((A_m + R m + 1) * metricNorm (W k) (e k)) +
            (1 + η k) * metricNorm (W k) (e k) ^ 2 =
            (1 + ηTilde k) * A_m + E_lyap m := by dsimp only [ηTilde, E_lyap, k]; ring
        dsimp only [D', k] at hcomb ⊢; linarith [hstep_W]
      have hA_le : A_m ≤ D' m - δ * ‖pPrev m - pT m‖ ^ 2 := by
        dsimp only [A_m, D', k]
        linarith [mul_le_mul_of_nonneg_right (hM_gap m) (sq_nonneg ‖pPrev m - pT m‖)]
      have hmul_A := mul_le_mul_of_nonneg_left hA_le (by linarith [hηT_nn k] : 0 ≤ 1 + ηTilde k)
      have hδ_drop : δ * ‖pPrev m - pT m‖ ^ 2 ≤
          (1 + ηTilde k) * (δ * ‖pPrev m - pT m‖ ^ 2) :=
        le_mul_of_one_le_left (mul_nonneg hδ_pos.le (sq_nonneg _)) (by linarith [hηT_nn k])
      dsimp only [k] at hD_step1 hmul_A hδ_drop; linarith
    obtain ⟨hbdd, hb_sum, -, -⟩ := robbins_siegmund_deterministic hD'_nn
      (fun m ↦ hηT_nn (m + 1)) (fun m ↦ mul_nonneg hδ_pos.le (sq_nonneg _)) hE_lyap_nn
      hD'_rec hηT_succ_sum hE_lyap_sum
    exact ⟨hbdd, hb_sum⟩
  rcases hzer with ⟨x_star₀, hx_star₀⟩
  have hpPrev_pT_sum : Summable (fun n ↦ ‖pPrev n - pT n‖ ^ 2) := by
    simpa only [inv_mul_cancel_left₀ hδ_pos.ne'] using (hLyap_for_zero hx_star₀).2.mul_left δ⁻¹
  have hqf_and_xpT : ∀ {z : H}, z ∈ zeroSet (opAdd A (ofFun B)) →
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Summable ε ∧
        ∀ n, metricNorm (W (n + 1)) (x (n + 1) - z) ^ 2 ≤
          (1 + η n) * metricNorm (W n) (x n - z) ^ 2 - μ⁻¹ * ‖x n - pT n‖ ^ 2 + ε n := by
    intro z hz
    obtain ⟨B_D, hB_D⟩ := (hLyap_for_zero hz).1
    set B_z : ℝ := Real.sqrt (max 0 B_D)
    have hxz_bdd : ∀ n, metricNorm (W (n + 1)) (x (n + 1) - z) ≤ B_z := fun n ↦ by
      have hd : metricNorm (W (n + 1)) (x (n + 1) - z) ^ 2 ≤ max 0 B_D :=
        (le_add_of_nonneg_right (mul_nonneg (hM_pos n).le (sq_nonneg _))).trans
          ((hB_D (mem_range_self n)).trans (le_max_right 0 B_D))
      rw [← Real.sqrt_sq (metricNorm_nonneg _ _)]; exact Real.sqrt_le_sqrt hd
    have hzn_bdd : ∀ n, metricNorm (W (n + 1)) (xTNext n - z) ≤
        B_z + metricNorm (W (n + 1)) (e n) := fun n ↦ by
      have hid : xTNext n - z = (x (n + 1) - z) + e n := by
        dsimp only [e, shadowErr, xTNext, x]; abel
      rw [hid]
      linarith [metricNorm_add_le (hW_met (n + 1)) (x (n + 1) - z) (e n), hxz_bdd n]
    let ε : ℕ → ℝ := fun n ↦
      (1 + η n) * (lam ^ 2 * β ^ 2 * μ * ‖pPrev n - pT n‖ ^ 2) +
        2 * B_z * metricNorm (W (n + 1)) (e n) + 3 * metricNorm (W (n + 1)) (e n) ^ 2
    have hε_nn : ∀ n, 0 ≤ ε n := fun n ↦ by
      dsimp only [ε]
      have h1 : 0 ≤ 1 + η n := by linarith [hη_nn n]
      have h2 : 0 ≤ B_z := Real.sqrt_nonneg _
      have h3 : 0 ≤ metricNorm (W (n + 1)) (e n) := metricNorm_nonneg _ _
      positivity
    have hε_sum : Summable ε := by
      have hp_sc := hpPrev_pT_sum.mul_left (lam ^ 2 * β ^ 2 * μ)
      have h1 : Summable (fun n ↦ (1 + η n) * (lam ^ 2 * β ^ 2 * μ * ‖pPrev n - pT n‖ ^ 2)) := by
        have heq : (fun n ↦ (1 + η n) * (lam ^ 2 * β ^ 2 * μ * ‖pPrev n - pT n‖ ^ 2)) =
            fun n ↦ (lam ^ 2 * β ^ 2 * μ * ‖pPrev n - pT n‖ ^ 2) +
              η n * (lam ^ 2 * β ^ 2 * μ * ‖pPrev n - pT n‖ ^ 2) := funext fun n ↦ by ring
        rw [heq]
        exact hp_sc.add (summable_mul_of_nonneg hη_nn hη_sum (fun _ ↦ by positivity) hp_sc)
      exact (h1.add (he_Wsucc_sum.mul_left (2 * B_z))).add
        ((summable_sq_of_nonneg (fun _ ↦ metricNorm_nonneg _ _) he_Wsucc_sum).mul_left 3)
    refine ⟨ε, hε_nn, hε_sum, fun n ↦ ?_⟩
    have hsh := shadow_step_metricNorm_sq_le hA hB_mono hB_lip hα hμ hU hU_norm hγ_pos
      a b c x₀ p_init hz n
    change metricNorm (W n) (xTNext n - z) ^ 2 ≤
      metricNorm (W n) (x n - z) ^ 2 - μ⁻¹ * ‖x n - pT n‖ ^ 2 +
        (γ n) ^ 2 * β ^ 2 * μ * ‖pPrev n - pT n‖ ^ 2 at hsh
    have hW_z := hW_step_sq n (xTNext n - z)
    have hx_sub_z : x (n + 1) - z = (xTNext n - z) - e n := by
      dsimp only [e, shadowErr, xTNext, x]; abel
    have hpol : metricNorm (W (n + 1)) (x (n + 1) - z) ^ 2 =
        metricNorm (W (n + 1)) (xTNext n - z) ^ 2 -
          2 * ⟪xTNext n - z, W (n + 1) (e n)⟫_ℝ +
          metricNorm (W (n + 1)) (e n) ^ 2 := by rw [hx_sub_z, metricNorm_sub_sq (hW_met (n + 1))]
    have hcs : -2 * ⟪xTNext n - z, W (n + 1) (e n)⟫_ℝ ≤
        2 * B_z * metricNorm (W (n + 1)) (e n) + 2 * metricNorm (W (n + 1)) (e n) ^ 2 := by
      have habs := abs_inner_metric_le (hW_met (n + 1)) (xTNext n - z) (e n)
      have h1 : -2 * ⟪xTNext n - z, W (n + 1) (e n)⟫_ℝ ≤
          2 * (metricNorm (W (n + 1)) (xTNext n - z) * metricNorm (W (n + 1)) (e n)) := by
        linarith [neg_abs_le ⟪xTNext n - z, W (n + 1) (e n)⟫_ℝ]
      have h2 := mul_le_mul_of_nonneg_right (hzn_bdd n) (metricNorm_nonneg (W (n + 1)) (e n))
      nlinarith [metricNorm_nonneg (W (n + 1)) (e n)]
    have hγ2_le : (γ n) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ (hγ_pos n).le (hγ_le n) 2
    have h1η_nn : 0 ≤ 1 + η n := by linarith [hη_nn n]
    have hmul_sh := mul_le_mul_of_nonneg_left hsh h1η_nn
    have hdrop_η : μ⁻¹ * ‖x n - pT n‖ ^ 2 ≤ (1 + η n) * (μ⁻¹ * ‖x n - pT n‖ ^ 2) :=
      le_mul_of_one_le_left (mul_nonneg hμ_inv_pos.le (sq_nonneg _)) (by linarith [hη_nn n])
    have hp_up : (1 + η n) * ((γ n) ^ 2 * β ^ 2 * μ * ‖pPrev n - pT n‖ ^ 2) ≤
        (1 + η n) * (lam ^ 2 * β ^ 2 * μ * ‖pPrev n - pT n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hγ2_le (sq_nonneg β)) hμ.le) (sq_nonneg _))
        h1η_nn
    dsimp only [ε]; linarith
  have hqf : IsVarMetricQuasiFejer (fun t ↦ t ^ 2) W (zeroSet (opAdd A (ofFun B))) x := by
    refine ⟨η, hη_nn, hη_sum, fun z hz ↦ ?_⟩
    obtain ⟨ε, hε_nn, hε_sum, hrec⟩ := hqf_and_xpT hz
    exact ⟨ε, hε_nn, hε_sum, fun n ↦ by
      linarith [hrec n, mul_nonneg hμ_inv_pos.le (sq_nonneg ‖x n - pT n‖)]⟩
  have hx_sub_pT_sum : Summable (fun n ↦ ‖x n - pT n‖ ^ 2) := by
    obtain ⟨ε₀, hε₀_nn, hε₀_sum, hrec₀⟩ := hqf_and_xpT hx_star₀
    obtain ⟨-, hb_sum, -, -⟩ := robbins_siegmund_deterministic
      (fun n ↦ sq_nonneg (metricNorm (W n) (x n - x_star₀))) hη_nn
      (fun n ↦ mul_nonneg hμ_inv_pos.le (sq_nonneg _)) hε₀_nn hrec₀ hη_sum hε₀_sum
    simpa only [mul_inv_cancel_left₀ hμ.ne'] using hb_sum.mul_left μ
  have hxp_sum : Summable (fun n ↦ ‖x n - p n‖ ^ 2) := by
    have hp_sq := summable_sq_of_nonneg (fun _ ↦ norm_nonneg _) hp_norm_sum
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((hx_sub_pT_sum.mul_left 2).add (hp_sq.mul_left 2))
    have ht : ‖x n - p n‖ ≤ ‖x n - pT n‖ + ‖p n - pT n‖ := by
      have h1 := norm_sub_le (x n - pT n) (p n - pT n); rwa [sub_sub_sub_cancel_right] at h1
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (add_sq_le_two _ _)
  have hyq_sum : Summable (fun n ↦ ‖y n - q n‖ ^ 2) := by
    have he_sq := summable_sq_of_nonneg (fun _ ↦ norm_nonneg _) he_norm_sum
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (((hx_sub_pT_sum.mul_left 3).add
        (hpPrev_pT_sum.mul_left (3 * (lam * μ * β) ^ 2))).add (he_sq.mul_left 3))
    have hid : y n - q n = (x n - pT n) + -(γ n • U n (B (pPrev n) - B (pT n))) + e n := by
      dsimp only [e, shadowErr, x, y, q, pT, pPrev]
      rw [tsengEPX_succ, shadowXNext_eq]; abel
    rw [hid]
    have h3 := norm_add_three_sq_le (x n - pT n) (-(γ n • U n (B (pPrev n) - B (pT n)))) (e n)
    have hmid : ‖-(γ n • U n (B (pPrev n) - B (pT n)))‖ ≤ lam * μ * β * ‖pPrev n - pT n‖ := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (hγ_pos n).le]
      exact (mul_le_mul (hγ_le n)
        (((U n).le_opNorm _).trans
          (mul_le_mul (hU_norm n) (hB_lip (pPrev n) (pT n)) (norm_nonneg _) hμ.le))
        (norm_nonneg _) hlam_pos.le).trans_eq (by ring)
    have hmid_sq := (pow_le_pow_left₀ (norm_nonneg _) hmid 2).trans_eq (mul_pow _ _ _)
    linarith
  have hcluster_in_zer : ∀ z : H, IsWeakSeqClusterPt x z → z ∈ zeroSet (opAdd A (ofFun B)) := by
    rintro z ⟨k, hk, hxk_weak⟩
    have hx_pT_zero := tendsto_zero_of_summable_norm_sq hx_sub_pT_sum
    have hpPrev_pT_zero := tendsto_zero_of_summable_norm_sq hpPrev_pT_sum
    have hpT_weak : Tendsto (fun m ↦ toWeakSpace ℝ H (pT (k m))) atTop
        (𝓝 (toWeakSpace ℝ H z)) := by
      have hdiff_weak : Tendsto (fun m ↦ toWeakSpace ℝ H (x (k m) - pT (k m))) atTop
          (𝓝 (toWeakSpace ℝ H 0)) :=
        (((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hx_pT_zero).comp hk.tendsto_atTop
      have hsub := hxk_weak.sub hdiff_weak
      rw [map_zero, sub_zero] at hsub
      exact hsub.congr fun m ↦ by rw [← map_sub (toWeakSpace ℝ H), sub_sub_cancel]
    let u : ℕ → H := fun n ↦
      (γ n)⁻¹ • W n (shadowY A B U γ a b c x₀ p_init n - pT n) + B (pT n)
    have hu_mem : ∀ n, u n ∈ opAdd A (ofFun B) (pT n) := fun n ↦
      ⟨(γ n)⁻¹ • W n (shadowY A B U γ a b c x₀ p_init n - pT n),
        sub_resolvent_smul_image_mem hA hα (hγ_pos n) (hU n) _, B (pT n), rfl, rfl⟩
    have hu_eq : ∀ n, u n = (γ n)⁻¹ • W n (x n - pT n) + (B (pT n) - B (pPrev n)) := fun n ↦ by
      dsimp only [u, shadowY, x, pPrev]
      have h1 : tsengEPX A B U γ a b c x₀ p_init n -
          γ n • U n (B (tsengEPPPrev A B U γ a b c x₀ p_init n)) - pT n =
          (tsengEPX A B U γ a b c x₀ p_init n - pT n) -
            γ n • U n (B (tsengEPPPrev A B U γ a b c x₀ p_init n)) := by abel
      rw [h1, map_sub, map_smul, posConeInv_apply_apply hα (hU n), smul_sub,
        inv_smul_smul₀ (hγ_pos n).ne']; abel
    obtain ⟨-, -, c_γ, hc_γ_pos, hc_γ_ev⟩ :=
      exists_eventually_ge_of_liminf_pos hγ_pos hγ_le hγ_liminf
    have hu_zero : Tendsto u atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (g := fun n ↦ c_γ⁻¹ * α⁻¹ * ‖x n - pT n‖ + β * ‖pPrev n - pT n‖)
          (Eventually.of_forall fun n ↦ norm_nonneg (u n))
          (hc_γ_ev.mono fun n hn ↦ ?_) ?_
      · rw [hu_eq n]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hγ_pos n).le)]
          exact (mul_le_mul (inv_anti₀ hc_γ_pos hn)
            (((W n).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hW_norm n) (norm_nonneg _)))
            (norm_nonneg _) (inv_pos.mpr hc_γ_pos).le).trans_eq (by ring)
        · have hl := hB_lip (pT n) (pPrev n); rwa [norm_sub_rev (pT n) (pPrev n)] at hl
      · have h1 := (tendsto_zero_iff_norm_tendsto_zero.mp hx_pT_zero).const_mul (c_γ⁻¹ * α⁻¹)
        have h2 := (tendsto_zero_iff_norm_tendsto_zero.mp hpPrev_pT_zero).const_mul β
        simpa using h1.add h2
    have hAB_max :=
      hA.add_ofFun_of_lipschitzWith hB_mono (lipschitzWith_of_norm_sub_le hβ.le hB_lip)
    exact hAB_max.mem_of_tendsto_toWeakSpace_of_tendsto hpT_weak
      (hu_zero.comp hk.tendsto_atTop) (fun m ↦ hu_mem (k m))
  have hφ_mono : StrictMonoOn (fun t : ℝ ↦ t ^ 2) (Set.Ici 0) := fun a ha b _ hab ↦ by
    have ha0 : 0 ≤ a := ha; nlinarith
  obtain ⟨x_bar, hx_bar_mem, hx_weak⟩ :=
    (hqf.exists_mem_tendsto_toWeakSpace_iff_forall_isWeakSeqClusterPt hμ_inv_pos
      (fun t _ ↦ sq_nonneg t) hφ_mono (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      hW_cone hW_inf hW_lim ⟨x_star₀, hx_star₀⟩).mpr hcluster_in_zer
  have hp_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (p n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) := by
    have hxp_zero := tendsto_zero_of_summable_norm_sq hxp_sum
    have hdiff_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n - p n)) atTop
        (𝓝 (toWeakSpace ℝ H 0)) := ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hxp_zero
    have hsub := hx_weak.sub hdiff_weak
    rw [map_zero, sub_zero] at hsub
    exact hsub.congr fun n ↦ by rw [← map_sub (toWeakSpace ℝ H), sub_sub_cancel]
  exact ⟨⟨hxp_sum, hyq_sum⟩, ⟨x_bar, hx_bar_mem, hx_weak, hp_weak⟩⟩

end CompleteSpaceHelpers
end ProofInfrastructure

/-! ### Main Convergence Theorems and OGDA Specializations -/

section MainTheoremAndRemarks
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convergence of the variable-metric Tseng algorithm with extrapolation from the past and
summable error terms under an explicit uniform operator-norm upper bound $\|U_n\| \le \mu$ and
step-size ceiling $\lambda < (\sqrt{10}\mu\beta)^{-1}$:
(i) $\sum_n \|x_n - p_n\|^2 < \infty$ and $\sum_n \|y_n - q_n\|^2 < \infty$, and
(ii) there exists $\bar{x} \in \mathrm{zer}(A + B)$ such that $x_n \rightharpoonup \bar{x}$ and
$p_n \rightharpoonup \bar{x}$ weakly in $H$. -/
theorem tsengEP_convergence_of_opNorm_le [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {α β μ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ)
    {B : H → H} (hB_mono : IsMonotoneOperator B) (hB_lip : ∀ x y : H, ‖B x - B y‖ ≤ β * ‖x - y‖)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty) {η : ℕ → ℝ} (hη_nn : ∀ n, 0 ≤ η n)
    (hη_sum : Summable η) {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_norm : ∀ n, ‖U n‖ ≤ μ) (hU_step : ∀ n, LoewnerLE (U n) ((1 + η n) • U (n + 1)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (Real.sqrt 10 * μ * β)) (hγ_liminf : 0 < Filter.liminf γ atTop)
    {a b c : ℕ → H} (ha : Summable (fun n ↦ ‖a n‖)) (hb : Summable (fun n ↦ ‖b n‖))
    (hc : Summable (fun n ↦ ‖c n‖)) (x₀ p_init : H) :
    let x := tsengEPX A B U γ a b c x₀ p_init
    let y := tsengEPY A B U γ a b c x₀ p_init
    let p := tsengEPP A B U γ a b c x₀ p_init
    let q := tsengEPQ A B U γ a b c x₀ p_init
    (Summable (fun n ↦ ‖x n - p n‖ ^ 2) ∧ Summable (fun n ↦ ‖y n - q n‖ ^ 2)) ∧
      ∃ x_bar ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) := by
  have hlam_pos : 0 < lam := (hγ_pos 0).trans_le (hγ_le 0)
  have hprod_lt : lam * (Real.sqrt 10 * μ * β) < 1 := (lt_div_iff₀ (by positivity)).mp hlam
  have hsq_lt := pow_lt_pow_left₀ hprod_lt (by positivity) (by norm_num : 2 ≠ 0)
  have hgap : (1 + (4 : ℝ)) * lam ^ 2 * μ * β ^ 2 < 1 / (2 * μ) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * μ)]
    have hexp : (lam * (Real.sqrt 10 * μ * β)) ^ 2 = 10 * lam ^ 2 * μ ^ 2 * β ^ 2 := by
      calc (lam * (Real.sqrt 10 * μ * β)) ^ 2
          = Real.sqrt 10 ^ 2 * (lam ^ 2 * μ ^ 2 * β ^ 2) := by ring
        _ = 10 * lam ^ 2 * μ ^ 2 * β ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
    linarith
  exact tsengEP_core_convergence hA hα hβ hμ hB_mono hB_lip hzer hη_nn hη_sum hU hU_norm
    hU_step hγ_pos hγ_le hγ_liminf ha hb hc (by norm_num) hgap (.inl rfl) x₀ p_init

/-- Convergence of the variable-metric Tseng algorithm with extrapolation from the past and
summable error terms in exact supremum form $\mu = \sup_{n \in \mathbb{N}} \|U_n\| < +\infty$:
for maximally monotone $A$, monotone $\beta$-Lipschitz $B$ with $\mathrm{zer}(A + B) \ne \emptyset$,
summable $(\eta_n) \ge 0$, $(U_n) \subset \mathcal{P}_\alpha(H)$ ($\alpha > 0$) with bounded
operator norms and $U_n \preccurlyeq (1 + \eta_n) U_{n+1}$, positive step sizes
$\gamma_n \le \lambda < (\sqrt{10} (\sup_n \|U_n\|) \beta)^{-1}$ with $\liminf_n \gamma_n > 0$,
and absolutely summable error sequences $a, b, c$, one has
$\sum_n \|x_n - p_n\|^2 < \infty$, $\sum_n \|y_n - q_n\|^2 < \infty$, and weak convergence
$x_n \rightharpoonup \bar{x}$ and $p_n \rightharpoonup \bar{x}$ to some
$\bar{x} \in \mathrm{zer}(A + B)$. -/
theorem tsengEP_convergence [CompleteSpace H] [Nontrivial H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {B : H → H}
    (hB_mono : IsMonotoneOperator B) (hB_lip : ∀ x y : H, ‖B x - B y‖ ≤ β * ‖x - y‖)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty) {η : ℕ → ℝ} (hη_nn : ∀ n, 0 ≤ η n)
    (hη_sum : Summable η) {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_bdd : BddAbove (Set.range fun n ↦ ‖U n‖))
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η n) • U (n + 1))) {γ : ℕ → ℝ} {lam : ℝ}
    (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (Real.sqrt 10 * (⨆ n, ‖U n‖) * β)) (hγ_liminf : 0 < Filter.liminf γ atTop)
    {a b c : ℕ → H} (ha : Summable (fun n ↦ ‖a n‖)) (hb : Summable (fun n ↦ ‖b n‖))
    (hc : Summable (fun n ↦ ‖c n‖)) (x₀ p_init : H) :
    let x := tsengEPX A B U γ a b c x₀ p_init
    let y := tsengEPY A B U γ a b c x₀ p_init
    let p := tsengEPP A B U γ a b c x₀ p_init
    let q := tsengEPQ A B U γ a b c x₀ p_init
    (Summable (fun n ↦ ‖x n - p n‖ ^ 2) ∧ Summable (fun n ↦ ‖y n - q n‖ ^ 2)) ∧
      ∃ x_bar ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) :=
  tsengEP_convergence_of_opNorm_le hA hα hβ
    (hα.trans_le ((hU 0).le_opNorm.trans (le_ciSup hU_bdd 0))) hB_mono hB_lip hzer hη_nn hη_sum hU
    (fun n ↦ le_ciSup hU_bdd n) hU_step hγ_pos hγ_le hlam hγ_liminf ha hb hc x₀ p_init

/-- Variable-metric OGDA specialization with resolvent error (`a = 0`, `c = 0`):
$p_n = J_{\gamma_n U_n A}(x_n - \gamma_n U_n B(p_{n-1})) + b_n$. -/
theorem tsengEPP_zero_ac (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (b : ℕ → H) (x₀ p_init : H) (n : ℕ) :
    tsengEPP A B U γ 0 b 0 x₀ p_init n =
      resolvent (fun z ↦ (γ n • U n) '' A z) 1
        (tsengEPX A B U γ 0 b 0 x₀ p_init n -
          γ n • U n (B (tsengEPPPrev A B U γ 0 b 0 x₀ p_init n))) + b n := by simp

/-- Variable-metric OGDA state update (`a = 0`, `c = 0`):
$x_{n+1} = p_n + \gamma_n U_n (B(p_{n-1}) - B(p_n))$. -/
theorem tsengEPX_succ_zero_ac (A : H → Set H) (B : H → H) (U : ℕ → H →L[ℝ] H)
    (γ : ℕ → ℝ) (b : ℕ → H) (x₀ p_init : H) (n : ℕ) :
    tsengEPX A B U γ 0 b 0 x₀ p_init (n + 1) =
      tsengEPP A B U γ 0 b 0 x₀ p_init n +
        γ n • U n (B (tsengEPPPrev A B U γ 0 b 0 x₀ p_init n) -
          B (tsengEPP A B U γ 0 b 0 x₀ p_init n)) := by
  simpa using tsengEPX_succ_eq A B U γ 0 b 0 x₀ p_init n

/-- Resolvent identity $J_{(\gamma \mathrm{Id}) A}(y) = J_{\gamma A}(y)$ for scalar multiples of
the identity operator. -/
theorem resolvent_smul_id_image_one (A : H → Set H) (γ : ℝ) (y : H) :
    resolvent (fun z ↦ (γ • ContinuousLinearMap.id ℝ H) '' A z) 1 y = resolvent A γ y := by
  let chooseOrZero (R : H → Prop) : H :=
    @dite H (Exists R) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)
  have hPQ : (fun x ↦ ∃ v ∈ (γ • ContinuousLinearMap.id ℝ H) '' A x, x + (1 : ℝ) • v = y) =
      (fun x ↦ ∃ u ∈ A x, x + γ • u = y) := funext fun x ↦ propext <| by
    simp only [Set.mem_image, smul_apply, ContinuousLinearMap.id_apply, one_smul]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨γ • u, ⟨u, hu, rfl⟩, h⟩⟩
  rw [resolvent_def, resolvent_def]
  exact congrArg chooseOrZero hPQ

/-- Single-sequence OGDA recurrence (`a = 0`, `b = 0`, `c = 0`, `U_n = Id`) for general step sizes:
$p_{n+1} = J_{\gamma_{n+1} A}(p_n - (\gamma_n + \gamma_{n+1}) B(p_n) + \gamma_n B(p_{n-1}))$. -/
theorem tsengEPP_zero_id_succ (A : H → Set H) (B : H → H) (γ : ℕ → ℝ) (x₀ p_init : H) (n : ℕ) :
    let U_id : ℕ → H →L[ℝ] H := fun _ ↦ ContinuousLinearMap.id ℝ H
    tsengEPP A B U_id γ 0 0 0 x₀ p_init (n + 1) =
      resolvent A (γ (n + 1))
        (tsengEPP A B U_id γ 0 0 0 x₀ p_init n -
          (γ n + γ (n + 1)) • B (tsengEPP A B U_id γ 0 0 0 x₀ p_init n) +
          γ n • B (tsengEPPPrev A B U_id γ 0 0 0 x₀ p_init n)) := by
  intro U_id
  rw [tsengEPP_apply, Pi.zero_apply, add_zero, resolvent_smul_id_image_one,
    tsengEPY_apply, tsengEPPPrev_succ, tsengEPX_succ_zero_ac]; congr 1
  simp only [U_id, Pi.zero_apply, add_zero, ContinuousLinearMap.id_apply, smul_sub, add_smul]; abel

/-- Constant-step Malitsky–Tam / OGDA single-sequence recurrence
(`a = 0`, `b = 0`, `c = 0`, `U_n = Id`, $\gamma_n \equiv \gamma_{\mathrm{const}}$):
$p_{n+1} = J_{\gamma_{\mathrm{const}} A}(p_n - 2\gamma_{\mathrm{const}} B(p_n) +
\gamma_{\mathrm{const}} B(p_{n-1}))$. -/
theorem tsengEPP_ogda_const_succ (A : H → Set H) (B : H → H) (γ_const : ℝ)
    (x₀ p_init : H) (n : ℕ) :
    let U_id : ℕ → H →L[ℝ] H := fun _ ↦ ContinuousLinearMap.id ℝ H
    let γ : ℕ → ℝ := fun _ ↦ γ_const
    tsengEPP A B U_id γ 0 0 0 x₀ p_init (n + 1) =
      resolvent A γ_const
        (tsengEPP A B U_id γ 0 0 0 x₀ p_init n -
          (2 * γ_const) • B (tsengEPP A B U_id γ 0 0 0 x₀ p_init n) +
          γ_const • B (tsengEPPPrev A B U_id γ 0 0 0 x₀ p_init n)) := by
  simpa only [two_mul] using tsengEPP_zero_id_succ A B (fun _ ↦ γ_const) x₀ p_init n

/-- Error-free variable-metric extrapolated Tseng convergence under the relaxed step-size bound
$\gamma_n \le \lambda < (2 \mu \beta)^{-1}$ (`a = 0`, `b = 0`, `c = 0`, $\|U_n\| \le \mu$). -/
theorem tsengEP_errorFree_convergence_of_opNorm_le [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {α β μ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ)
    {B : H → H} (hB_mono : IsMonotoneOperator B) (hB_lip : ∀ x y : H, ‖B x - B y‖ ≤ β * ‖x - y‖)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty) {η : ℕ → ℝ} (hη_nn : ∀ n, 0 ≤ η n)
    (hη_sum : Summable η) {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_norm : ∀ n, ‖U n‖ ≤ μ) (hU_step : ∀ n, LoewnerLE (U n) ((1 + η n) • U (n + 1)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (2 * μ * β)) (hγ_liminf : 0 < Filter.liminf γ atTop) (x₀ p_init : H) :
    let x := tsengEPX A B U γ 0 0 0 x₀ p_init
    let y := tsengEPY A B U γ 0 0 0 x₀ p_init
    let p := tsengEPP A B U γ 0 0 0 x₀ p_init
    let q := tsengEPQ A B U γ 0 0 0 x₀ p_init
    (Summable (fun n ↦ ‖x n - p n‖ ^ 2) ∧ Summable (fun n ↦ ‖y n - q n‖ ^ 2)) ∧
      ∃ x_bar ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) := by
  have hlam_pos : 0 < lam := (hγ_pos 0).trans_le (hγ_le 0)
  have hprod_lt : lam * (2 * μ * β) < 1 := (lt_div_iff₀ (by positivity)).mp hlam
  have hsq_lt := pow_lt_pow_left₀ hprod_lt (by positivity) (by norm_num : 2 ≠ 0)
  have hgap : (1 + (1 : ℝ)) * lam ^ 2 * μ * β ^ 2 < 1 / (2 * μ) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * μ)]; nlinarith
  have hz_sum : Summable (fun _ : ℕ ↦ ‖(0 : H)‖) := by simp
  exact tsengEP_core_convergence hA hα hβ hμ hB_mono hB_lip hzer hη_nn hη_sum hU hU_norm
    hU_step hγ_pos hγ_le hγ_liminf hz_sum hz_sum hz_sum le_rfl hgap (.inr ⟨rfl, rfl, rfl, rfl⟩)
    x₀ p_init

/-- Error-free variable-metric extrapolated Tseng convergence in supremum form
$\mu = \sup_n \|U_n\|$ under the relaxed step-size bound
$\gamma_n \le \lambda < (2 (\sup_n \|U_n\|) \beta)^{-1}$. -/
theorem tsengEP_errorFree_convergence [CompleteSpace H] [Nontrivial H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {B : H → H}
    (hB_mono : IsMonotoneOperator B) (hB_lip : ∀ x y : H, ‖B x - B y‖ ≤ β * ‖x - y‖)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty) {η : ℕ → ℝ} (hη_nn : ∀ n, 0 ≤ η n)
    (hη_sum : Summable η) {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_bdd : BddAbove (Set.range fun n ↦ ‖U n‖))
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η n) • U (n + 1))) {γ : ℕ → ℝ} {lam : ℝ}
    (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam) (hlam : lam < 1 / (2 * (⨆ n, ‖U n‖) * β))
    (hγ_liminf : 0 < Filter.liminf γ atTop) (x₀ p_init : H) :
    let x := tsengEPX A B U γ 0 0 0 x₀ p_init
    let y := tsengEPY A B U γ 0 0 0 x₀ p_init
    let p := tsengEPP A B U γ 0 0 0 x₀ p_init
    let q := tsengEPQ A B U γ 0 0 0 x₀ p_init
    (Summable (fun n ↦ ‖x n - p n‖ ^ 2) ∧ Summable (fun n ↦ ‖y n - q n‖ ^ 2)) ∧
      ∃ x_bar ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) :=
  tsengEP_errorFree_convergence_of_opNorm_le hA hα hβ
    (hα.trans_le ((hU 0).le_opNorm.trans (le_ciSup hU_bdd 0))) hB_mono hB_lip hzer hη_nn
    hη_sum hU (fun n ↦ le_ciSup hU_bdd n) hU_step hγ_pos hγ_le hlam hγ_liminf x₀ p_init

/-- Constant step-size error-free variable-metric extrapolated Tseng convergence under
$0 < \gamma_{\mathrm{const}} < (2 \mu \beta)^{-1}$ and $\|U_n\| \le \mu$. -/
theorem tsengEP_errorFree_const_convergence_of_opNorm_le [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {α β μ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμ : 0 < μ)
    {B : H → H} (hB_mono : IsMonotoneOperator B) (hB_lip : ∀ x y : H, ‖B x - B y‖ ≤ β * ‖x - y‖)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty) {η : ℕ → ℝ} (hη_nn : ∀ n, 0 ≤ η n)
    (hη_sum : Summable η) {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_norm : ∀ n, ‖U n‖ ≤ μ) (hU_step : ∀ n, LoewnerLE (U n) ((1 + η n) • U (n + 1)))
    {γ_const : ℝ} (hγ_pos : 0 < γ_const) (hγ_lt : γ_const < 1 / (2 * μ * β)) (x₀ p_init : H) :
    let x := tsengEPX A B U (fun _ ↦ γ_const) 0 0 0 x₀ p_init
    let y := tsengEPY A B U (fun _ ↦ γ_const) 0 0 0 x₀ p_init
    let p := tsengEPP A B U (fun _ ↦ γ_const) 0 0 0 x₀ p_init
    let q := tsengEPQ A B U (fun _ ↦ γ_const) 0 0 0 x₀ p_init
    (Summable (fun n ↦ ‖x n - p n‖ ^ 2) ∧ Summable (fun n ↦ ‖y n - q n‖ ^ 2)) ∧
      ∃ x_bar ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) := by
  have hliminf : 0 < Filter.liminf (fun _ : ℕ ↦ γ_const) atTop := by
    rwa [(tendsto_const_nhds (x := γ_const) (f := (atTop : Filter ℕ))).liminf_eq]
  exact tsengEP_errorFree_convergence_of_opNorm_le hA hα hβ hμ hB_mono hB_lip hzer hη_nn hη_sum
    hU hU_norm hU_step (fun _ ↦ hγ_pos) (fun _ ↦ le_rfl) hγ_lt hliminf x₀ p_init

/-- Constant step-size error-free variable-metric extrapolated Tseng convergence in supremum form
$0 < \gamma_{\mathrm{const}} < (2 (\sup_n \|U_n\|) \beta)^{-1}$. -/
theorem tsengEP_errorFree_const_convergence [CompleteSpace H] [Nontrivial H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {B : H → H}
    (hB_mono : IsMonotoneOperator B) (hB_lip : ∀ x y : H, ‖B x - B y‖ ≤ β * ‖x - y‖)
    (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty) {η : ℕ → ℝ} (hη_nn : ∀ n, 0 ≤ η n)
    (hη_sum : Summable η) {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_bdd : BddAbove (Set.range fun n ↦ ‖U n‖))
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η n) • U (n + 1))) {γ_const : ℝ}
    (hγ_pos : 0 < γ_const) (hγ_lt : γ_const < 1 / (2 * (⨆ n, ‖U n‖) * β)) (x₀ p_init : H) :
    let x := tsengEPX A B U (fun _ ↦ γ_const) 0 0 0 x₀ p_init
    let y := tsengEPY A B U (fun _ ↦ γ_const) 0 0 0 x₀ p_init
    let p := tsengEPP A B U (fun _ ↦ γ_const) 0 0 0 x₀ p_init
    let q := tsengEPQ A B U (fun _ ↦ γ_const) 0 0 0 x₀ p_init
    (Summable (fun n ↦ ‖x n - p n‖ ^ 2) ∧ Summable (fun n ↦ ‖y n - q n‖ ^ 2)) ∧
      ∃ x_bar ∈ zeroSet (opAdd A (ofFun B)),
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) :=
  tsengEP_errorFree_const_convergence_of_opNorm_le hA hα hβ
    (hα.trans_le ((hU 0).le_opNorm.trans (le_ciSup hU_bdd 0))) hB_mono hB_lip hzer
    hη_nn hη_sum hU (fun n ↦ le_ciSup hU_bdd n) hU_step hγ_pos hγ_lt x₀ p_init

end MainTheoremAndRemarks

/-! ### Intended-Domain Non-Vacuity Witness on Non-Cocoercive Operators -/

section NonVacuityWitness

/-- Skew-symmetric quarter-turn rotation $B(x_0, x_1) = (-x_1, x_0)$ on `EuclideanSpace ℝ (Fin 2)`:
a monotone, $1$-Lipschitz operator that fails cocoercivity for every constant $c > 0$. -/
noncomputable def tsengSkewRot (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -x 1 else x 0

/-- Definitional unfolding of `tsengSkewRot`. -/
theorem tsengSkewRot_def :
    tsengSkewRot = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then -x 1 else x 0 := rfl

/-- Coordinate evaluation of `tsengSkewRot`. -/
@[simp, grind =] theorem tsengSkewRot_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    tsengSkewRot x i = if i = 0 then -x 1 else x 0 := rfl

/-- Non-degenerate intended-domain witness instantiating `tsengEP_convergence` end-to-end on
`EuclideanSpace ℝ (Fin 2)` with:
- set-valued maximally monotone normal cone $A = N_{\overline{B}(0, 1)}$ to the closed unit disk,
- monotone $1$-Lipschitz skew-symmetric operator $B = \mathrm{tsengSkewRot}$ that is not
  $c$-cocoercive for any $c > 0$,
- non-constant variable metrics $U_n = (1 + 2^{-(n+1)}) \mathrm{Id} \in \mathcal{P}_1$ with
  $\sup_n \|U_n\| = 3 / 2$,
- non-constant step sizes $\gamma_n = \frac{1}{10} - \frac{1}{20} 2^{-n}$ satisfying
  $\gamma_n \le \frac{1}{10} < (\sqrt{10} \cdot \frac{3}{2} \cdot 1)^{-1}$ and
  $\liminf_n \gamma_n > 0$,
- nonzero norm-summable error sequences $a, b, c$. -/
theorem tsengEP_noncocoercive_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      VariationalAnalysis.convexNormalCone C
    let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := tsengSkewRot
    let U : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ (1 + (2⁻¹ : ℝ) ^ (n + 1)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let γ : ℕ → ℝ := fun n ↦ 1 / 10 - (1 / 20) * (2⁻¹ : ℝ) ^ n
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
    let a : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (2⁻¹ : ℝ) ^ n • e₀
    let b : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1) • e₀
    let c : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (2⁻¹ : ℝ) ^ (n + 2) • e₀
    IsMaximalMonotone A ∧ IsMonotoneOperator B ∧ (∀ x y, ‖B x - B y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ κ > 0, ¬ IsCocoercive κ B) ∧ U 0 ≠ U 1 ∧ γ 0 ≠ γ 1 ∧ a 0 ≠ 0 ∧ b 0 ≠ 0 ∧ c 0 ≠ 0 ∧
      (∀ x₀ p_init : EuclideanSpace ℝ (Fin 2),
        let xSeq := tsengEPX A B U γ a b c x₀ p_init
        let ySeq := tsengEPY A B U γ a b c x₀ p_init
        let pSeq := tsengEPP A B U γ a b c x₀ p_init
        let qSeq := tsengEPQ A B U γ a b c x₀ p_init
        (Summable (fun n ↦ ‖xSeq n - pSeq n‖ ^ 2) ∧
          Summable (fun n ↦ ‖ySeq n - qSeq n‖ ^ 2)) ∧
          ∃ x_bar ∈ zeroSet (opAdd A (ofFun B)),
            Tendsto xSeq atTop (𝓝 x_bar) ∧ Tendsto pSeq atTop (𝓝 x_bar)) := by
  intro C A B U γ e₀ a b c
  have h10_fin : (1 : Fin 2) ≠ 0 := by decide
  have hA : IsMaximalMonotone A := isMaximalMonotone_convexNormalCone
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall (convex_closedBall 0 1)
  have hB_mono : IsMonotoneOperator B := fun x y ↦ by
    dsimp only [B]; rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, tsengSkewRot_apply, ↓reduceIte, h10_fin, RCLike.inner_apply,
      conj_trivial]
    linarith
  have hB_lip : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖B x - B y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    dsimp only [B]
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    refine Real.sqrt_le_sqrt ?_
    simp only [PiLp.sub_apply, tsengSkewRot_apply, ↓reduceIte, h10_fin, Real.norm_eq_abs, sq_abs]
    linarith
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hB_not_coc : ∀ κ > 0, ¬ IsCocoercive κ B := fun κ hκ hcoc ↦ by
    have h1 := hcoc e₀ 0
    have hinner : ⟪B e₀ - B 0, e₀ - 0⟫_ℝ = 0 := by
      dsimp only [B, e₀]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    have hBnrm : ‖B e₀ - B 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [B, e₀]
    rw [hinner, hBnrm, mul_one] at h1; linarith
  have hU01 : U 0 ≠ U 1 := fun heq ↦ by
    have hv := DFunLike.congr_fun heq e₀
    simp only [U, smul_apply, ContinuousLinearMap.id_apply] at hv
    have hsub : ((1 + (2⁻¹ : ℝ) ^ 1) - (1 + (2⁻¹ : ℝ) ^ 2)) • e₀ = 0 := by
      rw [sub_smul, hv, sub_self]
    exact he₀_ne ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have hγ01 : γ 0 ≠ γ 1 := by dsimp only [γ]; norm_num
  have ha0 : a 0 ≠ 0 := by simpa [a] using he₀_ne
  have hb0 : b 0 ≠ 0 := smul_ne_zero (by norm_num) he₀_ne
  have hc0 : c 0 ≠ 0 := smul_ne_zero (by norm_num) he₀_ne
  have hzer : (zeroSet (opAdd A (ofFun B))).Nonempty := by
    refine ⟨0, 0, VariationalAnalysis.zero_mem_convexNormalCone
      (Metric.mem_closedBall_self zero_le_one), B 0, rfl, ?_⟩
    ext i; fin_cases i <;> simp [B]
  let η : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1)
  have hgeom : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) := by
    simpa only [one_div] using summable_geometric_two
  have hη_nn : ∀ n, 0 ≤ η n := fun n ↦ by positivity
  have hη_sum : Summable η := by
    have heq : η = fun n ↦ (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ n := funext fun n ↦ by
      dsimp only [η]; rw [pow_succ, mul_comm]
    rw [heq]; exact hgeom.mul_left 2⁻¹
  have hU_cone : ∀ n, InPosSelfAdjointCone 1 (U n) := fun n ↦ by
    refine (inPosSelfAdjointCone_id (H := EuclideanSpace ℝ (Fin 2))).smul (by positivity) |>.mono ?_
    linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 1) by positivity]
  have hU_norm : ∀ n, ‖U n‖ ≤ 3 / 2 := fun n ↦ by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (by positivity)]
    have hp : (2⁻¹ : ℝ) ^ (n + 1) ≤ (2⁻¹ : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
    norm_num at hp; linarith
  have hU_bdd : BddAbove (Set.range fun n ↦ ‖U n‖) :=
    ⟨3 / 2, by rintro _ ⟨n, rfl⟩; exact hU_norm n⟩
  have hU_step : ∀ n, LoewnerLE (U n) ((1 + η n) • U (n + 1)) := fun n x ↦ by
    simp only [U, η, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hc : 1 + (2⁻¹ : ℝ) ^ (n + 1) ≤
        (1 + (2⁻¹ : ℝ) ^ (n + 1)) * (1 + (2⁻¹ : ℝ) ^ (n + 1 + 1)) :=
      le_mul_of_one_le_right (by positivity)
        (by linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 1 + 1) by positivity])
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)).trans_eq (by ring)
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ by
    dsimp only [γ]; linarith [pow_le_one₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (n := n)]
  have hγ_le : ∀ n, γ n ≤ 1 / 10 := fun n ↦ by
    dsimp only [γ]; linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n by positivity]
  have hlam : (1 / 10 : ℝ) < 1 / (Real.sqrt 10 * (⨆ n, ‖U n‖) * 1) := by
    have hsup_le : (⨆ n, ‖U n‖) ≤ 3 / 2 := ciSup_le hU_norm
    have hsup_pos : 0 < ⨆ n, ‖U n‖ :=
      zero_lt_one.trans_le ((hU_cone 0).le_opNorm.trans (le_ciSup hU_bdd 0))
    have hsqrt10 : Real.sqrt 10 < 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hγ_liminf : 0 < Filter.liminf γ atTop := by
    have hlim : Tendsto γ atTop (𝓝 (1 / 10 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / 20 : ℝ) * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul (1 / 20 : ℝ)
      simpa [γ] using (tendsto_const_nhds (x := (1 / 10 : ℝ))).sub h0
    rw [hlim.liminf_eq]; norm_num
  have ha_sum : Summable (fun n ↦ ‖a n‖) :=
    hgeom.congr fun n ↦ by simp [a, norm_smul, he₀_norm]
  have hb_sum : Summable (fun n ↦ ‖b n‖) :=
    hη_sum.congr fun n ↦ by simp [b, η, norm_smul, he₀_norm]
  have hc_sum : Summable (fun n ↦ ‖c n‖) :=
    (hη_sum.comp_injective Nat.succ_injective).congr fun n ↦ by simp [c, η, norm_smul, he₀_norm]
  refine ⟨hA, hB_mono, hB_lip, hB_not_coc, hU01, hγ01, ha0, hb0, hc0, fun x₀ p_init ↦ ?_⟩
  obtain ⟨hsums, x_bar, hx_bar, hx_w, hp_w⟩ :=
    tsengEP_convergence hA zero_lt_one zero_lt_one hB_mono hB_lip hzer hη_nn hη_sum
      hU_cone hU_bdd hU_step hγ_pos hγ_le hlam hγ_liminf ha_sum hb_sum hc_sum x₀ p_init
  exact ⟨hsums, x_bar, hx_bar, tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_w,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hp_w⟩

end NonVacuityWitness

end Papers.arxiv_2207_11107
