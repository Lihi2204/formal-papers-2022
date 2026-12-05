module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Ryland Williams, Hunter Scott
   Heidenreich, "To Know by the Company Words Keep and What Else Lies in the Vicinity",
   arXiv:2205.00148 (v1), https://arxiv.org/abs/2205.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00148.CoOccurrenceIFM
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word2Vec SGNS Objective and Frequency-Ratios Property

Formalizes the Skip-Gram with Negative Sampling (SGNS) pair objective, its derivative and
exact stationary-point characterization, and the asymmetric `(1 - α)`-scaled frequency-ratios
property under the Independent Frequencies Model (IFM) from Section 4.2.5 and Appendix C of
Williams and Heidenreich (`arXiv:2205.00148v1`).

## Main declarations

- `Papers.arxiv_2205_00148.powerNormalizer` and
  `Papers.arxiv_2205_00148.powerNormalizer_pos`: normalization constant
  `M_f^{m,α} = ∑ s ∈ V, (f^m_s)^α` for the `α`-power negative-sampling noise distribution.
- `Papers.arxiv_2205_00148.sgnsPairObj`,
  `Papers.arxiv_2205_00148.hasDerivAt_sgnsPairObj`, and
  `Papers.arxiv_2205_00148.sgnsPairObj_critical_point_iff`: SGNS pair objective
  `F_{t,s} log σ(z) + k f^m_t P_{ns}(s) log σ(-z)`, its derivative via `Real.sigmoid`, and its
  exact critical-point characterization.
- `Papers.arxiv_2205_00148.IsPaperSGNSConvergent`,
  `Papers.arxiv_2205_00148.sgns_paper_ifm_right_frp`,
  `Papers.arxiv_2205_00148.sgns_paper_ifm_left_zero`, and
  `Papers.arxiv_2205_00148.sgns_paper_alpha_one_vanishes`: Appendix C convergence equation
  and its `(1 - α)`-scaled right-hand frequency-ratios property, vanishing left-hand
  differences, and vanishing at `α = 1`.
- `Papers.arxiv_2205_00148.IsTrueSGNSConvergent` and
  `Papers.arxiv_2205_00148.sgns_true_ifm_right_frp`: exact stationary-point convergence
  condition of `sgnsPairObj` and its right-hand `(1 - α)`-scaled frequency-ratios property
  under the IFM.
- `Papers.arxiv_2205_00148.exists_sgns_ifm_model` and
  `Papers.arxiv_2205_00148.exists_paper_sgns_ifm_model`: non-degenerate realizability
  witnesses on `EuclideanSpace ℝ (Fin 2)` with `α = 3 / 4`.

## Source correspondence

- `acl_latex.tex:181-188`: Section 4.2.5 theorem on Word2Vec SGNS asymmetric frequency-ratios
  property `⟨u_w, v_t - v_s⟩ = (1 - α) log(f^m_s / f^m_t)`.
- `acl_latex.tex:335-362`: Appendix C proof via the `α`-power
  unigram noise normalizer `M_f^{m,α}`, shifted-PMI convergence equation, IFM substitution,
  vanishing at `α = 1`, and vanishing `U`-vector differences `⟨u_t - u_s, v_w⟩ = 0`.

## Formalization Notes

- In `acl_latex.tex:341-345` (`arXiv:2205.00148v1`), the SGNS shifted-PMI convergence equation
  is printed with an overall sign flip as
  `\vec{u}_t \vec{v}_s^T = -\log[(F^m_{t,s}/f^m_t)(M_f^{m,\alpha}/(f^m_s)^\alpha)] + \log k`
  rather than `+\log[(F^m_{t,s}/f^m_t)(M_f^{m,\alpha}/(f^m_s)^\alpha)] - \log k` (the exact
  stationary point of `sgnsPairObj`, proved in `sgnsPairObj_critical_point_iff`). Consequently,
  under the printed equation (`IsPaperSGNSConvergent`), substituting the IFM yields
  `⟨u_w, v_t - v_s⟩ = (1 - α) log(f^m_s / f^m_t)` (`sgns_paper_ifm_right_frp`), whereas under
  the exact SGNS stationary-point condition (`IsTrueSGNSConvergent`), substituting the IFM
  yields `⟨u_w, v_t - v_s⟩ = (1 - α) log(f^m_t / f^m_s)` (`sgns_true_ifm_right_frp`).
-/

public section

namespace Papers.arxiv_2205_00148

section PowerNormalizer

variable {V : Type*} [Fintype V]

/-- Normalization constant `M_f^{m,α} = ∑ s ∈ V, (f^m_s)^α` for the `α`-power unigram negative
sampling distribution. -/
noncomputable def powerNormalizer (f_m : V → ℝ) (α : ℝ) : ℝ :=
  ∑ s : V, f_m s ^ α

/-- Definitional unfolding of `powerNormalizer`. -/
lemma powerNormalizer_def (f_m : V → ℝ) (α : ℝ) :
    powerNormalizer f_m α = ∑ s : V, f_m s ^ α := by
  rw [powerNormalizer]

/-- The `α`-power normalization constant `M_f^{m,α}` is strictly positive on any nonempty
vocabulary when all inflated unigram frequencies are strictly positive. -/
theorem powerNormalizer_pos [Nonempty V] {f_m : V → ℝ} (hf : ∀ s : V, 0 < f_m s) (α : ℝ) :
    0 < powerNormalizer f_m α := by
  rw [powerNormalizer_def]
  exact Finset.sum_pos (fun s _ ↦ Real.rpow_pos_of_pos (hf s) α) Finset.univ_nonempty

end PowerNormalizer

section SGNSObjective

/-- Skip-Gram with Negative Sampling (SGNS) pair objective
`F_{t,s} log σ(z) + k * f^m_t * P_{ns} * log σ(-z)` for inner-product score `z = ⟨u_t, v_s⟩`. -/
noncomputable def sgnsPairObj (F_ts f_m_t P_ns k z : ℝ) : ℝ :=
  F_ts * Real.log (Real.sigmoid z) + k * f_m_t * P_ns * Real.log (Real.sigmoid (-z))

/-- Definitional unfolding of `sgnsPairObj`. -/
lemma sgnsPairObj_def (F_ts f_m_t P_ns k z : ℝ) :
    sgnsPairObj F_ts f_m_t P_ns k z =
      F_ts * Real.log (Real.sigmoid z) + k * f_m_t * P_ns * Real.log (Real.sigmoid (-z)) := by
  rw [sgnsPairObj]

/-- Derivative of the SGNS pair objective with respect to the inner-product score `z`:
`(d/dz) sgnsPairObj = F_{t,s} (1 - σ(z)) - k * f^m_t * P_{ns} * σ(z)`. -/
theorem hasDerivAt_sgnsPairObj (F_ts f_m_t P_ns k z : ℝ) :
    HasDerivAt (sgnsPairObj F_ts f_m_t P_ns k)
      (F_ts * (1 - Real.sigmoid z) - k * f_m_t * P_ns * Real.sigmoid z) z := by
  have hpos : HasDerivAt (fun y : ℝ ↦ Real.log (Real.sigmoid y)) (1 - Real.sigmoid z) z := by
    have h1 := (Real.hasDerivAt_sigmoid z).log (Real.sigmoid_pos z).ne'
    have h2 : Real.sigmoid z * (1 - Real.sigmoid z) / Real.sigmoid z = 1 - Real.sigmoid z :=
      mul_div_cancel_left₀ _ (Real.sigmoid_pos z).ne'
    rwa [h2] at h1
  have hneg : HasDerivAt (fun y : ℝ ↦ Real.log (Real.sigmoid (-y))) (-Real.sigmoid z) z := by
    have hcomp : HasDerivAt (fun y : ℝ ↦ Real.sigmoid (-y))
        (Real.sigmoid (-z) * (1 - Real.sigmoid (-z)) * -1) z :=
      (Real.hasDerivAt_sigmoid (-z)).comp z (hasDerivAt_neg z)
    have h1 := hcomp.log (Real.sigmoid_pos (-z)).ne'
    have h2 :
        Real.sigmoid (-z) * (1 - Real.sigmoid (-z)) * -1 / Real.sigmoid (-z) =
          -Real.sigmoid z := by
      have hne : Real.sigmoid (-z) ≠ 0 := (Real.sigmoid_pos (-z)).ne'
      field_simp [hne]
      rw [Real.sigmoid_neg z]
      ring
    rwa [h2] at h1
  have hsum : HasDerivAt
      (fun y : ℝ ↦
        F_ts * Real.log (Real.sigmoid y) + k * f_m_t * P_ns * Real.log (Real.sigmoid (-y)))
      (F_ts * (1 - Real.sigmoid z) + k * f_m_t * P_ns * (-Real.sigmoid z)) z :=
    (hpos.const_mul F_ts).add (hneg.const_mul (k * f_m_t * P_ns))
  have hfun :
      (fun y : ℝ ↦
        F_ts * Real.log (Real.sigmoid y) + k * f_m_t * P_ns * Real.log (Real.sigmoid (-y))) =
      sgnsPairObj F_ts f_m_t P_ns k := by
    funext y
    exact (sgnsPairObj_def F_ts f_m_t P_ns k y).symm
  rw [hfun] at hsum
  convert hsum using 1
  ring

/-- Stationary-point characterization for `sgnsPairObj`: under `F_{t,s} > 0`, `k > 0`, `f^m_t > 0`,
`f^m > 0`, and `P_{ns} = (f^m_s)^α / M_f^{m,α}`, the derivative of `sgnsPairObj` vanishes if and
only if `z = log ((F_{t,s} / f^m_t) * (M_f^{m,α} / (f^m_s)^α)) - log k`. -/
theorem sgnsPairObj_critical_point_iff {V : Type*} [Fintype V] [Nonempty V]
    {F_ts f_m_t P_ns k z α : ℝ} {f_m : V → ℝ} {s : V}
    (hF : 0 < F_ts) (hk : 0 < k) (hft : 0 < f_m_t) (hf : ∀ w : V, 0 < f_m w)
    (hP : P_ns = f_m s ^ α / powerNormalizer f_m α) :
    F_ts * (1 - Real.sigmoid z) - k * f_m_t * P_ns * Real.sigmoid z = 0 ↔
      z = Real.log ((F_ts / f_m_t) * (powerNormalizer f_m α / f_m s ^ α)) - Real.log k := by
  have hM : 0 < powerNormalizer f_m α := powerNormalizer_pos hf α
  have hfsα : 0 < f_m s ^ α := Real.rpow_pos_of_pos (hf s) α
  have hPpos : 0 < P_ns := by
    rw [hP]
    exact div_pos hfsα hM
  set B : ℝ := k * f_m_t * P_ns
  have hB : 0 < B := by positivity
  have hAB : 0 < F_ts + B := by positivity
  have hexp_pos : 0 < 1 + Real.exp (-z) := by positivity
  have hstep1 :
      F_ts * (1 - Real.sigmoid z) - B * Real.sigmoid z = 0 ↔ Real.exp (-z) = B / F_ts := by
    rw [Real.sigmoid_def]
    constructor
    · intro h
      have hmul :
          (F_ts * (1 - (1 + Real.exp (-z))⁻¹) - B * (1 + Real.exp (-z))⁻¹) *
            (1 + Real.exp (-z)) = 0 := by
        rw [h, zero_mul]
      field_simp [hexp_pos.ne'] at hmul
      have heq : F_ts * Real.exp (-z) = B := by linarith
      exact (eq_div_iff hF.ne').mpr (by linarith)
    · intro h
      have heq : Real.exp (-z) * F_ts = B := (eq_div_iff hF.ne').mp h
      field_simp [hexp_pos.ne']
      linarith
  have hstep2 : Real.exp (-z) = B / F_ts ↔ z = Real.log (F_ts / B) := by
    constructor
    · intro h
      have hlog : -z = Real.log (B / F_ts) := by
        rw [← Real.log_exp (-z), h]
      rw [Real.log_div hB.ne' hF.ne'] at hlog
      rw [Real.log_div hF.ne' hB.ne']
      linarith
    · intro h
      have hneg : -z = Real.log (B / F_ts) := by
        rw [h, Real.log_div hF.ne' hB.ne', Real.log_div hB.ne' hF.ne']
        ring
      rw [hneg, Real.exp_log (div_pos hB hF)]
  have hratio :
      F_ts / B = ((F_ts / f_m_t) * (powerNormalizer f_m α / f_m s ^ α)) / k := by
    dsimp only [B]
    rw [hP]
    field_simp [hk.ne', hft.ne', hM.ne', hfsα.ne']
  have hnum : 0 < (F_ts / f_m_t) * (powerNormalizer f_m α / f_m s ^ α) := by positivity
  rw [hstep1, hstep2, hratio, Real.log_div hnum.ne' hk.ne']

end SGNSObjective

section SGNSFrequencyRatios

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convergence equation stated in Appendix C (`acl_latex.tex:341-345`) of Williams and
Heidenreich: `⟨u_t, v_s⟩ = -log ((F_{t,s} / f^m_t) * (M_f^{m,α} / (f^m_s)^α)) + log k`. -/
def IsPaperSGNSConvergent (F : V → V → ℝ) (f_m : V → ℝ) (u v : V → E) (α k : ℝ) : Prop :=
  ∀ t s : V,
    inner ℝ (u t) (v s) =
      -Real.log ((F t s / f_m t) * (powerNormalizer f_m α / f_m s ^ α)) + Real.log k

/-- Definitional unfolding of `IsPaperSGNSConvergent`. -/
lemma isPaperSGNSConvergent_def (F : V → V → ℝ) (f_m : V → ℝ) (u v : V → E) (α k : ℝ) :
    IsPaperSGNSConvergent F f_m u v α k =
      ∀ t s : V,
        inner ℝ (u t) (v s) =
          -Real.log ((F t s / f_m t) * (powerNormalizer f_m α / f_m s ^ α)) + Real.log k := by
  rw [IsPaperSGNSConvergent]

/-- Characterization of `IsPaperSGNSConvergent`. -/
@[simp]
lemma isPaperSGNSConvergent_iff (F : V → V → ℝ) (f_m : V → ℝ) (u v : V → E) (α k : ℝ) :
    IsPaperSGNSConvergent F f_m u v α k ↔
      ∀ t s : V,
        inner ℝ (u t) (v s) =
          -Real.log ((F t s / f_m t) * (powerNormalizer f_m α / f_m s ^ α)) + Real.log k :=
  Iff.rfl

/-- Exact stationary-point convergence equation of `sgnsPairObj`:
`⟨u_t, v_s⟩ = log ((F_{t,s} / f^m_t) * (M_f^{m,α} / (f^m_s)^α)) - log k`. -/
def IsTrueSGNSConvergent (F : V → V → ℝ) (f_m : V → ℝ) (u v : V → E) (α k : ℝ) : Prop :=
  ∀ t s : V,
    inner ℝ (u t) (v s) =
      Real.log ((F t s / f_m t) * (powerNormalizer f_m α / f_m s ^ α)) - Real.log k

/-- Definitional unfolding of `IsTrueSGNSConvergent`. -/
lemma isTrueSGNSConvergent_def (F : V → V → ℝ) (f_m : V → ℝ) (u v : V → E) (α k : ℝ) :
    IsTrueSGNSConvergent F f_m u v α k =
      ∀ t s : V,
        inner ℝ (u t) (v s) =
          Real.log ((F t s / f_m t) * (powerNormalizer f_m α / f_m s ^ α)) - Real.log k := by
  rw [IsTrueSGNSConvergent]

/-- Characterization of `IsTrueSGNSConvergent`. -/
@[simp]
lemma isTrueSGNSConvergent_iff (F : V → V → ℝ) (f_m : V → ℝ) (u v : V → E) (α k : ℝ) :
    IsTrueSGNSConvergent F f_m u v α k ↔
      ∀ t s : V,
        inner ℝ (u t) (v s) =
          Real.log ((F t s / f_m t) * (powerNormalizer f_m α / f_m s ^ α)) - Real.log k :=
  Iff.rfl

private lemma log_sgns_ifm_term {m : ℕ} (hm : 0 < m) {f_m : V → ℝ}
    (hf : ∀ x : V, 0 < f_m x) (α : ℝ) (x y : V) :
    Real.log ((ifmMatrix m f_m x y / f_m x) * (powerNormalizer f_m α / f_m y ^ α)) =
      Real.log (2 * (m : ℝ) * powerNormalizer f_m α / totalTokens f_m) +
        (1 - α) * Real.log (f_m y) := by
  have hM : 0 < totalTokens f_m := @totalTokens_pos V _ ⟨x⟩ f_m hf
  have hMα : 0 < powerNormalizer f_m α := @powerNormalizer_pos V _ ⟨x⟩ f_m hf α
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfx : 0 < f_m x := hf x
  have hfy : 0 < f_m y := hf y
  have hfyα : 0 < f_m y ^ α := Real.rpow_pos_of_pos hfy α
  have hfy1α : 0 < f_m y ^ (1 - α) := Real.rpow_pos_of_pos hfy (1 - α)
  have hC : 0 < 2 * (m : ℝ) * powerNormalizer f_m α / totalTokens f_m := by positivity
  have hdecomp :
      (ifmMatrix m f_m x y / f_m x) * (powerNormalizer f_m α / f_m y ^ α) =
        (2 * (m : ℝ) * powerNormalizer f_m α / totalTokens f_m) * f_m y ^ (1 - α) := by
    rw [ifmMatrix_def, Real.rpow_sub hfy 1 α, Real.rpow_one]
    field_simp [hM.ne', hfx.ne', hfyα.ne']
  rw [hdecomp, Real.log_mul hC.ne' hfy1α.ne', Real.log_rpow hfy]

/-- Theorem (Section 4.2.5 and Appendix C of Williams and Heidenreich): under the Appendix C
SGNS convergence condition on the IFM `ifmMatrix m f_m`, `V`-vector differences acting on any
`u_w` satisfy the `(1 - α)`-scaled frequency-ratios property
`⟨u_w, v_t - v_s⟩ = (1 - α) log (f^m_s / f^m_t)`. -/
theorem sgns_paper_ifm_right_frp {m : ℕ} (hm : 0 < m) {f_m : V → ℝ}
    (hf : ∀ x : V, 0 < f_m x) {u v : V → E} (α k : ℝ)
    (hconv : IsPaperSGNSConvergent (ifmMatrix m f_m) f_m u v α k) (w t s : V) :
    inner ℝ (u w) (v t - v s) = (1 - α) * Real.log (f_m s / f_m t) := by
  have hwt := hconv w t
  have hws := hconv w s
  rw [log_sgns_ifm_term hm hf α w t] at hwt
  rw [log_sgns_ifm_term hm hf α w s] at hws
  rw [inner_sub_right, hwt, hws, Real.log_div (hf s).ne' (hf t).ne']
  ring

/-- Appendix C (`acl_latex.tex:358-360`): under the Appendix C SGNS convergence condition on the
IFM, left-hand `U`-vector differences acting on any `v_w` vanish identically:
`⟨u_t - u_s, v_w⟩ = 0`. -/
theorem sgns_paper_ifm_left_zero {m : ℕ} (hm : 0 < m) {f_m : V → ℝ}
    (hf : ∀ x : V, 0 < f_m x) {u v : V → E} (α k : ℝ)
    (hconv : IsPaperSGNSConvergent (ifmMatrix m f_m) f_m u v α k) (t s w : V) :
    inner ℝ (u t - u s) (v w) = 0 := by
  have htw := hconv t w
  have hsw := hconv s w
  rw [log_sgns_ifm_term hm hf α t w] at htw
  rw [log_sgns_ifm_term hm hf α s w] at hsw
  rw [inner_sub_left, htw, hsw, sub_self]

/-- At `α = 1`, the right-hand SGNS frequency-ratios property vanishes:
`⟨u_w, v_t - v_s⟩ = 0`. -/
theorem sgns_paper_alpha_one_vanishes {m : ℕ} (hm : 0 < m) {f_m : V → ℝ}
    (hf : ∀ x : V, 0 < f_m x) {u v : V → E} (k : ℝ)
    (hconv : IsPaperSGNSConvergent (ifmMatrix m f_m) f_m u v 1 k) (w t s : V) :
    inner ℝ (u w) (v t - v s) = 0 := by
  rw [sgns_paper_ifm_right_frp hm hf 1 k hconv w t s]
  ring

/-- Under the exact stationary-point SGNS convergence condition (`IsTrueSGNSConvergent`) on the
IFM `ifmMatrix m f_m`, right-hand `V`-vector differences satisfy
`⟨u_w, v_t - v_s⟩ = (1 - α) log (f^m_t / f^m_s)` and left-hand `U`-vector differences vanish:
`⟨u_t - u_s, v_w⟩ = 0`. -/
theorem sgns_true_ifm_right_frp {m : ℕ} (hm : 0 < m) {f_m : V → ℝ}
    (hf : ∀ x : V, 0 < f_m x) {u v : V → E} (α k : ℝ)
    (hconv : IsTrueSGNSConvergent (ifmMatrix m f_m) f_m u v α k) (w t s : V) :
    inner ℝ (u w) (v t - v s) = (1 - α) * Real.log (f_m t / f_m s) ∧
      inner ℝ (u t - u s) (v w) = 0 := by
  have hwt := hconv w t
  have hws := hconv w s
  have htw := hconv t w
  have hsw := hconv s w
  rw [log_sgns_ifm_term hm hf α w t] at hwt
  rw [log_sgns_ifm_term hm hf α w s] at hws
  rw [log_sgns_ifm_term hm hf α t w] at htw
  rw [log_sgns_ifm_term hm hf α s w] at hsw
  refine ⟨?_, ?_⟩
  · rw [inner_sub_right, hwt, hws, Real.log_div (hf t).ne' (hf s).ne']
    ring
  · rw [inner_sub_left, htw, hsw, sub_self]

end SGNSFrequencyRatios

section RealizabilityWitnesses

private noncomputable def basisVec0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private noncomputable def basisVec1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

private lemma inner_basisVec0 (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ basisVec0 y = y 0 := by
  simp [basisVec0, PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_basisVec1 (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ basisVec1 y = y 1 := by
  simp [basisVec1, PiLp.inner_apply, Fin.sum_univ_two]

private lemma basisVec0_ne_basisVec1 : basisVec0 ≠ basisVec1 := by
  intro h
  have h0 : basisVec0 0 = basisVec1 0 := congrArg (fun x ↦ x 0) h
  simp [basisVec0, basisVec1] at h0

/-- Non-degenerate realizability witness on `EuclideanSpace ℝ (Fin 2)` with `α = 3 / 4` and
negative sampling rate `k = 5`: for the 2-word vocabulary with frequencies `(2, 1)` and window
`m = 1`, there exist distinct word vectors `u, v : Fin 2 → EuclideanSpace ℝ (Fin 2)` satisfying
`IsTrueSGNSConvergent` and realizing an exact stationary point of `sgnsPairObj` for every
word-context pair `(t, s)`. -/
theorem exists_sgns_ifm_model :
    ∃ (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      u 0 ≠ u 1 ∧ v 0 ≠ v 1 ∧
      IsTrueSGNSConvergent (ifmMatrix 1 (![2, 1] : Fin 2 → ℝ))
        (![2, 1] : Fin 2 → ℝ) u v (3 / 4) 5 ∧
      ∀ t s : Fin 2,
        ifmMatrix 1 (![2, 1] : Fin 2 → ℝ) t s * (1 - Real.sigmoid (inner ℝ (u t) (v s))) -
          5 * (![2, 1] : Fin 2 → ℝ) t *
            ((![2, 1] : Fin 2 → ℝ) s ^ (3 / 4 : ℝ) /
              powerNormalizer (![2, 1] : Fin 2 → ℝ) (3 / 4)) *
            Real.sigmoid (inner ℝ (u t) (v s)) = 0 := by
  let f : Fin 2 → ℝ := ![2, 1]
  let F : Fin 2 → Fin 2 → ℝ := ifmMatrix 1 f
  let z : Fin 2 → Fin 2 → ℝ := fun t s ↦
    Real.log ((F t s / f t) * (powerNormalizer f (3 / 4) / f s ^ (3 / 4 : ℝ))) - Real.log 5
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![basisVec0, basisVec1]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![z 0 0, z 1 0], WithLp.toLp 2 ![z 0 1, z 1 1]]
  have hf : ∀ x : Fin 2, 0 < f x := by
    intro x
    fin_cases x <;> norm_num [f]
  have hconv : IsTrueSGNSConvergent F f u v (3 / 4) 5 := by
    intro t s
    fin_cases t <;> fin_cases s <;>
      simp [u, v, inner_basisVec0, inner_basisVec1, z]
  refine ⟨u, v, basisVec0_ne_basisVec1, ?_, hconv, ?_⟩
  · intro hv
    have hdiff0 : inner ℝ (u 0) (v 0 - v 1) = 0 := by
      rw [hv, sub_self, inner_zero_right]
    have hfrp := (sgns_true_ifm_right_frp (by norm_num : 0 < 1) hf (3 / 4) 5 hconv 0 0 1).1
    rw [hdiff0] at hfrp
    have hf01 : f 0 / f 1 = 2 := by
      simp [f]
    rw [hf01] at hfrp
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  · intro t s
    exact (sgnsPairObj_critical_point_iff
      (ifmMatrix_pos (by norm_num : 0 < 1) hf t s)
      (by norm_num : (0 : ℝ) < 5) (hf t) hf rfl).mpr (hconv t s)

/-- Non-degenerate realizability witness on `EuclideanSpace ℝ (Fin 2)` with `α = 3 / 4` and
`k = 5` for the printed Appendix C convergence relation `IsPaperSGNSConvergent`. -/
theorem exists_paper_sgns_ifm_model :
    ∃ (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      u 0 ≠ u 1 ∧ v 0 ≠ v 1 ∧
      IsPaperSGNSConvergent (ifmMatrix 1 (![2, 1] : Fin 2 → ℝ))
        (![2, 1] : Fin 2 → ℝ) u v (3 / 4) 5 := by
  rcases exists_sgns_ifm_model with ⟨u, v, hu, hv, hconv, _⟩
  refine ⟨u, fun s ↦ -v s, hu, ?_, ?_⟩
  · intro hneg
    apply hv
    have h0 := congrArg Neg.neg hneg
    simpa only [neg_neg] using h0
  · intro t s
    rw [inner_neg_right, hconv t s]
    ring

end RealizabilityWitnesses

end Papers.arxiv_2205_00148

end
