module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Zachary Stevens,
   "Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations",
   arXiv:2206.02905, https://arxiv.org/abs/2206.02905. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02905.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Nonstandard Time-to-Event QoI and Error Representation (`arXiv:2206.02905`)

This module formalizes the attainment and multi-occurrence properties of the nonstandard
time-to-event quantity of interest (`\S 2.2.1`) and the adjoint-based error representation
(`Theorem 3.3`, `\S 3.2.2`, and `\S 5`) in Jehanzeb Chaudhry and Zachary Stevens,
*Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations* (`arXiv:2206.02905`),
verified under standard Lean axioms.

## Main declarations

- Attainment and multi-occurrence stepping for `odeFirstEventTimeAfter` / `odeNonstandardQoI`:
  `Papers.arxiv_2206_02905.isAttainedFirstEventTimeAfter_of_continuousOn`,
  `Papers.arxiv_2206_02905.odeNonstandardQoI_mem_Ioc_and_eq_threshold`,
  `Papers.arxiv_2206_02905.odeFirstEventTimeAfter_eq_second_occurrence`.
- Exact temporal and spatial first-order Taylor remainders, quadratic remainder bounds, and the
  gradient-adjoint identity:
  `Papers.arxiv_2206_02905.nsqoiTimeRemainder`,
  `Papers.arxiv_2206_02905.nsqoiStateRemainder`,
  `Papers.arxiv_2206_02905.fderiv_inner_psi_eq_inner_adjoint`,
  `Papers.arxiv_2206_02905.abs_nsqoiTimeRemainder_le`,
  `Papers.arxiv_2206_02905.abs_nsqoiStateRemainder_le`.
- Nonstandard QoI error representation (`Theorem 3.3`), leading-order error estimate, temporal
  error decomposition, linear-ODE specialization, and genuine-carrier sign counterexamples:
  `Papers.arxiv_2206_02905.nsqoiDenominator`,
  `Papers.arxiv_2206_02905.nsqoiUnrepairedDenominator`,
  `Papers.arxiv_2206_02905.nsqoiNonlinearPaperDenominator`,
  `Papers.arxiv_2206_02905.nsqoiLeadingErrorEstimate`,
  `Papers.arxiv_2206_02905.nsqoi_threshold_residual_identity`,
  `Papers.arxiv_2206_02905.nsqoi_error_representation`,
  `Papers.arxiv_2206_02905.nsqoi_linear_ode_denominator_eq`,
  `Papers.arxiv_2206_02905.nsqoi_leading_estimate_error_eq`,
  `Papers.arxiv_2206_02905.nsqoi_leading_estimate_decomp`,
  `Papers.arxiv_2206_02905.nsqoi_unrepaired_sign_counterexample`,
  `Papers.arxiv_2206_02905.nsqoi_nonlinear_denominator_discrepancy`.

## Source correspondence

- `main.tex` (`arXiv:2206.02905`), Section 2.2.1 (`main.tex:181-193`):
  `isAttainedFirstEventTimeAfter_of_continuousOn`,
  `odeNonstandardQoI_mem_Ioc_and_eq_threshold`, `odeFirstEventTimeAfter_eq_second_occurrence`.
- `main.tex:328-350` (`Theorem 3.3`), `main.tex:738-740` (Section 5.2), and
  `main.tex:892-895` (`\label{eq:nsqoi_ode}`, Section 5.3):
  `nsqoiTimeRemainder`, `nsqoiStateRemainder`, `fderiv_inner_psi_eq_inner_adjoint`,
  `abs_nsqoiTimeRemainder_le`, `abs_nsqoiStateRemainder_le`, `nsqoi_error_representation`,
  `nsqoi_linear_ode_denominator_eq`, `nsqoi_leading_estimate_error_eq`,
  `nsqoi_leading_estimate_decomp`, `nsqoi_unrepaired_sign_counterexample`,
  `nsqoi_nonlinear_denominator_discrepancy`.

## Formalization notes

See `Papers/arxiv_2206_02905/README.md` (`## Formalization Notes`) for documented statement
discrepancies and machine-checked counterexamples for `\eqref{eq:err_rep_NS}` (`main.tex:331`)
and `\eqref{eq:nsqoi_ode}` (`main.tex:894`).
-/

public section

namespace Papers.arxiv_2206_02905

open MeasureTheory Finset Set Filter
open scoped RealInnerProductSpace Topology ContDiff

/-! ### 1. Attainment and Multi-Occurrence Properties of `odeFirstEventTimeAfter` -/

section Attainment

/-- If `u` is continuous on `[tHat, T]`, the event set `{t ∈ (tHat, T] | ⟪u(t), ψ⟫ = R}` is
nonempty, and `tHat < sInf {t ∈ (tHat, T] | ⟪u(t), ψ⟫ = R}` (which holds automatically whenever
`⟪u(tHat), ψ⟫ ≠ R`), then `odeNonstandardQoI ψ R T tHat u` attains the minimum in `(tHat, T]`. -/
theorem isAttainedFirstEventTimeAfter_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : E} {R T tHat : ℝ} {u : ℝ → E}
    (hu : ContinuousOn u (Icc tHat T))
    (hne : (odeEventTimesAfter ψ R T u tHat).Nonempty)
    (hgt : tHat < sInf (odeEventTimesAfter ψ R T u tHat)) :
    IsAttainedFirstEventTimeAfter ψ R T tHat u (odeNonstandardQoI ψ R T tHat u) := by
  let S := odeEventTimesAfter ψ R T u tHat
  let K : Set ℝ := {t ∈ Icc tHat T | ⟪u t, ψ⟫ = R}
  have hSK : S ⊆ K := by
    intro t ht
    rw [mem_odeEventTimesAfter_iff] at ht
    exact ⟨Ioc_subset_Icc_self ht.1, ht.2⟩
  have hK_closed : IsClosed K := by
    have hcont : ContinuousOn (fun t ↦ ⟪u t, ψ⟫) (Icc tHat T) := hu.inner continuousOn_const
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_bdd : BddBelow S := by
    refine ⟨tHat, fun t ht ↦ ?_⟩
    rw [mem_odeEventTimesAfter_iff] at ht
    exact ht.1.1.le
  have hmem_clos : sInf S ∈ closure S := csInf_mem_closure hne hS_bdd
  have hmem_K : sInf S ∈ K := hK_closed.closure_subset_iff.mpr hSK hmem_clos
  rw [odeNonstandardQoI_apply, isAttainedFirstEventTimeAfter_iff]
  refine ⟨⟨⟨hgt, hmem_K.1.2⟩, hmem_K.2⟩, fun t ht hR ↦ csInf_le hS_bdd ?_⟩
  rw [mem_odeEventTimesAfter_iff]
  exact ⟨ht, hR⟩

/-- Under the attainment hypotheses of `isAttainedFirstEventTimeAfter_of_continuousOn`, the
nonstandard QoI `tStar = odeNonstandardQoI ψ R T tHat u` lies in `(tHat, T]` and satisfies
`⟪u(tStar), ψ⟫ = R`. -/
theorem odeNonstandardQoI_mem_Ioc_and_eq_threshold {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : E} {R T tHat : ℝ} {u : ℝ → E}
    (hu : ContinuousOn u (Icc tHat T))
    (hne : (odeEventTimesAfter ψ R T u tHat).Nonempty)
    (hgt : tHat < sInf (odeEventTimesAfter ψ R T u tHat)) :
    odeNonstandardQoI ψ R T tHat u ∈ Ioc tHat T ∧
      ⟪u (odeNonstandardQoI ψ R T tHat u), ψ⟫ = R := by
  have hatt := isAttainedFirstEventTimeAfter_of_continuousOn hu hne hgt
  rw [isAttainedFirstEventTimeAfter_iff] at hatt
  exact hatt.1

/-- Multi-occurrence stepping (`main.tex:189-191`): if `t₁ = H(u, 0)` is the first occurrence of
`⟪u(t), ψ⟫ = R` in `(0, T]` and `t₂ = H(u, t₁)` is the attained next occurrence in `(t₁, T]`,
then for any intermediate time `tHat` with `t₁ ≤ tHat < t₂`, `H(u, tHat) = t₂`. -/
theorem odeFirstEventTimeAfter_eq_second_occurrence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : E} {R T tHat : ℝ} {u : ℝ → E}
    (h₂ : IsAttainedFirstEventTimeAfter ψ R T (odeFirstEventTimeAfter ψ R T u 0) u
      (odeFirstEventTimeAfter ψ R T u (odeFirstEventTimeAfter ψ R T u 0)))
    (ht_lo : odeFirstEventTimeAfter ψ R T u 0 ≤ tHat)
    (ht_hi : tHat < odeFirstEventTimeAfter ψ R T u (odeFirstEventTimeAfter ψ R T u 0)) :
    odeFirstEventTimeAfter ψ R T u tHat =
      odeFirstEventTimeAfter ψ R T u (odeFirstEventTimeAfter ψ R T u 0) := by
  set t₁ := odeFirstEventTimeAfter ψ R T u 0
  set t₂ := odeFirstEventTimeAfter ψ R T u t₁
  rw [isAttainedFirstEventTimeAfter_iff] at h₂
  have hatt : IsAttainedFirstEventTimeAfter ψ R T tHat u t₂ := by
    rw [isAttainedFirstEventTimeAfter_iff]
    refine ⟨⟨⟨ht_hi, h₂.1.1.2⟩, h₂.1.2⟩, fun t ht hR ↦ ?_⟩
    exact h₂.2 t ⟨lt_of_le_of_lt ht_lo ht.1, ht.2⟩ hR
  have hqoi := odeNonstandardQoI_eq_of_isAttained hatt
  rw [odeNonstandardQoI_apply, ← odeFirstEventTimeAfter_apply] at hqoi
  exact hqoi

end Attainment

/-! ### 2. Exact Taylor Remainders, Gradient-Adjoint Identity, and Theorem 3.3 -/

section ErrorRepresentation

/-- Exact temporal first-order Taylor remainder
`R₁ = ⟪u(t_t), ψ⟫ - ⟪u(t_c), ψ⟫ - (t_t - t_c) * ⟪f(u(t_c), t_c), ψ⟫` of `t ↦ ⟪u(t), ψ⟫` at `t_c`
along an ODE trajectory solving `u'(t) = f(u(t), t)`. -/
def nsqoiTimeRemainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (f : E → ℝ → E) (u : ℝ → E) (t_c t_t : ℝ) : ℝ :=
  ⟪u t_t, ψ⟫ - ⟪u t_c, ψ⟫ - (t_t - t_c) * ⟪f (u t_c) t_c, ψ⟫

lemma nsqoiTimeRemainder_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (f : E → ℝ → E) (u : ℝ → E) :
    nsqoiTimeRemainder ψ f u =
      fun t_c t_t ↦ ⟪u t_t, ψ⟫ - ⟪u t_c, ψ⟫ - (t_t - t_c) * ⟪f (u t_c) t_c, ψ⟫ := by
  rfl

@[simp, grind =]
lemma nsqoiTimeRemainder_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (f : E → ℝ → E) (u : ℝ → E) (t_c t_t : ℝ) :
    nsqoiTimeRemainder ψ f u t_c t_t =
      ⟪u t_t, ψ⟫ - ⟪u t_c, ψ⟫ - (t_t - t_c) * ⟪f (u t_c) t_c, ψ⟫ := by
  rfl

/-- Exact spatial first-order Taylor remainder
`R₂ = ⟪f(u(t_c), t_c), ψ⟫ - ⟪f(U(t_c), t_c), ψ⟫ - D_z(⟪f(·, t_c), ψ⟫)(U(t_c))(u(t_c) - U(t_c))`
around `U(t_c)`. -/
noncomputable def nsqoiStateRemainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (f : E → ℝ → E) (u U : ℝ → E) (t_c : ℝ) : ℝ :=
  ⟪f (u t_c) t_c, ψ⟫ - ⟪f (U t_c) t_c, ψ⟫ -
    (fderiv ℝ (fun z ↦ ⟪f z t_c, ψ⟫) (U t_c)) (u t_c - U t_c)

lemma nsqoiStateRemainder_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (f : E → ℝ → E) (u U : ℝ → E) :
    nsqoiStateRemainder ψ f u U = fun t_c ↦
      ⟪f (u t_c) t_c, ψ⟫ - ⟪f (U t_c) t_c, ψ⟫ -
        (fderiv ℝ (fun z ↦ ⟪f z t_c, ψ⟫) (U t_c)) (u t_c - U t_c) := by
  rfl

@[simp, grind =]
lemma nsqoiStateRemainder_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E) (f : E → ℝ → E) (u U : ℝ → E) (t_c : ℝ) :
    nsqoiStateRemainder ψ f u U t_c =
      ⟪f (u t_c) t_c, ψ⟫ - ⟪f (U t_c) t_c, ψ⟫ -
        (fderiv ℝ (fun z ↦ ⟪f z t_c, ψ⟫) (U t_c)) (u t_c - U t_c) := by
  rfl

/-- Gradient-adjoint identity `D_z(⟪g(z), ψ⟫)(x₀)(e) = ⟪e, (D_z g(x₀))^* ψ⟫` in a real Hilbert
space. -/
theorem fderiv_inner_psi_eq_inner_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → E} {x₀ : E}
    (hg : DifferentiableAt ℝ g x₀) (ψ e : E) :
    fderiv ℝ (fun z ↦ ⟪g z, ψ⟫) x₀ e = ⟪e, (fderiv ℝ g x₀).adjoint ψ⟫ := by
  rw [(hg.hasFDerivAt.inner ℝ (hasFDerivAt_const ψ x₀)).fderiv]
  simp [ContinuousLinearMap.adjoint_inner_right]

/-- Quadratic bound `|R₁| ≤ (M_t / 2) * (t_t - t_c)^2` on the temporal Taylor remainder when
`g(t) = ⟪u(t), ψ⟫` is `C^2` along `uIcc t_c t_t` with `|g''(t)| ≤ M_t` and
`u'(t_c) = f(u(t_c), t_c)`. -/
theorem abs_nsqoiTimeRemainder_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E} {f : E → ℝ → E} {u : ℝ → E} {t_c t_t M_t : ℝ}
    (hderiv : HasDerivAt u (f (u t_c) t_c) t_c)
    (hsmooth : ∀ t ∈ uIcc t_c t_t, ContDiffAt ℝ 2 (fun s ↦ ⟪u s, ψ⟫) t)
    (hbound : ∀ t ∈ uIoo t_c t_t, |iteratedDeriv 2 (fun s ↦ ⟪u s, ψ⟫) t| ≤ M_t) :
    |nsqoiTimeRemainder ψ f u t_c t_t| ≤ (M_t / 2) * (t_t - t_c) ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ ⟪u s, ψ⟫
  have hg_deriv : HasDerivAt g ⟪f (u t_c) t_c, ψ⟫ t_c := by
    simpa [g] using hderiv.inner ℝ (hasDerivAt_const t_c ψ)
  have htaylor : taylorWithinEval g 1 univ t_c t_t =
      ⟪u t_c, ψ⟫ + (t_t - t_c) * ⟪f (u t_c) t_c, ψ⟫ := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, smul_eq_mul,
      hg_deriv.deriv, g]
    ring
  have hrem : g t_t - taylorWithinEval g 1 univ t_c t_t = nsqoiTimeRemainder ψ f u t_c t_t := by
    rw [htaylor, nsqoiTimeRemainder_apply]
    dsimp [g]
    ring
  have hle := TauCeti.abs_sub_taylorWithinEval_le (n := 1) (x₀ := t_c) (x := t_t) hsmooth hbound
  rw [hrem] at hle
  refine hle.trans_eq ?_
  simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, sq_abs]
  ring

/-- Quadratic bound `|R₂| ≤ (M_u / 2) * ‖u(t_c) - U(t_c)‖^2` on the spatial Taylor remainder when
`φ(z) = ⟪f(z, t_c), ψ⟫` is `C^2` along the segment from `U(t_c)` to `u(t_c)` with second Fréchet
derivative norm `‖D_z^2 φ(z)‖ ≤ M_u`. -/
theorem abs_nsqoiStateRemainder_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E} {f : E → ℝ → E} {u U : ℝ → E} {t_c M_u : ℝ}
    (hsmooth : ∀ s ∈ uIcc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (fun z ↦ ⟪f z t_c, ψ⟫) (U t_c + s • (u t_c - U t_c)))
    (hbound : ∀ s ∈ uIoo (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ ⟪f z t_c, ψ⟫)) (U t_c + s • (u t_c - U t_c))‖ ≤ M_u) :
    |nsqoiStateRemainder ψ f u U t_c| ≤ (M_u / 2) * ‖u t_c - U t_c‖ ^ 2 := by
  let d : E := u t_c - U t_c
  let φ : E → ℝ := fun z ↦ ⟪f z t_c, ψ⟫
  let seg : ℝ → E := fun s ↦ U t_c + s • d
  let γ : ℝ → ℝ := fun s ↦ φ (seg s)
  have hseg_smooth : ContDiff ℝ 2 seg :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hseg_deriv : ∀ s : ℝ, HasDerivAt seg d s := by
    intro s
    simpa [seg] using ((hasDerivAt_id s).smul_const d).const_add (U t_c)
  have hγ_smooth : ∀ s ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ 2 γ s := by
    intro s hs
    exact (hsmooth s hs).comp s hseg_smooth.contDiffAt
  have hγ_deriv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt γ (fderiv ℝ φ (seg s) d) s := by
    intro s hs
    have hφd : DifferentiableAt ℝ φ (seg s) := (hsmooth s hs).differentiableAt (by norm_num)
    exact hφd.hasFDerivAt.comp_hasDerivAt s (hseg_deriv s)
  have hγ'_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ fderiv ℝ φ (seg r) d) (fderiv ℝ (fderiv ℝ φ) (seg s) d d) s := by
    intro s hs
    have hφd2 : DifferentiableAt ℝ (fderiv ℝ φ) (seg s) :=
      ((hsmooth s hs).fderiv_right_succ (n := 1)).differentiableAt_one
    have h1 : HasDerivAt (fun r ↦ fderiv ℝ φ (seg r))
        (fderiv ℝ (fderiv ℝ φ) (seg s) d) s := by
      have hc := (hφd2.hasFDerivAt.comp s (hseg_deriv s).hasFDerivAt).hasDerivAt
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply] using hc
    simpa using h1.clm_apply (hasDerivAt_const s d)
  have hγ_bound : ∀ s ∈ uIoo (0 : ℝ) 1, |iteratedDeriv 2 γ s| ≤ M_u * ‖d‖ ^ 2 := by
    intro s hs
    have hs' : s ∈ uIcc (0 : ℝ) 1 := uIoo_subset_uIcc_self hs
    have hderiv_eq : deriv γ =ᶠ[𝓝 s] fun r ↦ fderiv ℝ φ (seg r) d := by
      have hnhds : uIoo (0 : ℝ) 1 ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
      filter_upwards [hnhds] with r hr
      exact (hγ_deriv r (uIoo_subset_uIcc_self hr)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq, (hγ'_deriv s hs').deriv,
      ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ φ) (seg s) d d‖
        ≤ ‖fderiv ℝ (fderiv ℝ φ) (seg s) d‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ d
      _ ≤ (‖fderiv ℝ (fderiv ℝ φ) (seg s)‖ * ‖d‖) * ‖d‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ d
      _ = ‖fderiv ℝ (fderiv ℝ φ) (seg s)‖ * ‖d‖ ^ 2 := by ring
      _ ≤ M_u * ‖d‖ ^ 2 := by
        gcongr
        exact hbound s hs
  have htaylor : taylorWithinEval γ 1 univ 0 1 =
      ⟪f (U t_c) t_c, ψ⟫ + (fderiv ℝ φ (U t_c)) d := by
    have h0 : HasDerivAt γ (fderiv ℝ φ (seg 0) d) 0 := hγ_deriv 0 left_mem_uIcc
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, smul_eq_mul,
      h0.deriv, γ, φ, seg, zero_smul, add_zero, sub_zero, mul_one]
    ring
  have hrem : γ 1 - taylorWithinEval γ 1 univ 0 1 = nsqoiStateRemainder ψ f u U t_c := by
    rw [htaylor, nsqoiStateRemainder_apply]
    dsimp only [γ, φ, seg, d]
    rw [one_smul, add_sub_cancel]
    ring
  have hle := TauCeti.abs_sub_taylorWithinEval_le (n := 1) (x₀ := 0) (x := 1) hγ_smooth hγ_bound
  rw [hrem] at hle
  refine hle.trans_eq ?_
  simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, sub_zero, abs_one, one_pow,
    mul_one, d]
  ring

/-- Repaired linearized NSQoI denominator
`𝒞 = -(⟪f(U(t_c), t_c), ψ⟫ + ⟪e_c, (D_u f(U(t_c), t_c))^* ψ⟫)` (`main.tex:331, 349, 739`). -/
noncomputable def nsqoiDenominator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E) (e_c : E) (t_c : ℝ) : ℝ :=
  -(⟪f (U t_c) t_c, ψ⟫ + ⟪e_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫)

lemma nsqoiDenominator_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E) (e_c : E) :
    nsqoiDenominator ψ f U e_c = fun t_c ↦
      -(⟪f (U t_c) t_c, ψ⟫ + ⟪e_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫) := by
  rfl

@[simp, grind =]
lemma nsqoiDenominator_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E) (e_c : E) (t_c : ℝ) :
    nsqoiDenominator ψ f U e_c t_c =
      -(⟪f (U t_c) t_c, ψ⟫ + ⟪e_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫) := by
  rfl

/-- Unrepaired denominator `⟪f(U(t_c), t_c), ψ⟫ + ⟪e_c, (D_u f(U(t_c), t_c))^* ψ⟫` printed in
`\eqref{eq:err_rep_NS}` (`main.tex:331`) and `\eqref{eq:NS_err_decomp}` (`main.tex:349`). -/
noncomputable def nsqoiUnrepairedDenominator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E)
    (e_c : E) (t_c : ℝ) : ℝ :=
  ⟪f (U t_c) t_c, ψ⟫ + ⟪e_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫

lemma nsqoiUnrepairedDenominator_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E) (e_c : E) :
    nsqoiUnrepairedDenominator ψ f U e_c = fun t_c ↦
      ⟪f (U t_c) t_c, ψ⟫ + ⟪e_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫ := by
  rfl

@[simp, grind =]
lemma nsqoiUnrepairedDenominator_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E) (e_c : E) (t_c : ℝ) :
    nsqoiUnrepairedDenominator ψ f U e_c t_c =
      ⟪f (U t_c) t_c, ψ⟫ + ⟪e_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫ := by
  rfl

/-- Denominator `⟪U(t_c), (D_u f(U(t_c), t_c))^* ψ⟫ - ⟪f(U(t_c), t_c), ψ⟫ +
⟪e_c, (D_u f(U(t_c), t_c))^* ψ⟫` printed in `\eqref{eq:nsqoi_ode}` (`main.tex:894`). -/
noncomputable def nsqoiNonlinearPaperDenominator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E)
    (e_c : E) (t_c : ℝ) : ℝ :=
  ⟪U t_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫ - ⟪f (U t_c) t_c, ψ⟫ +
    ⟪e_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫

lemma nsqoiNonlinearPaperDenominator_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E) (e_c : E) :
    nsqoiNonlinearPaperDenominator ψ f U e_c = fun t_c ↦
      ⟪U t_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫ - ⟪f (U t_c) t_c, ψ⟫ +
        ⟪e_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫ := by
  rfl

@[simp, grind =]
lemma nsqoiNonlinearPaperDenominator_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E)
    (e_c : E) (t_c : ℝ) :
    nsqoiNonlinearPaperDenominator ψ f U e_c t_c =
      ⟪U t_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫ - ⟪f (U t_c) t_c, ψ⟫ +
        ⟪e_c, (fderiv ℝ (fun z ↦ f z t_c) (U t_c)).adjoint ψ⟫ := by
  rfl

/-- Leading-order nonstandard QoI error estimate `⟪e_c, ψ⟫ / nsqoiDenominator ψ f U e_c t_c`
obtained by neglecting `R₁` and `R₂` (`\eqref{eq:approx1}`, `main.tex:339-342`). -/
noncomputable def nsqoiLeadingErrorEstimate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E)
    (e_c : E) (t_c : ℝ) : ℝ :=
  ⟪e_c, ψ⟫ / nsqoiDenominator ψ f U e_c t_c

lemma nsqoiLeadingErrorEstimate_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E) (e_c : E) :
    nsqoiLeadingErrorEstimate ψ f U e_c = fun t_c ↦
      ⟪e_c, ψ⟫ / nsqoiDenominator ψ f U e_c t_c := by
  rfl

@[simp, grind =]
lemma nsqoiLeadingErrorEstimate_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ψ : E) (f : E → ℝ → E) (U : ℝ → E) (e_c : E) (t_c : ℝ) :
    nsqoiLeadingErrorEstimate ψ f U e_c t_c =
      ⟪e_c, ψ⟫ / nsqoiDenominator ψ f U e_c t_c := by
  rfl

/-- Exact threshold-residual identity relating `t_t - t_c`, `e_c = u(t_c) - U(t_c)`, `R₁`, and `R₂`
whenever `⟪u(t_t), ψ⟫ = R = ⟪U(t_c), ψ⟫`. -/
theorem nsqoi_threshold_residual_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E} {R t_t t_c : ℝ} {f : E → ℝ → E}
    {u U : ℝ → E}
    (huR : ⟪u t_t, ψ⟫ = R) (hUR : ⟪U t_c, ψ⟫ = R)
    (hf : DifferentiableAt ℝ (fun z ↦ f z t_c) (U t_c)) :
    (t_t - t_c) *
        (nsqoiDenominator ψ f U (u t_c - U t_c) t_c - nsqoiStateRemainder ψ f u U t_c) =
      ⟪u t_c - U t_c, ψ⟫ + nsqoiTimeRemainder ψ f u t_c t_t := by
  have hgrad := fderiv_inner_psi_eq_inner_adjoint hf ψ (u t_c - U t_c)
  simp only [nsqoiDenominator_apply, nsqoiStateRemainder_apply, nsqoiTimeRemainder_apply, hgrad,
    inner_sub_left]
  linarith [huR, hUR]

/-- **Theorem 3.3 (`\label{thm:NS_error_rep}`, repaired `\eqref{eq:err_rep_NS}`,
`main.tex:328-334`)**: when `⟪u(t_t), ψ⟫ = R = ⟪U(t_c), ψ⟫` and the denominator `𝒞 - R₂` is
nonzero, `t_t - t_c = (⟪e_c, ψ⟫ + R₁) / (nsqoiDenominator ψ f U e_c t_c - R₂) =
-(⟪e_c, ψ⟫ + R₁) / (⟪f(U(t_c), t_c), ψ⟫ + ⟪e_c, (D_u f(U(t_c), t_c))^* ψ⟫ + R₂)`. -/
theorem nsqoi_error_representation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E} {R t_t t_c : ℝ} {f : E → ℝ → E}
    {u U : ℝ → E}
    (huR : ⟪u t_t, ψ⟫ = R) (hUR : ⟪U t_c, ψ⟫ = R)
    (hf : DifferentiableAt ℝ (fun z ↦ f z t_c) (U t_c))
    (hden : nsqoiDenominator ψ f U (u t_c - U t_c) t_c - nsqoiStateRemainder ψ f u U t_c ≠ 0) :
    t_t - t_c =
      (⟪u t_c - U t_c, ψ⟫ + nsqoiTimeRemainder ψ f u t_c t_t) /
        (nsqoiDenominator ψ f U (u t_c - U t_c) t_c - nsqoiStateRemainder ψ f u U t_c) := by
  rw [eq_div_iff hden]
  exact nsqoi_threshold_residual_identity huR hUR hf

/-- Linear-ODE reduction (`main.tex:738-740`): for `f(z, t) = f̃(t) - A z`, the repaired
denominator `nsqoiDenominator` equals `⟪U(t_c), A^* ψ⟫ - ⟪f̃(t_c), ψ⟫ + ⟪e_c, A^* ψ⟫`, matching
Section 5.2 verbatim. -/
theorem nsqoi_linear_ode_denominator_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ψ : E) (fTilde : ℝ → E) (A : E →L[ℝ] E)
    (U : ℝ → E) (e_c : E) (t_c : ℝ) :
    nsqoiDenominator ψ (fun z t ↦ fTilde t - A z) U e_c t_c =
      ⟪U t_c, A.adjoint ψ⟫ - ⟪fTilde t_c, ψ⟫ + ⟪e_c, A.adjoint ψ⟫ := by
  have hderiv : fderiv ℝ (fun z ↦ fTilde t_c - A z) (U t_c) = -A := by
    have h1 : HasFDerivAt (fun z ↦ fTilde t_c - A z) (-A) (U t_c) := by
      convert (hasFDerivAt_const (fTilde t_c) (U t_c)).sub A.hasFDerivAt using 1
      simp
    exact h1.fderiv
  rw [nsqoiDenominator_apply, hderiv, map_neg, neg_apply, inner_neg_right, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- Exact discrepancy between `t_t - t_c` and `nsqoiLeadingErrorEstimate ψ f U e_c t_c`
(`\eqref{eq:approx1}`, `main.tex:339-342`) in terms of `R₁` and `R₂`. -/
theorem nsqoi_leading_estimate_error_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E} {R t_t t_c : ℝ} {f : E → ℝ → E}
    {u U : ℝ → E}
    (huR : ⟪u t_t, ψ⟫ = R) (hUR : ⟪U t_c, ψ⟫ = R)
    (hf : DifferentiableAt ℝ (fun z ↦ f z t_c) (U t_c))
    (hD : nsqoiDenominator ψ f U (u t_c - U t_c) t_c ≠ 0)
    (hDR : nsqoiDenominator ψ f U (u t_c - U t_c) t_c - nsqoiStateRemainder ψ f u U t_c ≠ 0) :
    (t_t - t_c) - nsqoiLeadingErrorEstimate ψ f U (u t_c - U t_c) t_c =
      (nsqoiTimeRemainder ψ f u t_c t_t * nsqoiDenominator ψ f U (u t_c - U t_c) t_c +
          ⟪u t_c - U t_c, ψ⟫ * nsqoiStateRemainder ψ f u U t_c) /
        ((nsqoiDenominator ψ f U (u t_c - U t_c) t_c - nsqoiStateRemainder ψ f u U t_c) *
          nsqoiDenominator ψ f U (u t_c - U t_c) t_c) := by
  rw [nsqoi_error_representation huR hUR hf hDR, nsqoiLeadingErrorEstimate_apply,
    div_sub_div _ _ hDR hD]
  ring

/-- Temporal subinterval error decomposition of the leading-order NSQoI error estimate
(`\eqref{eq:NS_err_decomp}`, `main.tex:346-350`). -/
theorem nsqoi_leading_estimate_decomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ : E} {f : E → ℝ → E} {U U' φ₁ : ℝ → E}
    {e_c : E} {t_c : ℝ} {NStar : ℕ} {tGrid : ℕ → ℝ}
    (herr : ⟪e_c, ψ⟫ =
      ∑ i ∈ Finset.range NStar, odeIntervalErrorContribution f U U' φ₁ (tGrid i) (tGrid (i + 1))) :
    nsqoiLeadingErrorEstimate ψ f U e_c t_c =
      (nsqoiDenominator ψ f U e_c t_c)⁻¹ *
        ∑ i ∈ Finset.range NStar,
          odeIntervalErrorContribution f U U' φ₁ (tGrid i) (tGrid (i + 1)) := by
  rw [nsqoiLeadingErrorEstimate_apply, herr, div_eq_inv_mul]

end ErrorRepresentation

/-! ### 3. Genuine-Carrier Counterexamples for Sign Discrepancies -/

section Counterexamples

private noncomputable def unitVec1 : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

private lemma inner_unitVec1 : ⟪unitVec1, unitVec1⟫ = 1 := by
  simp [unitVec1]

private lemma norm_unitVec1 : ‖unitVec1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    inner_unitVec1]

private lemma inner_smul_unitVec1_right (a : ℝ) : ⟪a • unitVec1, unitVec1⟫ = a := by
  rw [inner_smul_left, inner_unitVec1]
  simp

private lemma norm_smul_unitVec1 (a : ℝ) : ‖a • unitVec1‖ = |a| := by
  rw [norm_smul, norm_unitVec1, Real.norm_eq_abs, mul_one]

private lemma isAttained_linear_unitVec1 {a : ℝ} (ha : 0 < a) (hT : 2 / a ≤ 5) :
    IsAttainedFirstEventTimeAfter unitVec1 2 5 0 (fun t ↦ (a * t) • unitVec1) (2 / a) := by
  rw [isAttainedFirstEventTimeAfter_iff]
  refine ⟨⟨⟨div_pos (by norm_num) ha, hT⟩, ?_⟩, fun t _ hR ↦ ?_⟩
  · rw [inner_smul_unitVec1_right]
    exact mul_div_cancel₀ 2 ha.ne'
  · rw [inner_smul_unitVec1_right] at hR
    rw [div_le_iff₀ ha]
    linarith

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` to the unedited sign in `\eqref{eq:err_rep_NS}`
(`main.tex:331`): for the unit-velocity ODE `u'(t) = e₁`, `u(0) = 0`, threshold `R = 2` on `[0, 5]`,
and the convergent family `U_δ(t) = (1 + δ) t e₁` (`δ > 0`), all hypotheses of Theorem 3.3 hold,
yet for any quadratic remainder functions `R₁(δ) = O((t_t - t_c(δ))^2)` and
`R₂(δ) = O(‖u(t_c(δ)) - U_δ(t_c(δ))‖^2)` there exists `δ > 0` where the unrepaired formula fails. -/
theorem nsqoi_unrepaired_sign_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (ψ u₀ : EuclideanSpace ℝ (Fin 1)) (R T tHat : ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 1)) (U : ℝ → ℝ → EuclideanSpace ℝ (Fin 1)),
      IsODEStrongSolutionOn f u₀ T u ∧
      (∀ δ > 0, U δ 0 = u₀) ∧
      IsAttainedFirstEventTimeAfter ψ R T tHat u 2 ∧
      (∀ δ > 0, IsAttainedFirstEventTimeAfter ψ R T tHat (U δ) (2 / (1 + δ))) ∧
      ∀ (R₁ R₂ : ℝ → ℝ),
        (∃ C₁ ≥ 0, ∀ δ > 0,
          |R₁ δ| ≤
            C₁ * (odeNonstandardQoI ψ R T tHat u - odeNonstandardQoI ψ R T tHat (U δ)) ^ 2) →
        (∃ C₂ ≥ 0, ∀ δ > 0,
          |R₂ δ| ≤ C₂ *
            ‖u (odeNonstandardQoI ψ R T tHat (U δ)) -
              U δ (odeNonstandardQoI ψ R T tHat (U δ))‖ ^ 2) →
        ∃ δ > 0,
          let t_t := odeNonstandardQoI ψ R T tHat u
          let t_c := odeNonstandardQoI ψ R T tHat (U δ)
          t_t - t_c ≠
            (⟪u t_c - U δ t_c, ψ⟫ + R₁ δ) /
              (nsqoiUnrepairedDenominator ψ f (U δ) (u t_c - U δ t_c) t_c + R₂ δ) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ unitVec1
  let ψ : EuclideanSpace ℝ (Fin 1) := unitVec1
  let u₀ : EuclideanSpace ℝ (Fin 1) := 0
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (1 * t) • unitVec1
  let U : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun δ t ↦ ((1 + δ) * t) • unitVec1
  have hatt_u : IsAttainedFirstEventTimeAfter ψ 2 5 0 u 2 := by
    simpa [u, ψ] using isAttained_linear_unitVec1 zero_lt_one (by norm_num)
  have hatt_U : ∀ δ > 0, IsAttainedFirstEventTimeAfter ψ 2 5 0 (U δ) (2 / (1 + δ)) := by
    intro δ hδ
    have h1δ : 0 < 1 + δ := by linarith
    refine isAttained_linear_unitVec1 h1δ ?_
    rw [div_le_iff₀ h1δ]
    linarith
  refine ⟨f, ψ, u₀, 2, 5, 0, u, U, ?_, ?_, hatt_u, hatt_U, ?_⟩
  · rw [isODEStrongSolutionOn_iff]
    refine ⟨by simp [u, u₀], fun t _ ↦ ?_⟩
    simpa [u, f] using (hasDerivAt_id t).smul_const unitVec1
  · intro δ _
    simp [U, u₀]
  · rintro R₁ R₂ ⟨C₁, hC₁, hR₁⟩ ⟨C₂, hC₂, hR₂⟩
    have htt : odeNonstandardQoI ψ 2 5 0 u = 2 := odeNonstandardQoI_eq_of_isAttained hatt_u
    let δ : ℝ := 1 / (4 * (C₁ + C₂) + 1)
    have hden_pos : 0 < 4 * (C₁ + C₂) + 1 := by linarith
    have hδ : 0 < δ := div_pos zero_lt_one hden_pos
    have h1δ : 0 < 1 + δ := by linarith
    have htc : odeNonstandardQoI ψ 2 5 0 (U δ) = 2 / (1 + δ) :=
      odeNonstandardQoI_eq_of_isAttained (hatt_U δ hδ)
    refine ⟨δ, hδ, ?_⟩
    dsimp only
    rw [htt, htc]
    let Δ : ℝ := 2 * δ / (1 + δ)
    have hΔ_pos : 0 < Δ := div_pos (by linarith) h1δ
    have hΔ_lt2 : Δ < 2 := by
      dsimp [Δ]
      rw [div_lt_iff₀ h1δ]
      linarith
    have hsub_t : 2 - 2 / (1 + δ) = Δ := by
      dsimp [Δ]
      field_simp [h1δ.ne']
      ring
    have herr_vec : u (2 / (1 + δ)) - U δ (2 / (1 + δ)) = (-Δ) • unitVec1 := by
      simp only [u, U, Δ, ← sub_smul]
      congr 1
      field_simp [h1δ.ne']
      ring
    have herr_inner : ⟪u (2 / (1 + δ)) - U δ (2 / (1 + δ)), ψ⟫ = -Δ := by
      rw [herr_vec]
      dsimp only [ψ]
      exact inner_smul_unitVec1_right (-Δ)
    have herr_norm : ‖u (2 / (1 + δ)) - U δ (2 / (1 + δ))‖ = Δ := by
      rw [herr_vec, norm_smul_unitVec1, abs_neg, abs_of_pos hΔ_pos]
    have hunrep :
        nsqoiUnrepairedDenominator ψ f (U δ) (u (2 / (1 + δ)) - U δ (2 / (1 + δ))) (2 / (1 + δ)) =
          1 := by
      rw [nsqoiUnrepairedDenominator_apply]
      have hf0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ unitVec1) (U δ (2 / (1 + δ))) = 0 :=
        fderiv_const_apply _
      dsimp only [f, ψ]
      rw [hf0, map_zero, zero_apply, inner_zero_right, add_zero, inner_unitVec1]
    rw [hsub_t, herr_inner, hunrep]
    have hR₁_b : |R₁ δ| ≤ C₁ * Δ ^ 2 := by
      have h := hR₁ δ hδ
      rw [htt, htc, hsub_t] at h
      exact h
    have hR₂_b : |R₂ δ| ≤ C₂ * Δ ^ 2 := by
      have h := hR₂ δ hδ
      rw [htc, herr_norm] at h
      exact h
    have hsmall : (C₁ + C₂) * Δ < 1 / 2 := by
      have hΔ_le : Δ ≤ 2 * δ := div_le_self (by linarith) (by linarith)
      calc (C₁ + C₂) * Δ
          ≤ (C₁ + C₂) * (2 * δ) := by gcongr
        _ = 2 * (C₁ + C₂) / (4 * (C₁ + C₂) + 1) := by dsimp [δ]; ring
        _ < 1 / 2 := by rw [div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
    have hR₂_lt1 : |R₂ δ| < 1 := by
      calc |R₂ δ|
          ≤ C₂ * Δ ^ 2 := hR₂_b
        _ ≤ ((C₁ + C₂) * Δ) * Δ := by nlinarith [sq_nonneg Δ]
        _ < (1 / 2) * 2 := by nlinarith [abs_nonneg (R₂ δ)]
        _ = 1 := by norm_num
    have hden1_pos : 0 < 1 + R₂ δ := by linarith [(abs_lt.mp hR₂_lt1).1]
    intro heq
    rw [eq_div_iff hden1_pos.ne'] at heq
    have hR₁_ub : R₁ δ ≤ C₁ * Δ ^ 2 := le_trans (le_abs_self _) hR₁_b
    have hR₂_lb : -(C₂ * Δ ^ 2) ≤ R₂ δ := by linarith [(abs_le.mp hR₂_b).1]
    have h1 : 2 * Δ ≤ (C₁ * Δ + C₂ * Δ ^ 2) * Δ := by nlinarith
    have h2 : C₁ * Δ + C₂ * Δ ^ 2 < 3 / 2 := by
      have hC₁Δ : C₁ * Δ ≤ (C₁ + C₂) * Δ := by nlinarith
      nlinarith
    nlinarith

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` to the nonlinear denominator printed in
`\eqref{eq:nsqoi_ode}` (`main.tex:894`): for the nonlinear autonomous ODE `u'(t) = (u₁^2 + 1) e₁`,
`ψ = e₁`, `U(t) = t e₁`, `e_c = 0`, and `t_c = 1`, the exact linearized denominator
`nsqoiDenominator` equals `-2`, whereas `nsqoiNonlinearPaperDenominator` vanishes (`0`). -/
theorem nsqoi_nonlinear_denominator_discrepancy :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (ψ : EuclideanSpace ℝ (Fin 1)) (U : ℝ → EuclideanSpace ℝ (Fin 1))
      (e_c : EuclideanSpace ℝ (Fin 1)) (t_c : ℝ),
      nsqoiDenominator ψ f U e_c t_c = -2 ∧
      nsqoiNonlinearPaperDenominator ψ f U e_c t_c = 0 ∧
      nsqoiNonlinearPaperDenominator ψ f U e_c t_c ≠ nsqoiDenominator ψ f U e_c t_c := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun z _ ↦ (⟪z, unitVec1⟫ ^ 2 + 1) • unitVec1
  let ψ : EuclideanSpace ℝ (Fin 1) := unitVec1
  let U : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • unitVec1
  let e_c : EuclideanSpace ℝ (Fin 1) := 0
  let t_c : ℝ := 1
  have hU1 : U t_c = unitVec1 := by simp [U, t_c]
  have hfU1 : f (U t_c) t_c = (2 : ℝ) • unitVec1 := by
    rw [hU1]
    dsimp only [f]
    rw [inner_unitVec1]
    norm_num
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((2 : ℝ) • innerSL ℝ unitVec1).smulRight unitVec1
  have hderiv : fderiv ℝ (fun z ↦ f z t_c) (U t_c) = L := by
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ⟪z, unitVec1⟫)
        (innerSL ℝ unitVec1) (U t_c) := by
      convert (innerSL ℝ unitVec1).hasFDerivAt using 1
      ext z
      simp [innerSL_apply_apply, real_inner_comm]
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ⟪z, unitVec1⟫ ^ 2 + 1)
        ((2 : ℝ) • innerSL ℝ unitVec1) (U t_c) := by
      have h := (hlin.pow 2).add_const (1 : ℝ)
      rw [hU1, inner_unitVec1] at h
      have h' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ⟪z, unitVec1⟫ ^ 2 + 1)
          ((2 : ℝ) • innerSL ℝ unitVec1) unitVec1 := by
        simpa using h
      exact hU1 ▸ h'
    exact (hsq.smul_const unitVec1).fderiv
  have hadj : L.adjoint ψ = (2 : ℝ) • unitVec1 := by
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    dsimp only [L, ψ]
    rw [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_smul_unitVec1_right, inner_smul_right, real_inner_comm]
  have hden : nsqoiDenominator ψ f U e_c t_c = -2 := by
    rw [nsqoiDenominator_apply, hfU1]
    dsimp only [e_c, ψ]
    rw [inner_zero_left, add_zero, inner_smul_unitVec1_right]
  have hpaper : nsqoiNonlinearPaperDenominator ψ f U e_c t_c = 0 := by
    rw [nsqoiNonlinearPaperDenominator_apply, hderiv, hadj, hfU1, hU1]
    dsimp only [e_c, ψ]
    rw [inner_zero_left, add_zero, inner_smul_unitVec1_right, inner_smul_right, inner_unitVec1]
    ring
  refine ⟨f, ψ, U, e_c, t_c, hden, hpaper, ?_⟩
  rw [hden, hpaper]
  norm_num

end Counterexamples

end Papers.arxiv_2206_02905
