module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Projective splitting
   with backward, half-forward and proximal-Newton steps", arXiv:2208.10680v2,
   https://arxiv.org/abs/2208.10680. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10680.ProximalNewtonSubproblem
public import Papers.arxiv_2208_10680.ScalingGaugeBisection

/-!
# Bracketing-Bisection Procedure and Constructive Execution Trace Realization

Finite termination of the initial-guess bracketing and geometric-mean bisection procedure
(Algorithm 3) for solving Problem A, together with unconditional constructive realization of full
projective splitting execution traces `AlgMainTrace` and `StepBounds` under standard Lean axioms:

1. **Initial-guess bracketing and geometric-mean bisection**: `algProcInitBracket`,
   `algProcCandidate`, `IsAlgProcHit`, `algProcStepSize`, and `algProcOutput`, proving finite
   termination and correctness of the output triple $(\rho, x, y)$ both when $m > 0$,
   $\hat{\delta} \ge 0$, $w \notin (A + B + C + D)(G z)$ (`algProc_terminates_of_notMem`) and when
   $\hat{\delta} > 0$ (`algProc_terminates_of_deltaHat_pos`).
2. **Constructive realization of projective splitting traces**: `defaultNonSmoothStep`,
   `algProcOutput_isAlgMainBlockStep`, `exists_algMainTrace`, `stepBounds_of_nonSmooth_eq`, and
   `exists_algMainTrace_with_stepBounds` (producing a trace `tr : AlgMainTrace P cfg` satisfying
   `StepBounds tr` from any initial pair $(z_0, w_0)$ without restricting $\hat{\rho} > 0$).

## Main declarations

* `IsScalingGauge.congr`, `algProcInitBracket`, `algProcInitBracket_def`,
  `algProcInitBracket_of_lt`, `algProcInitBracket_of_gt`, `algProcInitBracket_of_mem_Icc`,
  `algProcCandidate`, `algProcCandidate_zero`, `algProcCandidate_succ`, `IsAlgProcHit`,
  `isAlgProcHit_def`, `isAlgProcHit_iff`, `IsScalingGauge.exists_algProcHit`, `algProcStepSize`,
  `algProcStepSize_def`, `IsScalingGauge.algProcStepSize_spec`, `algProcStepSize_eq_of_mem_Icc`
* `algProcOutput`, `algProcOutput_def`, `isScalingGauge_algProcTestFun_of_notMem`,
  `isScalingGauge_algProcTestFun_of_deltaHat_pos`, `algProc_terminates_of_notMem`,
  `algProc_terminates_of_deltaHat_pos`
* `defaultNonSmoothStep`, `defaultNonSmoothStep_def`, `defaultNonSmoothStep_pos`,
  `algProcOutput_isAlgMainBlockStep`, `exists_algMainTrace`, `stepBounds_of_nonSmooth_eq`,
  `exists_algMainTrace_with_stepBounds`

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v2` (`main.tex`, Section 5):
* , , : `algProcInitBracket`,
  `algProcCandidate`, `IsAlgProcHit`, `IsScalingGauge.exists_algProcHit`, `algProcStepSize`,
  `algProcOutput`, `isScalingGauge_algProcTestFun_of_notMem`,
  `isScalingGauge_algProcTestFun_of_deltaHat_pos`, `algProc_terminates_of_notMem`,
  `algProc_terminates_of_deltaHat_pos`.
* , , :
  `defaultNonSmoothStep`, `algProcOutput_isAlgMainBlockStep`, `exists_algMainTrace`,
  `stepBounds_of_nonSmooth_eq`, `exists_algMainTrace_with_stepBounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10680

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Initial-Guess Bracketing, Geometric-Mean Bisection, and Termination -/

section BracketingLoop

/-- Congruence of `IsScalingGauge` for functions agreeing on $(0, \infty)$. -/
theorem IsScalingGauge.congr {f g : ℝ → ℝ} (hf : IsScalingGauge f)
    (heq : Set.EqOn f g (Set.Ioi 0)) : IsScalingGauge g := by
  rw [isScalingGauge_iff]
  refine ⟨hf.continuousOn.congr heq.symm, fun ρ hρ ↦ ?_, fun μ ρ hμ hμρ ↦ ?_⟩
  · rw [← heq hρ]
    exact hf.pos hρ
  · have hρ : 0 < ρ := hμ.trans hμρ
    rw [← heq hμ, ← heq hρ]
    exact hf.bounds hμ hμρ

/-- Initial bracket constructed from an arbitrary positive trial step size $\rho_0 > 0$:
$(\rho_0, \rho_0 \theta_{\mathrm{high}} / f(\rho_0))$ when $f(\rho_0) < \theta_{\mathrm{low}}$,
$(\rho_0 \theta_{\mathrm{low}} / f(\rho_0), \rho_0)$ when $f(\rho_0) > \theta_{\mathrm{high}}$,
and $(\rho_0, \rho_0)$ when $f(\rho_0) \in [\theta_{\mathrm{low}}, \theta_{\mathrm{high}}]$. -/
noncomputable def algProcInitBracket (f : ℝ → ℝ) (θLow θHigh ρ₀ : ℝ) : ℝ × ℝ := by
  classical
  exact if f ρ₀ < θLow then (ρ₀, ρ₀ * θHigh / f ρ₀)
    else if θHigh < f ρ₀ then (ρ₀ * θLow / f ρ₀, ρ₀)
    else (ρ₀, ρ₀)

/-- Definitional unfolding of `algProcInitBracket`. -/
theorem algProcInitBracket_def (f : ℝ → ℝ) (θLow θHigh ρ₀ : ℝ) :
    algProcInitBracket f θLow θHigh ρ₀ = by
      classical
      exact if f ρ₀ < θLow then (ρ₀, ρ₀ * θHigh / f ρ₀)
        else if θHigh < f ρ₀ then (ρ₀ * θLow / f ρ₀, ρ₀)
        else (ρ₀, ρ₀) :=
  rfl

/-- Evaluation of `algProcInitBracket` when $f(\rho_0) < \theta_{\mathrm{low}}$. -/
theorem algProcInitBracket_of_lt {f : ℝ → ℝ} {θLow θHigh ρ₀ : ℝ} (hlt : f ρ₀ < θLow) :
    algProcInitBracket f θLow θHigh ρ₀ = (ρ₀, ρ₀ * θHigh / f ρ₀) := by
  classical
  simp only [algProcInitBracket_def, hlt, ↓reduceIte]

/-- Evaluation of `algProcInitBracket` when $\theta_{\mathrm{low}} \le \theta_{\mathrm{high}}$ and
$\theta_{\mathrm{high}} < f(\rho_0)$. -/
theorem algProcInitBracket_of_gt {f : ℝ → ℝ} {θLow θHigh ρ₀ : ℝ}
    (hθ : θLow ≤ θHigh) (hgt : θHigh < f ρ₀) :
    algProcInitBracket f θLow θHigh ρ₀ = (ρ₀ * θLow / f ρ₀, ρ₀) := by
  classical
  have hnot_lt : ¬ f ρ₀ < θLow := by linarith
  simp only [algProcInitBracket_def, hnot_lt, hgt, ↓reduceIte]

/-- Evaluation of `algProcInitBracket` when $\theta_{\mathrm{low}} \le f(\rho_0) \le
\theta_{\mathrm{high}}$. -/
theorem algProcInitBracket_of_mem_Icc {f : ℝ → ℝ} {θLow θHigh ρ₀ : ℝ}
    (hLow : θLow ≤ f ρ₀) (hHigh : f ρ₀ ≤ θHigh) :
    algProcInitBracket f θLow θHigh ρ₀ = (ρ₀, ρ₀) := by
  classical
  have hnot_lt : ¬ f ρ₀ < θLow := not_lt.mpr hLow
  have hnot_gt : ¬ θHigh < f ρ₀ := not_lt.mpr hHigh
  simp only [algProcInitBracket_def, hnot_lt, hnot_gt, ↓reduceIte]

/-- Sequence of candidate step sizes generated by the bracketing-bisection procedure starting at
$\rho_0$: checks $\rho_0$ at stage $0$, then geometric-mean midpoints of the iterated bisection
brackets starting from `algProcInitBracket`. -/
noncomputable def algProcCandidate (f : ℝ → ℝ) (θLow θHigh ρ₀ : ℝ) : ℕ → ℝ
  | 0 => ρ₀
  | k + 1 =>
    geomBisecMid ((geomBisecStep f θLow θHigh)^[k] (algProcInitBracket f θLow θHigh ρ₀))

@[simp]
theorem algProcCandidate_zero (f : ℝ → ℝ) (θLow θHigh ρ₀ : ℝ) :
    algProcCandidate f θLow θHigh ρ₀ 0 = ρ₀ :=
  rfl

@[simp]
theorem algProcCandidate_succ (f : ℝ → ℝ) (θLow θHigh ρ₀ : ℝ) (k : ℕ) :
    algProcCandidate f θLow θHigh ρ₀ (k + 1) =
      geomBisecMid ((geomBisecStep f θLow θHigh)^[k] (algProcInitBracket f θLow θHigh ρ₀)) :=
  rfl

/-- Stopping condition at stage $k$: the candidate step size $\rho_k$ is strictly positive and
satisfies $\theta_{\mathrm{low}} \le f(\rho_k) \le \theta_{\mathrm{high}}$. -/
def IsAlgProcHit (f : ℝ → ℝ) (θLow θHigh ρ₀ : ℝ) (k : ℕ) : Prop :=
  0 < algProcCandidate f θLow θHigh ρ₀ k ∧
    θLow ≤ f (algProcCandidate f θLow θHigh ρ₀ k) ∧
    f (algProcCandidate f θLow θHigh ρ₀ k) ≤ θHigh

/-- Definitional unfolding of `IsAlgProcHit`. -/
theorem isAlgProcHit_def (f : ℝ → ℝ) (θLow θHigh ρ₀ : ℝ) (k : ℕ) :
    IsAlgProcHit f θLow θHigh ρ₀ k ↔
      0 < algProcCandidate f θLow θHigh ρ₀ k ∧
        θLow ≤ f (algProcCandidate f θLow θHigh ρ₀ k) ∧
        f (algProcCandidate f θLow θHigh ρ₀ k) ≤ θHigh :=
  Iff.rfl

@[simp, grind =]
theorem isAlgProcHit_iff {f : ℝ → ℝ} {θLow θHigh ρ₀ : ℝ} {k : ℕ} :
    IsAlgProcHit f θLow θHigh ρ₀ k ↔
      0 < algProcCandidate f θLow θHigh ρ₀ k ∧
        θLow ≤ f (algProcCandidate f θLow θHigh ρ₀ k) ∧
        f (algProcCandidate f θLow θHigh ρ₀ k) ≤ θHigh :=
  Iff.rfl

/-- Finite termination of the initial-guess bracketing and geometric-mean bisection procedure for
any degree-$(1, 4)$ scaling gauge $f$, target band $0 < \theta_{\mathrm{low}} <
\theta_{\mathrm{high}}$, and initial guess $\rho_0 > 0$. -/
theorem IsScalingGauge.exists_algProcHit {f : ℝ → ℝ} (hf : IsScalingGauge f)
    {θLow θHigh ρ₀ : ℝ} (hθLow : 0 < θLow) (hθ : θLow < θHigh) (hρ₀ : 0 < ρ₀) :
    ∃ k : ℕ, IsAlgProcHit f θLow θHigh ρ₀ k := by
  by_cases hlt : f ρ₀ < θLow
  · obtain ⟨hlow, hhigh⟩ := hf.bracket_of_lt hθLow hθ hρ₀ hlt
    obtain ⟨k, hk⟩ := hf.exists_geomBisec_hit hθLow hθ hρ₀ hlow.le hhigh
    refine ⟨k + 1, ?_⟩
    simpa only [isAlgProcHit_iff, algProcCandidate_succ, algProcInitBracket_of_lt hlt] using hk
  · have hge : θLow ≤ f ρ₀ := le_of_not_gt hlt
    by_cases hgt : θHigh < f ρ₀
    · obtain ⟨hlow, hhigh⟩ := hf.bracket_of_gt hθLow hθ hρ₀ hgt
      have ht_low : 0 < ρ₀ * θLow / f ρ₀ := div_pos (mul_pos hρ₀ hθLow) (hf.pos hρ₀)
      obtain ⟨k, hk⟩ := hf.exists_geomBisec_hit hθLow hθ ht_low hlow hhigh.le
      refine ⟨k + 1, ?_⟩
      simpa only [isAlgProcHit_iff, algProcCandidate_succ,
        algProcInitBracket_of_gt hθ.le hgt] using hk
    · exact ⟨0, hρ₀, hge, le_of_not_gt hgt⟩

/-- First-hit step size returned by the bracketing-bisection procedure starting at $\rho_0$,
defaulting to $\rho_0$ if no hit exists. -/
noncomputable def algProcStepSize (f : ℝ → ℝ) (θLow θHigh ρ₀ : ℝ) : ℝ := by
  classical
  exact if hex : ∃ k : ℕ, IsAlgProcHit f θLow θHigh ρ₀ k then
    algProcCandidate f θLow θHigh ρ₀ (Nat.find hex)
  else
    ρ₀

/-- Definitional unfolding of `algProcStepSize`. -/
theorem algProcStepSize_def (f : ℝ → ℝ) (θLow θHigh ρ₀ : ℝ) :
    algProcStepSize f θLow θHigh ρ₀ = by
      classical
      exact if hex : ∃ k : ℕ, IsAlgProcHit f θLow θHigh ρ₀ k then
        algProcCandidate f θLow θHigh ρ₀ (Nat.find hex)
      else
        ρ₀ :=
  rfl

/-- Correctness of `algProcStepSize` for any degree-$(1, 4)$ scaling gauge $f$: the returned step
size $\rho$ satisfies $\rho > 0$ and $\theta_{\mathrm{low}} \le f(\rho) \le
\theta_{\mathrm{high}}$. -/
theorem IsScalingGauge.algProcStepSize_spec {f : ℝ → ℝ} (hf : IsScalingGauge f)
    {θLow θHigh ρ₀ : ℝ} (hθLow : 0 < θLow) (hθ : θLow < θHigh) (hρ₀ : 0 < ρ₀) :
    0 < algProcStepSize f θLow θHigh ρ₀ ∧
      θLow ≤ f (algProcStepSize f θLow θHigh ρ₀) ∧
      f (algProcStepSize f θLow θHigh ρ₀) ≤ θHigh := by
  classical
  have hex := hf.exists_algProcHit hθLow hθ hρ₀
  have heq : algProcStepSize f θLow θHigh ρ₀ =
      algProcCandidate f θLow θHigh ρ₀ (Nat.find hex) := by
    simp only [algProcStepSize_def, hex, ↓reduceDIte]
  rw [heq]
  exact isAlgProcHit_iff.mp (Nat.find_spec hex)

/-- Immediate stage-$0$ return: if $\rho_0 > 0$ already satisfies
$\theta_{\mathrm{low}} \le f(\rho_0) \le \theta_{\mathrm{high}}$, then
`algProcStepSize f θLow θHigh ρ₀ = ρ₀`. -/
theorem algProcStepSize_eq_of_mem_Icc {f : ℝ → ℝ} {θLow θHigh ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hLow : θLow ≤ f ρ₀) (hHigh : f ρ₀ ≤ θHigh) :
    algProcStepSize f θLow θHigh ρ₀ = ρ₀ := by
  classical
  have h0 : IsAlgProcHit f θLow θHigh ρ₀ 0 := ⟨hρ₀, hLow, hHigh⟩
  have hex : ∃ k : ℕ, IsAlgProcHit f θLow θHigh ρ₀ k := ⟨0, h0⟩
  have hfind : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex h0)
  have heq : algProcStepSize f θLow θHigh ρ₀ =
      algProcCandidate f θLow θHigh ρ₀ (Nat.find hex) := by
    simp only [algProcStepSize_def, hex, ↓reduceDIte]
  rw [heq, hfind, algProcCandidate_zero]

end BracketingLoop

section BracketingProblemA

section OutputDef

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Output triple $(\rho, x, y)$ of the bracketing-bisection procedure for the proximal-Newton
subproblem starting at initial trial step size $\rho_0$. -/
noncomputable def algProcOutput (A : H → Set H) (B C D : H → H)
    (G : H₀ →L[ℝ] H) (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat θLow θHigh : ℝ)
    (z : H₀) (w : H) (ρ₀ : ℝ) : ℝ × H × H :=
  let ρ := algProcStepSize (algProcTestFun A B C D G ℓ β m δHat z w) θLow θHigh ρ₀
  let x := probAResolventPoint A B C D G z w ρ
  (ρ, x, probADualPoint B D G z w ρ x)

/-- Definitional unfolding of `algProcOutput`. -/
theorem algProcOutput_def (A : H → Set H) (B C D : H → H)
    (G : H₀ →L[ℝ] H) (ℓ : ℝ≥0) (β : ℝ≥0∞) (m : ℝ≥0) (δHat θLow θHigh : ℝ)
    (z : H₀) (w : H) (ρ₀ : ℝ) :
    algProcOutput A B C D G ℓ β m δHat θLow θHigh z w ρ₀ =
      let ρ := algProcStepSize (algProcTestFun A B C D G ℓ β m δHat z w) θLow θHigh ρ₀
      let x := probAResolventPoint A B C D G z w ρ
      (ρ, x, probADualPoint B D G z w ρ x) :=
  rfl

end OutputDef

section Termination

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- When $\beta > 0$, $m > 0$, $\hat{\delta} \ge 0$, and $w \notin (A + B + C + D)(G z)$, the
step-size test function `algProcTestFun` agrees with `probAGaugeEReal` on $(0, \infty)$ and is a
degree-$(1, 4)$ scaling gauge. -/
theorem isScalingGauge_algProcTestFun_of_notMem {A : H → Set H} {B C D : H → H}
    {G : H₀ →L[ℝ] H} {β : ℝ≥0∞} {m : ℝ≥0} {δHat : ℝ} {z : H₀} {w : H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (ℓ : ℝ≥0)
    (hβ : 0 < β) (hm : 0 < m) (hδ : 0 ≤ δHat)
    (hw : w ∉ MonotoneOperator.opAdd A
      (MonotoneOperator.ofFun fun u ↦ B u + C u + D u) (G z)) :
    (∀ ρ > 0, probAGaugeEReal ℓ β m δHat G z ρ (probAResolventPoint A B C D G z w ρ) =
        ((algProcTestFun A B C D G ℓ β m δHat z w ρ : ℝ) : EReal)) ∧
      IsScalingGauge (algProcTestFun A B C D G ℓ β m δHat z w) := by
  have hT := isMaximalMonotone_probAShiftedOp hA hD_diff hD_mono B C G z w
  have hz : G z ∉ MonotoneOperator.zeroSet (probAShiftedOp A B C D G z w) :=
    mt gz_mem_zeroSet_probAShiftedOp_iff.mp hw
  have hm_sq : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos (NNReal.coe_pos.mpr hm)
  have ha : 0 ≤ 4 * (ℓ : ℝ) ^ 2 / (m : ℝ) ^ 2 := by positivity
  have hb : 0 ≤ (invBeta β + δHat) / (m : ℝ) ^ 2 :=
    div_nonneg (add_nonneg (invBeta_nonneg β) hδ) hm_sq.le
  have hg := (isScalingGauge_probBTestFun hT ha hb hz).const_mul hm_sq
  refine ⟨fun ρ _ ↦ probAGaugeEReal_eq_coe_probAGauge ℓ hβ m δHat G z ρ _,
    hg.congr fun ρ hρ ↦
      (algProcTestFun_eq_mul_probBTestFun hA hD_diff hD_mono hβ hm hρ).2.symm⟩

/-- When $\beta > 0$ and $\hat{\delta} > 0$, the step-size test function `algProcTestFun` agrees
with `probAGaugeEReal` on $(0, \infty)$ and is a degree-$(1, 4)$ scaling gauge for arbitrary
$m \ge 0$ and arbitrary $z \in H_0$, $w \in H$. -/
theorem isScalingGauge_algProcTestFun_of_deltaHat_pos {A : H → Set H} {D : H → H}
    {β : ℝ≥0∞} {δHat : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (B C : H → H) (G : H₀ →L[ℝ] H) (ℓ : ℝ≥0) (m : ℝ≥0)
    (z : H₀) (w : H) (hβ : 0 < β) (hδ : 0 < δHat) :
    (∀ ρ > 0, probAGaugeEReal ℓ β m δHat G z ρ (probAResolventPoint A B C D G z w ρ) =
        ((algProcTestFun A B C D G ℓ β m δHat z w ρ : ℝ) : EReal)) ∧
      IsScalingGauge (algProcTestFun A B C D G ℓ β m δHat z w) := by
  refine ⟨fun ρ _ ↦ probAGaugeEReal_eq_coe_probAGauge ℓ hβ m δHat G z ρ _, ?_⟩
  have hlin_pos : 0 < invBeta β + δHat := add_pos_of_nonneg_of_pos (invBeta_nonneg β) hδ
  rcases eq_zero_or_pos m with rfl | hm
  · have hquad := isScalingGauge_quadLinear (a := 4 * (ℓ : ℝ) ^ 2)
      (b := invBeta β + δHat) (by positivity) hlin_pos
    refine hquad.congr fun ρ _ ↦ ?_
    simp [algProcTestFun_apply]
  · have hT := isMaximalMonotone_probAShiftedOp hA hD_diff hD_mono B C G z w
    have hm_sq : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos (NNReal.coe_pos.mpr hm)
    have ha : 0 ≤ 4 * (ℓ : ℝ) ^ 2 / (m : ℝ) ^ 2 := by positivity
    have hb : 0 < (invBeta β + δHat) / (m : ℝ) ^ 2 := div_pos hlin_pos hm_sq
    have hg := (isScalingGauge_probBTestFun_of_b_pos hT ha hb (G z)).const_mul hm_sq
    exact hg.congr fun ρ hρ ↦
      (algProcTestFun_eq_mul_probBTestFun hA hD_diff hD_mono hβ hm hρ).2.symm

/-- Finite termination and output correctness of the bracketing-bisection procedure when
$\beta > 0$, $m > 0$, $\hat{\delta} \ge 0$, $0 < \theta_{\mathrm{low}} < \theta_{\mathrm{high}}$,
$\rho_0 > 0$, and $w \notin (A + B + C + D)(G z)$. -/
theorem algProc_terminates_of_notMem {A : H → Set H} {B C D : H → H}
    {G : H₀ →L[ℝ] H} {β : ℝ≥0∞} {m : ℝ≥0} {δHat θLow θHigh ρ₀ : ℝ} {z : H₀} {w : H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (ℓ : ℝ≥0)
    (hβ : 0 < β) (hm : 0 < m) (hδ : 0 ≤ δHat)
    (hθLow : 0 < θLow) (hθ : θLow < θHigh) (hρ₀ : 0 < ρ₀)
    (hw : w ∉ MonotoneOperator.opAdd A
      (MonotoneOperator.ofFun fun u ↦ B u + C u + D u) (G z)) :
    (∃ k : ℕ, IsAlgProcHit (algProcTestFun A B C D G ℓ β m δHat z w) θLow θHigh ρ₀ k) ∧
      let out := algProcOutput A B C D G ℓ β m δHat θLow θHigh z w ρ₀
      IsProbASol A B C D G ℓ β m δHat θLow θHigh z w out.1 out.2.1 ∧
        out.2.2 = probADualPoint B D G z w out.1 out.2.1 := by
  have hf := (isScalingGauge_algProcTestFun_of_notMem hA hD_diff hD_mono ℓ hβ hm hδ hw).2
  obtain ⟨hρ_pos, hLow, hHigh⟩ := hf.algProcStepSize_spec hθLow hθ hρ₀
  refine ⟨hf.exists_algProcHit hθLow hθ hρ₀, ?_⟩
  dsimp only [algProcOutput]
  exact ⟨(isProbASol_iff_of_pos hβ).mpr ⟨hρ_pos, rfl, hLow, hHigh⟩, rfl⟩

/-- Finite termination and output correctness of the bracketing-bisection procedure when
$\beta > 0$, $\hat{\delta} > 0$, $0 < \theta_{\mathrm{low}} < \theta_{\mathrm{high}}$, and
$\rho_0 > 0$ (for arbitrary $m \ge 0$ and arbitrary $z \in H_0$, $w \in H$). -/
theorem algProc_terminates_of_deltaHat_pos {A : H → Set H} {D : H → H}
    {β : ℝ≥0∞} {δHat θLow θHigh ρ₀ : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hD_diff : ContDiff ℝ 1 D)
    (hD_mono : IsMonotoneOperator D)
    (B C : H → H) (G : H₀ →L[ℝ] H) (ℓ : ℝ≥0) (m : ℝ≥0)
    (z : H₀) (w : H)
    (hβ : 0 < β) (hδ : 0 < δHat) (hθLow : 0 < θLow) (hθ : θLow < θHigh) (hρ₀ : 0 < ρ₀) :
    (∃ k : ℕ, IsAlgProcHit (algProcTestFun A B C D G ℓ β m δHat z w) θLow θHigh ρ₀ k) ∧
      let out := algProcOutput A B C D G ℓ β m δHat θLow θHigh z w ρ₀
      IsProbASol A B C D G ℓ β m δHat θLow θHigh z w out.1 out.2.1 ∧
        out.2.2 = probADualPoint B D G z w out.1 out.2.1 := by
  have hf :=
    (isScalingGauge_algProcTestFun_of_deltaHat_pos hA hD_diff hD_mono B C G ℓ m z w hβ hδ).2
  obtain ⟨hρ_pos, hLow, hHigh⟩ := hf.algProcStepSize_spec hθLow hθ hρ₀
  refine ⟨hf.exists_algProcHit hθLow hθ hρ₀, ?_⟩
  dsimp only [algProcOutput]
  exact ⟨(isProbASol_iff_of_pos hβ).mpr ⟨hρ_pos, rfl, hLow, hHigh⟩, rfl⟩

end Termination

end BracketingProblemA

/-! ### 2. Constructive Realization of Projective Splitting Execution Traces -/

section TraceRealization

universe u

section DefaultStepSize

variable {ι : Type*} [Fintype ι]
  {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Canonical admissible constant step size
$\rho_b = (2 ((4 \beta_b)^{-1} + \ell_b + 1))^{-1} > 0$ for non-smooth blocks
$b \notin \mathcal{I}_{\mathcal{D}}$. -/
noncomputable def defaultNonSmoothStep (P : CompositeInclusion H₀ H) (b : Option ι) : ℝ :=
  (2 * ((4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ) + 1))⁻¹

/-- Definitional unfolding of `defaultNonSmoothStep`. -/
theorem defaultNonSmoothStep_def (P : CompositeInclusion H₀ H) (b : Option ι) :
    defaultNonSmoothStep P b =
      (2 * ((4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ) + 1))⁻¹ :=
  rfl

/-- Strict positivity of `defaultNonSmoothStep P b` on every block $b$. -/
theorem defaultNonSmoothStep_pos (P : CompositeInclusion H₀ H) (b : Option ι) :
    0 < defaultNonSmoothStep P b := by
  rw [defaultNonSmoothStep_def]
  have h1 : 0 ≤ invBeta (P.β b) := invBeta_nonneg (P.β b)
  have h2 : 0 ≤ (P.ℓ b : ℝ) := NNReal.coe_nonneg (P.ℓ b)
  positivity

/-- Ceiling inequality $\mathrm{defaultNonSmoothStep}\;b < ((4 \beta_b)^{-1} + \ell_b)^{-1}$. -/
theorem defaultNonSmoothStep_lt_inv (P : CompositeInclusion H₀ H) (b : Option ι) :
    (ENNReal.ofReal (defaultNonSmoothStep P b) : ℝ≥0∞) <
      (ENNReal.ofReal ((4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ)))⁻¹ := by
  set q : ℝ := (4 : ℝ)⁻¹ * invBeta (P.β b) + (P.ℓ b : ℝ)
  have hq : 0 ≤ q := add_nonneg (mul_nonneg (by positivity) (invBeta_nonneg _))
    (NNReal.coe_nonneg _)
  have hρ : 0 < defaultNonSmoothStep P b := defaultNonSmoothStep_pos P b
  rw [ennreal_ofReal_lt_inv_ofReal_iff_mul_lt_one hρ hq]
  have hd : 0 < 2 * (q + 1) := by linarith
  have heq : defaultNonSmoothStep P b * q = q / (2 * (q + 1)) := by
    rw [defaultNonSmoothStep_def]
    change (2 * (q + 1))⁻¹ * q = q / (2 * (q + 1))
    rw [inv_mul_eq_div]
  rw [heq, div_lt_one hd]
  linarith

end DefaultStepSize

section ConstructTrace

variable {ι : Type*} [Fintype ι]
  {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : ι → Type u} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]

/-- On any active smooth block $b \in \mathcal{I}_{\mathcal{D}}$ with
$w_b \notin T_b(G_b z)$ and any initial trial guess $\rho_0 > 0$, `algProcOutput` produces a valid
inner-loop triple satisfying `IsAlgMainBlockStep`. -/
theorem algProcOutput_isAlgMainBlockStep (P : CompositeInclusion H₀ H)
    (cfg : SplittingThresholds) {b : Option ι} (hb : b ∈ P.smoothSet) (z : H₀)
    {wb : BlockSpace H₀ H b} (hwb : wb ∉ P.blockT b (P.blockG b z))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    let out := algProcOutput (P.A b) (P.B b) (P.C b) (P.D b) (P.blockG b)
      (P.ℓ b) (P.β b) (P.m b) cfg.δHat cfg.θLow cfg.θHigh z wb ρ₀
    IsAlgMainBlockStep P cfg b z wb out.1 out.2.1 out.2.2 := by
  have hwb' : wb ∉ MonotoneOperator.opAdd (P.A b)
      (MonotoneOperator.ofFun fun x ↦ P.B b x + P.C b x + P.D b x) (P.blockG b z) := by
    rwa [← P.blockT_def b]
  have hterm := (algProc_terminates_of_notMem (P.isMaximalMonotone_A b) (P.contDiff_D b)
    (P.isMonotone_D b) (P.ℓ b) (P.β_pos b) (P.m_pos_of_mem b hb) cfg.δHat_pos.le cfg.θLow_pos
    cfg.θLow_lt_high hρ₀ hwb').2
  obtain ⟨hsol, hy⟩ := hterm
  rw [isProbASol_iff_of_pos (P.β_pos b)] at hsol
  obtain ⟨hρ_pos, hx, hLow, hHigh⟩ := hsol
  rw [probAResolventPoint_def] at hx
  rw [probADualPoint_def] at hy
  rw [probAGauge_apply] at hLow hHigh
  exact Or.inr (Or.inl ⟨hwb, hb, hρ_pos, hx, hy, hLow, hHigh⟩)

private noncomputable def mkBlockTriple (P : CompositeInclusion H₀ H)
    (cfg : SplittingThresholds) (ρNS : Option ι → ℝ) (z : H₀) (w : PrimalSpace H)
    (b : Option ι) : ℝ × BlockSpace H₀ H b × BlockSpace H₀ H b := by
  classical
  let wb := P.blockDual w b
  exact if wb ∈ P.blockT b (P.blockG b z) then
    (cfg.ρHat, P.blockG b z, wb)
  else if b ∈ P.smoothSet then
    algProcOutput (P.A b) (P.B b) (P.C b) (P.D b) (P.blockG b)
      (P.ℓ b) (P.β b) (P.m b) cfg.δHat cfg.θLow cfg.θHigh z wb cfg.ρHat
  else
    let ρb := ρNS b
    let xb := MonotoneOperator.resolvent (P.A b) ρb
      (P.blockG b z + ρb • wb - ρb • (P.B b (P.blockG b z) + P.C b (P.blockG b z)))
    let yb := ρb⁻¹ • (P.blockG b z - xb) + wb + (P.B b xb - P.B b (P.blockG b z))
    (ρb, xb, yb)

private lemma mkBlockTriple_spec (P : CompositeInclusion H₀ H) (cfg : SplittingThresholds)
    {ρNS : Option ι → ℝ} (hρNS : ∀ b ∉ P.smoothSet, 0 < ρNS b)
    (z : H₀) (w : PrimalSpace H) (b : Option ι) :
    let out := mkBlockTriple P cfg ρNS z w b
    IsAlgMainBlockStep P cfg b z (P.blockDual w b) out.1 out.2.1 out.2.2 := by
  classical
  dsimp only [mkBlockTriple]
  by_cases hmem : P.blockDual w b ∈ P.blockT b (P.blockG b z)
  · simp only [hmem, ↓reduceIte]
    exact Or.inl ⟨hmem, rfl, rfl, rfl⟩
  · simp only [hmem, ↓reduceIte]
    by_cases hb : b ∈ P.smoothSet
    · simp only [hb, ↓reduceIte]
      exact algProcOutput_isAlgMainBlockStep P cfg hb z hmem cfg.ρHat_pos
    · simp only [hb, ↓reduceIte]
      exact Or.inr (Or.inr ⟨hmem, hb, hρNS b hb, rfl, rfl⟩)

private noncomputable def nextPrimalDual (P : CompositeInclusion H₀ H)
    (cfg : SplittingThresholds) (τ : ℕ → ℝ) (ρNonSmooth : ℕ → Option ι → ℝ)
    (k : ℕ) (zw : H₀ × PrimalSpace H) : H₀ × PrimalSpace H :=
  let z := zw.1
  let w := zw.2
  let x : ∀ b : Option ι, BlockSpace H₀ H b :=
    fun b ↦ (mkBlockTriple P cfg (ρNonSmooth k) z w b).2.1
  let y : ∀ b : Option ι, BlockSpace H₀ H b :=
    fun b ↦ (mkBlockTriple P cfg (ρNonSmooth k) z w b).2.2
  let uVec : PrimalSpace H := WithLp.toLp 2 fun i : ι ↦ x (some i) - P.G i (x none)
  let vVec : H₀ := ∑ i : ι, (P.G i).adjoint (y (some i)) + y none
  let φVal : ℝ := ⟪z, vVec⟫_ℝ + ∑ i : ι, ⟪w i, uVec i⟫_ℝ -
    ∑ b : Option ι, (⟪x b, y b⟫_ℝ + (4 : ℝ)⁻¹ * invBeta (P.β b) * ‖x b - P.blockG b z‖ ^ 2)
  let πVal : ℝ := cfg.γ⁻¹ * ‖vVec‖ ^ 2 + ∑ i : ι, ‖uVec i‖ ^ 2
  (if 0 < φVal then z - (cfg.γ⁻¹ * (τ k * (φVal / πVal))) • vVec else z,
    if 0 < φVal then w - (τ k * (φVal / πVal)) • uVec else w)

/-- Constructive existence of a complete projective splitting execution trace `AlgMainTrace P cfg`
starting from arbitrary $(z_0, w_0) \in H_0 \times \prod_i H_i$, relaxation factors
$\tau_k \in [\underline{\tau}, \overline{\tau}]$, and positive non-smooth step sizes
$\rho_{k, b} > 0$ ($b \notin \mathcal{I}_{\mathcal{D}}$), realized on smooth blocks via the
bracketing-bisection procedure. -/
theorem exists_algMainTrace (P : CompositeInclusion H₀ H) (cfg : SplittingThresholds)
    (z₀ : H₀) (w₀ : PrimalSpace H) {τ : ℕ → ℝ}
    (hτ : ∀ k, cfg.τLow ≤ τ k ∧ τ k ≤ cfg.τHigh)
    {ρNonSmooth : ℕ → Option ι → ℝ}
    (hρNS : ∀ k, ∀ b ∉ P.smoothSet, 0 < ρNonSmooth k b) :
    ∃ tr : AlgMainTrace P cfg,
      tr.z 0 = z₀ ∧
        tr.w 0 = w₀ ∧
        tr.τ = τ ∧
        ∀ k, ∀ b ∉ P.smoothSet,
          tr.blockW k b ∉ P.blockT b (P.blockG b (tr.z k)) →
            tr.ρ k b = ρNonSmooth k b := by
  classical
  let zw : ℕ → H₀ × PrimalSpace H :=
    Nat.rec (z₀, w₀) (nextPrimalDual P cfg τ ρNonSmooth)
  refine ⟨{
    z := fun k ↦ (zw k).1
    w := fun k ↦ (zw k).2
    ρ := fun k b ↦ (mkBlockTriple P cfg (ρNonSmooth k) (zw k).1 (zw k).2 b).1
    x := fun k b ↦ (mkBlockTriple P cfg (ρNonSmooth k) (zw k).1 (zw k).2 b).2.1
    y := fun k b ↦ (mkBlockTriple P cfg (ρNonSmooth k) (zw k).1 (zw k).2 b).2.2
    τ := τ
    block_step := fun k b ↦ mkBlockTriple_spec P cfg (hρNS k) (zw k).1 (zw k).2 b
    τ_mem := hτ
    z_succ := fun _ ↦ rfl
    w_succ := fun _ ↦ rfl
  }, rfl, rfl, rfl, fun k b hb hnotMem ↦ ?_⟩
  change (mkBlockTriple P cfg (ρNonSmooth k) (zw k).1 (zw k).2 b).1 = ρNonSmooth k b
  change P.blockDual (zw k).2 b ∉ P.blockT b (P.blockG b (zw k).1) at hnotMem
  simp only [mkBlockTriple, hnotMem, hb, ↓reduceIte]

/-- Any `AlgMainTrace P cfg` whose non-lucky non-smooth step sizes equal `defaultNonSmoothStep P b`
admits a canonical `StepBounds` witness. -/
noncomputable def stepBounds_of_nonSmooth_eq {P : CompositeInclusion H₀ H}
    {cfg : SplittingThresholds} (tr : AlgMainTrace P cfg)
    (hρ : ∀ k, ∀ b ∉ P.smoothSet,
      tr.blockW k b ∉ P.blockT b (P.blockG b (tr.z k)) →
        tr.ρ k b = defaultNonSmoothStep P b) :
    StepBounds tr where
  ρLow := defaultNonSmoothStep P
  ρHigh := defaultNonSmoothStep P
  ρLow_pos b _ := defaultNonSmoothStep_pos P b
  ρLow_le_high _ _ := le_rfl
  ρLow_le_step k b hb hnot := (hρ k b hb hnot).symm.le
  step_le_ρHigh k b hb hnot := (hρ k b hb hnot).le
  ρHigh_lt b _ := defaultNonSmoothStep_lt_inv P b

/-- Every initial pair $(z_0, w_0)$ and threshold configuration `cfg` unconditionally admit a full
projective splitting execution trace `tr : AlgMainTrace P cfg` together with uniform
`StepBounds tr`. -/
theorem exists_algMainTrace_with_stepBounds (P : CompositeInclusion H₀ H)
    (cfg : SplittingThresholds) (z₀ : H₀) (w₀ : PrimalSpace H) :
    ∃ tr : AlgMainTrace P cfg,
      tr.z 0 = z₀ ∧ tr.w 0 = w₀ ∧ Nonempty (StepBounds tr) := by
  obtain ⟨tr, hz₀, hw₀, _, hρ_ns⟩ := exists_algMainTrace P cfg z₀ w₀
    (τ := fun _ ↦ cfg.τLow)
    (fun _ ↦ ⟨le_rfl, cfg.τLow_lt_high.le⟩)
    (ρNonSmooth := fun _ b ↦ defaultNonSmoothStep P b)
    (fun _ b _ ↦ defaultNonSmoothStep_pos P b)
  exact ⟨tr, hz₀, hw₀, ⟨stepBounds_of_nonSmooth_eq tr hρ_ns⟩⟩

end ConstructTrace

end TraceRealization

end Papers.arxiv_2208_10680
