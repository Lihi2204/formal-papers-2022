module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Pitera, Łukasz Stettner,
   "Discrete-time risk sensitive portfolio optimization with proportional transaction costs",
   arXiv:2201.02828 (v1), https://arxiv.org/abs/2201.02828. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02828.ControlObjective

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Discounted Risk-Sensitive Bellman Operator and Single-Step Bounds

Formalization of the first half of Section 3 of Marcin Pitera and
Łukasz Stettner, *"Discrete-time risk sensitive portfolio optimization with proportional
transaction costs"* (`arXiv:2201.02828v1`), under standard Lean axioms. Value iteration,
existence of solutions (Theorem 3.2), Remark 3.3, span bounds (Lemma 3.4), and convexity are
formalized in `Papers.arxiv_2201_02828.DiscountedLimit`.

## Main declarations

- `discountedParamSet`: punctured risk-sensitivity domain $\Gamma = [\gamma_-, \gamma_+] \setminus
  \{0\}$.
- `singleStepUtility`, `zLowerBound`, `zUpperBound`, `zLowerBound_le_singleStepUtility`,
  `singleStepUtility_le_zUpperBound`: single-step utility $z_\delta(\pi', \pi)$ and uniform bounds
  $z^- \le z_\delta(\pi', \pi) \le z^+$ (Lemma 3.1, ).
- `discountedBellmanOp`, `IsDiscountedBellmanSol`, `abs_discountedBellmanOp_sub_le`,
  `abs_discountedBellmanOp_le`, `continuousOn_discountedBellmanOp`: discounted Bellman operator
  $T_\alpha$, one-step sup-norm non-expansiveness, boundedness, and $C$-Feller continuity.

## Source correspondence

- `\Gamma := [\gamma_-, \gamma_+] \setminus \{0\}` (`main.tex:284`), `\eqref{eq:Bellman1.d}`
  (`main.tex:280`): `discountedParamSet`, `discountedBellmanOp`, `IsDiscountedBellmanSol`
- Lemma 3.1 (, `main.tex:305-307`): `singleStepUtility`, `zLowerBound`,
  `zUpperBound`, `zLowerBound_le_singleStepUtility`, `singleStepUtility_le_zUpperBound`
- Theorem 3.2 (, $C$-Feller and non-expansiveness estimates,
  `main.tex:345-391`): `abs_discountedBellmanOp_sub_le`, `abs_discountedBellmanOp_le`,
  `continuousOn_discountedBellmanOp`

## Formalization Notes

- In the dominated-convergence bound of Theorem 3.2 (`main.tex:357`), the text writes
  $e^{\gamma_n \ln \langle \pi'_n, w(1)\rangle} \le e^{\gamma \min_i r_i(1)}$ for
  $\gamma \le \gamma_n < 0$; when $\min_i r_i(1) > 0$, one has $\gamma_n \min_i r_i(1) >
  \gamma \min_i r_i(1)$, whereas $e^{\gamma_n \min_i r_i(1)} \le 1 + e^{\gamma \min_i r_i(1)}$
  holds unconditionally and is integrable by Remark 2.2.
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2201_02828

/-! ### 1. Discounted risk-sensitivity domain $\Gamma$ and single-step bounds (Lemma 3.1) -/

section SingleStepBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The punctured risk-sensitivity interval $\Gamma = [\gamma_-, \gamma_+] \setminus \{0\}$, where
$\gamma_- = \min(0, \gamma)$ and $\gamma_+ = \max(0, \gamma)$. -/
def discountedParamSet (γ : ℝ) : Set ℝ := Set.Icc (min 0 γ) (max 0 γ) \ {0}

lemma discountedParamSet_def (γ : ℝ) :
    discountedParamSet γ = Set.Icc (min 0 γ) (max 0 γ) \ {0} := rfl

@[simp, grind =] lemma mem_discountedParamSet_iff {γ δ : ℝ} :
    δ ∈ discountedParamSet γ ↔ δ ∈ Set.Icc (min 0 γ) (max 0 γ) ∧ δ ≠ 0 := by
  simp [discountedParamSet]

lemma discountedParamSet_subset_Icc (γ : ℝ) :
    discountedParamSet γ ⊆ Set.Icc (min 0 γ) (max 0 γ) := fun _ h ↦ h.1

lemma discountedParamSet_eq_Ico_of_neg {γ : ℝ} (hγ : γ < 0) :
    discountedParamSet γ = Set.Ico γ 0 := by
  ext δ; simp only [mem_discountedParamSet_iff, Set.mem_Icc, min_eq_right hγ.le, max_eq_left hγ.le,
    Set.mem_Ico]
  exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩⟩

lemma discountedParamSet_eq_Ioc_of_pos {γ : ℝ} (hγ : 0 < γ) :
    discountedParamSet γ = Set.Ioc 0 γ := by
  ext δ; simp only [mem_discountedParamSet_iff, Set.mem_Icc, min_eq_left hγ.le, max_eq_right hγ.le,
    Set.mem_Ioc]
  exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨lt_of_le_of_ne h1 hne.symm, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩⟩

lemma self_mem_discountedParamSet {γ : ℝ} (hγ : γ ≠ 0) : γ ∈ discountedParamSet γ :=
  ⟨⟨min_le_right 0 γ, le_max_right 0 γ⟩, hγ⟩

private lemma ne_zero_of_mem_discountedParamSet {γ δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    γ ≠ 0 := by
  rintro rfl; have h1 := hδ.1
  rw [min_self, max_self, Set.Icc_self, Set.mem_singleton_iff] at h1; exact hδ.2 h1

lemma mul_exp_neg_mem_discountedParamSet {γ δ α : ℝ} (hδ : δ ∈ discountedParamSet γ) (hα : 0 < α) :
    δ * Real.exp (-α) ∈ discountedParamSet γ := by
  have he_pos : 0 < Real.exp (-α) := Real.exp_pos (-α)
  have he_lt_one : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨⟨?_, ?_⟩, mul_ne_zero hδ.2 he_pos.ne'⟩
  · rcases le_total δ 0 with hδ0 | hδ0
    · exact hδ.1.1.trans (by nlinarith)
    · exact (min_le_left 0 γ).trans (mul_nonneg hδ0 he_pos.le)
  · rcases le_total δ 0 with hδ0 | hδ0
    · exact (mul_nonpos_of_nonpos_of_nonneg hδ0 he_pos.le).trans (le_max_left 0 γ)
    · exact (by nlinarith : δ * Real.exp (-α) ≤ δ).trans hδ.1.2

lemma abs_le_abs_of_mem_discountedParamSet {γ δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    |δ| ≤ |γ| := by
  rcases le_total γ 0 with hγ | hγ
  · have h1 : γ ≤ δ := by simpa [min_eq_right hγ] using hδ.1.1
    have h2 : δ ≤ 0 := by simpa [max_eq_left hγ] using hδ.1.2
    rw [abs_of_nonpos h2, abs_of_nonpos hγ]; linarith
  · have h1 : 0 ≤ δ := by simpa [min_eq_left hγ] using hδ.1.1
    have h2 : δ ≤ γ := by simpa [max_eq_right hγ] using hδ.1.2
    rw [abs_of_nonneg h1, abs_of_nonneg hγ]; exact h2

/-- Single-period entropic utility $z_\delta(\pi', \pi) = \mu^\delta(\ln \langle \pi, w(1)\rangle +
\ln s(\pi', \pi))$. -/
noncomputable def singleStepUtility (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (δ : ℝ)
    (r₁ : Ω → Fin d → ℝ) (π' π : Fin d → ℝ) : ℝ :=
  entropicUtility P δ (fun ω ↦ Real.log (π ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π' π))

lemma singleStepUtility_def (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (δ : ℝ)
    (r₁ : Ω → Fin d → ℝ) (π' π : Fin d → ℝ) :
    singleStepUtility P c h δ r₁ π' π = entropicUtility P δ
      (fun ω ↦ Real.log (π ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π' π)) := rfl

/-- Uniform lower bound $z^- = -|\min_i \mu^\gamma(r_i(1))| - d \max_i \mathbb{E}|r_i(1)| -
\frac{\ln d}{|\gamma|} + \ln \tilde{s}$. -/
noncomputable def zLowerBound (P : Measure Ω) {d : ℕ} [NeZero d] (c h : Fin d → ℝ) (γ : ℝ)
    (r₁ : Ω → Fin d → ℝ) : ℝ :=
  -|Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦ entropicUtility P γ (fun ω ↦ r₁ ω i))| -
    (d : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ ∫ ω, |r₁ ω i| ∂P) -
    Real.log d / |γ| + Real.log (capitalDecayLowerBound c h)

/-- Uniform upper bound $z^+ = |\max_i \mu^\gamma(r_i(1))| + d \max_i \mathbb{E}|r_i(1)| +
\frac{\ln d}{|\gamma|}$. -/
noncomputable def zUpperBound (P : Measure Ω) {d : ℕ} [NeZero d] (_c _h : Fin d → ℝ) (γ : ℝ)
    (r₁ : Ω → Fin d → ℝ) : ℝ :=
  |Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ entropicUtility P γ (fun ω ↦ r₁ ω i))| +
    (d : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ ∫ ω, |r₁ ω i| ∂P) +
    Real.log d / |γ|

private lemma zBound_terms_nonneg (P : Measure Ω) {d : ℕ} [NeZero d] (γ : ℝ) (r₁ : Ω → Fin d → ℝ) :
    0 ≤ (d : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ ∫ ω, |r₁ ω i| ∂P) ∧
      0 ≤ Real.log d / |γ| := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨mul_nonneg (Nat.cast_nonneg d) ((integral_nonneg fun _ ↦ abs_nonneg _).trans
    (Finset.le_sup' (fun i : Fin d ↦ ∫ ω, |r₁ ω i| ∂P) (Finset.mem_univ 0))),
    div_nonneg (Real.log_nonneg hd1) (abs_nonneg γ)⟩

lemma zLowerBound_nonpos (P : Measure Ω) {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) (γ : ℝ) (r₁ : Ω → Fin d → ℝ) : zLowerBound P c h γ r₁ ≤ 0 := by
  obtain ⟨_, _⟩ := zBound_terms_nonneg P γ r₁
  have _ := Real.log_nonpos
    (capitalDecayLowerBound_pos hch).le (capitalDecayLowerBound_lt_one hch).le
  have _ := abs_nonneg (Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin d ↦ entropicUtility P γ (fun ω ↦ r₁ ω i)))
  dsimp [zLowerBound]; linarith

lemma zUpperBound_nonneg (P : Measure Ω) {d : ℕ} [NeZero d] (c h : Fin d → ℝ) (γ : ℝ)
    (r₁ : Ω → Fin d → ℝ) : 0 ≤ zUpperBound P c h γ r₁ := by
  obtain ⟨_, _⟩ := zBound_terms_nonneg P γ r₁
  have _ := abs_nonneg (Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin d ↦ entropicUtility P γ (fun ω ↦ r₁ ω i)))
  dsimp [zUpperBound]; linarith

lemma zLowerBound_le_zUpperBound (P : Measure Ω) {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) (γ : ℝ) (r₁ : Ω → Fin d → ℝ) :
    zLowerBound P c h γ r₁ ≤ zUpperBound P c h γ r₁ :=
  (zLowerBound_nonpos P hch γ r₁).trans (zUpperBound_nonneg P c h γ r₁)

private lemma integrable_minLogReturn_at1 {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) :
    Integrable (fun ω ↦ minLogReturn (r 1 ω)) P :=
  ((hr.identDistrib 1).comp measurable_minLogReturn).integrable_iff.mpr hr.integrable_minLogReturn

private lemma integrable_maxLogReturn_at1 {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) :
    Integrable (fun ω ↦ maxLogReturn (r 1 ω)) P :=
  ((hr.identDistrib 1).comp measurable_maxLogReturn).integrable_iff.mpr hr.integrable_maxLogReturn

private lemma integrable_exp_minLogReturn_at1 {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {γ δ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hδ : δ ∈ Set.Icc (min 0 γ) (max 0 γ)) :
    Integrable (fun ω ↦ Real.exp (δ * minLogReturn (r 1 ω))) P :=
  ((hr.identDistrib 1).comp (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_minLogReturn))).integrable_iff.mpr
    (hr.integrable_exp_minLogReturn hδ)

private lemma integrable_exp_maxLogReturn_at1 {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {γ δ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hδ : δ ∈ Set.Icc (min 0 γ) (max 0 γ)) :
    Integrable (fun ω ↦ Real.exp (δ * maxLogReturn (r 1 ω))) P :=
  ((hr.identDistrib 1).comp (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_maxLogReturn))).integrable_iff.mpr
    (hr.integrable_exp_maxLogReturn hδ)

private lemma integrable_exp_minLogReturn_add_const {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ δ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hδ : δ ∈ Set.Icc (min 0 γ) (max 0 γ)) (a : ℝ) :
    Integrable (fun ω ↦ Real.exp (δ * (minLogReturn (r 1 ω) + a))) P := by
  have h_eq : (fun ω ↦ Real.exp (δ * (minLogReturn (r 1 ω) + a))) =
      fun ω ↦ Real.exp (δ * a) * Real.exp (δ * minLogReturn (r 1 ω)) := by
    ext ω; rw [mul_add, Real.exp_add, mul_comm]
  rw [h_eq]; exact (integrable_exp_minLogReturn_at1 hr hδ).const_mul _

private lemma measurable_stepLog {d : ℕ} (c h : Fin d → ℝ) {r₁ : Ω → Fin d → ℝ}
    (hr₁ : Measurable r₁) (π π' : Fin d → ℝ) :
    Measurable (fun ω ↦ Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π')) :=
  (Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (Real.continuous_exp.measurable.comp
      ((measurable_pi_apply i).comp hr₁)))).add measurable_const

private lemma integrable_exp_stepLog {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ δ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hch : IsValidCostRates c h) (hδ : δ ∈ Set.Icc (min 0 γ) (max 0 γ)) {π' π : Fin d → ℝ}
    (hπ' : π' ∈ PortfolioSimplex d) (hπ : π ∈ PortfolioSimplex d) :
    Integrable (fun ω ↦ Real.exp (δ *
      (Real.log (π ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π' π)))) P := by
  refine ((integrable_exp_minLogReturn_add_const hr hδ
    (Real.log (capitalDecayLowerBound c h))).add (integrable_exp_maxLogReturn_at1 hr hδ)).mono'
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_stepLog c h (hr.measurable 1) π' π))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; dsimp only [Pi.add_apply]
  rcases le_total δ 0 with hδ0 | hδ0
  · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (minLogReturn_add_log_lower_le_step hch hπ' hπ (r 1 ω)) hδ0),
      Real.exp_pos (δ * maxLogReturn (r 1 ω))]
  · linarith [Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (step_le_maxLogReturn hch hπ' hπ (r 1 ω)) hδ0),
      Real.exp_pos (δ * (minLogReturn (r 1 ω) + Real.log (capitalDecayLowerBound c h)))]

private lemma integrable_stepLog {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hch : IsValidCostRates c h) {π' π : Fin d → ℝ} (hπ' : π' ∈ PortfolioSimplex d)
    (hπ : π ∈ PortfolioSimplex d) :
    Integrable (fun ω ↦ Real.log (π ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π' π)) P := by
  refine (((integrable_minLogReturn_at1 hr).norm.add (integrable_maxLogReturn_at1 hr).norm).add
    (integrable_const |Real.log (capitalDecayLowerBound c h)|)).mono'
    (measurable_stepLog c h (hr.measurable 1) π' π).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  change |Real.log (π ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π' π)| ≤
    ‖minLogReturn (r 1 ω)‖ + ‖maxLogReturn (r 1 ω)‖ + |Real.log (capitalDecayLowerBound c h)|
  simp only [Real.norm_eq_abs, abs_le]
  have _ := minLogReturn_add_log_lower_le_step hch hπ' hπ (r 1 ω)
  have _ := step_le_maxLogReturn hch hπ' hπ (r 1 ω)
  exact ⟨by linarith [neg_abs_le (minLogReturn (r 1 ω)),
      neg_abs_le (Real.log (capitalDecayLowerBound c h)), abs_nonneg (maxLogReturn (r 1 ω))],
    by linarith [le_abs_self (maxLogReturn (r 1 ω)),
      abs_nonneg (minLogReturn (r 1 ω)), abs_nonneg (Real.log (capitalDecayLowerBound c h))]⟩

private lemma integral_extremaLogReturn_bounds {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) :
    -((d : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ ∫ ω, |r 1 ω i| ∂P)) ≤
        ∫ ω, minLogReturn (r 1 ω) ∂P ∧
      ∫ ω, maxLogReturn (r 1 ω) ∂P ≤
        (d : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ ∫ ω, |r 1 ω i| ∂P) := by
  have hint_abs : ∀ i : Fin d, Integrable (fun ω ↦ |r 1 ω i|) P :=
    fun i ↦ (hr.integrable_return_at 1 i).norm
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin d, |r 1 ω i|) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_abs i
  let M_r := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ ∫ ω, |r 1 ω i| ∂P)
  have h_sum_b : ∫ ω, ∑ i : Fin d, |r 1 ω i| ∂P ≤ (d : ℝ) * M_r := by
    calc ∫ ω, ∑ i : Fin d, |r 1 ω i| ∂P
        = ∑ i : Fin d, ∫ ω, |r 1 ω i| ∂P := integral_finsetSum Finset.univ fun i _ ↦ hint_abs i
      _ ≤ ∑ _ : Fin d, M_r := Finset.sum_le_sum fun i _ ↦
          Finset.le_sup' (fun j : Fin d ↦ ∫ ω, |r 1 ω j| ∂P) (Finset.mem_univ i)
      _ = (d : ℝ) * M_r := by simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨?_, (integral_mono (integrable_maxLogReturn_at1 hr) hint_sum fun ω ↦ ?_).trans h_sum_b⟩
  · have h_neg := integral_mono hint_sum.neg (integrable_minLogReturn_at1 hr) fun ω ↦ by
      rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (r 1 ω) with ⟨i₀, _, hi₀⟩
      dsimp only [Pi.neg_apply]; rw [minLogReturn_def, hi₀, neg_le]
      exact (neg_le_abs _).trans
        (Finset.single_le_sum (fun i _ ↦ abs_nonneg (r 1 ω i)) (Finset.mem_univ i₀))
    dsimp only [Pi.neg_apply] at h_neg; rw [integral_neg] at h_neg; linarith
  · rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (r 1 ω) with ⟨i₀, _, hi₀⟩
    rw [maxLogReturn_def, hi₀]; exact (le_abs_self _).trans
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (r 1 ω i)) (Finset.mem_univ i₀))

private lemma log_integral_exp_le_add_log_sup {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) {X : Ω → ℝ}
    (hX_exp : Integrable (fun ω ↦ Real.exp (γ * X ω)) P)
    (hX_le : ∀ ω, Real.exp (γ * X ω) ≤ ∑ i : Fin d, Real.exp (γ * r 1 ω i)) :
    Real.log (∫ ω, Real.exp (γ * X ω) ∂P) ≤ Real.log d + Real.log (Finset.univ.sup'
      Finset.univ_nonempty (fun i : Fin d ↦ ∫ ω, Real.exp (γ * r 1 ω i) ∂P)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hint_i : ∀ i : Fin d, Integrable (fun ω ↦ Real.exp (γ * r 1 ω i)) P :=
    fun i ↦ hr.integrable_exp_return_at 1 i
  let M_exp := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin d ↦ ∫ ω, Real.exp (γ * r 1 ω i) ∂P)
  have hM_pos : 0 < M_exp := (integral_exp_pos (hint_i 0)).trans_le
    (Finset.le_sup' (fun i : Fin d ↦ ∫ ω, Real.exp (γ * r 1 ω i) ∂P) (Finset.mem_univ 0))
  have h_int : ∫ ω, Real.exp (γ * X ω) ∂P ≤ (d : ℝ) * M_exp := by
    calc ∫ ω, Real.exp (γ * X ω) ∂P
        ≤ ∫ ω, ∑ i : Fin d, Real.exp (γ * r 1 ω i) ∂P :=
          integral_mono hX_exp (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i) hX_le
      _ = ∑ i : Fin d, ∫ ω, Real.exp (γ * r 1 ω i) ∂P :=
          integral_finsetSum Finset.univ fun i _ ↦ hint_i i
      _ ≤ ∑ _ : Fin d, M_exp := Finset.sum_le_sum fun i _ ↦
          Finset.le_sup' (fun j : Fin d ↦ ∫ ω, Real.exp (γ * r 1 ω j) ∂P) (Finset.mem_univ i)
      _ = (d : ℝ) * M_exp := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [← Real.log_mul hd_pos.ne' hM_pos.ne']; exact Real.log_le_log (integral_exp_pos hX_exp) h_int

private lemma entropicUtility_minLogReturn_ge_of_neg {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hγ : γ < 0) :
    -|Finset.univ.inf' Finset.univ_nonempty (fun i : Fin d ↦
        entropicUtility P γ (fun ω ↦ r 1 ω i))| - Real.log d / |γ| ≤
      entropicUtility P γ (fun ω ↦ minLogReturn (r 1 ω)) := by
  have h_log_le := log_integral_exp_le_add_log_sup hr
    (integrable_exp_minLogReturn_at1 hr ⟨min_le_right 0 γ, le_max_right 0 γ⟩) fun ω ↦ by
      rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (r 1 ω) with ⟨i₀, _, hi₀⟩
      rw [minLogReturn_def, hi₀]; exact Finset.single_le_sum
        (f := fun i : Fin d ↦ Real.exp (γ * r 1 ω i)) (fun _ _ ↦ (Real.exp_pos _).le)
        (Finset.mem_univ i₀)
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin d ↦ ∫ ω, Real.exp (γ * r 1 ω i) ∂P) with ⟨i₀, _, hi₀⟩
  have h_inf_le := Finset.inf'_le (fun i : Fin d ↦ entropicUtility P γ (fun ω ↦ r 1 ω i))
    (Finset.mem_univ i₀)
  rw [entropicUtility_eq_inv_mul_log P hγ.ne, ← hi₀] at h_inf_le
  have _ : γ⁻¹ * Real.log d = -(Real.log d / |γ|) := by rw [abs_of_neg hγ, div_eq_mul_inv]; ring
  rw [entropicUtility_eq_inv_mul_log P hγ.ne]
  linarith [mul_le_mul_of_nonpos_left h_log_le (inv_lt_zero.mpr hγ).le,
    neg_abs_le (Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin d ↦ entropicUtility P γ (fun ω ↦ r 1 ω i)))]

private lemma entropicUtility_maxLogReturn_le_of_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hγ : 0 < γ) :
    entropicUtility P γ (fun ω ↦ maxLogReturn (r 1 ω)) ≤
      |Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦
        entropicUtility P γ (fun ω ↦ r 1 ω i))| + Real.log d / |γ| := by
  have h_log_le := log_integral_exp_le_add_log_sup hr
    (integrable_exp_maxLogReturn_at1 hr ⟨min_le_right 0 γ, le_max_right 0 γ⟩) fun ω ↦ by
      rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (r 1 ω) with ⟨i₀, _, hi₀⟩
      rw [maxLogReturn_def, hi₀]; exact Finset.single_le_sum
        (f := fun i : Fin d ↦ Real.exp (γ * r 1 ω i)) (fun _ _ ↦ (Real.exp_pos _).le)
        (Finset.mem_univ i₀)
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin d ↦ ∫ ω, Real.exp (γ * r 1 ω i) ∂P) with ⟨i₀, _, hi₀⟩
  have h_le_sup := Finset.le_sup' (fun i : Fin d ↦ entropicUtility P γ (fun ω ↦ r 1 ω i))
    (Finset.mem_univ i₀)
  rw [entropicUtility_eq_inv_mul_log P hγ.ne', ← hi₀] at h_le_sup
  have _ : γ⁻¹ * Real.log d = Real.log d / |γ| := by rw [abs_of_pos hγ, div_eq_mul_inv, mul_comm]
  rw [entropicUtility_eq_inv_mul_log P hγ.ne']
  linarith [mul_le_mul_of_nonneg_left h_log_le (inv_pos.mpr hγ).le,
    le_abs_self (Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin d ↦ entropicUtility P γ (fun ω ↦ r 1 ω i)))]

/-- Lower bound on the single-step entropic utility: $z^- \le z_\delta(\pi', \pi)$ for all
$\delta \in [\gamma_-, \gamma_+]$ and $\pi, \pi' \in \mathcal{S}$. -/
theorem zLowerBound_le_singleStepUtility {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ δ : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hγ : γ ≠ 0)
    (hδ : δ ∈ Set.Icc (min 0 γ) (max 0 γ)) {π' π : Fin d → ℝ} (hπ' : π' ∈ PortfolioSimplex d)
    (hπ : π ∈ PortfolioSimplex d) :
    zLowerBound P c h γ (r 1) ≤ singleStepUtility P c h δ (r 1) π' π := by
  have hint_min := integrable_minLogReturn_at1 hr
  have hint_min_c :
      Integrable (fun ω ↦ minLogReturn (r 1 ω) + Real.log (capitalDecayLowerBound c h)) P :=
    hint_min.add (integrable_const _)
  have h_pt : ∀ ω, minLogReturn (r 1 ω) + Real.log (capitalDecayLowerBound c h) ≤
      Real.log (π ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π' π) :=
    fun ω ↦ minLogReturn_add_log_lower_le_step hch hπ' hπ (r 1 ω)
  obtain ⟨_, _⟩ := zBound_terms_nonneg P γ (r 1)
  have hγ_mem : γ ∈ Set.Icc (min 0 γ) (max 0 γ) := ⟨min_le_right 0 γ, le_max_right 0 γ⟩
  rcases lt_or_gt_of_ne hγ with hγ_neg | hγ_pos
  · have _ : entropicUtility P γ (fun ω ↦ minLogReturn (r 1 ω)) +
        Real.log (capitalDecayLowerBound c h) ≤ singleStepUtility P c h δ (r 1) π' π := by
      rw [← entropicUtility_add_const P hγ (integrable_exp_minLogReturn_at1 hr hγ_mem) _,
        singleStepUtility_def]
      rcases eq_or_ne δ 0 with rfl | hδ_ne
      · rw [entropicUtility_zero_param]
        exact (entropicUtility_le_integral_of_neg P hγ_neg hint_min_c
          (integrable_exp_minLogReturn_add_const hr hγ_mem _)).trans
          (integral_mono hint_min_c (integrable_stepLog hr hch hπ' hπ) h_pt)
      · exact (entropicUtility_mono_param_of_neg P (by simpa [min_eq_right hγ_neg.le] using hδ.1)
          (lt_of_le_of_ne (by simpa [max_eq_left hγ_neg.le] using hδ.2) hδ_ne)
          ((measurable_minLogReturn.add measurable_const).comp
            (hr.measurable 1)).aestronglyMeasurable
          (integrable_exp_minLogReturn_add_const hr hγ_mem _)).trans
          (entropicUtility_mono P hδ_ne (integrable_exp_minLogReturn_add_const hr hδ _)
            (integrable_exp_stepLog hr hch hδ hπ' hπ) h_pt)
    have _ := entropicUtility_minLogReturn_ge_of_neg hr hγ_neg; dsimp [zLowerBound]; linarith
  · have _ : ∫ ω, minLogReturn (r 1 ω) ∂P + Real.log (capitalDecayLowerBound c h) ≤
        singleStepUtility P c h δ (r 1) π' π := by
      rw [← show ∫ ω, (minLogReturn (r 1 ω) + Real.log (capitalDecayLowerBound c h)) ∂P =
          ∫ ω, minLogReturn (r 1 ω) ∂P + Real.log (capitalDecayLowerBound c h) by
        rw [integral_add hint_min (integrable_const _), integral_const, probReal_univ, one_smul],
        singleStepUtility_def]
      rcases eq_or_ne δ 0 with rfl | hδ_ne
      · rw [entropicUtility_zero_param]
        exact integral_mono hint_min_c (integrable_stepLog hr hch hπ' hπ) h_pt
      · exact (integral_le_entropicUtility_of_pos P
          (lt_of_le_of_ne (by simpa [min_eq_left hγ_pos.le] using hδ.1) hδ_ne.symm) hint_min_c
          (integrable_exp_minLogReturn_add_const hr hδ _)).trans
          (entropicUtility_mono P hδ_ne (integrable_exp_minLogReturn_add_const hr hδ _)
            (integrable_exp_stepLog hr hch hδ hπ' hπ) h_pt)
    have _ := (integral_extremaLogReturn_bounds hr).1
    have _ := abs_nonneg (Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin d ↦ entropicUtility P γ (fun ω ↦ r 1 ω i)))
    dsimp [zLowerBound]; linarith

/-- Upper bound on the single-step entropic utility: $z_\delta(\pi', \pi) \le z^+$ for all
$\delta \in [\gamma_-, \gamma_+]$ and $\pi, \pi' \in \mathcal{S}$. -/
theorem singleStepUtility_le_zUpperBound {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ δ : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hγ : γ ≠ 0)
    (hδ : δ ∈ Set.Icc (min 0 γ) (max 0 γ)) {π' π : Fin d → ℝ} (hπ' : π' ∈ PortfolioSimplex d)
    (hπ : π ∈ PortfolioSimplex d) :
    singleStepUtility P c h δ (r 1) π' π ≤ zUpperBound P c h γ (r 1) := by
  have hint_max := integrable_maxLogReturn_at1 hr
  have h_pt : ∀ ω, Real.log (π ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π' π) ≤
      maxLogReturn (r 1 ω) := fun ω ↦ step_le_maxLogReturn hch hπ' hπ (r 1 ω)
  obtain ⟨_, _⟩ := zBound_terms_nonneg P γ (r 1)
  rcases lt_or_gt_of_ne hγ with hγ_neg | hγ_pos
  · have _ : singleStepUtility P c h δ (r 1) π' π ≤ ∫ ω, maxLogReturn (r 1 ω) ∂P := by
      rw [singleStepUtility_def]
      rcases eq_or_ne δ 0 with rfl | hδ_ne
      · rw [entropicUtility_zero_param]
        exact integral_mono (integrable_stepLog hr hch hπ' hπ) hint_max h_pt
      · exact (entropicUtility_mono P hδ_ne (integrable_exp_stepLog hr hch hδ hπ' hπ)
          (integrable_exp_maxLogReturn_at1 hr hδ) h_pt).trans
          (entropicUtility_le_integral_of_neg P
            (lt_of_le_of_ne (by simpa [max_eq_left hγ_neg.le] using hδ.2) hδ_ne) hint_max
            (integrable_exp_maxLogReturn_at1 hr hδ))
    have _ := (integral_extremaLogReturn_bounds hr).2
    have _ := abs_nonneg (Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin d ↦ entropicUtility P γ (fun ω ↦ r 1 ω i)))
    dsimp [zUpperBound]; linarith
  · have _ : singleStepUtility P c h δ (r 1) π' π ≤
        entropicUtility P γ (fun ω ↦ maxLogReturn (r 1 ω)) := by
      rw [singleStepUtility_def]
      rcases eq_or_ne δ 0 with rfl | hδ_ne
      · rw [entropicUtility_zero_param]
        exact (integral_mono (integrable_stepLog hr hch hπ' hπ) hint_max h_pt).trans
          (integral_le_entropicUtility_of_pos P hγ_pos hint_max
            (integrable_exp_maxLogReturn_at1 hr ⟨min_le_right 0 γ, le_max_right 0 γ⟩))
      · exact (entropicUtility_mono P hδ_ne (integrable_exp_stepLog hr hch hδ hπ' hπ)
          (integrable_exp_maxLogReturn_at1 hr hδ) h_pt).trans
          (entropicUtility_mono_param_of_pos P
            (lt_of_le_of_ne (by simpa [min_eq_left hγ_pos.le] using hδ.1) hδ_ne.symm)
            (by simpa [max_eq_right hγ_pos.le] using hδ.2)
            (measurable_maxLogReturn.comp (hr.measurable 1)).aestronglyMeasurable
            (integrable_exp_maxLogReturn_at1 hr ⟨min_le_right 0 γ, le_max_right 0 γ⟩))
    have _ := entropicUtility_maxLogReturn_le_of_pos hr hγ_pos; dsimp [zUpperBound]; linarith

end SingleStepBounds

/-! ### 2. Discounted Bellman operator $T_\alpha$, $C$-Feller property, and non-expansiveness -/

section DiscountedBellmanOp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The discounted Bellman operator $T_\alpha$ from `\eqref{eq:Bellman1.d}`:
$T_\alpha v(\pi, \delta) = \delta \sup_{\pi' \in \mathcal{S}} \mu^\delta(\ln \langle \pi',
w(1)\rangle + \ln s(\pi, \pi') + \delta^{-1} v(G(\pi', w(1)), \delta e^{-\alpha}))$. -/
noncomputable def discountedBellmanOp (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (α : ℝ)
    (r₁ : Ω → Fin d → ℝ) (v : (Fin d → ℝ) → ℝ → ℝ) (π : Fin d → ℝ) (δ : ℝ) : ℝ :=
  δ * sSup ((fun π' ↦ entropicUtility P δ (fun ω ↦
    Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
      δ⁻¹ * v (relativeShift π' (expVec (r₁ ω))) (δ * Real.exp (-α)))) '' PortfolioSimplex d)

lemma discountedBellmanOp_def (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (α : ℝ)
    (r₁ : Ω → Fin d → ℝ) (v : (Fin d → ℝ) → ℝ → ℝ) (π : Fin d → ℝ) (δ : ℝ) :
    discountedBellmanOp P c h α r₁ v π δ = δ * sSup ((fun π' ↦ entropicUtility P δ (fun ω ↦
      Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
        δ⁻¹ * v (relativeShift π' (expVec (r₁ ω))) (δ * Real.exp (-α)))) ''
      PortfolioSimplex d) := rfl

/-- Solution predicate for the discounted Bellman equation `\eqref{eq:Bellman1.d}` on
$\mathcal{S} \times \Gamma$. -/
def IsDiscountedBellmanSol (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (γ α : ℝ)
    (r₁ : Ω → Fin d → ℝ) (v : (Fin d → ℝ) → ℝ → ℝ) : Prop :=
  ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ,
    v π δ = discountedBellmanOp P c h α r₁ v π δ

lemma isDiscountedBellmanSol_def (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ) (γ α : ℝ)
    (r₁ : Ω → Fin d → ℝ) (v : (Fin d → ℝ) → ℝ → ℝ) :
    IsDiscountedBellmanSol P c h γ α r₁ v = (∀ π ∈ PortfolioSimplex d,
      ∀ δ ∈ discountedParamSet γ, v π δ = discountedBellmanOp P c h α r₁ v π δ) := rfl

@[simp, grind =] lemma isDiscountedBellmanSol_iff {P : Measure Ω} {d : ℕ} {c h : Fin d → ℝ}
    {γ α : ℝ} {r₁ : Ω → Fin d → ℝ} {v : (Fin d → ℝ) → ℝ → ℝ} :
    IsDiscountedBellmanSol P c h γ α r₁ v ↔ ∀ π ∈ PortfolioSimplex d,
      ∀ δ ∈ discountedParamSet γ, v π δ = discountedBellmanOp P c h α r₁ v π δ := Iff.rfl

/-- Continuity and uniform boundedness of a value function on $\mathcal{S} \times \Gamma$. -/
def IsContBdd {d : ℕ} (γ : ℝ) (v : (Fin d → ℝ) → ℝ → ℝ) (M : ℝ) : Prop :=
  ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v p.1 p.2)
    (PortfolioSimplex d ×ˢ discountedParamSet γ) ∧
  ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |v π δ| ≤ M

lemma isContBdd_zero {d : ℕ} (γ : ℝ) : IsContBdd (d := d) γ (fun _ _ ↦ 0) 0 :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ by simp⟩

/-- Single-action objective inside the discounted Bellman operator $T_\alpha$. -/
noncomputable def discountedBellmanInner (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ)
    (α : ℝ) (r₁ : Ω → Fin d → ℝ) (v : (Fin d → ℝ) → ℝ → ℝ) (π π' : Fin d → ℝ) (δ : ℝ) : ℝ :=
  δ * entropicUtility P δ (fun ω ↦
    Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
      δ⁻¹ * v (relativeShift π' (expVec (r₁ ω))) (δ * Real.exp (-α)))

lemma discountedBellmanInner_def (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ)
    (α : ℝ) (r₁ : Ω → Fin d → ℝ) (v : (Fin d → ℝ) → ℝ → ℝ) (π π' : Fin d → ℝ) (δ : ℝ) :
    discountedBellmanInner P c h α r₁ v π π' δ = δ * entropicUtility P δ (fun ω ↦
      Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
        δ⁻¹ * v (relativeShift π' (expVec (r₁ ω))) (δ * Real.exp (-α))) := rfl

private lemma mul_sSup_image {ι : Type*} {K : Set ι} (hK : K.Nonempty) {c : ℝ} (hc : 0 < c)
    {f : ι → ℝ} (hf : BddAbove (f '' K)) : c * sSup (f '' K) = sSup ((fun x ↦ c * f x) '' K) := by
  have hcf : BddAbove ((fun x ↦ c * f x) '' K) := ⟨c * sSup (f '' K), by
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hf (Set.mem_image_of_mem f hx)) hc.le⟩
  refine le_antisymm ?_ ?_
  · rw [← le_div_iff₀' hc]; refine csSup_le (hK.image f) ?_
    rintro _ ⟨x, hx, rfl⟩; rw [le_div_iff₀' hc]; exact le_csSup hcf (Set.mem_image_of_mem _ hx)
  · refine csSup_le (hK.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hf (Set.mem_image_of_mem f hx)) hc.le

private lemma measurable_discountedBellmanArg {d : ℕ} {γ : ℝ} {r₁ : Ω → Fin d → ℝ}
    (hr₁ : Measurable r₁) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ))
    {π' : Fin d → ℝ} (hπ' : π' ∈ PortfolioSimplex d) {δ' : ℝ} (hδ' : δ' ∈ discountedParamSet γ) :
    Measurable (fun ω ↦ v (relativeShift π' (expVec (r₁ ω))) δ') := by
  let S : Set ((Fin d → ℝ) × ℝ) := PortfolioSimplex d ×ˢ discountedParamSet γ
  have hv_meas : Measurable (S.domRestrict (fun p : (Fin d → ℝ) × ℝ ↦ v p.1 p.2)) :=
    (continuousOn_iff_continuous_domRestrict.mp hv_cont).measurable
  have h_pair_meas : Measurable (fun ω ↦ (relativeShift π' (expVec (r₁ ω)), δ')) :=
    (measurable_relativeShift_expVec.comp (measurable_const.prodMk hr₁)).prodMk measurable_const
  exact hv_meas.comp (Measurable.subtype_mk (p := (· ∈ S)) h_pair_meas
    (h := fun ω ↦ ⟨relativeShift_expVec_mem_portfolioSimplex hπ' _, hδ'⟩))

private lemma integrable_exp_discountedBellmanArg {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α M : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : IsContBdd γ v M) (hα : 0 < α) {π π' : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d)
    (hπ' : π' ∈ PortfolioSimplex d) {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    Integrable (fun ω ↦ Real.exp (δ *
      (Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
        δ⁻¹ * v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))))) P := by
  have hδ' := mul_exp_neg_mem_discountedParamSet hδ hα
  have h_meas := Real.continuous_exp.measurable.comp ((measurable_const (a := δ)).mul
    ((measurable_stepLog c h (hr.measurable 1) π π').add ((measurable_const (a := δ⁻¹)).mul
      (measurable_discountedBellmanArg (hr.measurable 1) hv.1 hπ' hδ'))))
  refine ((integrable_exp_stepLog hr hch hδ.1 hπ hπ').mul_const (Real.exp M)).mono'
    h_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show δ * (Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
      δ⁻¹ * v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))) =
      δ * (Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π')) +
        v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α)) by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hδ.2, one_mul], Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans
    (hv.2 _ (relativeShift_expVec_mem_portfolioSimplex hπ' _) _ hδ'))) (Real.exp_pos _).le

lemma integrable_exp_log_dot_add_v {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α M : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : IsContBdd γ v M) (hα : 0 < α) {π π' : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d)
    (hπ' : π' ∈ PortfolioSimplex d) {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    Integrable (fun ω ↦ Real.exp (δ * Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
      v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α)))) P := by
  have h_fac : (fun ω ↦ Real.exp (δ * Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
      v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α)))) =
      fun ω ↦ Real.exp (-(δ * Real.log (capitalDecay c h π π'))) *
        Real.exp (δ * (Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
          δ⁻¹ * v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α)))) := by
    ext ω; rw [← Real.exp_add]; congr 1
    rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hδ.2, one_mul]; ring
  rw [h_fac]; exact (integrable_exp_discountedBellmanArg hr hch hv hα hπ hπ' hδ).const_mul _

lemma discountedBellmanInner_eq_add_log {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α M : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : IsContBdd γ v M) (hα : 0 < α) {π π' : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d)
    (hπ' : π' ∈ PortfolioSimplex d) {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    discountedBellmanInner P c h α (r 1) v π π' δ = δ * Real.log (capitalDecay c h π π') +
      Real.log (∫ ω, Real.exp (δ * Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
        v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))) ∂P) := by
  have h_rew : (fun ω ↦ Real.exp (δ * (Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
      Real.log (capitalDecay c h π π') +
        δ⁻¹ * v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))))) =
      fun ω ↦ Real.exp (δ * Real.log (capitalDecay c h π π')) *
        Real.exp (δ * Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
          v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))) := by
    ext ω; rw [← Real.exp_add]; congr 1
    rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hδ.2, one_mul]; ring
  rw [discountedBellmanInner, entropicUtility_eq_inv_mul_log P hδ.2, h_rew, integral_const_mul,
    Real.log_mul (Real.exp_pos _).ne'
      (integral_exp_pos (integrable_exp_log_dot_add_v hr hch hv hα hπ hπ' hδ)).ne',
    Real.log_exp, ← mul_assoc, mul_inv_cancel₀ hδ.2, one_mul]

private lemma abs_discountedBellmanInner_sub_le {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α Mu Mw D : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {u w : (Fin d → ℝ) → ℝ → ℝ}
    (hu : IsContBdd γ u Mu) (hw : IsContBdd γ w Mw) (hα : 0 < α) {π π' : Fin d → ℝ}
    (hπ : π ∈ PortfolioSimplex d) (hπ' : π' ∈ PortfolioSimplex d) {δ : ℝ}
    (hδ : δ ∈ discountedParamSet γ)
    (h_diff : ∀ x ∈ PortfolioSimplex d, |u x (δ * Real.exp (-α)) - w x (δ * Real.exp (-α))| ≤ D) :
    |discountedBellmanInner P c h α (r 1) u π π' δ -
      discountedBellmanInner P c h α (r 1) w π π' δ| ≤ D := by
  have h_one_side : ∀ {u' w' : (Fin d → ℝ) → ℝ → ℝ} {M₁ M₂ : ℝ},
      IsContBdd γ u' M₁ → IsContBdd γ w' M₂ →
      (∀ x ∈ PortfolioSimplex d, |u' x (δ * Real.exp (-α)) - w' x (δ * Real.exp (-α))| ≤ D) →
      entropicUtility P δ (fun ω ↦ Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
          Real.log (capitalDecay c h π π') +
          δ⁻¹ * u' (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))) ≤
        entropicUtility P δ (fun ω ↦ Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
          Real.log (capitalDecay c h π π') +
          δ⁻¹ * w' (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α))) + |δ⁻¹| * D := by
    intro u' w' M₁ M₂ hu' hw' hd'
    have hint_w := integrable_exp_discountedBellmanArg hr hch hw' hα hπ hπ' hδ
    have h_pt : ∀ ω, Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
        δ⁻¹ * u' (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α)) ≤
        Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
          δ⁻¹ * w' (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α)) + |δ⁻¹| * D := by
      intro ω; have hd := abs_le.mp (hd' _ (relativeShift_expVec_mem_portfolioSimplex hπ' (r 1 ω)))
      rcases le_total δ⁻¹ 0 with hinv | hinv
      · rw [abs_of_nonpos hinv]; nlinarith
      · rw [abs_of_nonneg hinv]; nlinarith
    have hint_w_shift : Integrable (fun ω ↦ Real.exp (δ *
        (Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
          δ⁻¹ * w' (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α)) + |δ⁻¹| * D))) P := by
      have h_eq : (fun ω ↦ Real.exp (δ * (Real.log (π' ⬝ᵥ expVec (r 1 ω)) +
          Real.log (capitalDecay c h π π') +
            δ⁻¹ * w' (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α)) + |δ⁻¹| * D))) =
          fun ω ↦ Real.exp (δ * (|δ⁻¹| * D)) * Real.exp (δ *
            (Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
              δ⁻¹ * w' (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α)))) := by
        ext ω; rw [mul_add, Real.exp_add, mul_comm]
      rw [h_eq]; exact hint_w.const_mul _
    exact (entropicUtility_mono P hδ.2
      (integrable_exp_discountedBellmanArg hr hch hu' hα hπ hπ' hδ)
      hint_w_shift h_pt).trans_eq (entropicUtility_add_const P hδ.2 hint_w _)
  have h_hi := h_one_side hu hw h_diff
  have h_lo := h_one_side hw hu fun x hx ↦ by rw [abs_sub_comm]; exact h_diff x hx
  have h_abs : |δ| * (|δ⁻¹| * D) = D := by
    rw [← mul_assoc, ← abs_mul, mul_inv_cancel₀ hδ.2, abs_one, one_mul]
  rw [abs_le]; dsimp [discountedBellmanInner]
  rcases lt_or_gt_of_ne hδ.2 with hδ_neg | hδ_pos
  · rw [abs_of_neg hδ_neg] at h_abs
    exact ⟨by linarith [mul_le_mul_of_nonpos_left h_hi hδ_neg.le],
      by linarith [mul_le_mul_of_nonpos_left h_lo hδ_neg.le]⟩
  · rw [abs_of_pos hδ_pos] at h_abs
    exact ⟨by linarith [mul_le_mul_of_nonneg_left h_lo hδ_pos.le],
      by linarith [mul_le_mul_of_nonneg_left h_hi hδ_pos.le]⟩

private lemma abs_discountedBellmanInner_le {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α M : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : IsContBdd γ v M) (hα : 0 < α) {π π' : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d)
    (hπ' : π' ∈ PortfolioSimplex d) {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    |discountedBellmanInner P c h α (r 1) v π π' δ| ≤
      |δ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) + M := by
  have h_step := abs_discountedBellmanInner_sub_le hr hch hv (isContBdd_zero γ) hα hπ hπ' hδ
    fun x hx ↦ by
      simpa using hv.2 x hx (δ * Real.exp (-α)) (mul_exp_neg_mem_discountedParamSet hδ hα)
  have h_z_abs : |singleStepUtility P c h δ (r 1) π π'| ≤
      zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1) := by
    have _ := zLowerBound_le_singleStepUtility hr hch (ne_zero_of_mem_discountedParamSet hδ)
      hδ.1 hπ hπ'
    have _ := singleStepUtility_le_zUpperBound hr hch (ne_zero_of_mem_discountedParamSet hδ)
      hδ.1 hπ hπ'
    have _ := zLowerBound_nonpos P hch γ (r 1); have _ := zUpperBound_nonneg P c h γ (r 1)
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have h_zero_abs : |discountedBellmanInner P c h α (r 1) (fun _ _ ↦ 0) π π' δ| ≤
      |δ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) := by
    rw [show discountedBellmanInner P c h α (r 1) (fun _ _ ↦ 0) π π' δ =
        δ * singleStepUtility P c h δ (r 1) π π' by
      simp [discountedBellmanInner, singleStepUtility], abs_mul]
    exact mul_le_mul_of_nonneg_left h_z_abs (abs_nonneg δ)
  have h_tri := abs_add_le
    (discountedBellmanInner P c h α (r 1) v π π' δ -
      discountedBellmanInner P c h α (r 1) (fun _ _ ↦ 0) π π' δ)
    (discountedBellmanInner P c h α (r 1) (fun _ _ ↦ 0) π π' δ)
  rw [sub_add_cancel] at h_tri; linarith

lemma bddAbove_signed_discountedBellmanInner {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α M : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : IsContBdd γ v M) (hα : 0 < α) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) {δ : ℝ}
    (hδ : δ ∈ discountedParamSet γ) (s : ℝ) (hs : |s| ≤ 1) :
    BddAbove ((fun π' ↦ s * discountedBellmanInner P c h α (r 1) v π π' δ) ''
      PortfolioSimplex d) := by
  refine ⟨|δ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) + M, ?_⟩
  rintro _ ⟨π', hπ', rfl⟩
  have h1 := mul_le_mul hs (abs_discountedBellmanInner_le hr hch hv hα hπ hπ' hδ)
    (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at h1; exact (le_abs_self _).trans h1

private lemma bddAbove_entropicArg_of_bdd {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α M : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : IsContBdd γ v M) (hα : 0 < α) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) {δ : ℝ}
    (hδ : δ ∈ discountedParamSet γ) :
    BddAbove ((fun π' ↦ entropicUtility P δ (fun ω ↦
      Real.log (π' ⬝ᵥ expVec (r 1 ω)) + Real.log (capitalDecay c h π π') +
        δ⁻¹ * v (relativeShift π' (expVec (r 1 ω))) (δ * Real.exp (-α)))) ''
      PortfolioSimplex d) := by
  refine ⟨|δ⁻¹| * (|δ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) + M), ?_⟩
  rintro _ ⟨π', hπ', rfl⟩
  have hmul := mul_le_mul_of_nonneg_left
    (abs_discountedBellmanInner_le hr hch hv hα hπ hπ' hδ) (abs_nonneg δ⁻¹)
  dsimp [discountedBellmanInner] at hmul
  rw [← abs_mul, ← mul_assoc, inv_mul_cancel₀ hδ.2, one_mul] at hmul
  exact (le_abs_self _).trans hmul

lemma discountedBellmanOp_eq_of_pos_of_bdd {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α M : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : IsContBdd γ v M) (hα : 0 < α) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) {δ : ℝ}
    (hδ : δ ∈ discountedParamSet γ) (hδ_pos : 0 < δ) :
    discountedBellmanOp P c h α (r 1) v π δ =
      sSup ((fun π' ↦ discountedBellmanInner P c h α (r 1) v π π' δ) '' PortfolioSimplex d) := by
  rw [discountedBellmanOp_def, mul_sSup_image (portfolioSimplex_nonempty d) hδ_pos
    (bddAbove_entropicArg_of_bdd hr hch hv hα hπ hδ)]; rfl

lemma discountedBellmanOp_eq_of_neg_of_bdd {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α M : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : IsContBdd γ v M) (hα : 0 < α) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) {δ : ℝ}
    (hδ : δ ∈ discountedParamSet γ) (hδ_neg : δ < 0) :
    discountedBellmanOp P c h α (r 1) v π δ = -sSup
      ((fun π' ↦ -discountedBellmanInner P c h α (r 1) v π π' δ) '' PortfolioSimplex d) := by
  rw [discountedBellmanOp_def, show δ * sSup _ = -((-δ) * sSup _) by ring,
    mul_sSup_image (portfolioSimplex_nonempty d) (neg_pos.mpr hδ_neg)
      (bddAbove_entropicArg_of_bdd hr hch hv hα hπ hδ)]
  congr 2; ext y; simp only [Set.mem_image]
  exact exists_congr fun π' ↦ and_congr_right fun _ ↦ by rw [discountedBellmanInner, neg_mul]

private lemma abs_sSup_image_sub_le {ι : Type*} {K : Set ι} (hK_ne : K.Nonempty)
    {f g : ι → ℝ} (hf_bdd : BddAbove (f '' K)) (hg_bdd : BddAbove (g '' K)) {D : ℝ}
    (h_diff : ∀ x ∈ K, |f x - g x| ≤ D) : |sSup (f '' K) - sSup (g '' K)| ≤ D := by
  have h_le : ∀ a b : ι → ℝ, BddAbove (b '' K) → (∀ x ∈ K, a x - b x ≤ D) →
      sSup (a '' K) - sSup (b '' K) ≤ D := fun a b hb hsub ↦ by
    rw [sub_le_iff_le_add']; refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩; linarith [hsub x hx, le_csSup hb (Set.mem_image_of_mem _ hx)]
  have h_rev : ∀ x ∈ K, g x - f x ≤ D := fun x hx ↦ by linarith [(abs_le.mp (h_diff x hx)).1]
  rw [abs_le]
  exact ⟨by linarith [h_le g f hf_bdd h_rev],
    h_le f g hg_bdd fun x hx ↦ (abs_le.mp (h_diff x hx)).2⟩

/-- One-step sup-norm non-expansiveness of $T_\alpha$: for any $\pi \in \mathcal{S}$ and
$\delta \in \Gamma$, $|T_\alpha u(\pi, \delta) - T_\alpha w(\pi, \delta)| \le
\sup_{x \in \mathcal{S}} |u(x, \delta e^{-\alpha}) - w(x, \delta e^{-\alpha})|$. -/
theorem abs_discountedBellmanOp_sub_le {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hch : IsValidCostRates c h) {u w : (Fin d → ℝ) → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ u p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ))
    {Mu : ℝ} (hu_bdd : ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |u π δ| ≤ Mu)
    (hw_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ w p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ))
    {Mw : ℝ} (hw_bdd : ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |w π δ| ≤ Mw)
    (hα : 0 < α) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) {δ : ℝ}
    (hδ : δ ∈ discountedParamSet γ) {D : ℝ} (_hD_nonneg : 0 ≤ D)
    (h_diff : ∀ x ∈ PortfolioSimplex d, |u x (δ * Real.exp (-α)) - w x (δ * Real.exp (-α))| ≤ D) :
    |discountedBellmanOp P c h α (r 1) u π δ - discountedBellmanOp P c h α (r 1) w π δ| ≤ D := by
  have hu : IsContBdd γ u Mu := ⟨hu_cont, hu_bdd⟩; have hw : IsContBdd γ w Mw := ⟨hw_cont, hw_bdd⟩
  have h_in_diff : ∀ π' ∈ PortfolioSimplex d, |discountedBellmanInner P c h α (r 1) u π π' δ -
      discountedBellmanInner P c h α (r 1) w π π' δ| ≤ D :=
    fun π' hπ' ↦ abs_discountedBellmanInner_sub_le hr hch hu hw hα hπ hπ' hδ h_diff
  rcases lt_or_gt_of_ne hδ.2 with hδ_neg | hδ_pos
  · rw [discountedBellmanOp_eq_of_neg_of_bdd hr hch hu hα hπ hδ hδ_neg,
      discountedBellmanOp_eq_of_neg_of_bdd hr hch hw hα hπ hδ hδ_neg, neg_sub_neg]
    exact abs_sSup_image_sub_le (portfolioSimplex_nonempty d)
      (by simpa using bddAbove_signed_discountedBellmanInner hr hch hw hα hπ hδ (-1) (by simp))
      (by simpa using bddAbove_signed_discountedBellmanInner hr hch hu hα hπ hδ (-1) (by simp))
      fun π' hπ' ↦ by rw [neg_sub_neg]; exact h_in_diff π' hπ'
  · rw [discountedBellmanOp_eq_of_pos_of_bdd hr hch hu hα hπ hδ hδ_pos,
      discountedBellmanOp_eq_of_pos_of_bdd hr hch hw hα hπ hδ hδ_pos]
    exact abs_sSup_image_sub_le (portfolioSimplex_nonempty d)
      (by simpa using bddAbove_signed_discountedBellmanInner hr hch hu hα hπ hδ 1 (by simp))
      (by simpa using bddAbove_signed_discountedBellmanInner hr hch hw hα hπ hδ 1 (by simp))
      h_in_diff

lemma abs_discountedBellmanOp_zero_le_of_delta {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) (hα : 0 < α)
    {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    |discountedBellmanOp P c h α (r 1) (fun _ _ ↦ 0) π δ| ≤
      |δ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) := by
  have h_sup_bound : ∀ s : ℝ, |s| ≤ 1 → |sSup ((fun π' ↦
      s * discountedBellmanInner P c h α (r 1) (fun _ _ ↦ 0) π π' δ) '' PortfolioSimplex d)| ≤
      |δ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) := by
    intro s hs
    have hbdd := bddAbove_signed_discountedBellmanInner hr hch (isContBdd_zero γ) hα hπ hδ s hs
    have h_pt : ∀ π' ∈ PortfolioSimplex d,
        |s * discountedBellmanInner P c h α (r 1) (fun _ _ ↦ 0) π π' δ| ≤
          |δ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) := fun π' hπ' ↦ by
      rw [abs_mul]; simpa using mul_le_mul hs
        (by simpa using abs_discountedBellmanInner_le hr hch (isContBdd_zero γ) hα hπ hπ' hδ)
        (abs_nonneg _) zero_le_one
    have _ := le_csSup hbdd (Set.mem_image_of_mem _ (uniformWeight_mem_portfolioSimplex d))
    have _ := (abs_le.mp (h_pt _ (uniformWeight_mem_portfolioSimplex d))).1
    rw [abs_le]; refine ⟨by linarith, csSup_le ((portfolioSimplex_nonempty d).image _) ?_⟩
    rintro _ ⟨π', hπ', rfl⟩; exact (abs_le.mp (h_pt π' hπ')).2
  rcases lt_or_gt_of_ne hδ.2 with hδ_neg | hδ_pos
  · rw [discountedBellmanOp_eq_of_neg_of_bdd hr hch (isContBdd_zero γ) hα hπ hδ hδ_neg, abs_neg]
    simpa using h_sup_bound (-1) (by simp)
  · rw [discountedBellmanOp_eq_of_pos_of_bdd hr hch (isContBdd_zero γ) hα hπ hδ hδ_pos]
    simpa using h_sup_bound 1 (by simp)

/-- Boundedness of $T_\alpha v$ for continuous bounded $v$ on $\mathcal{S} \times \Gamma$:
$|T_\alpha v(\pi, \delta)| \le |\gamma|(z^+ - z^-) + M$. -/
theorem abs_discountedBellmanOp_le {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ))
    {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hv_bdd : ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |v π δ| ≤ M) (hα : 0 < α)
    {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) {δ : ℝ} (hδ : δ ∈ discountedParamSet γ) :
    |discountedBellmanOp P c h α (r 1) v π δ| ≤
      |γ| * (zUpperBound P c h γ (r 1) - zLowerBound P c h γ (r 1)) + M := by
  have h0_b : ∀ x ∈ PortfolioSimplex d, ∀ t ∈ discountedParamSet γ, |(0 : ℝ)| ≤ 0 := by simp
  have h_diff := abs_discountedBellmanOp_sub_le hr hch hv_cont hv_bdd continuousOn_const h0_b
    hα hπ hδ hM_nonneg fun x hx ↦ by
      simpa using hv_bdd x hx (δ * Real.exp (-α)) (mul_exp_neg_mem_discountedParamSet hδ hα)
  have _ := abs_discountedBellmanOp_zero_le_of_delta hr hch hα hπ hδ
  have _ := mul_le_mul_of_nonneg_right (abs_le_abs_of_mem_discountedParamSet hδ)
    (sub_nonneg.mpr (zLowerBound_le_zUpperBound P hch γ (r 1)))
  have h_tri := abs_add_le
    (discountedBellmanOp P c h α (r 1) v π δ - discountedBellmanOp P c h α (r 1) (fun _ _ ↦ 0) π δ)
    (discountedBellmanOp P c h α (r 1) (fun _ _ ↦ 0) π δ)
  rw [sub_add_cancel] at h_tri; linarith

private lemma continuousOn_sSup_image {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {E : Set α} {K : Set β} (hK_comp : IsCompact K)
    {F : α → β → ℝ} (hF : ContinuousOn (fun q : α × β ↦ F q.1 q.2) (E ×ˢ K)) :
    ContinuousOn (fun x ↦ sSup ((fun y ↦ F x y) '' K)) E := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g : E → K → ℝ := fun x y ↦ F x.1 y.1
  have hg_cont : Continuous ↿g := (continuousOn_iff_continuous_domRestrict.mp hF).comp
    (((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk fun q ↦ ⟨q.1.2, q.2.2⟩)
  refine ((isCompact_iff_isCompact_univ.mp hK_comp).continuous_sSup hg_cont).congr fun x ↦ ?_
  dsimp [Set.domRestrict, g]; congr 1; ext r; simp

private lemma exp_delta_log_dot_le {d : ℕ} [NeZero d] {γ δ : ℝ} (hδ : δ ∈ discountedParamSet γ)
    {π' : Fin d → ℝ} (hπ' : π' ∈ PortfolioSimplex d) (r₁ : Fin d → ℝ) :
    Real.exp (δ * Real.log (π' ⬝ᵥ expVec r₁)) ≤
      1 + Real.exp (γ * minLogReturn r₁) + Real.exp (γ * maxLogReturn r₁) := by
  have h_of_max : ∀ x y : ℝ, x ≤ max 0 y → Real.exp x ≤ 1 + Real.exp y := fun x y hxy ↦ by
    rcases le_max_iff.mp hxy with hx0 | hxy'
    · linarith [Real.exp_le_one_iff.mpr hx0, Real.exp_pos y]
    · linarith [Real.exp_le_exp.mpr hxy']
  rcases le_total δ 0 with hδ0 | hδ0
  · have _ : Real.exp (δ * minLogReturn r₁) ≤ 1 + Real.exp (γ * minLogReturn r₁) :=
      h_of_max (δ * minLogReturn r₁) (γ * minLogReturn r₁) (by
        rcases le_total γ 0 with hγ0 | hγ0
        · have hγ_le : γ ≤ δ := by simpa [min_eq_right hγ0] using hδ.1.1
          rcases le_total (minLogReturn r₁) 0 with hm0 | hm0
          · exact (mul_le_mul_of_nonpos_right hγ_le hm0).trans (le_max_right 0 _)
          · exact (mul_nonpos_of_nonpos_of_nonneg hδ0 hm0).trans (le_max_left 0 _)
        · have h0_le : 0 ≤ δ := by simpa [min_eq_left hγ0] using hδ.1.1
          rw [le_antisymm hδ0 h0_le, zero_mul]; exact le_max_left 0 _)
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (minLogReturn_le_log_dotProduct_expVec hπ' r₁) hδ0), Real.exp_pos (γ * maxLogReturn r₁)]
  · have _ : Real.exp (δ * maxLogReturn r₁) ≤ 1 + Real.exp (γ * maxLogReturn r₁) :=
      h_of_max (δ * maxLogReturn r₁) (γ * maxLogReturn r₁) (by
        rcases le_total γ 0 with hγ0 | hγ0
        · have hle0 : δ ≤ 0 := by simpa [max_eq_left hγ0] using hδ.1.2
          rw [le_antisymm hle0 hδ0, zero_mul]; exact le_max_left 0 _
        · have h_le : δ ≤ γ := by simpa [max_eq_right hγ0] using hδ.1.2
          rcases le_total (maxLogReturn r₁) 0 with hm0 | hm0
          · exact (mul_nonpos_of_nonneg_of_nonpos hδ0 hm0).trans (le_max_left 0 _)
          · exact (mul_le_mul_of_nonneg_right h_le hm0).trans (le_max_right 0 _))
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (log_dotProduct_expVec_le_maxLogReturn hπ' r₁) hδ0), Real.exp_pos (γ * minLogReturn r₁)]

private lemma continuousOn_discountedBellmanInner {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α M : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv : IsContBdd γ v M) (hα : 0 < α) :
    ContinuousOn (fun q : ((Fin d → ℝ) × ℝ) × (Fin d → ℝ) ↦
      discountedBellmanInner P c h α (r 1) v q.1.1 q.2 q.1.2)
      ((PortfolioSimplex d ×ˢ discountedParamSet γ) ×ˢ PortfolioSimplex d) := by
  let Dom := (PortfolioSimplex d ×ˢ discountedParamSet γ) ×ˢ PortfolioSimplex d
  have h_log_s : ContinuousOn (fun q : ((Fin d → ℝ) × ℝ) × (Fin d → ℝ) ↦
      q.1.2 * Real.log (capitalDecay c h q.1.1 q.2)) Dom := by
    have h_pair : ContinuousOn (fun q : ((Fin d → ℝ) × ℝ) × (Fin d → ℝ) ↦ (q.1.1, q.2)) Dom :=
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
    have h_dec := (continuousOn_log_capitalDecay hch).comp' h_pair fun q hq ↦ ⟨hq.1.1, hq.2⟩
    exact ContinuousOn.mul (continuous_snd.comp continuous_fst).continuousOn h_dec
  let I_fn : ((Fin d → ℝ) × ℝ) × (Fin d → ℝ) → ℝ := fun q ↦
    ∫ ω, Real.exp (q.1.2 * Real.log (q.2 ⬝ᵥ expVec (r 1 ω)) +
      v (relativeShift q.2 (expVec (r 1 ω))) (q.1.2 * Real.exp (-α))) ∂P
  have h_I_cont : ContinuousOn I_fn Dom := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_seqContinuous.mpr fun u q h_tendsto ↦ ?_
    let f : ℕ → Ω → ℝ := fun n ω ↦
      Real.exp ((u n).1.1.2 * Real.log ((u n).1.2 ⬝ᵥ expVec (r 1 ω)) +
        v (relativeShift (u n).1.2 (expVec (r 1 ω))) ((u n).1.1.2 * Real.exp (-α)))
    let B : Ω → ℝ := fun ω ↦
      (1 + Real.exp (γ * minLogReturn (r 1 ω)) + Real.exp (γ * maxLogReturn (r 1 ω))) * Real.exp M
    have hγ_mem : γ ∈ Set.Icc (min 0 γ) (max 0 γ) := ⟨min_le_right 0 γ, le_max_right 0 γ⟩
    have hB_int : Integrable B P :=
      (((integrable_const (1 : ℝ)).add (integrable_exp_minLogReturn_at1 hr hγ_mem)).add
        (integrable_exp_maxLogReturn_at1 hr hγ_mem)).mul_const (Real.exp M)
    have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) P := fun n ↦ by
      have h_log_m : Measurable (fun ω ↦ Real.log ((u n).1.2 ⬝ᵥ expVec (r 1 ω))) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp
            ((measurable_pi_apply i).comp (hr.measurable 1))))
      exact (Real.continuous_exp.measurable.comp ((measurable_const.mul h_log_m).add
        (measurable_discountedBellmanArg (hr.measurable 1) hv.1 (u n).2.2
          (mul_exp_neg_mem_discountedParamSet (u n).2.1.2 hα)))).aestronglyMeasurable
    have h_dom : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ B ω := by
      intro n; filter_upwards with ω; dsimp [f, B]; rw [abs_of_pos (Real.exp_pos _), Real.exp_add]
      exact mul_le_mul (exp_delta_log_dot_le (u n).2.1.2 (u n).2.2 (r 1 ω))
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hv.2 _
          (relativeShift_expVec_mem_portfolioSimplex (u n).2.2 _) _
          (mul_exp_neg_mem_discountedParamSet (u n).2.1.2 hα))))
        (Real.exp_pos _).le (by positivity)
    have h_pt : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (nhds
        (Real.exp (q.1.1.2 * Real.log (q.1.2 ⬝ᵥ expVec (r 1 ω)) +
          v (relativeShift q.1.2 (expVec (r 1 ω))) (q.1.1.2 * Real.exp (-α))))) := by
      filter_upwards with ω
      have h_val := continuous_subtype_val.continuousAt.tendsto.comp h_tendsto
      have h_dot := ((continuous_id.dotProduct
        (continuous_const (y := expVec (r 1 ω)))).continuousAt.tendsto).comp h_val.snd_nhds
      have h_log_dot := (Real.continuousAt_log
        (dotProduct_expVec_pos q.2.2 (r 1 ω)).ne').tendsto.comp h_dot
      have h_shift :=
        ((continuousOn_relativeShift_expVec (r 1 ω)).continuousWithinAt q.2.2).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_val.snd_nhds
            (Eventually.of_forall fun n ↦ (u n).2.2))
      have h_v_lim :=
        (hv.1.continuousWithinAt ⟨relativeShift_expVec_mem_portfolioSimplex q.2.2 _,
          mul_exp_neg_mem_discountedParamSet q.2.1.2 hα⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (h_shift.prodMk_nhds (h_val.fst_nhds.snd_nhds.mul tendsto_const_nhds))
            (Eventually.of_forall fun n ↦ ⟨relativeShift_expVec_mem_portfolioSimplex (u n).2.2 _,
              mul_exp_neg_mem_discountedParamSet (u n).2.1.2 hα⟩))
      exact Real.continuous_exp.continuousAt.tendsto.comp
        ((h_val.fst_nhds.snd_nhds.mul h_log_dot).add h_v_lim)
    exact tendsto_integral_of_dominated_convergence B hf_meas hB_int h_dom h_pt
  have h_I_pos : ∀ q ∈ Dom, 0 < I_fn q := fun q hq ↦
    integral_exp_pos (integrable_exp_log_dot_add_v hr hch hv hα hq.1.1 hq.2 hq.1.2)
  exact (h_log_s.add (ContinuousOn.log h_I_cont fun q hq ↦ (h_I_pos q hq).ne')).congr
    fun q hq ↦ discountedBellmanInner_eq_add_log hr hch hv hα hq.1.1 hq.2 hq.1.2

/-- $C$-Feller continuity property of $T_\alpha$: if $v$ is continuous and bounded on
$\mathcal{S} \times \Gamma$, then $T_\alpha v$ is continuous on $\mathcal{S} \times \Gamma$. -/
theorem continuousOn_discountedBellmanOp {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    [NeZero d] {c h : Fin d → ℝ} {γ α : ℝ} {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (hch : IsValidCostRates c h) {v : (Fin d → ℝ) → ℝ → ℝ}
    (hv_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ v p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ))
    {M : ℝ} (_hM_nonneg : 0 ≤ M)
    (hv_bdd : ∀ π ∈ PortfolioSimplex d, ∀ δ ∈ discountedParamSet γ, |v π δ| ≤ M) (hα : 0 < α) :
    ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ discountedBellmanOp P c h α (r 1) v p.1 p.2)
      (PortfolioSimplex d ×ˢ discountedParamSet γ) := by
  have hv : IsContBdd γ v M := ⟨hv_cont, hv_bdd⟩
  let F : ((Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ := fun p π' ↦
    discountedBellmanInner P c h α (r 1) v p.1 π' p.2
  have h_inner_cont := continuousOn_discountedBellmanInner hr hch hv hα
  have h_pos_cont := continuousOn_sSup_image (isCompact_portfolioSimplex d) (F := F) h_inner_cont
  have h_neg_cont := (continuousOn_sSup_image (isCompact_portfolioSimplex d)
    (F := fun p π' ↦ -F p π') h_inner_cont.neg).neg
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun u p h_tendsto ↦ ?_
  have h_val := continuous_subtype_val.continuousAt.tendsto.comp h_tendsto
  have h_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_val
    (Eventually.of_forall fun n ↦ (u n).2)
  rcases lt_or_gt_of_ne p.2.2.2 with hδ_neg | hδ_pos
  · have h_lim := (h_neg_cont.continuousWithinAt p.2).tendsto.comp h_within
    dsimp [F] at h_lim
    rw [← discountedBellmanOp_eq_of_neg_of_bdd hr hch hv hα p.2.1 p.2.2 hδ_neg] at h_lim
    refine h_lim.congr' ?_
    filter_upwards [h_val.snd_nhds.eventually (Iio_mem_nhds hδ_neg)] with n hn
    exact (discountedBellmanOp_eq_of_neg_of_bdd hr hch hv hα (u n).2.1 (u n).2.2 hn).symm
  · have h_lim := (h_pos_cont.continuousWithinAt p.2).tendsto.comp h_within
    dsimp [F] at h_lim
    rw [← discountedBellmanOp_eq_of_pos_of_bdd hr hch hv hα p.2.1 p.2.2 hδ_pos] at h_lim
    refine h_lim.congr' ?_
    filter_upwards [h_val.snd_nhds.eventually (Ioi_mem_nhds hδ_pos)] with n hn
    exact (discountedBellmanOp_eq_of_pos_of_bdd hr hch hv hα (u n).2.1 (u n).2.2 hn).symm

end DiscountedBellmanOp

end Papers.arxiv_2201_02828
