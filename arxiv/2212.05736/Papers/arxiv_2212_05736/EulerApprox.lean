module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of mean
field type control system with major agent", arXiv:2212.05736 (v1),
https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md.
-/

public import Papers.arxiv_2212_05736.Trajectories

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Kernel.Integral

/-!
# Euler-Delay Approximations and A Priori Estimates

Formalizes the Peano-type Euler-delay approximation scheme `(16)`–`(18)` and uniform a priori
bounds and Lipschitz estimates (Lemmas 5.1–5.5) from Section 5 of
Yurii Averboukh, *"Stability analysis of mean field type control system with major agent"*
(`arXiv:2212.05736v1`, `averboukh-stability_DI_ab.tex`):

* Grid `stepTime`, `gridPt`, delayed time `delayTime`, and recursive approximations
  `eulerApproxMinor`, `eulerApproxMajor`, `eulerApproxCurve`, `eulerApproxMeasure`,
  `eulerApproxLaw` satisfying `(16)`–`(18)` (`eulerApproxMajor_eq_add_integral`,
  `eulerApproxMinor_eq_add_integral`).
* Lemma 5.1 (`\label{lm:ineq_last_two}`, `norm_eulerApproxMajor_add_momentNorm_le`) and
  Lemma 5.2 (`\label{lm:ineq_x_N}`, `norm_eulerApproxMinor_le`), repairing the paper's draft
  prefactor $t + \|y_0\| + 2\varsigma_p(m_0)$ and exponent $2At$ to
  $(2At + \|y_0\| + \varsigma_p(m_0))e^{3At}$.
* Corollary 5.3 (`lipschitzWith_eulerApproxMajor`), Corollary 5.4
  (`lipschitzWith_eulerApproxMeasure`), and Lemma 5.5
  (`lipschitzWith_eulerApproxMinor_of_norm_le`).
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

section GridAndDelay

/-- Grid point $t_k^N = k T / N$ on $[0, T]$. -/
def stepTime {T : ℝ} (N k : ℕ) : ℝ := (k : ℝ) * T / (N : ℝ)

theorem stepTime_def {T : ℝ} (N k : ℕ) :
    stepTime (T := T) N k = (k : ℝ) * T / (N : ℝ) := by unfold stepTime; rfl

@[simp] theorem stepTime_zero {T : ℝ} (N : ℕ) : stepTime (T := T) N 0 = 0 := by simp
    [stepTime_def]

theorem stepTime_nonneg {T : ℝ} (hT : 0 ≤ T) (N k : ℕ) : 0 ≤ stepTime (T := T) N k := by
  rw [stepTime_def]; positivity

theorem stepTime_le_of_le {T : ℝ} (hT : 0 ≤ T) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    stepTime (T := T) N k ≤ T := by
  rw [stepTime_def, div_le_iff₀ (Nat.cast_pos.mpr hN)]
  nlinarith [show (k : ℝ) ≤ (N : ℝ) from Nat.cast_le.mpr hk]

theorem stepTime_self {T : ℝ} {N : ℕ} (hN : 0 < N) : stepTime (T := T) N N = T := by
  rw [stepTime_def, mul_div_cancel_left₀ T (Nat.cast_ne_zero.mpr hN.ne')]

theorem stepTime_succ_sub {T : ℝ} (N k : ℕ) :
    stepTime (T := T) N (k + 1) - stepTime (T := T) N k = T / (N : ℝ) := by
  simp only [stepTime_def, Nat.cast_add, Nat.cast_one]; ring

/-- Clamped grid point $\min(T, \max(0, t_k^N)) \in [0, T]$. -/
def gridPt {T : ℝ} (hT : 0 < T) (N k : ℕ) : TimeInterval T :=
  clampTime hT.le (stepTime (T := T) N k)

theorem gridPt_def {T : ℝ} (hT : 0 < T) (N k : ℕ) :
    gridPt hT N k = clampTime hT.le (stepTime (T := T) N k) := by unfold gridPt; rfl

@[simp] theorem gridPt_zero {T : ℝ} (hT : 0 < T) (N : ℕ) :
    gridPt hT N 0 = ⟨0, ⟨le_rfl, hT.le⟩⟩ := by
  rw [gridPt_def, stepTime_zero, clampTime_of_mem hT.le ⟨le_rfl, hT.le⟩]

theorem gridPt_val_of_le {T : ℝ} (hT : 0 < T) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    (gridPt hT N k).1 = stepTime (T := T) N k := by
  rw [gridPt_def, clampTime_of_mem hT.le ⟨stepTime_nonneg hT.le N k, stepTime_le_of_le hT.le hN
      hk⟩]

@[simp] theorem gridPt_self {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    gridPt hT N N = ⟨T, ⟨hT.le, le_rfl⟩⟩ := by
  ext; rw [gridPt_val_of_le hT hN le_rfl, stepTime_self hN]

/-- Delayed time $\min(T, \max(0, \tau - T / N)) \in [0, T]$ implementing constant extension for
$\tau < T / N$. -/
def delayTime {T : ℝ} (hT : 0 < T) {N : ℕ} (_hN : 0 < N) (τ : ℝ) : TimeInterval T :=
  ⟨max 0 (min T (τ - T / (N : ℝ))), le_max_left 0 _, max_le hT.le (min_le_left T _)⟩

@[simp] theorem delayTime_val {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (τ : ℝ) :
    (delayTime hT hN τ).1 = max 0 (min T (τ - T / (N : ℝ))) := by unfold delayTime; rfl

theorem delayTime_val_le_stepTime {T : ℝ} (hT : 0 < T) {N k : ℕ} (hN : 0 < N) {τ : ℝ}
    (hτ : τ ≤ stepTime (T := T) N (k + 1)) : (delayTime hT hN τ).1 ≤ stepTime (T := T) N k := by
  rw [delayTime_val, max_le_iff]
  have hsub := stepTime_succ_sub (T := T) N k
  exact ⟨stepTime_nonneg hT.le N k, min_le_of_right_le (by linarith)⟩

theorem delayTime_val_le_self {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ) :
    (delayTime hT hN τ).1 ≤ τ := by
  rw [delayTime_val, max_le_iff]
  have : 0 ≤ T / (N : ℝ) := div_nonneg hT.le (Nat.cast_nonneg N)
  exact ⟨hτ, min_le_of_right_le (by linarith)⟩

theorem lipschitzWith_delayTime {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    LipschitzWith 1 (delayTime hT hN) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, delayTime_val]
  calc |max 0 (min T (a - T / (N : ℝ))) - max 0 (min T (b - T / (N : ℝ)))|
      ≤ max |0 - 0| |min T (a - T / (N : ℝ)) - min T (b - T / (N : ℝ))| :=
        abs_max_sub_max_le_max _ _ _ _
    _ = |min T (a - T / (N : ℝ)) - min T (b - T / (N : ℝ))| := by simp
    _ ≤ max |T - T| |(a - T / (N : ℝ)) - (b - T / (N : ℝ))| := abs_min_sub_min_le_max _ _ _ _
    _ = |a - b| := by simp

theorem dist_delayTime_self_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) (q : TimeInterval T) :
    dist (delayTime hT hN q.1) q ≤ T / (N : ℝ) := by
  have hdiv : 0 ≤ T / (N : ℝ) := div_nonneg hT.le (Nat.cast_nonneg N)
  rw [Subtype.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr (delayTime_val_le_self hT hN q.2.1)), neg_sub]
  have h2 : q.1 - T / (N : ℝ) ≤ (delayTime hT hN q.1).1 := by
    rw [delayTime_val]; exact le_max_of_le_right (le_min (by linarith [q.2.2]) le_rfl)
  linarith

end GridAndDelay

section StepwiseConstruction

private lemma one_add_mul_exp_le_exp {c a t : ℝ} :
    (1 + c * (t - a)) * Real.exp (c * a) ≤ Real.exp (c * t) := by
  calc (1 + c * (t - a)) * Real.exp (c * a)
      ≤ Real.exp (c * (t - a)) * Real.exp (c * a) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (c * (t - a))])
          (Real.exp_nonneg _)
    _ = Real.exp (c * t) := by rw [← Real.exp_add]; congr 1; ring

private lemma linear_mul_exp_mono {a b c x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hxy : x ≤ y) (hx : 0 ≤ x) :
    (a * x + b) * Real.exp (c * x) ≤ (a * y + b) * Real.exp (c * y) :=
  mul_le_mul (by gcongr) (Real.exp_le_exp.mpr (by gcongr)) (Real.exp_nonneg _)
    (add_nonneg (mul_nonneg ha (hx.trans hxy)) hb)

private lemma eLpNorm_ofReal_const_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) {R : Ω → ℝ} (hR : ∀ ω, 0 ≤ R ω) :
    eLpNorm (fun ω ↦ ENNReal.ofReal (c * R ω)) p μ ≤
      ENNReal.ofReal c * eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ := by
  have h1 : eLpNorm (fun ω ↦ ENNReal.ofReal (c * R ω)) p μ = eLpNorm (fun ω ↦ c * R ω) p μ :=
    eLpNorm_ofReal (fun ω ↦ c * R ω) (ae_of_all _ fun ω ↦ mul_nonneg hc (hR ω))
  have h2 : eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ = eLpNorm R p μ :=
    eLpNorm_ofReal R (ae_of_all _ hR)
  rw [h1, h2]
  simpa [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal hc] using
    eLpNorm_const_smul_le (c := c) (f := R)

section DelayContinuity

variable {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
  [TopologicalSpace U] [TopologicalSpace V]

/-- Continuity of delayed `fI` integrand. -/
theorem continuous_fI_delay (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (x : CurveSpace T d)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d') :
    Continuous fun q : TimeInterval T × U ↦ f.fI q.1 (x (delayTime hT hN q.1.1))
      (m (delayTime hT hN q.1.1)) (y (delayTime hT hN q.1.1)) q.2 := by
  have hdel := (lipschitzWith_delayTime hT hN).continuous.comp
    (continuous_subtype_val.comp (continuous_fst : Continuous fun q : TimeInterval T × U ↦ q.1))
  exact f.continuous_fI.comp (continuous_fst.prodMk ((x.continuous.comp hdel).prodMk
    ((m.continuous.comp hdel).prodMk ((y.continuous.comp hdel).prodMk continuous_snd))))

/-- Continuity of delayed `fII` integrand. -/
theorem continuous_fII_delay (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (x : CurveSpace T d)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d') :
    Continuous fun q : TimeInterval T × V ↦ f.fII q.1 (x (delayTime hT hN q.1.1))
      (m (delayTime hT hN q.1.1)) (y (delayTime hT hN q.1.1)) q.2 := by
  have hdel := (lipschitzWith_delayTime hT hN).continuous.comp
    (continuous_subtype_val.comp (continuous_fst : Continuous fun q : TimeInterval T × V ↦ q.1))
  exact f.continuous_fII.comp (continuous_fst.prodMk ((x.continuous.comp hdel).prodMk
    ((m.continuous.comp hdel).prodMk ((y.continuous.comp hdel).prodMk continuous_snd))))

/-- Continuity of delayed `g` integrand. -/
theorem continuous_g_delay (hT : 0 < T) {N : ℕ} (hN : 0 < N) (g : MajorDynamics T p d d' V)
    (y : CurveSpace T d') (m : C(TimeInterval T, WassSpace p d)) :
    Continuous fun q : TimeInterval T × V ↦
      g.g q.1 (y (delayTime hT hN q.1.1)) (m (delayTime hT hN q.1.1)) q.2 := by
  have hdel := (lipschitzWith_delayTime hT hN).continuous.comp
    (continuous_subtype_val.comp (continuous_fst : Continuous fun q : TimeInterval T × V ↦ q.1))
  exact g.continuous_g.comp (continuous_fst.prodMk
    ((y.continuous.comp hdel).prodMk ((m.continuous.comp hdel).prodMk continuous_snd)))

end DelayContinuity

/-- Inductive state at step `k` of the Euler-delay approximation scheme. -/
structure EulerStepState (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (d d' : ℕ) (U : Type*)
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (m₀ : WassSpace p d) (α : MinorControlDist T p d U m₀) where
  /-- Major-agent trajectory at step `k`. -/
  y : CurveSpace T d'
  /-- Minor-agent trajectory flow at step `k`. -/
  x : StateSpace d × RelaxedControl T U → CurveSpace T d
  x_meas : Measurable x
  x_bound : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (z : StateSpace d × RelaxedControl T U) (t : TimeInterval T), ‖x z t‖ ≤ C₀ + C₁ * ‖z.1‖
  x_lip : ∃ L₀ L₁ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
    ∀ (z : StateSpace d × RelaxedControl T U) (t₁ t₂ : TimeInterval T),
      ‖x z t₂ - x z t₁‖ ≤ (L₀ + L₁ * ‖z.1‖) * |t₂.1 - t₁.1|
  /-- Marginal distribution flow at step `k`. -/
  m : C(TimeInterval T, WassSpace p d)
  m_map : ∀ t : TimeInterval T,
    ((m t : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) =
      (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _).map fun z ↦ x z
          t)

section StepwiseConstruction

variable {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]

omit [MetricSpace U] [CompactSpace U] [BorelSpace U] in
private lemma eLpNorm_fst_eq_momentNorm {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀) :
    eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal ‖z.1‖) p
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _) =
      ENNReal.ofReal (momentNorm p m₀) := by
  let αM : Measure (StateSpace d × RelaxedControl T U) :=
    ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)
  have hfst : αM.map Prod.fst = ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure _) :=
    congrArg ProbabilityMeasure.toMeasure α.fst_eq
  rw [show (fun z : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal ‖z.1‖) =
      fun z ↦ ‖z.1‖ₑ by ext z; rw [ofReal_norm],
    show eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ ‖z.1‖ₑ) p αM =
      eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p (αM.map Prod.fst) by
      rw [eLpNorm_map_measure (by fun_prop) measurable_fst.aemeasurable]; rfl,
    hfst, eLpNorm_norm_eq_ofReal_momentNorm m₀]

omit [MetricSpace U] [CompactSpace U] [BorelSpace U] in
private lemma eLpNorm_fst_ofReal_ne_top {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀) :
    eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal ‖z.1‖) p
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _) ≠ ∞ := by
  rw [eLpNorm_fst_eq_momentNorm]; exact ENNReal.ofReal_ne_top

omit [MetricSpace U] [CompactSpace U] [BorelSpace U] in
private lemma eLpNorm_fst_ofReal_toReal {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀) :
    (eLpNorm (fun z : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal ‖z.1‖) p
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)).toReal =
      momentNorm p m₀ := by
  rw [eLpNorm_fst_eq_momentNorm, ENNReal.toReal_ofReal (momentNorm_nonneg p m₀)]

/-- Half-open step interval $(a, t] \cap [0, T]$. -/
def stepHalfOpenSet (a t : TimeInterval T) : Set (TimeInterval T) :=
  {r | a.1 < r.1 ∧ r.1 ≤ t.1}

private lemma measurableSet_stepHalfOpenSet (a t : TimeInterval T) :
    MeasurableSet (stepHalfOpenSet a t) :=
  (isOpen_lt continuous_const continuous_subtype_val).measurableSet.inter
    (isClosed_le continuous_subtype_val continuous_const).measurableSet

private lemma stepIntegral_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : RelaxedControl T U) {φ : TimeInterval T × U → E} (hφ : Continuous φ)
    (a t : TimeInterval T) :
    (∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), φ q ∂ξ.measure) =
      (∫ q in {q : TimeInterval T × U | q.1.1 ≤ (max a t).1}, φ q ∂ξ.measure) -
        (∫ q in {q : TimeInterval T × U | q.1.1 ≤ a.1}, φ q ∂ξ.measure) := by
  have hSdiff : MeasurableSet (stepHalfOpenSet a t ×ˢ (Set.univ : Set U)) :=
    (measurableSet_stepHalfOpenSet a t).prod MeasurableSet.univ
  have hunion : {q : TimeInterval T × U | q.1.1 ≤ (max a t).1} =
      {q : TimeInterval T × U | q.1.1 ≤ a.1} ∪ (stepHalfOpenSet a t ×ˢ Set.univ) := by
    ext q; simp only [stepHalfOpenSet, mem_ofPred_eq, mem_union, mem_prod, mem_univ, and_true,
      le_max_iff, Subtype.coe_le_coe]
    exact ⟨fun h ↦ h.elim Or.inl fun h2 ↦ (le_or_gt q.1.1 a.1).elim Or.inl fun hgt ↦ Or.inr ⟨hgt,
        h2⟩,
      fun h ↦ h.elim Or.inl fun h2 ↦ Or.inr h2.2⟩
  have hdisj : Disjoint {q : TimeInterval T × U | q.1.1 ≤ a.1}
      (stepHalfOpenSet a t ×ˢ (Set.univ : Set U)) :=
    Set.disjoint_left.mpr fun q h1 h2 ↦ by linarith [show q.1.1 ≤ a.1 from h1, show a.1 < q.1.1
        from h2.1.1]
  have hint : Integrable φ ξ.measure := integrable_of_continuous_relaxedControl ξ hφ
  rw [hunion, setIntegral_union hdisj hSdiff hint.integrableOn hint.integrableOn,
      add_sub_cancel_left]

private lemma norm_stepIntegral_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : RelaxedControl T U) {φ : TimeInterval T × U → E} (hφ : Continuous φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ q : TimeInterval T × U, ‖φ q‖ ≤ C)
    (a t₁ t₂ : TimeInterval T) :
    ‖(∫ q in stepHalfOpenSet a t₂ ×ˢ (Set.univ : Set U), φ q ∂ξ.measure) -
      (∫ q in stepHalfOpenSet a t₁ ×ˢ (Set.univ : Set U), φ q ∂ξ.measure)‖ ≤ C * |t₂.1 - t₁.1| :=
          by
  rw [stepIntegral_eq_sub ξ hφ a t₂, stepIntegral_eq_sub ξ hφ a t₁, sub_sub_sub_cancel_right]
  have h1 := norm_setIntegral_relaxedControl_sub_le (t₁.2.1.trans t₁.2.2) ξ hφ hC hbound
    (max a t₁) (max a t₂)
  simp_rw [RelaxedControl.measure_def]
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((abs_max_sub_max_le_max a.1 t₂.1 a.1 t₁.1).trans (by simp)) hC)

/-- Norm bound for relaxed-control integrals over `stepHalfOpenSet`. -/
theorem norm_stepIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : 0 ≤ T) (ξ : RelaxedControl T U) {φ : TimeInterval T × U → E} (hφ : Continuous φ)
    {M : TimeInterval T → ℝ} (hM : Continuous M)
    (hbound : ∀ q : TimeInterval T × U, ‖φ q‖ ≤ M q.1)
    {a t : TimeInterval T} (hat : a.1 ≤ t.1) :
    ‖∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), φ q ∂ξ.measure‖ ≤
      ∫ τ in a.1..t.1, M (clampTime hT τ) := by
  have hint_φ : Integrable φ ξ.measure := integrable_of_continuous_relaxedControl ξ hφ
  have hint_M : Integrable (fun q : TimeInterval T × U ↦ M q.1) ξ.measure :=
    integrable_of_continuous_relaxedControl ξ (hM.comp continuous_fst)
  have hM_eq : (∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), M q.1 ∂ξ.measure) =
      ∫ τ in a.1..t.1, M (clampTime hT τ) := by
    rw [stepIntegral_eq_sub ξ (by fun_prop : Continuous fun q : TimeInterval T × U ↦ M q.1) a t,
      show (max a t).1 = max a.1 t.1 by rfl, max_eq_right (Subtype.coe_le_coe.mp hat)]
    have hIt := setIntegral_relaxedControl_fst hT ξ t hM
    have hIa := setIntegral_relaxedControl_fst hT ξ a hM
    rw [← RelaxedControl.measure_def] at hIt hIa
    have hcont_c : Continuous (fun τ : ℝ ↦ M (clampTime hT τ)) := hM.comp (continuous_clampTime
        hT)
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hcont_c.intervalIntegrable (μ := volume) 0 a.1)
      (hcont_c.intervalIntegrable (μ := volume) a.1 t.1)]
  calc ‖∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), φ q ∂ξ.measure‖
      ≤ ∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), ‖φ q‖ ∂ξ.measure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), M q.1 ∂ξ.measure :=
        setIntegral_mono_on hint_φ.norm.integrableOn hint_M.integrableOn
          ((measurableSet_stepHalfOpenSet a t).prod MeasurableSet.univ) fun q _ ↦ hbound q
    _ = ∫ τ in a.1..t.1, M (clampTime hT τ) := hM_eq

/-- Wasserstein distance bound for affine-Lipschitz pushforwards. -/
theorem dist_pushforward_le_of_lip {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Φ₁ Φ₂ : Ω → StateSpace d} (hΦ₁ : Measurable Φ₁)
    (hΦ₂ : Measurable Φ₂) {m₁ m₂ : WassSpace p d}
    (hm₁ : ((m₁ : ProbabilityMeasure (StateSpace d)) : Measure _) = μ.map Φ₁)
    (hm₂ : ((m₂ : ProbabilityMeasure (StateSpace d)) : Measure _) = μ.map Φ₂)
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    {R : Ω → ℝ} (hR_nn : ∀ ω, 0 ≤ R ω) (hbound : ∀ ω, ‖Φ₁ ω - Φ₂ ω‖ ≤ c₀ + c₁ * R ω)
    (hR_fin : eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ ≠ ∞) :
    dist m₁ m₂ ≤ c₀ + c₁ * (eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ).toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hdiag : Measurable fun ω : Ω ↦ (ω, ω) := measurable_id.prodMk measurable_id
  let π : Measure (Ω × Ω) := μ.map fun ω ↦ (ω, ω)
  have hπ : TauCeti.IsCoupling π μ μ :=
    ⟨by ext s hs; dsimp only [π]; rw [Measure.fst_apply hs, Measure.map_apply hdiag
        (measurable_fst hs)]; rfl,
     by ext s hs; dsimp only [π]; rw [Measure.snd_apply hs, Measure.map_apply hdiag
         (measurable_snd hs)]; rfl⟩
  have hmap_lp : eLpNorm (fun w : Ω × Ω ↦ edist (Φ₁ w.1) (Φ₂ w.2)) p π =
      eLpNorm (fun ω ↦ edist (Φ₁ ω) (Φ₂ ω)) p μ :=
    eLpNorm_map_measure (g := fun w : Ω × Ω ↦ edist (Φ₁ w.1) (Φ₂ w.2))
      (f := fun ω : Ω ↦ (ω, ω)) (continuous_edist.measurable.comp
        ((hΦ₁.comp measurable_fst).prodMk (hΦ₂.comp measurable_snd))).aestronglyMeasurable
      hdiag.aemeasurable
  let f₀ : Ω → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal c₀
  let f₁ : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (c₁ * R ω)
  have hc0_norm : eLpNorm f₀ p μ = ENNReal.ofReal c₀ := by
    rw [eLpNorm_const (ENNReal.ofReal c₀) hp0 (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]
  have hdom : eLpNorm (fun ω ↦ edist (Φ₁ ω) (Φ₂ ω)) p μ ≤
      ENNReal.ofReal c₀ + ENNReal.ofReal c₁ * eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ := by
    refine (eLpNorm_mono_eNorm (continuous_edist.measurable.comp
      (hΦ₁.prodMk hΦ₂)).aestronglyMeasurable fun ω ↦ ?_).trans
      ((eLpNorm_add_le (f := f₀) (g := f₁) (Fact.out : 1 ≤ p)).trans
        (add_le_add (le_of_eq hc0_norm) (eLpNorm_ofReal_const_mul_le hc₁ hR_nn)))
    dsimp only [Function.comp_def, Pi.add_apply, f₀, f₁]
    rw [eNorm_eq_self, eNorm_eq_self, edist_dist, dist_eq_norm]
    exact (ENNReal.ofReal_le_ofReal (hbound ω)).trans_eq
      (ENNReal.ofReal_add hc₀ (mul_nonneg hc₁ (hR_nn ω)))
  have htop : ENNReal.ofReal c₀ +
      ENNReal.ofReal c₁ * eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ ≠ ∞ :=
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR_fin.lt_top⟩).ne
  have hdist := dist_map_le_eLpNorm_coupling hπ hΦ₁ hΦ₂ hm₁ hm₂
    (by rw [hmap_lp]; exact ne_top_of_le_ne_top htop hdom)
  rw [hmap_lp] at hdist
  calc dist m₁ m₂
      ≤ (ENNReal.ofReal c₀ +
          ENNReal.ofReal c₁ * eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ).toReal :=
        hdist.trans (ENNReal.toReal_mono htop hdom)
    _ = c₀ + c₁ * (eLpNorm (fun ω ↦ ENNReal.ofReal (R ω)) p μ).toReal := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            hR_fin),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀, ENNReal.toReal_ofReal hc₁]

omit [MetricSpace U] [CompactSpace U] [BorelSpace U] in
private lemma measurable_uncurry_indicator {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E]
    {Φ : (StateSpace d × RelaxedControl T U) → Ω → E}
    (hΦ : Measurable (Function.uncurry Φ)) {S : Set Ω} (hS : MeasurableSet S) :
    Measurable (Function.uncurry fun (z : StateSpace d × RelaxedControl T U) (q : Ω) ↦
      S.indicator (Φ z) q) := by
  rw [show (Function.uncurry fun z q ↦ S.indicator (Φ z) q) =
      (Set.univ ×ˢ S).indicator (Function.uncurry Φ) by
    ext ⟨z, q⟩; by_cases hq : q ∈ S <;> simp [hq]]
  exact hΦ.indicator (MeasurableSet.univ.prod hS)

omit [MetricSpace U] [CompactSpace U] [BorelSpace U] in
private lemma measurable_stepIntegral_relaxedControl
    {Φ : (StateSpace d × RelaxedControl T U) → TimeInterval T × U → StateSpace d}
    (hΦ_meas : Measurable (Function.uncurry Φ)) (a t : TimeInterval T) :
    Measurable fun z : StateSpace d × RelaxedControl T U ↦
      ∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), Φ z q ∂z.2.measure := by
  let S : Set (TimeInterval T × U) := stepHalfOpenSet a t ×ˢ Set.univ
  have hS : MeasurableSet S := (measurableSet_stepHalfOpenSet a t).prod MeasurableSet.univ
  let μ : StateSpace d × RelaxedControl T U → Measure (TimeInterval T × U) := fun z ↦ z.2.measure
  have hμ_meas : Measurable μ := by
    rw [show μ = Subtype.val ∘ RelaxedControl.toFiniteMeasure ∘ Prod.snd by
      ext z s; exact congrArg (fun ν : Measure _ ↦ ν s) (RelaxedControl.measure_def z.2)]
    exact measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_snd)
  have hm : Measurable fun z ↦ 1 + μ z univ :=
    measurable_const.add ((Measure.measurable_coe .univ).comp hμ_meas)
  have hκ : StronglyMeasurable fun z ↦
      ∫ q, S.indicator (Φ z) q ∂(ProbabilityTheory.Kernel.mk μ hμ_meas).normalize z :=
    MeasureTheory.StronglyMeasurable.integral_kernel_prod_right
      (measurable_uncurry_indicator hΦ_meas hS).stronglyMeasurable
  rw [show (fun z : StateSpace d × RelaxedControl T U ↦ ∫ q in S, Φ z q ∂z.2.measure) =
      (fun z ↦ (1 + μ z univ).toReal •
        ∫ q, S.indicator (Φ z) q ∂(ProbabilityTheory.Kernel.mk μ hμ_meas).normalize z) by
    funext z; rw [← integral_indicator hS]
    exact (ProbabilityTheory.Kernel.mk μ hμ_meas).integral_eq_smul_normalize
      (measure_ne_top (μ z) univ) (S.indicator (Φ z))]
  exact (hm.ennreal_toReal.stronglyMeasurable.smul hκ).measurable

omit [MetricSpace U] [CompactSpace U] [BorelSpace U] in
private lemma measurable_stepIntegral_constMeasure (ζ : RelaxedControl T V)
    {Φ : (StateSpace d × RelaxedControl T U) → TimeInterval T × V → StateSpace d}
    (hΦ_meas : Measurable (Function.uncurry Φ)) (a t : TimeInterval T) :
    Measurable fun z : StateSpace d × RelaxedControl T U ↦
      ∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set V), Φ z q ∂ζ.measure := by
  let S : Set (TimeInterval T × V) := stepHalfOpenSet a t ×ˢ Set.univ
  have hS : MeasurableSet S := (measurableSet_stepHalfOpenSet a t).prod MeasurableSet.univ
  rw [show (fun z : StateSpace d × RelaxedControl T U ↦ ∫ q in S, Φ z q ∂ζ.measure) =
      fun z ↦ ∫ q, S.indicator (Φ z) q ∂ζ.measure by ext z; simp only [integral_indicator hS]]
  exact (measurable_uncurry_indicator hΦ_meas
      hS).stronglyMeasurable.integral_prod_right.measurable

omit [MetricSpace U] [CompactSpace U] [BorelSpace U] in
private lemma measurable_uncurry_minorStep {W : Type*}
    [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {F : TimeInterval T → StateSpace d → WassSpace p d → StateSpace d' → W → StateSpace d}
    (hF_cont : Continuous fun q : TimeInterval T × StateSpace d × WassSpace p d × StateSpace d' ×
        W ↦
      F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    {x : StateSpace d × RelaxedControl T U → CurveSpace T d} (hx_meas : Measurable x)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d') :
    Measurable (Function.uncurry fun (z : StateSpace d × RelaxedControl T U)
      (q : TimeInterval T × W) ↦
      F q.1 (x z (delayTime hT hN q.1.1)) (m (delayTime hT hN q.1.1))
        (y (delayTime hT hN q.1.1)) q.2) := by
  borelize (WassSpace p d)
  have hdel : Continuous fun q : TimeInterval T × W ↦ delayTime hT hN q.1.1 :=
    (lipschitzWith_delayTime hT hN).continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hst : Measurable fun p : (StateSpace d × RelaxedControl T U) × (TimeInterval T × W) ↦
      x p.1 (delayTime hT hN p.2.1.1) :=
    (continuous_eval (X := TimeInterval T) (Y := StateSpace d)).measurable.comp
      ((hx_meas.comp measurable_fst).prodMk (hdel.measurable.comp measurable_snd))
  exact hF_cont.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
    (hst.prodMk (((m.continuous.comp hdel).measurable.comp measurable_snd).prodMk
      (((y.continuous.comp hdel).measurable.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd)))))

private def eulerStepInit (m₀ : WassSpace p d) (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) : EulerStepState T p d d' U m₀ α where
  y := ContinuousMap.const _ y₀
  x := fun z ↦ ContinuousMap.const _ z.1
  x_meas := ContinuousMap.measurable_iff_eval.mpr fun _ ↦ measurable_fst
  x_bound := ⟨0, 1, le_rfl, zero_le_one, fun z _ ↦ by simp⟩
  x_lip := ⟨0, 0, le_rfl, le_rfl, fun _ _ _ ↦ by simp⟩
  m := ContinuousMap.const _ m₀
  m_map := fun _ ↦ by
    have h := congrArg ProbabilityMeasure.toMeasure α.fst_eq.symm
    simpa [Function.comp_def] using h

/-- Continuity of the single-step major-agent Euler update curve. -/
theorem eulerStepNext_y_cont (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (g : MajorDynamics T p d d' V) (ζ : RelaxedControl T V) (a : TimeInterval T)
    (y : CurveSpace T d') (m : C(TimeInterval T, WassSpace p d)) :
    Continuous fun t : TimeInterval T ↦ y (min t a) +
      ∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set V),
        g.g q.1 (y (delayTime hT hN q.1.1)) (m (delayTime hT hN q.1.1)) q.2 ∂ζ.measure := by
  have hTV : Nonempty (TimeInterval T × V) :=
    ⟨⟨⟨0, ⟨le_rfl, hT.le⟩⟩, (nonempty_of_relaxedControl hT ζ).some⟩⟩
  let φg : TimeInterval T × V → StateSpace d' := fun q ↦
    g.g q.1 (y (delayTime hT hN q.1.1)) (m (delayTime hT hN q.1.1)) q.2
  have hφg_cont : Continuous φg := continuous_g_delay hT hN g y m
  have hMg_bdd : BddAbove (Set.range fun q : TimeInterval T × V ↦ ‖φg q‖) :=
    (isCompact_range (continuous_norm.comp hφg_cont)).bddAbove
  have hMg_nn : 0 ≤ ⨆ q : TimeInterval T × V, ‖φg q‖ :=
    (norm_nonneg (φg hTV.some)).trans (le_ciSup hMg_bdd hTV.some)
  refine (y.continuous.comp (continuous_id.min continuous_const)).add
    (LipschitzWith.of_dist_le_mul (K := ⟨_, hMg_nn⟩) fun t₂ t₁ ↦ ?_).continuous
  rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
  exact norm_stepIntegral_sub_le ζ hφg_cont hMg_nn (fun q ↦ le_ciSup hMg_bdd q) a t₁ t₂

private lemma eulerStepNext_lip (hT : 0 < T) {N : ℕ} (hN : 0 < N) {A : ℝ} (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f) {m₀ : WassSpace p d}
    {α : MinorControlDist T p d U m₀} (ζ : RelaxedControl T V) (a : TimeInterval T)
    (st : EulerStepState T p d d' U m₀ α) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ ∀ (z : StateSpace d × RelaxedControl T U) (t₁ t₂ : TimeInterval
        T),
      ‖(st.x z (min t₂ a) +
          (∫ q in stepHalfOpenSet a t₂ ×ˢ (Set.univ : Set U), f.fI q.1
            (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
            (st.y (delayTime hT hN q.1.1)) q.2 ∂z.2.measure) +
          (∫ q in stepHalfOpenSet a t₂ ×ˢ (Set.univ : Set V), f.fII q.1
            (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
            (st.y (delayTime hT hN q.1.1)) q.2 ∂ζ.measure)) -
        (st.x z (min t₁ a) +
          (∫ q in stepHalfOpenSet a t₁ ×ˢ (Set.univ : Set U), f.fI q.1
            (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
            (st.y (delayTime hT hN q.1.1)) q.2 ∂z.2.measure) +
          (∫ q in stepHalfOpenSet a t₁ ×ˢ (Set.univ : Set V), f.fII q.1
            (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
            (st.y (delayTime hT hN q.1.1)) q.2 ∂ζ.measure))‖ ≤
        (M₀ + M₁ * ‖z.1‖) * |t₂.1 - t₁.1| := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hx_bnd⟩ := st.x_bound
  obtain ⟨L₀, L₁, hL₀, hL₁, hx_lip⟩ := st.x_lip
  have hm_cont_norm : Continuous fun r : TimeInterval T ↦ momentNorm p (st.m r) := by
    simp_rw [momentNorm_eq_dist_dirac]; exact continuous_const.dist st.m.continuous
  let Bm : ℝ := ⨆ r : TimeInterval T, momentNorm p (st.m r)
  let By : ℝ := ⨆ r : TimeInterval T, ‖st.y r‖
  have hBm_bdd : BddAbove (Set.range fun r : TimeInterval T ↦ momentNorm p (st.m r)) :=
    (isCompact_range hm_cont_norm).bddAbove
  have hBy_bdd : BddAbove (Set.range fun r : TimeInterval T ↦ ‖st.y r‖) :=
    (isCompact_range (continuous_norm.comp st.y.continuous)).bddAbove
  have hBm_nn : 0 ≤ Bm := (momentNorm_nonneg p (st.m a)).trans (le_ciSup hBm_bdd a)
  have hBy_nn : 0 ≤ By := (norm_nonneg (st.y a)).trans (le_ciSup hBy_bdd a)
  let M₀ : ℝ := L₀ + 2 * (A * (1 + C₀ + Bm + By))
  let M₁ : ℝ := L₁ + 2 * (A * C₁)
  refine ⟨M₀, M₁, by dsimp only [M₀]; positivity, by dsimp only [M₁]; positivity, fun z t₁ t₂ ↦
      ?_⟩
  obtain ⟨u₀⟩ := nonempty_of_relaxedControl hT z.2
  obtain ⟨v₀⟩ := nonempty_of_relaxedControl hT ζ
  let ΦI : TimeInterval T × U → StateSpace d := fun q ↦ f.fI q.1
    (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
    (st.y (delayTime hT hN q.1.1)) q.2
  let ΦII : TimeInterval T × V → StateSpace d := fun q ↦ f.fII q.1
    (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
    (st.y (delayTime hT hN q.1.1)) q.2
  let Lz : ℝ := A * (1 + C₀ + Bm + By) + (A * C₁) * ‖z.1‖
  have hLz : 0 ≤ Lz := by dsimp only [Lz]; positivity
  have hΦ_lin : ∀ (u : U) (q : TimeInterval T × V), ‖ΦI (q.1, u)‖ + ‖ΦII q‖ ≤ Lz := by
    intro u q
    have h1 := hf.1 q.1 (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
      (st.y (delayTime hT hN q.1.1)) u q.2
    have h2 := hx_bnd z (delayTime hT hN q.1.1)
    have h3 : momentNorm p (st.m (delayTime hT hN q.1.1)) ≤ Bm := le_ciSup hBm_bdd _
    have h4 : ‖st.y (delayTime hT hN q.1.1)‖ ≤ By := le_ciSup hBy_bdd _
    dsimp only [ΦI, ΦII, Lz] at h1 ⊢; nlinarith
  have hI_d := norm_stepIntegral_sub_le z.2 (continuous_fI_delay hT hN f (st.x z) st.m st.y)
    hLz (fun q ↦ (le_add_of_nonneg_right (norm_nonneg (ΦII (q.1, v₀)))).trans (hΦ_lin q.2 (q.1,
        v₀)))
    a t₁ t₂
  have hII_d := norm_stepIntegral_sub_le ζ (continuous_fII_delay hT hN f (st.x z) st.m st.y)
    hLz (fun q ↦ (le_add_of_nonneg_left (norm_nonneg (ΦI (q.1, u₀)))).trans (hΦ_lin u₀ q))
    a t₁ t₂
  have hmin_d : ‖st.x z (min t₂ a) - st.x z (min t₁ a)‖ ≤ (L₀ + L₁ * ‖z.1‖) * |t₂.1 - t₁.1| :=
    (hx_lip z (min t₁ a) (min t₂ a)).trans (mul_le_mul_of_nonneg_left
      ((abs_min_sub_min_le_max t₂.1 a.1 t₁.1 a.1).trans (by simp)) (by positivity))
  have htri : ‖(st.x z (min t₂ a) +
      (∫ q in stepHalfOpenSet a t₂ ×ˢ (Set.univ : Set U), ΦI q ∂z.2.measure) +
      (∫ q in stepHalfOpenSet a t₂ ×ˢ (Set.univ : Set V), ΦII q ∂ζ.measure)) -
      (st.x z (min t₁ a) +
      (∫ q in stepHalfOpenSet a t₁ ×ˢ (Set.univ : Set U), ΦI q ∂z.2.measure) +
      (∫ q in stepHalfOpenSet a t₁ ×ˢ (Set.univ : Set V), ΦII q ∂ζ.measure))‖ ≤
      ‖st.x z (min t₂ a) - st.x z (min t₁ a)‖ +
      ‖(∫ q in stepHalfOpenSet a t₂ ×ˢ (Set.univ : Set U), ΦI q ∂z.2.measure) -
        (∫ q in stepHalfOpenSet a t₁ ×ˢ (Set.univ : Set U), ΦI q ∂z.2.measure)‖ +
      ‖(∫ q in stepHalfOpenSet a t₂ ×ˢ (Set.univ : Set V), ΦII q ∂ζ.measure) -
        (∫ q in stepHalfOpenSet a t₁ ×ˢ (Set.univ : Set V), ΦII q ∂ζ.measure)‖ := by
    rw [show ∀ (x₁ x₂ u₁ u₂ v₁ v₂ : StateSpace d),
      (x₂ + u₂ + v₂) - (x₁ + u₁ + v₁) = (x₂ - x₁) + (u₂ - u₁) + (v₂ - v₁) by intros; abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [show (L₀ + L₁ * ‖z.1‖) * |t₂.1 - t₁.1| + Lz * |t₂.1 - t₁.1| + Lz * |t₂.1 - t₁.1| =
    (M₀ + M₁ * ‖z.1‖) * |t₂.1 - t₁.1| by dsimp only [M₀, M₁, Lz]; ring]

end StepwiseConstruction

section StepwiseAux

variable {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MetricSpace V] [MeasurableSpace V]

private lemma eulerStepNext_aux [CompactSpace V] [BorelSpace V]
    (hT : 0 < T) {N : ℕ} (hN : 0 < N) {A : ℝ} (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f) {m₀ : WassSpace p d}
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) (k : ℕ)
    (st : EulerStepState T p d d' U m₀ α) :
    let a : TimeInterval T := gridPt hT N k
    let xNextFun : (StateSpace d × RelaxedControl T U) → TimeInterval T → StateSpace d := fun z t
        ↦
      st.x z (min t a) +
        (∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), f.fI q.1 (st.x z (delayTime hT hN
            q.1.1))
          (st.m (delayTime hT hN q.1.1)) (st.y (delayTime hT hN q.1.1)) q.2 ∂z.2.measure) +
        (∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set V),
          f.fII q.1 (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
            (st.y (delayTime hT hN q.1.1)) q.2 ∂ζ.measure)
    ∃ (hx_cont : ∀ z, Continuous (xNextFun z))
      (_hx_meas : Measurable fun z ↦ (⟨xNextFun z, hx_cont z⟩ : CurveSpace T d))
      (_hx_bnd : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ z t, ‖xNextFun z t‖ ≤ C₀ + C₁ * ‖z.1‖)
      (_hx_lip : ∃ L₀ L₁ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
        ∀ z t₁ t₂, ‖xNextFun z t₂ - xNextFun z t₁‖ ≤ (L₀ + L₁ * ‖z.1‖) * |t₂.1 - t₁.1|)
      (m : C(TimeInterval T, WassSpace p d)),
      ∀ t : TimeInterval T,
        ((m t : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) =
          (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _).map
            fun z ↦ xNextFun z t) := by
  intro a xNextFun
  obtain ⟨C₀, C₁, _, _, hx_bnd⟩ := st.x_bound
  obtain ⟨M₀, M₁, hM₀, hM₁, hx_step_lip⟩ := eulerStepNext_lip hT hN hA hf ζ a st
  have hx_cont : ∀ z, Continuous (xNextFun z) := fun z ↦
    (LipschitzWith.of_dist_le_mul (K := ⟨M₀ + M₁ * ‖z.1‖, by positivity⟩) fun t₂ t₁ ↦ by
      rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]; exact hx_step_lip z t₁ t₂).continuous
  have hxNext_meas : Measurable fun z : StateSpace d × RelaxedControl T U ↦
      (⟨xNextFun z, hx_cont z⟩ : CurveSpace T d) :=
    ContinuousMap.measurable_iff_eval.mpr fun t ↦
      (((ContinuousMap.measurable_eval (min t a)).comp st.x_meas).add
        (measurable_stepIntegral_relaxedControl
          (measurable_uncurry_minorStep hT hN f.continuous_fI st.x_meas st.m st.y) a t)).add
        (measurable_stepIntegral_constMeasure ζ
          (measurable_uncurry_minorStep hT hN f.continuous_fII st.x_meas st.m st.y) a t)
  let D₀ : ℝ := C₀ + M₀ * T; let D₁ : ℝ := C₁ + M₁ * T
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  have hxNext_bnd : ∀ (z : StateSpace d × RelaxedControl T U) (t : TimeInterval T),
      ‖xNextFun z t‖ ≤ D₀ + D₁ * ‖z.1‖ := by
    intro z t; let t0 : TimeInterval T := ⟨0, ⟨le_rfl, hT.le⟩⟩
    have h0 : xNextFun z t0 = st.x z t0 := by
      have hemp : stepHalfOpenSet a t0 = ∅ := by
        ext r; simp only [stepHalfOpenSet, t0, mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_and, not_le]; intro hr; linarith [a.2.1]
      dsimp only [xNextFun]
      rw [min_eq_left (show (⟨0, ⟨le_rfl, hT.le⟩⟩ : TimeInterval T) ≤ a from a.2.1), hemp,
        Set.empty_prod, Set.empty_prod, MeasureTheory.setIntegral_empty,
        MeasureTheory.setIntegral_empty, add_zero, add_zero]
    have h1 : ‖xNextFun z t - xNextFun z t0‖ ≤ (M₀ + M₁ * ‖z.1‖) * T :=
      (hx_step_lip z t0 t).trans (mul_le_mul_of_nonneg_left (by
        simpa [t0, abs_of_nonneg t.2.1] using t.2.2) (by positivity))
    have h2 := norm_add_le (xNextFun z t0) (xNextFun z t - xNextFun z t0)
    rw [add_sub_cancel] at h2; rw [h0] at h1 h2; have h3 := hx_bnd z t0
    have hmul : (M₀ + M₁ * ‖z.1‖) * T = M₀ * T + M₁ * T * ‖z.1‖ := by ring
    dsimp only [D₀, D₁]; linarith
  let αP : ProbabilityMeasure (StateSpace d × RelaxedControl T U) := α
  let mProb : TimeInterval T → ProbabilityMeasure (StateSpace d) := fun t ↦ αP.map (fun z ↦
      xNextFun z t)
  have hm_map_eq : ∀ t : TimeInterval T,
      ((mProb t : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) =
        ((αP : Measure (StateSpace d × RelaxedControl T U)).map fun z ↦ xNextFun z t) :=
    fun _ ↦ ProbabilityMeasure.toMeasure_map (ν := αP) (f := fun z ↦ xNextFun z _)
  have hm_fin : ∀ t : TimeInterval T,
      TauCeti.HasFiniteMoment p (mProb t : Measure (StateSpace d)) := by
    intro t
    have hxm_t : Measurable (fun z : StateSpace d × RelaxedControl T U ↦ xNextFun z t) :=
      (ContinuousMap.measurable_eval t).comp hxNext_meas
    rw [hm_map_eq t, TauCeti.hasFiniteMoment_map_iff_memLp_edist hxm_t.aemeasurable (0 :
        StateSpace d)]
    change eLpNorm (fun z ↦ edist (xNextFun z t) 0) p (αP : Measure _) < ∞
    let αM : Measure (StateSpace d × RelaxedControl T U) := αP
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hc0 : eLpNorm (fun _ : StateSpace d × RelaxedControl T U ↦ ENNReal.ofReal D₀) p αM =
        ENNReal.ofReal D₀ := by
      rw [eLpNorm_const (ENNReal.ofReal D₀) hp0 (IsProbabilityMeasure.ne_zero αM),
        measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]
    have hD1 := (eLpNorm_ofReal_const_mul_le (μ := αM) (p := p) hD₁
      (fun _ : StateSpace d × RelaxedControl T U ↦ norm_nonneg _)).trans_eq
      (congrArg (ENNReal.ofReal D₁ * ·) (eLpNorm_fst_eq_momentNorm α))
    have hdom := (eLpNorm_mono_eNorm (continuous_edist.measurable.comp
        (hxm_t.prodMk (measurable_const (a := (0 : StateSpace d))))).aestronglyMeasurable
        (g := fun z ↦ ENNReal.ofReal D₀ + ENNReal.ofReal (D₁ * ‖z.1‖)) fun z ↦ by
        dsimp only [Function.comp_def]
        rw [eNorm_eq_self, edist_zero_right, ← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (hxNext_bnd z t)).trans_eq
          (ENNReal.ofReal_add hD₀ (mul_nonneg hD₁ (norm_nonneg _)))).trans
      ((@eLpNorm_add_le _ ℝ≥0∞ _ _ _ p αM (fun _ ↦ ENNReal.ofReal D₀)
        (fun z ↦ ENNReal.ofReal (D₁ * ‖z.1‖)) _ Fact.out).trans (add_le_add hc0.le hD1))
    exact lt_of_le_of_lt hdom (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
  let mFun : TimeInterval T → WassSpace p d := fun t ↦ TauCeti.WassersteinSpace.mk (mProb t)
      (hm_fin t)
  have hm_cont : Continuous mFun := by
    let Lm : ℝ := M₀ + M₁ * momentNorm p m₀
    have hLm : 0 ≤ Lm := add_nonneg hM₀ (mul_nonneg hM₁ (momentNorm_nonneg p m₀))
    refine (LipschitzWith.of_dist_le_mul (K := ⟨Lm, hLm⟩) fun t₂ t₁ ↦ ?_).continuous
    have h1 := dist_pushforward_le_of_lip
      ((ContinuousMap.measurable_eval t₂).comp hxNext_meas)
      ((ContinuousMap.measurable_eval t₁).comp hxNext_meas)
      ((congrArg ProbabilityMeasure.toMeasure
        (TauCeti.WassersteinSpace.coe_mk (mProb t₂) (hm_fin t₂))).trans (hm_map_eq t₂))
      ((congrArg ProbabilityMeasure.toMeasure
        (TauCeti.WassersteinSpace.coe_mk (mProb t₁) (hm_fin t₁))).trans (hm_map_eq t₁))
      (mul_nonneg hM₀ (abs_nonneg _)) (mul_nonneg hM₁ (abs_nonneg _))
      (fun _ ↦ norm_nonneg _) (fun z ↦ (hx_step_lip z t₁ t₂).trans_eq (by ring))
      (eLpNorm_fst_ofReal_ne_top α)
    rw [eLpNorm_fst_ofReal_toReal α] at h1; rw [Subtype.dist_eq, Real.dist_eq]
    exact h1.trans_eq (by
      change _ = (M₀ + M₁ * momentNorm p m₀) * |t₂.1 - t₁.1|
      ring)
  exact ⟨hx_cont, hxNext_meas, ⟨D₀, D₁, hD₀, hD₁, hxNext_bnd⟩,
    ⟨M₀, M₁, hM₀, hM₁, hx_step_lip⟩, ⟨mFun, hm_cont⟩,
    fun t ↦ (congrArg ProbabilityMeasure.toMeasure
      (TauCeti.WassersteinSpace.coe_mk (mProb t) (hm_fin t))).trans (hm_map_eq t)⟩

end StepwiseAux

section StepwiseConstruction

variable {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]

/-- Single Euler-delay update step from `k` to `k + 1`. -/
def eulerStepNext (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V)
    (k : ℕ) (st : EulerStepState T p d d' U m₀ α) :
    EulerStepState T p d d' U m₀ α := by
  classical
  by_cases hex : ∃ A : ℝ, 0 ≤ A ∧ IsSLLL0 A f
  · let haux := eulerStepNext_aux hT hN (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2 α ζ k st
    exact
      { y := ⟨fun t ↦ st.y (min t (gridPt hT N k)) +
            ∫ q in stepHalfOpenSet (gridPt hT N k) t ×ˢ (Set.univ : Set V),
              g.g q.1 (st.y (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1)) q.2 ∂ζ.measure,
          eulerStepNext_y_cont hT hN g ζ (gridPt hT N k) st.y st.m⟩
        x := fun z ↦ ⟨_, haux.choose z⟩
        x_meas := haux.choose_spec.choose
        x_bound := haux.choose_spec.choose_spec.choose
        x_lip := haux.choose_spec.choose_spec.choose_spec.choose
        m := haux.choose_spec.choose_spec.choose_spec.choose_spec.choose
        m_map := haux.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec }
  · exact st

/-- `k`-step Euler-delay approximation state. -/
def eulerStep (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    ℕ → EulerStepState T p d d' U m₀ α
  | 0 => eulerStepInit m₀ y₀ α
  | k + 1 => eulerStepNext hT hN f g α ζ k (eulerStep hT hN f g y₀ α ζ k)

@[simp]
theorem eulerStep_zero_y (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) (t : TimeInterval T) :
    (eulerStep hT hN f g y₀ α ζ 0).y t = y₀ := by
  unfold eulerStep eulerStepInit; rfl

@[simp]
theorem eulerStep_zero_x (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V)
    (z : StateSpace d × RelaxedControl T U) (t : TimeInterval T) :
    (eulerStep hT hN f g y₀ α ζ 0).x z t = z.1 := by
  unfold eulerStep eulerStepInit; rfl

@[simp]
theorem eulerStep_zero_m (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) (t : TimeInterval T) :
    (eulerStep hT hN f g y₀ α ζ 0).m t = m₀ := by
  unfold eulerStep eulerStepInit; rfl

theorem eulerStep_succ_def (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) (k : ℕ) :
    eulerStep hT hN f g y₀ α ζ (k + 1) =
      eulerStepNext hT hN f g α ζ k (eulerStep hT hN f g y₀ α ζ k) := by
  simp only [eulerStep]

/-- Unfolding specification of `eulerStepNext` under `IsSLLL0`. -/
theorem eulerStepNext_spec {A : ℝ} (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f)
    (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (g : MajorDynamics T p d d' V) {m₀ : WassSpace p d} (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) (k : ℕ) (st : EulerStepState T p d d' U m₀ α) :
    (eulerStepNext hT hN f g α ζ k st).y =
      ⟨fun t ↦ st.y (min t (gridPt hT N k)) +
        ∫ q in stepHalfOpenSet (gridPt hT N k) t ×ˢ (Set.univ : Set V),
          g.g q.1 (st.y (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1)) q.2 ∂ζ.measure,
        eulerStepNext_y_cont hT hN g ζ (gridPt hT N k) st.y st.m⟩ ∧
    ∀ z t, (eulerStepNext hT hN f g α ζ k st).x z t =
      st.x z (min t (gridPt hT N k)) +
        (∫ q in stepHalfOpenSet (gridPt hT N k) t ×ˢ (Set.univ : Set U),
          f.fI q.1 (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
            (st.y (delayTime hT hN q.1.1)) q.2 ∂z.2.measure) +
        (∫ q in stepHalfOpenSet (gridPt hT N k) t ×ˢ (Set.univ : Set V),
          f.fII q.1 (st.x z (delayTime hT hN q.1.1)) (st.m (delayTime hT hN q.1.1))
            (st.y (delayTime hT hN q.1.1)) q.2 ∂ζ.measure) := by
  have hex : ∃ A : ℝ, 0 ≤ A ∧ IsSLLL0 A f := ⟨A, hA, hf⟩
  simp only [eulerStepNext, hex, ↓reduceDIte]; exact ⟨trivial, fun _ _ ↦ rfl⟩

/-- Agreement of `eulerStep` at `k + 1` and `k` on $[0, t_k^N]$. -/
theorem eulerStep_agree_succ {A : ℝ} (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f)
    (hT : 0 < T) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (g : MajorDynamics T p d d' V) {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V)
    {t : TimeInterval T} (ht : t.1 ≤ stepTime (T := T) N k) :
    (eulerStep hT hN f g y₀ α ζ (k + 1)).y t = (eulerStep hT hN f g y₀ α ζ k).y t ∧
    (∀ z, (eulerStep hT hN f g y₀ α ζ (k + 1)).x z t = (eulerStep hT hN f g y₀ α ζ k).x z t) ∧
    (eulerStep hT hN f g y₀ α ζ (k + 1)).m t = (eulerStep hT hN f g y₀ α ζ k).m t := by
  obtain ⟨hy_eq, hx_eq⟩ := eulerStepNext_spec hA hf hT hN g α ζ k (eulerStep hT hN f g y₀ α ζ k)
  let a := gridPt hT N k
  have hmin : min t a = t :=
    min_eq_left (Subtype.coe_le_coe.mp (ht.trans_eq (gridPt_val_of_le hT hN hk).symm))
  have hemp : stepHalfOpenSet a t = ∅ := by
    ext r; simp only [stepHalfOpenSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
      not_le]; intro hr; linarith [gridPt_val_of_le hT hN hk]
  have hy_step : (eulerStep hT hN f g y₀ α ζ (k + 1)).y t = (eulerStep hT hN f g y₀ α ζ k).y t :=
      by
    change (eulerStepNext hT hN f g α ζ k _).y t = _; rw [hy_eq]; dsimp only
        [ContinuousMap.coe_mk]
    rw [hmin, hemp, Set.empty_prod, MeasureTheory.setIntegral_empty, add_zero]
  have hx_step : ∀ z, (eulerStep hT hN f g y₀ α ζ (k + 1)).x z t =
      (eulerStep hT hN f g y₀ α ζ k).x z t := by
    intro z; change (eulerStepNext hT hN f g α ζ k _).x z t = _
    rw [hx_eq z, hmin, hemp, Set.empty_prod, Set.empty_prod,
      MeasureTheory.setIntegral_empty, MeasureTheory.setIntegral_empty, add_zero, add_zero]
  refine ⟨hy_step, hx_step, ?_⟩
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [(eulerStep hT hN f g y₀ α ζ (k + 1)).m_map t, (eulerStep hT hN f g y₀ α ζ k).m_map t]
  simp_rw [hx_step]

/-- Agreement of `eulerStep` at `m ≥ k` on $[0, t_k^N]$. -/
theorem eulerStep_agree_of_le {A : ℝ} (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f)
    (hT : 0 < T) {N k m : ℕ} (hN : 0 < N) (hkm : k ≤ m) (hmN : m ≤ N)
    (g : MajorDynamics T p d d' V) {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V)
    {t : TimeInterval T} (ht : t.1 ≤ stepTime (T := T) N k) :
    (eulerStep hT hN f g y₀ α ζ m).y t = (eulerStep hT hN f g y₀ α ζ k).y t ∧
    (∀ z, (eulerStep hT hN f g y₀ α ζ m).x z t = (eulerStep hT hN f g y₀ α ζ k).x z t) ∧
    (eulerStep hT hN f g y₀ α ζ m).m t = (eulerStep hT hN f g y₀ α ζ k).m t := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨rfl, fun _ ↦ rfl, rfl⟩
  | succ m hkm ih =>
    obtain ⟨hy1, hx1, hm1⟩ := ih (Nat.le_of_succ_le hmN)
    have hle : t.1 ≤ stepTime (T := T) N m := ht.trans (by
      rw [stepTime_def, stepTime_def]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm) hT.le)
        (Nat.cast_nonneg N))
    obtain ⟨hy2, hx2, hm2⟩ := eulerStep_agree_succ hA hf hT hN (Nat.le_of_succ_le hmN) g y₀ α ζ
        hle
    exact ⟨hy2.trans hy1, fun z ↦ (hx2 z).trans (hx1 z), hm2.trans hm1⟩

/-- Euler-delay approximation $\hat{y}^N \in C([0, T]; \mathbb{R}^{d'})$ of the major-agent
trajectory. -/
def eulerApproxMajor (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) : CurveSpace T d' :=
  (eulerStep hT hN f g y₀ α ζ N).y

theorem eulerApproxMajor_def (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    eulerApproxMajor hT hN f g y₀ α ζ = (eulerStep hT hN f g y₀ α ζ N).y := by
  unfold eulerApproxMajor; rfl

/-- Euler-delay approximation $\hat{x}^N(t, x_0, \xi)$ of the minor-agent trajectory. -/
def eulerApproxMinor (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) (t : TimeInterval T) (x₀ : StateSpace d)
    (ξ : RelaxedControl T U) : StateSpace d :=
  (eulerStep hT hN f g y₀ α ζ N).x (x₀, ξ) t

theorem eulerApproxMinor_def (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) (t : TimeInterval T) (x₀ : StateSpace d)
    (ξ : RelaxedControl T U) :
    eulerApproxMinor hT hN f g y₀ α ζ t x₀ ξ = (eulerStep hT hN f g y₀ α ζ N).x (x₀, ξ) t := by
  unfold eulerApproxMinor; rfl

/-- Euler-delay trajectory map $\widehat{\mathscr{T}}_N^N : \mathbb{R}^d \times \mathcal{U}_T \to
C([0, T]; \mathbb{R}^d)$. -/
def eulerApproxCurve (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) (z : StateSpace d × RelaxedControl T U) : CurveSpace T d :=
  (eulerStep hT hN f g y₀ α ζ N).x z

theorem eulerApproxCurve_def (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) (z : StateSpace d × RelaxedControl T U) :
    eulerApproxCurve hT hN f g y₀ α ζ z = (eulerStep hT hN f g y₀ α ζ N).x z := by
  unfold eulerApproxCurve; rfl

@[simp]
theorem eulerApproxCurve_apply (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) (x₀ : StateSpace d) (ξ : RelaxedControl T U)
    (t : TimeInterval T) :
    eulerApproxCurve hT hN f g y₀ α ζ (x₀, ξ) t = eulerApproxMinor hT hN f g y₀ α ζ t x₀ ξ := by
  unfold eulerApproxCurve eulerApproxMinor; rfl

theorem measurable_eulerApproxCurve (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) : Measurable (eulerApproxCurve hT hN f g y₀ α ζ) :=
  (eulerStep hT hN f g y₀ α ζ N).x_meas

/-- Euler-delay marginal flow $\hat{m}^N(t) = e_t \sharp \hat{\gamma}_N^N \in
\mathcal{P}^p(\mathbb{R}^d)$. -/
def eulerApproxMeasure (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) : C(TimeInterval T, WassSpace p d) :=
  (eulerStep hT hN f g y₀ α ζ N).m

theorem eulerApproxMeasure_def (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) :
    eulerApproxMeasure hT hN f g y₀ α ζ = (eulerStep hT hN f g y₀ α ζ N).m := by
  unfold eulerApproxMeasure; rfl

/-- Euler-delay path distribution $\hat{\chi}^N = \widehat{\mathscr{T}}_N^N \sharp \alpha \in
\mathcal{P}(C([0, T]; \mathbb{R}^d))$. -/
def eulerApproxLaw (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) : ProbabilityMeasure (CurveSpace T d) :=
  (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)).map
    (eulerApproxCurve hT hN f g y₀ α ζ)

theorem eulerApproxLaw_toMeasure (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) :
    ((eulerApproxLaw hT hN f g y₀ α ζ : ProbabilityMeasure (CurveSpace T d)) : Measure _) =
      (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _).map
        (eulerApproxCurve hT hN f g y₀ α ζ)) := by
  let αP : ProbabilityMeasure (StateSpace d × RelaxedControl T U) := α
  change (αP.map (eulerApproxCurve hT hN f g y₀ α ζ) : Measure (CurveSpace T d)) = _
  exact ProbabilityMeasure.toMeasure_map (ν := αP) (f := eulerApproxCurve hT hN f g y₀ α ζ)

theorem eulerApproxMeasure_eq_map_evalAt (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (f : MinorDynamics T p d d' U V) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d') (α : MinorControlDist T p d U m₀)
    (ζ : RelaxedControl T V) (t : TimeInterval T) :
    ((eulerApproxMeasure hT hN f g y₀ α ζ t : ProbabilityMeasure (StateSpace d)) : Measure _) =
      ((eulerApproxLaw hT hN f g y₀ α ζ : Measure (CurveSpace T d)).map (evalAt t)) := by
  unfold eulerApproxMeasure
  rw [(eulerStep hT hN f g y₀ α ζ N).m_map t, eulerApproxLaw_toMeasure,
    Measure.map_map (continuous_evalAt t).measurable (measurable_eulerApproxCurve hT hN f g y₀ α
        ζ)]
  rfl

private lemma step_integral_union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : RelaxedControl T U) {φ : TimeInterval T × U → E} (hφ : Continuous φ)
    {a t : TimeInterval T} (hat : a.1 ≤ t.1) :
    (∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1}, φ q ∂ξ.measure) =
      (∫ q in {q : TimeInterval T × U | q.1.1 ≤ a.1}, φ q ∂ξ.measure) +
        ∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), φ q ∂ξ.measure := by
  have h1 := stepIntegral_eq_sub ξ hφ a t
  rw [show (max a t).1 = max a.1 t.1 by rfl, max_eq_right (Subtype.coe_le_coe.mp hat)] at h1
  rw [h1, add_sub_cancel]

private lemma setIntegral_relaxedControl_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : 0 < T) (ξ : RelaxedControl T U) {φ : TimeInterval T × U → E} (hφ : Continuous φ) :
    (∫ q in {q : TimeInterval T × U | q.1.1 ≤ (0 : ℝ)}, φ q ∂ξ.measure) = 0 := by
  have h1 := norm_setIntegral_relaxedControl_le hT.le ξ ⟨0, ⟨le_rfl, hT.le⟩⟩ hφ continuous_const
    (fun q ↦ le_ciSup (isCompact_range (continuous_norm.comp hφ)).bddAbove q)
  rw [← RelaxedControl.measure_def, intervalIntegral.integral_same] at h1
  exact norm_le_zero_iff.mp h1

/-- Global integral representation `(17)` for the Euler-delay
major-agent approximation $\hat{y}^N$. -/
theorem eulerApproxMajor_eq_add_integral {A : ℝ} (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f)
    (hT : 0 < T) {N : ℕ} (hN : 0 < N) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) (t : TimeInterval T) :
    eulerApproxMajor hT hN f g y₀ α ζ t =
      y₀ + ∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1},
        g.g q.1 (eulerApproxMajor hT hN f g y₀ α ζ (delayTime hT hN q.1.1))
          (eulerApproxMeasure hT hN f g y₀ α ζ (delayTime hT hN q.1.1)) q.2 ∂ζ.measure := by
  let yN := eulerApproxMajor hT hN f g y₀ α ζ; let mN := eulerApproxMeasure hT hN f g y₀ α ζ
  let φg : TimeInterval T × V → StateSpace d' := fun q ↦
    g.g q.1 (yN (delayTime hT hN q.1.1)) (mN (delayTime hT hN q.1.1)) q.2
  have hφg_c : Continuous φg := continuous_g_delay hT hN g yN mN
  suffices h : ∀ k ≤ N, ∀ t : TimeInterval T, t.1 ≤ stepTime (T := T) N k →
      (eulerStep hT hN f g y₀ α ζ k).y t = y₀ + ∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, φg
          q ∂ζ.measure from
    h N le_rfl t (t.2.2.trans_eq (stepTime_self hN).symm)
  intro k hkN; induction k with
  | zero =>
    intro t ht; have ht0 : t = ⟨0, ⟨le_rfl, hT.le⟩⟩ :=
      Subtype.ext (le_antisymm (ht.trans_eq (stepTime_zero N)) t.2.1)
    subst ht0; change y₀ = y₀ + _; rw [setIntegral_relaxedControl_zero hT ζ hφg_c, add_zero]
  | succ k ih =>
    intro t ht; rcases le_or_gt t.1 (stepTime (T := T) N k) with hle | hgt
    · rw [(eulerStep_agree_succ hA hf hT hN (Nat.le_of_succ_le hkN) g y₀ α ζ hle).1]
      exact ih (Nat.le_of_succ_le hkN) t hle
    · obtain ⟨hy_eq, _⟩ := eulerStepNext_spec hA hf hT hN g α ζ k (eulerStep hT hN f g y₀ α ζ k)
      let a := gridPt hT N k
      have ha_val : a.1 = stepTime (T := T) N k := gridPt_val_of_le hT hN (Nat.le_of_succ_le hkN)
      have hat : a.1 ≤ t.1 := ha_val.symm ▸ hgt.le
      have hcongr : (∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set V),
          g.g q.1 ((eulerStep hT hN f g y₀ α ζ k).y (delayTime hT hN q.1.1))
            ((eulerStep hT hN f g y₀ α ζ k).m (delayTime hT hN q.1.1)) q.2 ∂ζ.measure) =
          ∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set V), φg q ∂ζ.measure :=
        setIntegral_congr_fun ((measurableSet_stepHalfOpenSet a t).prod MeasurableSet.univ)
          fun q hq ↦ by
            obtain ⟨hy_ag, _, hm_ag⟩ := eulerStep_agree_of_le hA hf hT hN
              (Nat.le_of_succ_le hkN) le_rfl g y₀ α ζ (delayTime_val_le_stepTime hT hN
                  (hq.1.2.trans ht))
            dsimp only [φg, yN, mN, eulerApproxMajor, eulerApproxMeasure]; rw [hy_ag, hm_ag]
      change (eulerStepNext hT hN f g α ζ k _).y t = _; rw [hy_eq]; dsimp only
          [ContinuousMap.coe_mk]
      rw [min_eq_right (show gridPt hT N k ≤ t from hat), ih (Nat.le_of_succ_le hkN) a ha_val.le,
        hcongr, add_assoc, ← step_integral_union ζ hφg_c hat]

/-- Global integral representation `(16)` for the Euler-delay
minor-agent approximation $\hat{x}^N(\cdot, x_0, \xi)$. -/
theorem eulerApproxMinor_eq_add_integral {A : ℝ} (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f)
    (hT : 0 < T) {N : ℕ} (hN : 0 < N) (g : MajorDynamics T p d d' V)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V)
    (t : TimeInterval T) (x₀ : StateSpace d) (ξ : RelaxedControl T U) :
    eulerApproxMinor hT hN f g y₀ α ζ t x₀ ξ =
      x₀ +
        (∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1},
          f.fI q.1 (eulerApproxMinor hT hN f g y₀ α ζ (delayTime hT hN q.1.1) x₀ ξ)
            (eulerApproxMeasure hT hN f g y₀ α ζ (delayTime hT hN q.1.1))
            (eulerApproxMajor hT hN f g y₀ α ζ (delayTime hT hN q.1.1)) q.2 ∂ξ.measure) +
        (∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1},
          f.fII q.1 (eulerApproxMinor hT hN f g y₀ α ζ (delayTime hT hN q.1.1) x₀ ξ)
            (eulerApproxMeasure hT hN f g y₀ α ζ (delayTime hT hN q.1.1))
            (eulerApproxMajor hT hN f g y₀ α ζ (delayTime hT hN q.1.1)) q.2 ∂ζ.measure) := by
  let xN : CurveSpace T d := eulerApproxCurve hT hN f g y₀ α ζ (x₀, ξ)
  let yN := eulerApproxMajor hT hN f g y₀ α ζ; let mN := eulerApproxMeasure hT hN f g y₀ α ζ
  let φI : TimeInterval T × U → StateSpace d := fun q ↦ f.fI q.1
    (xN (delayTime hT hN q.1.1)) (mN (delayTime hT hN q.1.1)) (yN (delayTime hT hN q.1.1)) q.2
  let φII : TimeInterval T × V → StateSpace d := fun q ↦ f.fII q.1
    (xN (delayTime hT hN q.1.1)) (mN (delayTime hT hN q.1.1)) (yN (delayTime hT hN q.1.1)) q.2
  have hφI_c : Continuous φI := continuous_fI_delay hT hN f xN mN yN
  have hφII_c : Continuous φII := continuous_fII_delay hT hN f xN mN yN
  suffices h : ∀ k ≤ N, ∀ t : TimeInterval T, t.1 ≤ stepTime (T := T) N k →
      (eulerStep hT hN f g y₀ α ζ k).x (x₀, ξ) t =
        x₀ + (∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1}, φI q ∂ξ.measure) +
          (∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, φII q ∂ζ.measure) from
    h N le_rfl t (t.2.2.trans_eq (stepTime_self hN).symm)
  intro k hkN; induction k with
  | zero =>
    intro t ht; have ht0 : t = ⟨0, ⟨le_rfl, hT.le⟩⟩ :=
      Subtype.ext (le_antisymm (ht.trans_eq (stepTime_zero N)) t.2.1)
    subst ht0; change x₀ = x₀ + _ + _
    rw [setIntegral_relaxedControl_zero hT ξ hφI_c,
      setIntegral_relaxedControl_zero hT ζ hφII_c, add_zero, add_zero]
  | succ k ih =>
    intro t ht; rcases le_or_gt t.1 (stepTime (T := T) N k) with hle | hgt
    · rw [(eulerStep_agree_succ hA hf hT hN (Nat.le_of_succ_le hkN) g y₀ α ζ hle).2.1 (x₀, ξ)]
      exact ih (Nat.le_of_succ_le hkN) t hle
    · obtain ⟨_, hx_eq⟩ := eulerStepNext_spec hA hf hT hN g α ζ k (eulerStep hT hN f g y₀ α ζ k)
      let a := gridPt hT N k
      have ha_val : a.1 = stepTime (T := T) N k := gridPt_val_of_le hT hN (Nat.le_of_succ_le hkN)
      have hat : a.1 ≤ t.1 := ha_val.symm ▸ hgt.le
      have hag {r : TimeInterval T} (hr : r.1 ≤ t.1) :
          (eulerStep hT hN f g y₀ α ζ k).y (delayTime hT hN r.1) = yN (delayTime hT hN r.1) ∧
          (eulerStep hT hN f g y₀ α ζ k).x (x₀, ξ) (delayTime hT hN r.1) = xN (delayTime hT hN
              r.1) ∧
          (eulerStep hT hN f g y₀ α ζ k).m (delayTime hT hN r.1) = mN (delayTime hT hN r.1) := by
        obtain ⟨h1, h2, h3⟩ := eulerStep_agree_of_le hA hf hT hN (Nat.le_of_succ_le hkN) le_rfl
          g y₀ α ζ (delayTime_val_le_stepTime hT hN (hr.trans ht))
        exact ⟨h1.symm, (h2 (x₀, ξ)).symm, h3.symm⟩
      have hcongrI : (∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U),
          f.fI q.1 ((eulerStep hT hN f g y₀ α ζ k).x (x₀, ξ) (delayTime hT hN q.1.1))
            ((eulerStep hT hN f g y₀ α ζ k).m (delayTime hT hN q.1.1))
            ((eulerStep hT hN f g y₀ α ζ k).y (delayTime hT hN q.1.1)) q.2 ∂ξ.measure) =
          ∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set U), φI q ∂ξ.measure :=
        setIntegral_congr_fun ((measurableSet_stepHalfOpenSet a t).prod MeasurableSet.univ)
          fun q hq ↦ by obtain ⟨h1, h2, h3⟩ := hag hq.1.2; dsimp only [φI]; rw [h1, h2, h3]
      have hcongrII : (∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set V),
          f.fII q.1 ((eulerStep hT hN f g y₀ α ζ k).x (x₀, ξ) (delayTime hT hN q.1.1))
            ((eulerStep hT hN f g y₀ α ζ k).m (delayTime hT hN q.1.1))
            ((eulerStep hT hN f g y₀ α ζ k).y (delayTime hT hN q.1.1)) q.2 ∂ζ.measure) =
          ∫ q in stepHalfOpenSet a t ×ˢ (Set.univ : Set V), φII q ∂ζ.measure :=
        setIntegral_congr_fun ((measurableSet_stepHalfOpenSet a t).prod MeasurableSet.univ)
          fun q hq ↦ by obtain ⟨h1, h2, h3⟩ := hag hq.1.2; dsimp only [φII]; rw [h1, h2, h3]
      change (eulerStepNext hT hN f g α ζ k _).x (x₀, ξ) t = _
      rw [hx_eq (x₀, ξ), min_eq_right (show gridPt hT N k ≤ t from hat),
        ih (Nat.le_of_succ_le hkN) a ha_val.le, hcongrI, hcongrII,
        step_integral_union ξ hφI_c hat, step_integral_union ζ hφII_c hat]; abel

end StepwiseConstruction

end StepwiseConstruction

end Papers.arxiv_2212_05736
