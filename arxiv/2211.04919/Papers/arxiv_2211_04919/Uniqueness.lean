module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jader E. Brasil, Elismar R. Oliveira,
   Rafael Rigão Souza, "Thermodynamic formalism for general iterated function systems with
   measures", arXiv:2211.04919, https://arxiv.org/abs/2211.04919. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04919.Pressure
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Pressure Differentiability and Uniqueness of Equilibrium State Marginals

Formalization of the convex pressure functional $p(\varphi) = P(\exp(\varphi))$ on
$C(X, \mathbb{R})$, its convexity, monotonicity, $1$-Lipschitz continuity, chord-slope monotonicity,
one-sided directional derivative $d^+ p(\varphi)(\eta)$, subdifferential $\partial p(\varphi)$
in $\mathscr{M}_s(X)$, Gâteaux differentiability characterization (Theorem 6.1), and uniqueness
of the projected equilibrium-state marginal $\Phi(\hat{\mu}) = \pi_{X*}\hat{\mu}$ when $p$ is
Gâteaux differentiable at $\ln \psi$ (Corollary 6.2), from Section 6
(`\label{uniqueness-for-eqstates}`, lines 1170–1257) of Jader E. Brasil, Elismar R. Oliveira, and
Rafael Rigão Souza, *Thermodynamic formalism for general iterated function systems with measures*
(`arXiv:2211.04919v1`, https://arxiv.org/abs/2211.04919).

## Main declarations

- `expC`, `logPressureFunctional`, `coe_logPressureFunctional_eq_iSup`,
  `logPressureFunctional_add_const`, `monotone_logPressureFunctional`,
  `convex_logPressureFunctional`, `lipschitzWith_logPressureFunctional`: the convex pressure
  functional $p(\varphi) = P(\exp(\varphi))$ (`eq. \eqref{def-funcional-p}`) and its convex-analytic
  properties.
- `mul_slope_le_mul_slope_logPressureFunctional`, `rightDerivPressure`,
  `tendsto_nhdsWithin_Ioi_slope_logPressureFunctional`, `rightDerivPressure_smul_of_pos`,
  `rightDerivPressure_add_le`: chord-slope monotonicity and sublinearity of the one-sided
  directional derivative $d^+ p(\varphi)(\eta)$.
- `IsPressureSubgradient`, `ifsPressureSubdiff`, `IsGateauxDiffAt`, `HasGateauxDerivAt`:
  subgradients in $\mathscr{M}_s(X)$, subdifferential $\partial p(\varphi)$, and Gâteaux
  differentiability on a real normed space.
- `mem_ifsPressureSubdiff_iff_le_rightDerivPressure`,
  `subsingleton_ifsPressureSubdiff_iff_hasGateauxDerivAt`, `teo_gateaux_unicidade`:
  **Theorem 6.1**, characterizing $\partial p(\varphi)$ via
  $d^+ p(\varphi)$ and singleton $\partial p(\varphi)$ via Gâteaux differentiability.
- `toSignedMeasure_fstMarginal_mem_ifsPressureSubdiff_of_isIFSEquilibriumState`,
  `nonempty_ifsPressureSubdiff`,
  `unique_fstMarginal_equilibriumStates_of_hasGateauxDerivAt`: **Corollary 6.2**, showing every
  equilibrium state $\hat{\mu}$ projects to a subgradient $\Phi(\hat{\mu}) \in
  \partial p(\ln \psi)$ and that $\#\{\Phi(\hat{\mu})\} = 1$ under Gâteaux differentiability.

## Source correspondence

- `arXiv:2211.04919v1`, Section 6 (`\label{uniqueness-for-eqstates}`, lines 1170–1257):
  - Equation `\eqref{def-funcional-p}` (lines 1175–1177): `expC`, `logPressureFunctional`.
  - Subgradients and subdifferential (lines 1180–1186): `IsPressureSubgradient`,
    `ifsPressureSubdiff`.
  - Chord-slope inequality and one-sided derivative (lines 1190–1202):
    `mul_slope_le_mul_slope_logPressureFunctional`, `rightDerivPressure`,
    `tendsto_nhdsWithin_Ioi_slope_logPressureFunctional`.
  - Theorem 6.1 (`\label{teo-gateaux-unicidade}`, lines 1205–1220):
    `mem_ifsPressureSubdiff_iff_le_rightDerivPressure`,
    `subsingleton_ifsPressureSubdiff_iff_hasGateauxDerivAt`, `teo_gateaux_unicidade`.
  - Corollary 6.2 (lines 1223–1257):
    `toSignedMeasure_fstMarginal_mem_ifsPressureSubdiff_of_isIFSEquilibriumState`,
    `unique_fstMarginal_equilibriumStates_of_hasGateauxDerivAt`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported

namespace Papers.arxiv_2211_04919

/-! ### 1. The Convex Pressure Functional $p(\varphi) = P(\exp(\varphi))$ -/

section LogPressureFunctional

/-- Pointwise exponential $\exp(\varphi) \in C(X, \mathbb{R})$ of $\varphi \in C(X, \mathbb{R})$. -/
noncomputable def expC {X : Type*} [TopologicalSpace X] (φ : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun x ↦ Real.exp (φ x), Real.continuous_exp.comp φ.continuous⟩

theorem expC_def {X : Type*} [TopologicalSpace X] (φ : C(X, ℝ)) :
    expC φ = ⟨fun x ↦ Real.exp (φ x), Real.continuous_exp.comp φ.continuous⟩ := by rfl

@[simp, grind =]
theorem expC_apply {X : Type*} [TopologicalSpace X] (φ : C(X, ℝ)) (x : X) :
    expC φ x = Real.exp (φ x) := by rfl

theorem expC_pos {X : Type*} [TopologicalSpace X] (φ : C(X, ℝ)) (x : X) :
    0 < expC φ x := Real.exp_pos (φ x)

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- The log-potential topological pressure functional $p : C(X, \mathbb{R}) \to \mathbb{R}$ given
by $p(\varphi) = P(\exp(\varphi))$ (`eq. \eqref{def-funcional-p}`). -/
noncomputable def logPressureFunctional [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ : C(X, ℝ)) : ℝ :=
  ifsRealPressure hτ μ (expC_pos φ)

theorem logPressureFunctional_def [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ : C(X, ℝ)) :
    logPressureFunctional hτ μ φ = ifsRealPressure hτ μ (expC_pos φ) := by rfl

/-- Variational representation of $p(\varphi) = P(\exp(\varphi))$ in `EReal`:
$(p(\varphi) : \mathrm{EReal}) = \sup_{\hat{\nu} \in \mathcal{H}(\mathcal{R})}
\left\{ h_v^\mu(\hat{\nu}) + \int_X \varphi\, d\nu \right\}$. -/
theorem coe_logPressureFunctional_eq_iSup [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ : C(X, ℝ)) :
    (logPressureFunctional hτ μ φ : EReal) =
      ⨆ νHat : {νHat : ProbabilityMeasure (X × Θ) // νHat ∈ holonomicProbSet τ},
        (variationalEntropy hτ μ νHat.1 +
          ((∫ x, φ x ∂(fstMarginal νHat.1 : Measure X) : ℝ) : EReal)) := by
  rw [logPressureFunctional_def, coe_ifsRealPressure,
    ifsPressure_eq_iSup_variationalEntropy_add_integral]
  refine iSup_congr fun νHat ↦ ?_
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact Real.log_exp (φ x)

/-- Upper-bound characterization $p(\varphi) \le r$ via holonomic probability measures. -/
theorem logPressureFunctional_le_iff [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ : C(X, ℝ)) (r : ℝ) :
    logPressureFunctional hτ μ φ ≤ r ↔
      ∀ νHat ∈ holonomicProbSet τ,
        variationalEntropy hτ μ νHat +
          ((∫ x, φ x ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) ≤ (r : EReal) := by
  rw [← EReal.coe_le_coe_iff, coe_logPressureFunctional_eq_iSup]
  exact ⟨fun h νHat hν ↦ (le_iSup _ ⟨νHat, hν⟩).trans h, fun h ↦ iSup_le fun u ↦ h u.1 u.2⟩

/-- Lower bound $h_v^\mu(\hat{\nu}) + \int_X \varphi\, d\nu \le p(\varphi)$ for any
$\hat{\nu} \in \mathcal{H}(\mathcal{R})$. -/
theorem variationalEntropy_add_integral_le_logPressureFunctional [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (φ : C(X, ℝ))
    {νHat : ProbabilityMeasure (X × Θ)} (hν : νHat ∈ holonomicProbSet τ) :
    variationalEntropy hτ μ νHat +
      ((∫ x, φ x ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) ≤
      (logPressureFunctional hτ μ φ : EReal) :=
  (logPressureFunctional_le_iff hτ μ φ _).mp le_rfl νHat hν

/-- Translation property $p(\varphi + c) = p(\varphi) + c$ for constants $c \in \mathbb{R}$. -/
theorem logPressureFunctional_add_const [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ : C(X, ℝ)) (c : ℝ) :
    logPressureFunctional hτ μ (φ + ContinuousMap.const X c) =
      logPressureFunctional hτ μ φ + c := by
  refine le_antisymm ?_ ?_
  · rw [logPressureFunctional_le_iff]
    intro νHat hν
    have hle := variationalEntropy_add_integral_le_logPressureFunctional hτ μ φ hν
    have hint : ∫ x, (φ + ContinuousMap.const X c) x ∂(fstMarginal νHat : Measure X) =
        ∫ x, φ x ∂(fstMarginal νHat : Measure X) + c := by
      dsimp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
      rw [integral_add φ.continuous.integrable_of_compactSpace (integrable_const _),
        integral_const, probReal_univ, one_smul]
    rw [hint, EReal.coe_add, ← add_assoc, EReal.coe_add]
    gcongr
  · rw [← le_sub_iff_add_le, logPressureFunctional_le_iff]
    intro νHat hν
    have hle := variationalEntropy_add_integral_le_logPressureFunctional hτ μ
      (φ + ContinuousMap.const X c) hν
    have hint : ∫ x, (φ + ContinuousMap.const X c) x ∂(fstMarginal νHat : Measure X) =
        ∫ x, φ x ∂(fstMarginal νHat : Measure X) + c := by
      dsimp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
      rw [integral_add φ.continuous.integrable_of_compactSpace (integrable_const _),
        integral_const, probReal_univ, one_smul]
    rw [hint, EReal.coe_add, ← add_assoc] at hle
    induction hv : variationalEntropy hτ μ νHat using EReal.rec with
    | bot => simp
    | top => exact absurd hv (variationalEntropy_ne_top hτ μ νHat)
    | coe v =>
      rw [hv, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- Monotonicity of $p(\varphi)$ with respect to the pointwise order on $C(X, \mathbb{R})$. -/
theorem monotone_logPressureFunctional [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) : Monotone (logPressureFunctional hτ μ) := by
  intro φ₁ φ₂ hle
  rw [logPressureFunctional_le_iff]; intro νHat hν
  refine le_trans ?_ (variationalEntropy_add_integral_le_logPressureFunctional hτ μ φ₂ hν)
  refine add_le_add_right (EReal.coe_le_coe_iff.mpr ?_) _
  exact integral_mono φ₁.continuous.integrable_of_compactSpace
    φ₂.continuous.integrable_of_compactSpace hle

/-- Convexity inequality $p(a \varphi_1 + b \varphi_2) \le a p(\varphi_1) + b p(\varphi_2)$ for
$a, b \ge 0$ with $a + b = 1$. -/
theorem logPressureFunctional_convex_comb_le [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {φ₁ φ₂ : C(X, ℝ)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    logPressureFunctional hτ μ (a • φ₁ + b • φ₂) ≤
      a * logPressureFunctional hτ μ φ₁ + b * logPressureFunctional hτ μ φ₂ := by
  rw [logPressureFunctional_le_iff]; intro νHat hν
  induction hv : variationalEntropy hτ μ νHat using EReal.rec with
  | bot => simp
  | top => exact absurd hv (variationalEntropy_ne_top hτ μ νHat)
  | coe v =>
    have h1 := variationalEntropy_add_integral_le_logPressureFunctional hτ μ φ₁ hν
    have h2 := variationalEntropy_add_integral_le_logPressureFunctional hτ μ φ₂ hν
    rw [hv, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
    have hint : ∫ x, (a • φ₁ + b • φ₂) x ∂(fstMarginal νHat : Measure X) =
        a * ∫ x, φ₁ x ∂(fstMarginal νHat : Measure X) +
          b * ∫ x, φ₂ x ∂(fstMarginal νHat : Measure X) := by
      dsimp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [integral_add (φ₁.continuous.integrable_of_compactSpace.const_mul a)
          (φ₂.continuous.integrable_of_compactSpace.const_mul b),
        integral_const_mul, integral_const_mul]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, hint]
    have hv_comb : v = a * v + b * v := by
      calc
        v = (a + b) * v := by rw [hab, one_mul]
        _ = a * v + b * v := add_mul a b v
    nlinarith

/-- Convexity of $p : C(X, \mathbb{R}) \to \mathbb{R}$ on `Set.univ`. -/
theorem convexOn_logPressureFunctional [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) : ConvexOn ℝ Set.univ (logPressureFunctional hτ μ) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦
    logPressureFunctional_convex_comb_le hτ μ ha hb hab⟩

/-- $1$-Lipschitz continuity $|p(\varphi_1) - p(\varphi_2)| \le \|\varphi_1 - \varphi_2\|$. -/
theorem lipschitzWith_logPressureFunctional [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) : LipschitzWith 1 (logPressureFunctional hτ μ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro φ₁ φ₂
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hle1 : φ₁ ≤ φ₂ + ContinuousMap.const X ‖φ₁ - φ₂‖ := fun x ↦ by
    change φ₁ x ≤ φ₂ x + ‖φ₁ - φ₂‖
    have hx : φ₁ x - φ₂ x ≤ ‖φ₁ - φ₂‖ := (Real.le_norm_self _).trans ((φ₁ - φ₂).norm_coe_le_norm x)
    linarith
  have hle2 : φ₂ ≤ φ₁ + ContinuousMap.const X ‖φ₁ - φ₂‖ := fun x ↦ by
    change φ₂ x ≤ φ₁ x + ‖φ₁ - φ₂‖
    have hx : φ₂ x - φ₁ x ≤ ‖φ₁ - φ₂‖ := by
      rw [← norm_sub_rev]
      exact (Real.le_norm_self _).trans ((φ₂ - φ₁).norm_coe_le_norm x)
    linarith
  have hp1 := (monotone_logPressureFunctional hτ μ hle1).trans_eq
    (logPressureFunctional_add_const hτ μ φ₂ ‖φ₁ - φ₂‖)
  have hp2 := (monotone_logPressureFunctional hτ μ hle2).trans_eq
    (logPressureFunctional_add_const hτ μ φ₁ ‖φ₁ - φ₂‖)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Continuity of $p : C(X, \mathbb{R}) \to \mathbb{R}$. -/
theorem continuous_logPressureFunctional [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) : Continuous (logPressureFunctional hτ μ) :=
  (lipschitzWith_logPressureFunctional hτ μ).continuous

/-! ### 2. Chord-Slope Monotonicity and One-Sided Directional Derivative $d^+ p(\varphi)$ -/

/-- Chord-slope inequality
$s(p(\varphi + t\eta) - p(\varphi)) \le t(p(\varphi + s\eta) - p(\varphi))$
for $0 < t \le s$ (Section 6, line 1193). -/
theorem mul_slope_le_mul_slope_logPressureFunctional [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (φ η : C(X, ℝ))
    {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    s * (logPressureFunctional hτ μ (φ + t • η) - logPressureFunctional hτ μ φ) ≤
      t * (logPressureFunctional hτ μ (φ + s • η) - logPressureFunctional hτ μ φ) := by
  have hs : 0 < s := ht.trans_le hts
  have ha : 0 ≤ 1 - t / s := sub_nonneg.mpr ((div_le_one hs).mpr hts)
  have hb : 0 ≤ t / s := div_nonneg ht.le hs.le
  have hab : (1 - t / s) + t / s = 1 := sub_add_cancel 1 (t / s)
  have hcomb : φ + t • η = (1 - t / s) • φ + (t / s) • (φ + s • η) := by
    ext x
    dsimp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    field_simp [hs.ne']
    ring
  have hconv := logPressureFunctional_convex_comb_le hτ μ (φ₁ := φ) (φ₂ := φ + s • η) ha hb hab
  rw [← hcomb] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hs.le
  have hsimpl : s * ((1 - t / s) * logPressureFunctional hτ μ φ +
      (t / s) * logPressureFunctional hτ μ (φ + s • η)) =
      (s - t) * logPressureFunctional hτ μ φ + t * logPressureFunctional hτ μ (φ + s • η) := by
    field_simp [hs.ne']
  rw [hsimpl] at hmul
  linarith

/-- Difference-quotient monotonicity
$\frac{p(\varphi + t\eta) - p(\varphi)}{t} \le \frac{p(\varphi + s\eta) - p(\varphi)}{s}$
for $0 < t \le s$. -/
theorem slope_logPressureFunctional_le_of_le [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (φ η : C(X, ℝ))
    {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    (logPressureFunctional hτ μ (φ + t • η) - logPressureFunctional hτ μ φ) / t ≤
      (logPressureFunctional hτ μ (φ + s • η) - logPressureFunctional hτ μ φ) / s := by
  have hs : 0 < s := ht.trans_le hts
  rw [div_le_div_iff₀ ht hs]
  have h := mul_slope_le_mul_slope_logPressureFunctional hτ μ φ η ht hts
  linarith

/-- Uniform Lipschitz bounds $-\|\eta\| \le \frac{p(\varphi + t\eta) - p(\varphi)}{t} \le \|\eta\|$
for all $t > 0$. -/
theorem abs_slope_logPressureFunctional_le_norm [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (φ η : C(X, ℝ))
    {t : ℝ} (ht : 0 < t) :
    |(logPressureFunctional hτ μ (φ + t • η) - logPressureFunctional hτ μ φ) / t| ≤ ‖η‖ := by
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  have hlip := (lipschitzWith_logPressureFunctional hτ μ).dist_le_mul (φ + t • η) φ
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg ht.le, mul_comm] at hlip
  exact hlip

/-- One-sided directional derivative
$d^+ p(\varphi)(\eta) = \lim_{t \downarrow 0} \frac{p(\varphi + t\eta) - p(\varphi)}{t}$
(Section 6, line 1198). -/
noncomputable def rightDerivPressure [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ η : C(X, ℝ)) : ℝ :=
  sInf ((fun t : ℝ ↦
    (logPressureFunctional hτ μ (φ + t • η) - logPressureFunctional hτ μ φ) / t) '' Set.Ioi 0)

theorem rightDerivPressure_def [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ η : C(X, ℝ)) :
    rightDerivPressure hτ μ φ η =
      sInf ((fun t : ℝ ↦
        (logPressureFunctional hτ μ (φ + t • η) - logPressureFunctional hτ μ φ) / t) ''
          Set.Ioi 0) := by rfl

/-- Upper bound $d^+ p(\varphi)(\eta) \le \frac{p(\varphi + t\eta) - p(\varphi)}{t}$ for $t > 0$. -/
theorem rightDerivPressure_le_slope [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ η : C(X, ℝ)) {t : ℝ} (ht : 0 < t) :
    rightDerivPressure hτ μ φ η ≤
      (logPressureFunctional hτ μ (φ + t • η) - logPressureFunctional hτ μ φ) / t := by
  refine csInf_le ⟨-‖η‖, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (abs_le.mp (abs_slope_logPressureFunctional_le_norm hτ μ φ η hs)).1

/-- Norm bound $|d^+ p(\varphi)(\eta)| \le \|\eta\|$. -/
theorem abs_rightDerivPressure_le_norm [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ η : C(X, ℝ)) :
    |rightDerivPressure hτ μ φ η| ≤ ‖η‖ := by
  have hb := abs_le.mp (abs_slope_logPressureFunctional_le_norm hτ μ φ η zero_lt_one)
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine le_csInf (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (abs_le.mp (abs_slope_logPressureFunctional_le_norm hτ μ φ η ht)).1
  · exact (rightDerivPressure_le_slope hτ μ φ η zero_lt_one).trans hb.2

/-- Convergence $\lim_{t \downarrow 0} \frac{p(\varphi + t\eta) - p(\varphi)}{t} =
d^+ p(\varphi)(\eta)$ along `𝓝[>] 0`. -/
theorem tendsto_nhdsWithin_Ioi_slope_logPressureFunctional [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (φ η : C(X, ℝ)) :
    Tendsto
      (fun t : ℝ ↦ (logPressureFunctional hτ μ (φ + t • η) - logPressureFunctional hτ μ φ) / t)
      (𝓝[>] 0) (𝓝 (rightDerivPressure hτ μ φ η)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let S : ℝ → ℝ :=
    fun t ↦ (logPressureFunctional hτ μ (φ + t • η) - logPressureFunctional hτ μ φ) / t
  have hne : (S '' Set.Ioi 0).Nonempty := ⟨S 1, 1, zero_lt_one, rfl⟩
  have hlt : rightDerivPressure hτ μ φ η < rightDerivPressure hτ μ φ η + ε :=
    lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hSt₀⟩ := (csInf_lt_iff ⟨-‖η‖, by
    rintro _ ⟨s, hs, rfl⟩
    exact (abs_le.mp (abs_slope_logPressureFunctional_le_norm hτ μ φ η hs)).1⟩ hne).mp hlt
  refine ⟨t₀, ht₀, fun t ht_pos ht_dist ↦ ?_⟩
  have ht_lt : t < t₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
    exact ht_dist
  have h1 : rightDerivPressure hτ μ φ η ≤ S t := rightDerivPressure_le_slope hτ μ φ η ht_pos
  have h2 : S t ≤ S t₀ := slope_logPressureFunctional_le_of_le hτ μ φ η ht_pos ht_lt.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Positive homogeneity $d^+ p(\varphi)(c \eta) = c \, d^+ p(\varphi)(\eta)$ for $c > 0$. -/
theorem rightDerivPressure_smul_of_pos [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ η : C(X, ℝ)) {c : ℝ} (hc : 0 < c) :
    rightDerivPressure hτ μ φ (c • η) = c * rightDerivPressure hτ μ φ η := by
  have hlim1 := tendsto_nhdsWithin_Ioi_slope_logPressureFunctional hτ μ φ (c • η)
  have hlim2 : Tendsto (fun t : ℝ ↦
      c * ((logPressureFunctional hτ μ (φ + (c * t) • η) - logPressureFunctional hτ μ φ) / (c * t)))
      (𝓝[>] 0) (𝓝 (c * rightDerivPressure hτ μ φ η)) := by
    refine tendsto_const_nhds.mul
      ((tendsto_nhdsWithin_Ioi_slope_logPressureFunctional hτ μ φ η).comp ?_)
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ mul_pos hc ht⟩
    have h0 : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).continuousWithinAt
    simpa using h0
  have heq : (fun t : ℝ ↦
      (logPressureFunctional hτ μ (φ + t • (c • η)) - logPressureFunctional hτ μ φ) / t) =
      fun t : ℝ ↦
        c * ((logPressureFunctional hτ μ (φ + (c * t) • η) - logPressureFunctional hτ μ φ) /
          (c * t)) := by
    ext t
    rw [smul_smul, mul_comm t c]
    field_simp [hc.ne']
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- Subadditivity $d^+ p(\varphi)(\eta_1 + \eta_2) \le d^+ p(\varphi)(\eta_1) +
d^+ p(\varphi)(\eta_2)$. -/
theorem rightDerivPressure_add_le [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ η₁ η₂ : C(X, ℝ)) :
    rightDerivPressure hτ μ φ (η₁ + η₂) ≤
      rightDerivPressure hτ μ φ η₁ + rightDerivPressure hτ μ φ η₂ := by
  have hlim_lhs := tendsto_nhdsWithin_Ioi_slope_logPressureFunctional hτ μ φ (η₁ + η₂)
  have hlim_rhs : Tendsto (fun t : ℝ ↦
      (logPressureFunctional hτ μ (φ + (2 * t) • η₁) - logPressureFunctional hτ μ φ) / (2 * t) +
      (logPressureFunctional hτ μ (φ + (2 * t) • η₂) - logPressureFunctional hτ μ φ) / (2 * t))
      (𝓝[>] 0) (𝓝 (rightDerivPressure hτ μ φ η₁ + rightDerivPressure hτ μ φ η₂)) := by
    have h2t : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ mul_pos zero_lt_two ht⟩
      have h0 : Tendsto (fun t : ℝ ↦ (2 : ℝ) * t) (𝓝[>] 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).continuousWithinAt
      simpa using h0
    exact ((tendsto_nhdsWithin_Ioi_slope_logPressureFunctional hτ μ φ η₁).comp h2t).add
      ((tendsto_nhdsWithin_Ioi_slope_logPressureFunctional hτ μ φ η₂).comp h2t)
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
  have hcomb : φ + t • (η₁ + η₂) =
      ((1 / 2 : ℝ) • (φ + (2 * t) • η₁)) + ((1 / 2 : ℝ) • (φ + (2 * t) • η₂)) := by
    ext x
    dsimp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  have hconv := logPressureFunctional_convex_comb_le hτ μ
    (φ₁ := φ + (2 * t) • η₁) (φ₂ := φ + (2 * t) • η₂)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [← hcomb] at hconv
  calc
    (logPressureFunctional hτ μ (φ + t • (η₁ + η₂)) - logPressureFunctional hτ μ φ) / t
      ≤ ((1 / 2 * logPressureFunctional hτ μ (φ + (2 * t) • η₁) +
          1 / 2 * logPressureFunctional hτ μ (φ + (2 * t) • η₂)) -
          logPressureFunctional hτ μ φ) / t := by
        gcongr
    _ = (logPressureFunctional hτ μ (φ + (2 * t) • η₁) - logPressureFunctional hτ μ φ) / (2 * t) +
        (logPressureFunctional hτ μ (φ + (2 * t) • η₂) - logPressureFunctional hτ μ φ) /
          (2 * t) := by
        field_simp [ht.ne']
        ring

end LogPressureFunctional

/-! ### 3. Subdifferential $\partial p(\varphi) \subseteq \mathscr{M}_s(X)$ and Theorem 6.1 -/

section SubdifferentialAndGateaux

/-- Gâteaux differentiability of $F : E \to \mathbb{R}$ at $\varphi \in E$ with derivative
$L \in E^*$: $\lim_{t \to 0,\, t \ne 0} \frac{F(\varphi + t\eta) - F(\varphi)}{t} = L(\eta)$ for all
$\eta \in E$. -/
def IsGateauxDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (φ : E) (L : StrongDual ℝ E) : Prop :=
  ∀ η : E, Tendsto (fun t : ℝ ↦ (F (φ + t • η) - F φ) / t) (𝓝[≠] 0) (𝓝 (L η))

/-- Existence of a continuous linear Gâteaux derivative of $F$ at $\varphi$. -/
def HasGateauxDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (φ : E) : Prop :=
  ∃ L : StrongDual ℝ E, IsGateauxDiffAt F φ L

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Subgradient predicate for a Borel signed measure $\nu \in \mathscr{M}_s(X)$ at
$\varphi \in C(X, \mathbb{R})$: $p(\eta) \ge p(\varphi) + \int_X (\eta - \varphi)\, d\nu$ for all
$\eta \in C(X, \mathbb{R})$ (Section 6, line 1183). -/
def IsPressureSubgradient [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ : C(X, ℝ)) (ν : SignedMeasure X) : Prop :=
  ∀ η : C(X, ℝ),
    logPressureFunctional hτ μ φ + (∫ᵛ x, (η - φ) x ∂•ν) ≤ logPressureFunctional hτ μ η

/-- Subdifferential $\partial p(\varphi) \subseteq \mathscr{M}_s(X)$ of the log-pressure functional
at $\varphi \in C(X, \mathbb{R})$ (Section 6, line 1186). -/
def ifsPressureSubdiff [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ : C(X, ℝ)) : Set (SignedMeasure X) :=
  {ν | IsPressureSubgradient hτ μ φ ν}

@[simp, grind =]
theorem mem_ifsPressureSubdiff_iff [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {φ : C(X, ℝ)} {ν : SignedMeasure X} :
    ν ∈ ifsPressureSubdiff hτ μ φ ↔
      ∀ η : C(X, ℝ),
        logPressureFunctional hτ μ φ + (∫ᵛ x, (η - φ) x ∂•ν) ≤ logPressureFunctional hτ μ η := by
  rfl

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private lemma integral_lsmul_eq_integral_mul_local (s : SignedMeasure X) (f : X → ℝ) :
    (∫ᵛ x, f x ∂•s) = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; s] := by
  have hB : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      ContinuousLinearMap.mul ℝ ℝ := by ext; simp
  rw [hB]

private lemma toDual_signedMeasureEquivRegular_apply (ν : SignedMeasure X) (f : C(X, ℝ)) :
    VectorMeasure.regularSubmodule.toDual X ℝ (signedMeasureEquivRegular ν) f =
      ∫ᵛ x, f x ∂•ν := by
  rw [VectorMeasure.regularSubmodule.toDual_apply, coe_signedMeasureEquivRegular_apply,
    integral_lsmul_eq_integral_mul_local]

private lemma signedMeasure_integral_sub (ν : SignedMeasure X) (f g : C(X, ℝ)) :
    (∫ᵛ x, (f - g) x ∂•ν) = (∫ᵛ x, f x ∂•ν) - (∫ᵛ x, g x ∂•ν) := by
  simp only [← toDual_signedMeasureEquivRegular_apply]
  exact map_sub _ f g

private lemma signedMeasure_integral_neg (ν : SignedMeasure X) (f : C(X, ℝ)) :
    (∫ᵛ x, (-f) x ∂•ν) = -(∫ᵛ x, f x ∂•ν) := by
  simp only [← toDual_signedMeasureEquivRegular_apply]
  exact map_neg _ f

private lemma signedMeasure_integral_smul (ν : SignedMeasure X) (c : ℝ) (f : C(X, ℝ)) :
    (∫ᵛ x, (c • f) x ∂•ν) = c * (∫ᵛ x, f x ∂•ν) := by
  simp only [← toDual_signedMeasureEquivRegular_apply, map_smul, smul_eq_mul]

/-- **Theorem 6.1 (Part 1)**: a Borel signed measure
$\nu \in \mathscr{M}_s(X)$ belongs to $\partial p(\varphi)$ if and only if
$\nu(\eta) \le d^+ p(\varphi)(\eta)$ for all $\eta \in C(X, \mathbb{R})$. -/
theorem mem_ifsPressureSubdiff_iff_le_rightDerivPressure [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {φ : C(X, ℝ)} {ν : SignedMeasure X} :
    ν ∈ ifsPressureSubdiff hτ μ φ ↔
      ∀ η : C(X, ℝ), (∫ᵛ x, η x ∂•ν) ≤ rightDerivPressure hτ μ φ η := by
  rw [mem_ifsPressureSubdiff_iff]
  refine ⟨fun hsub η ↦ ?_, fun hle η ↦ ?_⟩
  · refine ge_of_tendsto (tendsto_nhdsWithin_Ioi_slope_logPressureFunctional hτ μ φ η) ?_
    refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
    have hstep := hsub (φ + t • η)
    rw [add_sub_cancel_left, signedMeasure_integral_smul] at hstep
    rw [le_div_iff₀ ht, mul_comm]
    linarith
  · have h1 := (hle (η - φ)).trans (rightDerivPressure_le_slope hτ μ φ (η - φ) zero_lt_one)
    rw [one_smul, add_sub_cancel, div_one] at h1
    linarith

/-- **Theorem 6.1 (Part 2)**: $\partial p(\varphi)$ is a
subsingleton if and only if $p$ is Gâteaux differentiable at $\varphi$. -/
theorem subsingleton_ifsPressureSubdiff_iff_hasGateauxDerivAt [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (φ : C(X, ℝ)) :
    (ifsPressureSubdiff hτ μ φ).Subsingleton ↔
      HasGateauxDerivAt (logPressureFunctional hτ μ) φ := by
  refine ⟨fun hsub ↦ ?_, fun ⟨L, hL⟩ ν₁ hν₁ ν₂ hν₂ ↦ ?_⟩
  · obtain ⟨νHat₀, heq₀⟩ := exists_equilibriumState hτ μ (expC_pos φ)
    rw [isIFSEquilibriumState_iff] at heq₀
    obtain ⟨hhol₀, heq₀⟩ := heq₀
    have hν₀_mem : ((fstMarginal νHat₀ : Measure X).toSignedMeasure) ∈
        ifsPressureSubdiff hτ μ φ := by
      rw [mem_ifsPressureSubdiff_iff]
      intro η
      have hle_eta := variationalEntropy_add_integral_le_logPressureFunctional hτ μ η hhol₀
      rw [← EReal.coe_le_coe_iff, EReal.coe_add]
      have hlog_exp : (fun x : X ↦ Real.log (expC φ x)) = fun x ↦ φ x :=
        funext fun x ↦ Real.log_exp (φ x)
      rw [hlog_exp, ← coe_ifsRealPressure] at heq₀
      have hdiff : (∫ᵛ x, (η - φ) x ∂•((fstMarginal νHat₀ : Measure X).toSignedMeasure)) =
          (∫ x, η x ∂(fstMarginal νHat₀ : Measure X)) -
            (∫ x, φ x ∂(fstMarginal νHat₀ : Measure X)) := by
        rw [integral_lsmul_eq_integral_mul_local, VectorMeasure.integral_mul_toSignedMeasure]
        change ∫ x, (η x - φ x) ∂(fstMarginal νHat₀ : Measure X) =
          (∫ x, η x ∂(fstMarginal νHat₀ : Measure X)) -
            (∫ x, φ x ∂(fstMarginal νHat₀ : Measure X))
        exact integral_sub η.continuous.integrable_of_compactSpace
          φ.continuous.integrable_of_compactSpace
      rw [logPressureFunctional_def, ← heq₀]
      induction hv : variationalEntropy hτ μ νHat₀ using EReal.rec with
      | bot => simp
      | top => exact absurd hv (variationalEntropy_ne_top hτ μ νHat₀)
      | coe v =>
        rw [hv, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_eta
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hdiff]
        linarith
    let ν₀ : SignedMeasure X := (fstMarginal νHat₀ : Measure X).toSignedMeasure
    let L₀ : StrongDual ℝ C(X, ℝ) :=
      VectorMeasure.regularSubmodule.toDual X ℝ (signedMeasureEquivRegular ν₀)
    have h0 : rightDerivPressure hτ μ φ 0 = 0 := by
      simpa using abs_rightDerivPressure_le_norm hτ μ φ 0
    have hdir_eq : ∀ η : C(X, ℝ), rightDerivPressure hτ μ φ η = L₀ η := by
      intro η₀
      let f₀ : Submodule.span ℝ ({η₀} : Set C(X, ℝ)) →ₗ[ℝ] ℝ :=
        { toFun := fun u ↦
            (Classical.choose (Submodule.mem_span_singleton.mp u.2)) * rightDerivPressure hτ μ φ η₀
          map_add' := fun u v ↦ by
            set a := Classical.choose (Submodule.mem_span_singleton.mp u.2)
            set b := Classical.choose (Submodule.mem_span_singleton.mp v.2)
            set c := Classical.choose (Submodule.mem_span_singleton.mp (u + v).2)
            have ha : a • η₀ = u.1 := Classical.choose_spec (Submodule.mem_span_singleton.mp u.2)
            have hb : b • η₀ = v.1 := Classical.choose_spec (Submodule.mem_span_singleton.mp v.2)
            have hc : c • η₀ = (u + v).1 :=
              Classical.choose_spec (Submodule.mem_span_singleton.mp (u + v).2)
            by_cases hη₀ : η₀ = 0
            · subst hη₀
              simp [h0]
            · have hcab : c = a + b := by
                have heq_smul : (c - (a + b)) • η₀ = 0 := by
                  rw [sub_smul, add_smul, hc, ha, hb]; simp
                exact sub_eq_zero.mp ((smul_eq_zero.mp heq_smul).resolve_right hη₀)
              rw [hcab, add_mul]
          map_smul' := fun r u ↦ by
            set a := Classical.choose (Submodule.mem_span_singleton.mp u.2)
            set c := Classical.choose (Submodule.mem_span_singleton.mp (r • u).2)
            have ha : a • η₀ = u.1 := Classical.choose_spec (Submodule.mem_span_singleton.mp u.2)
            have hc : c • η₀ = (r • u).1 :=
              Classical.choose_spec (Submodule.mem_span_singleton.mp (r • u).2)
            by_cases hη₀ : η₀ = 0
            · rw [hη₀]
              simp [h0]
            · have hcra : c = r * a := by
                have heq_smul : (c - r * a) • η₀ = 0 := by
                  rw [sub_smul, mul_smul, hc, ha, Submodule.coe_smul, sub_self]
                exact sub_eq_zero.mp ((smul_eq_zero.mp heq_smul).resolve_right hη₀)
              simp only [RingHom.id_apply, smul_eq_mul, hcra, mul_assoc] }
      have hf₀_self : f₀ ⟨η₀, Submodule.mem_span_singleton_self η₀⟩ =
          rightDerivPressure hτ μ φ η₀ := by
        dsimp only [f₀, LinearMap.coe_mk, AddHom.coe_mk]
        set a := Classical.choose (Submodule.mem_span_singleton.mp
          (Submodule.mem_span_singleton_self (R := ℝ) η₀))
        have ha : a • η₀ = η₀ := Classical.choose_spec (Submodule.mem_span_singleton.mp
          (Submodule.mem_span_singleton_self (R := ℝ) η₀))
        by_cases hη₀ : η₀ = 0
        · rw [hη₀]
          simp [h0]
        · have ha1 : a = 1 := by
            have heq_smul : (a - 1) • η₀ = 0 := by
              rw [sub_smul a (1 : ℝ) η₀, one_smul, ha, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp heq_smul).resolve_right hη₀)
          rw [ha1, one_mul]
      have hf₀_le : ∀ u : Submodule.span ℝ ({η₀} : Set C(X, ℝ)),
          f₀ u ≤ rightDerivPressure hτ μ φ u.1 := by
        intro u
        set a := Classical.choose (Submodule.mem_span_singleton.mp u.2)
        have ha : a • η₀ = u.1 := Classical.choose_spec (Submodule.mem_span_singleton.mp u.2)
        change a * rightDerivPressure hτ μ φ η₀ ≤ rightDerivPressure hτ μ φ u.1
        rw [← ha]
        rcases lt_trichotomy a 0 with ha_neg | ha0 | ha_pos
        · have ha_pos' : 0 < -a := neg_pos.mpr ha_neg
          have hneg_smul : (-a) • η₀ = -(a • η₀) := neg_smul a η₀
          have hsub0 : rightDerivPressure hτ μ φ 0 ≤
              rightDerivPressure hτ μ φ (a • η₀) + rightDerivPressure hτ μ φ (-(a • η₀)) := by
            simpa using rightDerivPressure_add_le hτ μ φ (a • η₀) (-(a • η₀))
          rw [h0, ← hneg_smul, rightDerivPressure_smul_of_pos hτ μ φ η₀ ha_pos'] at hsub0
          linarith
        · rw [ha0, zero_smul, zero_mul]
          exact h0.ge
        · rw [rightDerivPressure_smul_of_pos hτ μ φ η₀ ha_pos]
      obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear
        ⟨Submodule.span ℝ ({η₀} : Set C(X, ℝ)), f₀⟩
        (rightDerivPressure hτ μ φ)
        (fun c hc η ↦ rightDerivPressure_smul_of_pos hτ μ φ η hc)
        (fun η₁ η₂ ↦ rightDerivPressure_add_le hτ μ φ η₁ η₂)
        hf₀_le
      have hg_mono : Monotone g := by
        intro η₁ η₂ hle
        have hdiff_le : g (η₁ - η₂) ≤ 0 := by
          refine (hg_le (η₁ - η₂)).trans ?_
          refine (rightDerivPressure_le_slope hτ μ φ (η₁ - η₂) zero_lt_one).trans ?_
          rw [one_smul, div_one, sub_nonpos]
          have hle' : φ + (η₁ - η₂) ≤ φ := fun x ↦ by
            change φ x + (η₁ x - η₂ x) ≤ φ x
            have hx : η₁ x ≤ η₂ x := hle x
            linarith
          exact monotone_logPressureFunctional hτ μ hle'
        rw [map_sub, sub_nonpos] at hdiff_le
        exact hdiff_le
      let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
        { toFun := fun f ↦ g f.toContinuousMap
          map_add' := fun f₁ f₂ ↦ g.map_add f₁.toContinuousMap f₂.toContinuousMap
          map_smul' := fun c f ↦ g.map_smul c f.toContinuousMap
          monotone' := fun _ _ hle ↦ hg_mono hle }
      let m : Measure X := RealRMK.rieszMeasure Λ
      have : IsFiniteMeasure m :=
        ⟨lt_of_le_of_lt (RealRMK.rieszMeasure_le_of_eq_one Λ
            (f := ⟨1, HasCompactSupport.of_compactSpace _⟩) (fun _ ↦ zero_le_one)
            isCompact_univ (fun _ _ ↦ rfl)) ENNReal.ofReal_lt_top⟩
      let ν : SignedMeasure X := m.toSignedMeasure
      have hν_int : ∀ η : C(X, ℝ), (∫ᵛ x, η x ∂•ν) = g η := by
        intro η
        rw [integral_lsmul_eq_integral_mul_local, VectorMeasure.integral_mul_toSignedMeasure]
        let η_cc : C_c(X, ℝ) := ⟨η, HasCompactSupport.of_compactSpace η⟩
        exact RealRMK.integral_rieszMeasure Λ η_cc
      have hν_mem : ν ∈ ifsPressureSubdiff hτ μ φ := by
        rw [mem_ifsPressureSubdiff_iff_le_rightDerivPressure]
        intro η
        rw [hν_int η]
        exact hg_le η
      have hν_eq : ν = ν₀ := hsub hν_mem hν₀_mem
      have hL₀_eq : L₀ η₀ = g η₀ := by
        calc
          L₀ η₀ = ∫ᵛ x, η₀ x ∂•ν₀ := toDual_signedMeasureEquivRegular_apply ν₀ η₀
          _ = ∫ᵛ x, η₀ x ∂•ν := by rw [hν_eq]
          _ = g η₀ := hν_int η₀
      rw [hL₀_eq]
      exact ((hg_ext ⟨η₀, Submodule.mem_span_singleton_self η₀⟩).trans hf₀_self).symm
    refine ⟨L₀, fun η ↦ ?_⟩
    have hpos : Tendsto
        (fun t : ℝ ↦ (logPressureFunctional hτ μ (φ + t • η) - logPressureFunctional hτ μ φ) / t)
        (𝓝[>] 0) (𝓝 (L₀ η)) := by
      rw [← hdir_eq η]
      exact tendsto_nhdsWithin_Ioi_slope_logPressureFunctional hτ μ φ η
    have hneg : Tendsto
        (fun t : ℝ ↦ (logPressureFunctional hτ μ (φ + t • η) - logPressureFunctional hτ μ φ) / t)
        (𝓝[<] 0) (𝓝 (L₀ η)) := by
      have hneg_pos := tendsto_nhdsWithin_Ioi_slope_logPressureFunctional hτ μ φ (-η)
      rw [hdir_eq (-η), map_neg] at hneg_pos
      have hmap_neg : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨continuous_neg.continuousWithinAt.trans_eq (by simp),
          eventually_nhdsWithin_of_forall fun t ht ↦ neg_pos.mpr ht⟩
      have hcomp := hneg_pos.neg.comp hmap_neg
      rw [neg_neg] at hcomp
      refine hcomp.congr fun t ↦ ?_
      dsimp only [Function.comp_apply]
      have hsmul : (-t) • (-η) = t • η := neg_smul_neg t η
      rw [hsmul, div_neg, neg_neg]
    have hcompl : (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
      rw [← nhdsWithin_union, Set.Iio_union_Ioi]
    rw [hcompl]
    exact hneg.sup hpos
  · rw [mem_ifsPressureSubdiff_iff_le_rightDerivPressure] at hν₁ hν₂
    have hpos_lim : ∀ η : C(X, ℝ), rightDerivPressure hτ μ φ η = L η := fun η ↦
      tendsto_nhds_unique (tendsto_nhdsWithin_Ioi_slope_logPressureFunctional hτ μ φ η)
        ((hL η).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht))
    have heq_int : ∀ η : C(X, ℝ), (∫ᵛ x, η x ∂•ν₁) = (∫ᵛ x, η x ∂•ν₂) := by
      intro η
      have h1_le : (∫ᵛ x, η x ∂•ν₁) ≤ L η := by simpa [hpos_lim η] using hν₁ η
      have h1_ge : L η ≤ (∫ᵛ x, η x ∂•ν₁) := by
        have hneg := hν₁ (-η)
        rw [signedMeasure_integral_neg, hpos_lim (-η), map_neg] at hneg
        linarith
      have h2_le : (∫ᵛ x, η x ∂•ν₂) ≤ L η := by simpa [hpos_lim η] using hν₂ η
      have h2_ge : L η ≤ (∫ᵛ x, η x ∂•ν₂) := by
        have hneg := hν₂ (-η)
        rw [signedMeasure_integral_neg, hpos_lim (-η), map_neg] at hneg
        linarith
      linarith
    have hdual_eq :
        VectorMeasure.regularSubmodule.toDual X ℝ (signedMeasureEquivRegular ν₁) =
          VectorMeasure.regularSubmodule.toDual X ℝ (signedMeasureEquivRegular ν₂) := by
      ext η
      rw [toDual_signedMeasureEquivRegular_apply, toDual_signedMeasureEquivRegular_apply, heq_int η]
    exact signedMeasureEquivRegular.injective
      (VectorMeasure.regularSubmodule.toDual_injective hdual_eq)

/-- **Theorem 6.1**: combined statement of both parts. -/
theorem teo_gateaux_unicidade [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ : C(X, ℝ)) :
    (∀ ν : SignedMeasure X,
      ν ∈ ifsPressureSubdiff hτ μ φ ↔
        ∀ η : C(X, ℝ), (∫ᵛ x, η x ∂•ν) ≤ rightDerivPressure hτ μ φ η) ∧
    ((ifsPressureSubdiff hτ μ φ).Subsingleton ↔
      HasGateauxDerivAt (logPressureFunctional hτ μ) φ) :=
  ⟨fun _ ↦ mem_ifsPressureSubdiff_iff_le_rightDerivPressure hτ μ,
   subsingleton_ifsPressureSubdiff_iff_hasGateauxDerivAt hτ μ φ⟩

/-! ### 4. Corollary 6.2: Equilibrium-State Marginal Subgradient & Uniqueness -/

/-- For any equilibrium state $\hat{\mu}$ of $(\psi, \mu)$, the signed measure induced by its
first marginal $\Phi(\hat{\mu}) = \pi_{X*} \hat{\mu}$ belongs to $\partial p(\ln \psi)$
(Corollary 6.2, proof lines 1235–1254). -/
theorem toSignedMeasure_fstMarginal_mem_ifsPressureSubdiff_of_isIFSEquilibriumState [Nonempty X]
    {τ : Θ → X → X} (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ)
    {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) {μHat : ProbabilityMeasure (X × Θ)}
    (heq : IsIFSEquilibriumState hτ μ hψ μHat) :
    ((fstMarginal μHat : Measure X).toSignedMeasure) ∈
      ifsPressureSubdiff hτ μ ⟨fun x ↦ Real.log (ψ x), ψ.continuous.log fun x ↦ (hψ x).ne'⟩ := by
  let logψ : C(X, ℝ) := ⟨fun x ↦ Real.log (ψ x), ψ.continuous.log fun x ↦ (hψ x).ne'⟩
  rw [isIFSEquilibriumState_iff] at heq
  obtain ⟨hhol, hpress⟩ := heq
  have hexp_logψ : expC logψ = ψ := ContinuousMap.ext fun x ↦ Real.exp_log (hψ x)
  have hp_logψ : logPressureFunctional hτ μ logψ = ifsRealPressure hτ μ hψ := by
    rw [logPressureFunctional_def]
    congr 1
  rw [mem_ifsPressureSubdiff_iff]
  intro η
  have hle_eta := variationalEntropy_add_integral_le_logPressureFunctional hτ μ η hhol
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, hp_logψ, coe_ifsRealPressure, ← hpress]
  have hdiff : (∫ᵛ x, (η - logψ) x ∂•((fstMarginal μHat : Measure X).toSignedMeasure)) =
      (∫ x, η x ∂(fstMarginal μHat : Measure X)) -
        (∫ x, Real.log (ψ x) ∂(fstMarginal μHat : Measure X)) := by
    rw [integral_lsmul_eq_integral_mul_local, VectorMeasure.integral_mul_toSignedMeasure]
    change ∫ x, (η x - Real.log (ψ x)) ∂(fstMarginal μHat : Measure X) =
      (∫ x, η x ∂(fstMarginal μHat : Measure X)) -
        (∫ x, Real.log (ψ x) ∂(fstMarginal μHat : Measure X))
    exact integral_sub η.continuous.integrable_of_compactSpace
      (ψ.continuous.log fun x ↦ (hψ x).ne').integrable_of_compactSpace
  induction hv : variationalEntropy hτ μ μHat using EReal.rec with
  | bot => simp
  | top => exact absurd hv (variationalEntropy_ne_top hτ μ μHat)
  | coe v =>
    rw [hv, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_eta
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hdiff]
    linarith

/-- Nonemptiness of the subdifferential $\partial p(\varphi)$ for every
$\varphi \in C(X, \mathbb{R})$ (line 1188). -/
theorem nonempty_ifsPressureSubdiff [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (φ : C(X, ℝ)) :
    (ifsPressureSubdiff hτ μ φ).Nonempty := by
  obtain ⟨μHat, heq⟩ := exists_equilibriumState hτ μ (expC_pos φ)
  have hsub := toSignedMeasure_fstMarginal_mem_ifsPressureSubdiff_of_isIFSEquilibriumState
    hτ μ (expC_pos φ) heq
  have hlog : (⟨fun x ↦ Real.log (expC φ x),
      (expC φ).continuous.log fun x ↦ (expC_pos φ x).ne'⟩ : C(X, ℝ)) = φ :=
    ContinuousMap.ext fun x ↦ Real.log_exp (φ x)
  rw [hlog] at hsub
  exact ⟨_, hsub⟩

/-- **Corollary 6.2**: if $p(\varphi) = P(\exp(\varphi))$ is Gâteaux differentiable at
$\varphi = \ln \psi$, then all equilibrium states for $(\psi, \mu)$ share the exact same first
marginal $\Phi(\hat{\mu}) = \pi_{X*} \hat{\mu}$, so
$\#\{\Phi(\hat{\mu}) : \hat{\mu} \text{ is an equilibrium state for } \psi\} = 1$. -/
theorem unique_fstMarginal_equilibriumStates_of_hasGateauxDerivAt [Nonempty X]
    {τ : Θ → X → X} (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ)
    {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    (hdiff : HasGateauxDerivAt (logPressureFunctional hτ μ)
      ⟨fun x ↦ Real.log (ψ x), ψ.continuous.log fun x ↦ (hψ x).ne'⟩) :
    ∃! ν : ProbabilityMeasure X,
      ∃ μHat : ProbabilityMeasure (X × Θ),
        IsIFSEquilibriumState hτ μ hψ μHat ∧ fstMarginal μHat = ν := by
  obtain ⟨μHat₀, heq₀⟩ := exists_equilibriumState hτ μ hψ
  refine ⟨fstMarginal μHat₀, ⟨μHat₀, heq₀, rfl⟩, ?_⟩
  rintro ν ⟨μHat, heq, rfl⟩
  have hsub_singleton :=
    (subsingleton_ifsPressureSubdiff_iff_hasGateauxDerivAt hτ μ
      ⟨fun x ↦ Real.log (ψ x), ψ.continuous.log fun x ↦ (hψ x).ne'⟩).mpr hdiff
  have h1 := toSignedMeasure_fstMarginal_mem_ifsPressureSubdiff_of_isIFSEquilibriumState
    hτ μ hψ heq
  have h2 := toSignedMeasure_fstMarginal_mem_ifsPressureSubdiff_of_isIFSEquilibriumState
    hτ μ hψ heq₀
  have hs_eq : ((fstMarginal μHat : Measure X).toSignedMeasure) =
      ((fstMarginal μHat₀ : Measure X).toSignedMeasure) := hsub_singleton h1 h2
  have hm_eq : (fstMarginal μHat : Measure X) = (fstMarginal μHat₀ : Measure X) := by
    ext A hA
    have hreal : (fstMarginal μHat : Measure X).real A =
        (fstMarginal μHat₀ : Measure X).real A := by
      simpa [Measure.toSignedMeasure_apply_measurable hA] using congr($hs_eq A)
    simp only [Measure.real_def] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top (fstMarginal μHat : Measure X) A),
      ← ENNReal.ofReal_toReal (measure_ne_top (fstMarginal μHat₀ : Measure X) A)]
    exact congrArg ENNReal.ofReal hreal
  exact ProbabilityMeasure.toMeasure_injective hm_eq

end SubdifferentialAndGateaux

end Papers.arxiv_2211_04919
