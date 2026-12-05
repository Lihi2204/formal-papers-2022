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

public import Papers.arxiv_2211_04919.HolonomicLifting
public import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Variational Entropy and Average Entropy for Iterated Function Systems with Measures

Formalization of variational entropy, $\nu$-almost everywhere absolute continuity, average entropy,
optimal functions, the logarithmic Gibbs/Jensen inequality, and the comparison theorem
$h_a^\mu(\hat{\nu}) \le h_v^\mu(\hat{\nu}) \le 0$ with equality at optimal functions, from
Section 5 (`\label{entropy-and-pressure}`, lines 806–940) of Jader E. Brasil, Elismar R. Oliveira,
and Rafael Rigão Souza, *Thermodynamic formalism for general iterated function systems with
measures* (`arXiv:2211.04919v1`, https://arxiv.org/abs/2211.04919).

## Main declarations

- `probConvexComb`: convex combination of two `ProbabilityMeasure`s with weights $a + b = 1$.
- `variationalEntropy`, `variationalEntropy_nonpos`, `le_variationalEntropy_convexComb`,
  `upperSemicontinuous_variationalEntropy`, `variationalEntropy_eq_zero_of_invariant`: variational
  entropy $h_v^\mu(\hat{\nu})$ in `EReal`, concavity, weak$^*$ upper semicontinuity, and vanishing
  on holonomic liftings of $B_\mu$-invariant measures.
- `IsAEAbsolutelyContinuous`, `aeRadonNikodym`, `kernelRadonNikodym`, `averageEntropy`,
  `IsOptimalFunction`: $\nu$-a.e. absolute continuity $q \ll_\nu \mu$, jointly measurable
  kernel Radon–Nikodym selector, average entropy $h_a^\mu(\hat{\nu})$ in `EReal`, and optimal
  positive continuous functions.
- `integral_neg_log_le_of_prob_densities`, `averageEntropy_le_variationalEntropy`,
  `averageEntropy_eq_variationalEntropy_of_isOptimalFunction`: logarithmic Jensen inequality
  (Proposition 5.5) and comparison theorem $h_a^\mu(\hat{\nu}) \le h_v^\mu(\hat{\nu}) \le 0$ with
  optimal equality (Theorem 5.6).

## Source correspondence

- `arXiv:2211.04919v1`, Section 5 (`\label{entropy-and-pressure}`, lines 817–940):
  - Definition 5.1: `variationalEntropy`.
  - Definition 5.2 (lines 829–834): `IsAEAbsolutelyContinuous`, `aeRadonNikodym`,
    `kernelRadonNikodym`.
  - Definition 5.3 (lines 836–847): `averageEntropy`.
  - Definition 5.4: `IsOptimalFunction`.
  - Proposition 5.5: `integral_neg_log_le_of_prob_densities`.
  - Theorem 5.6: `averageEntropy_le_variationalEntropy`,
    `variationalEntropy_nonpos`, `averageEntropy_eq_variationalEntropy_of_isOptimalFunction`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2211_04919

/-! ### 1. Convex Combinations of Probability Measures and Variational Entropy -/

section VariationalEntropy

/-- Convex combination $a \nu_1 + b \nu_2 \in \mathscr{M}_1(\Omega)$ of two Borel probability
measures for $a, b \in \mathbb{R}_{\ge 0}$ with $a + b = 1$. -/
noncomputable def probConvexComb {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ≥0} (hab : a + b = 1)
    (ν₁ ν₂ : ProbabilityMeasure Ω) : ProbabilityMeasure Ω :=
  ⟨a • (ν₁ : Measure Ω) + b • (ν₂ : Measure Ω),
    ⟨by simp only [FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply, measure_univ,
      mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩⟩

theorem probConvexComb_def {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ≥0} (hab : a + b = 1)
    (ν₁ ν₂ : ProbabilityMeasure Ω) :
    (probConvexComb hab ν₁ ν₂ : Measure Ω) = a • (ν₁ : Measure Ω) + b • (ν₂ : Measure Ω) := by rfl

@[simp, grind =]
theorem coe_probConvexComb {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ≥0} (hab : a + b = 1)
    (ν₁ ν₂ : ProbabilityMeasure Ω) :
    (probConvexComb hab ν₁ ν₂ : Measure Ω) = a • (ν₁ : Measure Ω) + b • (ν₂ : Measure Ω) := by rfl

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Variational entropy $h_v^\mu(\hat{\nu}) = \inf_{g \in C(X,\mathbb{R}),\, g > 0} \int_X \ln
\frac{B_\mu(g)}{g}\, d\nu$ in `EReal`, where $\nu = \pi_{X*} \hat{\nu}$. Valued in `EReal` so the
infimum never totalizes when unbounded below. -/
noncomputable def variationalEntropy [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ)) : EReal :=
  ⨅ g : {g : C(X, ℝ) // ∀ x : X, 0 < g x},
    ((∫ x, Real.log (ifsConstTransferOp hτ μ g.1 x / g.1 x)
      ∂(fstMarginal νHat : Measure X) : ℝ) : EReal)

omit [BorelSpace X] in
theorem variationalEntropy_def [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ)) :
    variationalEntropy hτ μ νHat =
      ⨅ g : {g : C(X, ℝ) // ∀ x : X, 0 < g x},
        ((∫ x, Real.log (ifsConstTransferOp hτ μ g.1 x / g.1 x)
          ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) := by rfl

omit [BorelSpace X] in
omit [BorelSpace X] in
/-- Evaluation upper bound for `variationalEntropy` at any strictly positive
$g \in C(X, \mathbb{R})$. -/
theorem variationalEntropy_le_integral [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ))
    {g : C(X, ℝ)} (hg : ∀ x : X, 0 < g x) :
    variationalEntropy hτ μ νHat ≤
      ((∫ x, Real.log (ifsConstTransferOp hτ μ g x / g x)
        ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) :=
  iInf_le (fun u : {u : C(X, ℝ) // ∀ x : X, 0 < u x} ↦
    ((∫ x, Real.log (ifsConstTransferOp hτ μ u.1 x / u.1 x)
      ∂(fstMarginal νHat : Measure X) : ℝ) : EReal)) ⟨g, hg⟩

omit [BorelSpace X] in
@[simp, grind =]
theorem le_variationalEntropy_iff [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ)) (r : EReal) :
    r ≤ variationalEntropy hτ μ νHat ↔
      ∀ g : C(X, ℝ), (∀ x : X, 0 < g x) →
        r ≤ ((∫ x, Real.log (ifsConstTransferOp hτ μ g x / g x)
          ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) := by
  rw [variationalEntropy_def, le_iInf_iff]
  exact ⟨fun h g hg ↦ h ⟨g, hg⟩, fun h ⟨g, hg⟩ ↦ h g hg⟩

omit [BorelSpace X] in
/-- Upper bound $h_v^\mu(\hat{\nu}) \le 0$ for every $\hat{\nu} \in \mathscr{M}_1(X \times \Theta)$,
obtained by testing `variationalEntropy` at $g = 1$. -/
theorem variationalEntropy_nonpos [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ)) :
    variationalEntropy hτ μ νHat ≤ 0 := by
  have h1 := variationalEntropy_le_integral hτ μ νHat (g := 1) (fun _ ↦ zero_lt_one)
  simpa [ifsConstTransferOp_one] using h1

omit [BorelSpace X] in
/-- `variationalEntropy` never attains `⊤` (being at most `0`). -/
theorem variationalEntropy_ne_top [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ)) :
    variationalEntropy hτ μ νHat ≠ ⊤ :=
  ((variationalEntropy_nonpos hτ μ νHat).trans_lt (EReal.coe_lt_top 0)).ne

/-- Concavity of `variationalEntropy` under convex combinations in `ProbabilityMeasure (X × Θ)`.
-/
theorem le_variationalEntropy_convexComb [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {a b : ℝ≥0} (hab : a + b = 1)
    (ν₁ ν₂ : ProbabilityMeasure (X × Θ)) :
    ((a : ℝ) : EReal) * variationalEntropy hτ μ ν₁ +
        ((b : ℝ) : EReal) * variationalEntropy hτ μ ν₂ ≤
      variationalEntropy hτ μ (probConvexComb hab ν₁ ν₂) := by
  rw [le_variationalEntropy_iff]; intro g hg
  have hlog_c : Continuous (fun x : X ↦ Real.log (ifsConstTransferOp hτ μ g x / g x)) :=
    ((ifsConstTransferOp hτ μ g).continuous.div g.continuous fun x ↦ (hg x).ne').log
      fun x ↦ (div_pos (ifsConstTransferOp_pos hτ μ hg x) (hg x)).ne'
  let F : C(X, ℝ) := ⟨_, hlog_c⟩
  have hmix : (fstMarginal (probConvexComb hab ν₁ ν₂) : Measure X) =
      a • (fstMarginal ν₁ : Measure X) + b • (fstMarginal ν₂ : Measure X) := by
    ext s hs
    simp [coe_fstMarginal, Measure.fst, Measure.map_apply measurable_fst hs]
  have heq_int : ∫ x, Real.log (ifsConstTransferOp hτ μ g x / g x)
        ∂(fstMarginal (probConvexComb hab ν₁ ν₂) : Measure X) =
      (a : ℝ) * ∫ x, Real.log (ifsConstTransferOp hτ μ g x / g x) ∂(fstMarginal ν₁ : Measure X) +
        (b : ℝ) * ∫ x, Real.log (ifsConstTransferOp hτ μ g x / g x)
          ∂(fstMarginal ν₂ : Measure X) := by
    change ∫ x, F x ∂(fstMarginal (probConvexComb hab ν₁ ν₂) : Measure X) = _
    rw [hmix, integral_add_measure F.continuous.integrable_of_compactSpace
        F.continuous.integrable_of_compactSpace,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
    rfl
  rw [heq_int, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (variationalEntropy_le_integral hτ μ ν₁ hg)
      (EReal.coe_nonneg.mpr a.coe_nonneg))
    (mul_le_mul_of_nonneg_left (variationalEntropy_le_integral hτ μ ν₂ hg)
      (EReal.coe_nonneg.mpr b.coe_nonneg))

/-- Weak$^*$ upper semicontinuity of `variationalEntropy hτ μ` on `ProbabilityMeasure (X × Θ)`. -/
theorem upperSemicontinuous_variationalEntropy [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) :
    UpperSemicontinuous (variationalEntropy hτ μ) := by
  refine upperSemicontinuous_iInf (ι := {g : C(X, ℝ) // ∀ x : X, 0 < g x}) fun g ↦ ?_
  have hlog_c : Continuous (fun x : X ↦ Real.log (ifsConstTransferOp hτ μ g.1 x / g.1 x)) :=
    ((ifsConstTransferOp hτ μ g.1).continuous.div g.1.continuous fun x ↦ (g.2 x).ne').log
      fun x ↦ (div_pos (ifsConstTransferOp_pos hτ μ g.2 x) (g.2 x)).ne'
  let F : C(X, ℝ) := ⟨_, hlog_c⟩
  have hcont : Continuous (fun νHat : ProbabilityMeasure (X × Θ) ↦
      ∫ x, F x ∂(fstMarginal νHat : Measure X)) :=
    (ProbabilityMeasure.continuous_integral_continuousMap F).comp continuous_fstMarginal
  exact (EReal.continuous_coe_iff.mpr hcont).upperSemicontinuous

omit [BorelSpace X] in
/-- Pointwise Jensen bound $\int_\Theta \ln(g(\tau_\theta(x)))\, d\mu(\theta) \le
\ln(B_\mu(g)(x))$ for every strictly positive $g \in C(X, \mathbb{R})$. -/
lemma integral_log_comp_le_log_ifsConstTransferOp [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {g : C(X, ℝ)} (hg : ∀ x : X, 0 < g x)
    (x : X) :
    ∫ θ, Real.log (g (τ θ x)) ∂(μ : Measure Θ) ≤ Real.log (ifsConstTransferOp hτ μ g x) := by
  have hBpos : 0 < ifsConstTransferOp hτ μ g x := ifsConstTransferOp_pos hτ μ hg x
  have hgeval : Continuous (fun θ : Θ ↦ g (τ θ x)) := g.continuous.comp (hτ.continuous_eval x)
  have hlog_c : Continuous (fun θ : Θ ↦ Real.log (g (τ θ x) / ifsConstTransferOp hτ μ g x)) :=
    (hgeval.div_const _).log fun θ ↦ (div_pos (hg (τ θ x)) hBpos).ne'
  have hdiv_c : Continuous (fun θ : Θ ↦ g (τ θ x) / ifsConstTransferOp hτ μ g x - 1) :=
    (hgeval.div_const _).sub continuous_const
  have hint_le : ∫ θ, Real.log (g (τ θ x) / ifsConstTransferOp hτ μ g x) ∂(μ : Measure Θ) ≤
      ∫ θ, (g (τ θ x) / ifsConstTransferOp hτ μ g x - 1) ∂(μ : Measure Θ) :=
    integral_mono hlog_c.integrable_of_compactSpace hdiv_c.integrable_of_compactSpace
      fun θ ↦ Real.log_le_sub_one_of_pos (div_pos (hg (τ θ x)) hBpos)
  have hrhs0 : ∫ θ, (g (τ θ x) / ifsConstTransferOp hτ μ g x - 1) ∂(μ : Measure Θ) = 0 := by
    rw [integral_sub (hgeval.div_const _).integrable_of_compactSpace (integrable_const _),
      integral_div, ← ifsConstTransferOp_apply hτ μ g x, div_self hBpos.ne',
      integral_const, probReal_univ, one_smul, sub_self]
  have hlhs : ∫ θ, Real.log (g (τ θ x) / ifsConstTransferOp hτ μ g x) ∂(μ : Measure Θ) =
      ∫ θ, Real.log (g (τ θ x)) ∂(μ : Measure Θ) - Real.log (ifsConstTransferOp hτ μ g x) := by
    have heq : (fun θ : Θ ↦ Real.log (g (τ θ x) / ifsConstTransferOp hτ μ g x)) =
        fun θ ↦ Real.log (g (τ θ x)) - Real.log (ifsConstTransferOp hτ μ g x) := by
      ext θ; exact Real.log_div (hg (τ θ x)).ne' hBpos.ne'
    rw [heq, integral_sub (hgeval.log fun θ ↦ (hg (τ θ x)).ne').integrable_of_compactSpace
      (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith [hint_le, hrhs0, hlhs]

/-- Vanishing of `variationalEntropy` whenever the first marginal of $\hat{\nu}$ is invariant
under $\mathcal{L}_\mu$: $h_v^\mu(\hat{\nu}) = 0$ if $\mathcal{L}_\mu(\Phi(\hat{\nu})) =
\Phi(\hat{\nu})$. -/
theorem variationalEntropy_eq_zero_of_invariant [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {νHat : ProbabilityMeasure (X × Θ)}
    (hinv : ifsMarkovProb (isNormalizedMeasuredIFS_const hτ μ) (fstMarginal νHat) =
      fstMarginal νHat) :
    variationalEntropy hτ μ νHat = 0 := by
  refine le_antisymm (variationalEntropy_nonpos hτ μ νHat) ?_
  rw [← EReal.coe_zero, le_variationalEntropy_iff]; intro g hg
  rw [EReal.coe_le_coe_iff]
  have hBpos : ∀ x : X, 0 < ifsConstTransferOp hτ μ g x := ifsConstTransferOp_pos hτ μ hg
  let logg : C(X, ℝ) := ⟨fun x ↦ Real.log (g x), g.continuous.log fun x ↦ (hg x).ne'⟩
  let logBg : C(X, ℝ) := ⟨fun x ↦ Real.log (ifsConstTransferOp hτ μ g x),
    (ifsConstTransferOp hτ μ g).continuous.log fun x ↦ (hBpos x).ne'⟩
  have heq_sub : ∫ x, Real.log (ifsConstTransferOp hτ μ g x / g x) ∂(fstMarginal νHat : Measure X) =
      ∫ x, logBg x ∂(fstMarginal νHat : Measure X) - ∫ x, logg x ∂(fstMarginal νHat : Measure X)
      := by
    have heq : (fun x : X ↦ Real.log (ifsConstTransferOp hτ μ g x / g x)) =
        fun x ↦ logBg x - logg x := funext fun x ↦ Real.log_div (hBpos x).ne' (hg x).ne'
    rw [heq, integral_sub logBg.continuous.integrable_of_compactSpace
      logg.continuous.integrable_of_compactSpace]
  have hinv_int : ∫ x, logg x ∂(fstMarginal νHat : Measure X) =
      ∫ x, ifsConstTransferOp hτ μ logg x ∂(fstMarginal νHat : Measure X) := by
    simpa [ifsConstTransferOp_def, hinv] using
      integral_ifsMarkovProb (isNormalizedMeasuredIFS_const hτ μ) (fstMarginal νHat) logg
  have hpt : ∀ x : X, ifsConstTransferOp hτ μ logg x ≤ logBg x := fun x ↦ by
    rw [ifsConstTransferOp_apply]
    exact integral_log_comp_le_log_ifsConstTransferOp hτ μ hg x
  have hint_le : ∫ x, ifsConstTransferOp hτ μ logg x ∂(fstMarginal νHat : Measure X) ≤
      ∫ x, logBg x ∂(fstMarginal νHat : Measure X) :=
    integral_mono (ifsConstTransferOp hτ μ logg).continuous.integrable_of_compactSpace
      logBg.continuous.integrable_of_compactSpace hpt
  linarith

end VariationalEntropy

/-! ### 2. $\nu$-A.E. Absolute Continuity, Radon–Nikodym Selector, and Average Entropy -/

section AverageEntropy

/-- A family of measures $(q_x)_{x \in X}$ on $\Theta$ is $\nu$-almost everywhere absolutely
continuous with respect to $\mu$ ($q \ll_\nu \mu$) if $q_x \ll \mu$ for $\nu$-almost every $x \in
X$. -/
def IsAEAbsolutelyContinuous {Θ X : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (q : X → Measure Θ) (μ : Measure Θ) (ν : Measure X) : Prop :=
  ∀ᵐ x ∂ν, q x ≪ μ

theorem isAEAbsolutelyContinuous_def {Θ X : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (q : X → Measure Θ) (μ : Measure Θ) (ν : Measure X) :
    IsAEAbsolutelyContinuous q μ ν = ∀ᵐ x ∂ν, q x ≪ μ := by rfl

@[simp, grind =]
theorem isAEAbsolutelyContinuous_iff {Θ X : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {q : X → Measure Θ} {μ : Measure Θ} {ν : Measure X} :
    IsAEAbsolutelyContinuous q μ ν ↔ ∀ᵐ x ∂ν, q x ≪ μ := by rfl

/-- Pointwise Radon–Nikodym density $J_x(\theta) = \frac{dq_x}{d\mu}(\theta)$ when $q_x \ll \mu$
and $0$ otherwise (Definition 5.2). -/
noncomputable def aeRadonNikodym {Θ X : Type*} [MeasurableSpace Θ]
    (q : X → Measure Θ) (μ : Measure Θ) (x : X) (θ : Θ) : ℝ := by
  classical exact if q x ≪ μ then ((q x).rnDeriv μ θ).toReal else 0

theorem aeRadonNikodym_def {Θ X : Type*} [MeasurableSpace Θ]
    (q : X → Measure Θ) (μ : Measure Θ) (x : X) (θ : Θ) :
    aeRadonNikodym q μ x θ =
      (by classical exact if q x ≪ μ then ((q x).rnDeriv μ θ).toReal else 0) := by rfl

theorem aeRadonNikodym_nonneg {Θ X : Type*} [MeasurableSpace Θ]
    (q : X → Measure Θ) (μ : Measure Θ) (x : X) (θ : Θ) :
    0 ≤ aeRadonNikodym q μ x θ := by
  classical rw [aeRadonNikodym_def]; split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Jointly measurable kernel Radon–Nikodym density $J_x(\theta)$ of a kernel $\kappa : X \to
\mathcal{M}(\Theta)$ with respect to $\mu$, vanishing when $\neg (\kappa_x \ll \mu)$. -/
noncomputable def kernelRadonNikodym {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (κ : Kernel X Θ) (μ : Measure Θ) (x : X) (θ : Θ) : ℝ := by
  classical exact if κ x ≪ μ then (Kernel.rnDeriv κ (Kernel.const X μ) x θ).toReal else 0

theorem kernelRadonNikodym_def {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (κ : Kernel X Θ) (μ : Measure Θ) (x : X) (θ : Θ) :
    kernelRadonNikodym κ μ x θ =
      (by classical exact if κ x ≪ μ then (Kernel.rnDeriv κ (Kernel.const X μ) x θ).toReal else 0)
  := by rfl

theorem kernelRadonNikodym_nonneg {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (κ : Kernel X Θ) (μ : Measure Θ) (x : X) (θ : Θ) :
    0 ≤ kernelRadonNikodym κ μ x θ := by
  classical rw [kernelRadonNikodym_def]; split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Joint Borel measurability of `(x, θ) ↦ kernelRadonNikodym κ μ x θ` when $\Theta$ is compact
metric Borel. -/
theorem measurable_kernelRadonNikodym {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (κ : Kernel X Θ) [IsFiniteKernel κ] (μ : Measure Θ) [IsFiniteMeasure μ] :
    Measurable (fun p : X × Θ ↦ kernelRadonNikodym κ μ p.1 p.2) := by
  classical
  have hS : MeasurableSet {x : X | κ x ≪ Kernel.const X μ x} :=
    Kernel.measurableSet_absolutelyContinuous κ (Kernel.const X μ)
  have hS_prod : MeasurableSet ((Prod.fst : X × Θ → X) ⁻¹' {x : X | κ x ≪ μ}) :=
    measurable_fst (by simpa [Kernel.const_apply] using hS)
  have hrn : Measurable (fun p : X × Θ ↦
      (Kernel.rnDeriv κ (Kernel.const X μ) p.1 p.2).toReal) :=
    (Kernel.measurable_rnDeriv κ (Kernel.const X μ)).ennreal_toReal
  refine Measurable.ite hS_prod hrn measurable_const

/-- For every $x \in X$ with $\kappa_x \ll \mu$, `kernelRadonNikodym κ μ x` agrees $\mu$-a.e. with
`aeRadonNikodym κ μ x`. -/
theorem ae_eq_aeRadonNikodym_of_ac {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {κ : Kernel X Θ} [IsFiniteKernel κ] {μ : Measure Θ} [IsFiniteMeasure μ] {x : X}
    (hx : κ x ≪ μ) :
    kernelRadonNikodym κ μ x =ᵐ[μ] aeRadonNikodym (fun y ↦ κ y) μ x := by
  have hae := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := Kernel.const X μ) (a := x)
  rw [Kernel.const_apply] at hae
  filter_upwards [hae] with θ hθ
  classical simp only [kernelRadonNikodym_def, aeRadonNikodym_def, hx, ↓reduceIte]
  exact congrArg ENNReal.toReal hθ

/-- For every $x \in X$ with $\kappa_x \ll \mu$, integrating `ENNReal.ofReal (kernelRadonNikodym κ
μ x ·)` against $\mu$ recovers $\kappa_x$. -/
theorem withDensity_kernelRadonNikodym_eq {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {κ : Kernel X Θ} [IsFiniteKernel κ] {μ : Measure Θ} [IsFiniteMeasure μ] {x : X}
    (hx : κ x ≪ μ) :
    μ.withDensity (fun θ ↦ ENNReal.ofReal (kernelRadonNikodym κ μ x θ)) = κ x := by
  have h1 := Kernel.withDensity_rnDeriv_eq (κ := κ) (η := Kernel.const X μ) (a := x)
    (by simpa [Kernel.const_apply] using hx)
  rw [Kernel.withDensity_apply, Kernel.const_apply] at h1
  · have h_eq : (fun θ ↦ ENNReal.ofReal (kernelRadonNikodym κ μ x θ)) =ᵐ[μ]
        Kernel.rnDeriv κ (Kernel.const X μ) x := by
      filter_upwards [Kernel.rnDeriv_lt_top κ (Kernel.const X μ) (a := x)] with θ hθ
      classical simp only [kernelRadonNikodym_def, hx, ↓reduceIte, ENNReal.ofReal_toReal hθ.ne]
    exact (MeasureTheory.withDensity_congr_ae h_eq).trans h1
  · exact Kernel.measurable_rnDeriv κ (Kernel.const X μ)

/-- Almost-everywhere strict positivity of `kernelRadonNikodym κ μ x` under $\kappa_x$ whenever
$\kappa_x \ll \mu$. -/
theorem kernelRadonNikodym_pos_ae {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {κ : Kernel X Θ} [IsFiniteKernel κ] {μ : Measure Θ} [IsFiniteMeasure μ] {x : X}
    (hx : κ x ≪ μ) :
    ∀ᵐ θ ∂(κ x), 0 < kernelRadonNikodym κ μ x θ := by
  have hpos := Kernel.rnDeriv_toReal_pos (κ := κ) (η := Kernel.const X μ) (a := x)
    (by simpa [Kernel.const_apply] using hx)
  filter_upwards [hpos] with θ hθ
  classical simpa [kernelRadonNikodym_def, hx] using hθ

private lemma neg_mul_log_le_exp_neg_one {t : ℝ} (ht : 0 ≤ t) :
    -(t * Real.log t) ≤ Real.exp (-1) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [(Real.exp_pos (-1)).le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) ht_pos)
    rw [Real.log_div (Real.exp_pos (-1)).ne' ht_pos.ne', Real.log_exp] at h1
    have h2 : t * (-1 - Real.log t) ≤ t * (Real.exp (-1) / t - 1) :=
      mul_le_mul_of_nonneg_left h1 ht
    have h3 : t * (Real.exp (-1) / t - 1) = Real.exp (-1) - t := by
      rw [mul_sub, mul_div_cancel₀ _ ht_pos.ne', mul_one]
    linarith

private lemma ofReal_neg_log_mul_ofReal_le {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (-Real.log t) * ENNReal.ofReal t ≤ ENNReal.ofReal (Real.exp (-1)) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have hneg_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht ht1)
    rw [← ENNReal.ofReal_mul hneg_nn]
    exact ENNReal.ofReal_le_ofReal (by
      have h := neg_mul_log_le_exp_neg_one ht
      linarith)
  · have hpos : 0 < Real.log t := Real.log_pos ht1
    rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hpos.le), zero_mul]
    exact bot_le

/-- Extended integral of the positive part $\max(0, -\ln J)$ of $-\ln J$. -/
noncomputable def negLogLIntegral {Ω : Type*} [MeasurableSpace Ω] (J : Ω → ℝ) (m : Measure Ω) :
    ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (-Real.log (J p)) ∂m

/-- Extended integral of the negative part $\max(0, \ln J)$ of $-\ln J$. -/
noncomputable def posLogLIntegral {Ω : Type*} [MeasurableSpace Ω] (J : Ω → ℝ) (m : Measure Ω) :
    ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (Real.log (J p)) ∂m

theorem negLogLIntegral_def {Ω : Type*} [MeasurableSpace Ω] (J : Ω → ℝ) (m : Measure Ω) :
    negLogLIntegral J m = ∫⁻ p, ENNReal.ofReal (-Real.log (J p)) ∂m := by rfl

theorem posLogLIntegral_def {Ω : Type*} [MeasurableSpace Ω] (J : Ω → ℝ) (m : Measure Ω) :
    posLogLIntegral J m = ∫⁻ p, ENNReal.ofReal (Real.log (J p)) ∂m := by rfl

/-- Finite bound `negLogLIntegral J (ν ⊗ₘ κ) ≤ ENNReal.ofReal (Real.exp (-1))` whenever `J` is a
nonnegative measurable density of `κ` w.r.t. `μ` on `ν`-a.e. fiber. -/
lemma negLogLIntegral_le_of_withDensity {Θ X : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (κ : Kernel X Θ) [IsSFiniteKernel κ] (μ : ProbabilityMeasure Θ)
    (ν : Measure X) [IsProbabilityMeasure ν] {J : X × Θ → ℝ} (hJ_meas : Measurable J)
    (hJ_nn : ∀ p : X × Θ, 0 ≤ J p)
    (hJ_wd : ∀ᵐ x ∂ν, κ x = (μ : Measure Θ).withDensity (fun θ ↦ ENNReal.ofReal (J (x, θ)))) :
    negLogLIntegral J (ν ⊗ₘ κ) ≤ ENNReal.ofReal (Real.exp (-1)) := by
  have hm_neg : Measurable (fun p : X × Θ ↦ ENNReal.ofReal (-Real.log (J p))) :=
    (Real.measurable_log.comp hJ_meas).neg.ennreal_ofReal
  rw [negLogLIntegral_def, Measure.lintegral_compProd hm_neg]
  calc
    ∫⁻ x, (∫⁻ θ, ENNReal.ofReal (-Real.log (J (x, θ))) ∂κ x) ∂ν
      ≤ ∫⁻ _, (∫⁻ _, ENNReal.ofReal (Real.exp (-1)) ∂(μ : Measure Θ)) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hJ_wd] with x hx
        have hm1 : AEMeasurable (fun θ : Θ ↦ ENNReal.ofReal (J (x, θ))) (μ : Measure Θ) :=
          (hJ_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable
        have hm2 : AEMeasurable (fun θ : Θ ↦ ENNReal.ofReal (-Real.log (J (x, θ))))
            (μ : Measure Θ) :=
          (Real.measurable_log.comp
            (hJ_meas.comp (measurable_const.prodMk measurable_id))).neg.ennreal_ofReal.aemeasurable
        rw [hx, lintegral_withDensity_eq_lintegral_mul₀ hm1 hm2]
        exact lintegral_mono fun θ ↦ by
          rw [mul_comm]; exact ofReal_neg_log_mul_ofReal_le (hJ_nn (x, θ))
    _ = ENNReal.ofReal (Real.exp (-1)) := by simp

/-- Finite bound $\int_{X \times \Theta} \max(0, -\ln J_x(\theta))\, d(\nu \otimes_m \kappa) \le
e^{-1}$ for `kernelRadonNikodym κ μ` whenever $\kappa_x \ll \mu$ for $\nu$-a.e. $x$. -/
lemma negLogLIntegral_kernelRadonNikodym_le {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (κ : Kernel X Θ) [IsFiniteKernel κ] (μ : ProbabilityMeasure Θ)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hac : IsAEAbsolutelyContinuous (fun x ↦ κ x) μ ν) :
    negLogLIntegral (fun p : X × Θ ↦ kernelRadonNikodym κ μ p.1 p.2) (ν ⊗ₘ κ) ≤
      ENNReal.ofReal (Real.exp (-1)) :=
  negLogLIntegral_le_of_withDensity κ μ ν (measurable_kernelRadonNikodym κ μ)
    (fun p ↦ kernelRadonNikodym_nonneg κ μ p.1 p.2)
    (hac.mono fun _ hx ↦ (withDensity_kernelRadonNikodym_eq hx).symm)

/-- Average entropy $h_a^\mu(\hat{\nu}) = -\int_\Omega \ln J_x(\theta)\, d\nu_x(\theta)\,
d\nu(x)$ in `EReal` (Definition 5.3). Split into finite positive-part integral minus extended
negative-part integral so no $\infty - \infty$ indeterminacy arises. -/
noncomputable def averageEntropy {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ)) : EReal :=
  ((negLogLIntegral (fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2)
    (νHat : Measure (X × Θ)) : ℝ≥0∞) : EReal) -
  ((posLogLIntegral (fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2)
    (νHat : Measure (X × Θ)) : ℝ≥0∞) : EReal)

theorem averageEntropy_def {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ)) :
    averageEntropy μ νHat =
      ((negLogLIntegral (fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2)
        (νHat : Measure (X × Θ)) : ℝ≥0∞) : EReal) -
      ((posLogLIntegral (fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2)
        (νHat : Measure (X × Θ)) : ℝ≥0∞) : EReal) := by rfl

/-- When $(\nu_x) \ll_\nu \mu$, `averageEntropy μ νHat` is bounded above by $e^{-1}$ and hence
never equals `⊤`. -/
theorem averageEntropy_ne_top {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ))
    (hac : IsAEAbsolutelyContinuous (fun x ↦ fstCondKernel νHat x) μ
      (fstMarginal νHat : Measure X)) :
    averageEntropy μ νHat ≠ ⊤ := by
  have hle := negLogLIntegral_kernelRadonNikodym_le (fstCondKernel νHat) μ
    (fstMarginal νHat : Measure X) hac
  rw [compProd_fstMarginal_fstCondKernel] at hle
  have hlt : negLogLIntegral (fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2)
      (νHat : Measure (X × Θ)) < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  rw [averageEntropy_def, ← ENNReal.ofReal_toReal hlt.ne, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg]
  by_cases hb : posLogLIntegral (fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2)
      (νHat : Measure (X × Θ)) = ⊤
  · rw [hb]; change ((_ : ℝ) : EReal) - ((⊤ : ℝ≥0∞) : EReal) ≠ ⊤; simp
  · rw [← ENNReal.ofReal_toReal hb, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
      ← EReal.coe_sub]
    exact EReal.coe_ne_top _

/-- Whenever $\ln J_x(\theta)$ is $\hat{\nu}$-integrable, `averageEntropy μ νHat` equals the
Bochner integral $-\int_\Omega \ln J_x(\theta)\, d\hat{\nu}(x, \theta)$. -/
theorem averageEntropy_eq_neg_integral_log {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ))
    (hint : Integrable
      (fun p : X × Θ ↦ Real.log (kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2))
      (νHat : Measure (X × Θ))) :
    averageEntropy μ νHat =
      ((-(∫ p : X × Θ, Real.log (kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2)
        ∂(νHat : Measure (X × Θ))) : ℝ) : EReal) := by
  set f := fun p : X × Θ ↦ Real.log (kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2)
  set m := (νHat : Measure (X × Θ))
  have hpos_le : posLogLIntegral
      (fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2) m ≤
      ∫⁻ p, ‖f p‖ₑ ∂m := lintegral_mono fun p ↦ by
    have hle : f p ≤ ‖f p‖ := le_abs_self (f p)
    exact (ENNReal.ofReal_le_ofReal hle).trans (by simp [Real.eNorm_eq_ofReal_abs])
  have hneg_le : negLogLIntegral
      (fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2) m ≤
      ∫⁻ p, ‖f p‖ₑ ∂m := lintegral_mono fun p ↦ by
    have hle : -f p ≤ ‖f p‖ := neg_le_abs (f p)
    exact (ENNReal.ofReal_le_ofReal hle).trans (by simp [Real.eNorm_eq_ofReal_abs])
  have hpos_fin : posLogLIntegral
      (fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2) m < ⊤ :=
    hpos_le.trans_lt hint.2
  have hneg_fin : negLogLIntegral
      (fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2) m < ⊤ :=
    hneg_le.trans_lt hint.2
  rw [averageEntropy_def, ← ENNReal.ofReal_toReal hneg_fin.ne, ← ENNReal.ofReal_toReal hpos_fin.ne,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_sub]
  have hboch := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
  change ∫ p, f p ∂m = (posLogLIntegral _ m).toReal - (negLogLIntegral _ m).toReal at hboch
  congr 1; linarith

/-- Fiberwise equivalence of `kernelRadonNikodym (fstCondKernel νHat) μ x` and
`aeRadonNikodym (fun y ↦ fstCondKernel νHat y) μ x` almost everywhere with respect to
`fstCondKernel νHat x` for `fstMarginal νHat`-almost every $x \in X$ when $(\nu_x) \ll_\nu \mu$.
-/
theorem ae_kernelRadonNikodym_eq_aeRadonNikodym {Θ X : Type*} [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ))
    (hac : IsAEAbsolutelyContinuous (fun x ↦ fstCondKernel νHat x) μ
      (fstMarginal νHat : Measure X)) :
    ∀ᵐ x ∂(fstMarginal νHat : Measure X),
      kernelRadonNikodym (fstCondKernel νHat) μ x =ᵐ[fstCondKernel νHat x]
        aeRadonNikodym (fun y ↦ fstCondKernel νHat y) μ x :=
  hac.mono fun _ hx ↦ hx (ae_iff.mp (ae_eq_aeRadonNikodym_of_ac hx))

/-- An optimal positive continuous function $g \in C(X, \mathbb{R})$ for $(\hat{\nu}, \mu)$
satisfies $J_x(\theta) = \frac{g(\tau_\theta(x))}{B_\mu(g)(x)}$ $\mu$-a.e. for $\nu$-a.e. $x$
(Definition 5.4). -/
def IsOptimalFunction {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ)) (g : C(X, ℝ)) : Prop :=
  (∀ x : X, 0 < g x) ∧
  ∀ᵐ x ∂(fstMarginal νHat : Measure X), ∀ᵐ θ ∂(μ : Measure Θ),
    kernelRadonNikodym (fstCondKernel νHat) μ x θ = g (τ θ x) / ifsConstTransferOp hτ μ g x

theorem isOptimalFunction_def {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ)) (g : C(X, ℝ)) :
    IsOptimalFunction hτ μ νHat g = ((∀ x : X, 0 < g x) ∧
      ∀ᵐ x ∂(fstMarginal νHat : Measure X), ∀ᵐ θ ∂(μ : Measure Θ),
        kernelRadonNikodym (fstCondKernel νHat) μ x θ = g (τ θ x) / ifsConstTransferOp hτ μ g x) :=
  by rfl

@[simp, grind =]
theorem isOptimalFunction_iff {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) (νHat : ProbabilityMeasure (X × Θ)) (g : C(X, ℝ)) :
    IsOptimalFunction hτ μ νHat g ↔ ((∀ x : X, 0 < g x) ∧
      ∀ᵐ x ∂(fstMarginal νHat : Measure X), ∀ᵐ θ ∂(μ : Measure Θ),
        kernelRadonNikodym (fstCondKernel νHat) μ x θ = g (τ θ x) / ifsConstTransferOp hτ μ g x) :=
  by rfl

end AverageEntropy

/-! ### 3. Logarithmic Jensen Inequality (Proposition 5.5) and Entropy Comparison (Theorem 5.6) -/

section EntropyComparison

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- **Proposition 5.5**: for probability kernels
$dq_x(\theta) = Q_x(\theta)\,d\mu(\theta)$ and $dp_x(\theta) = P_x(\theta)\,d\mu(\theta)$ with
$P \in C(X \times \Theta, \mathbb{R})$ strictly positive and
$\ln Q \in L^1(\nu \otimes_m \kappa_Q)$,
$-\int_{X \times \Theta} \ln Q_x(\theta) \, d(\nu \otimes_m \kappa_Q) \le
-\int_{X \times \Theta} \ln P_x(\theta) \, d(\nu \otimes_m \kappa_Q)$. -/
theorem integral_neg_log_le_of_prob_densities (μ : ProbabilityMeasure Θ)
    (ν : Measure X) [IsProbabilityMeasure ν]
    {Q : X × Θ → ℝ} (hQ_meas : Measurable Q) (hQ_nn : ∀ p : X × Θ, 0 ≤ Q p)
    (hQ_one : ∀ᵐ x ∂ν, ∫ θ, Q (x, θ) ∂(μ : Measure Θ) = 1)
    {P : C(X × Θ, ℝ)} (hP_pos : ∀ p : X × Θ, 0 < P p)
    (hP_one : ∀ᵐ x ∂ν, ∫ θ, P (x, θ) ∂(μ : Measure Θ) = 1)
    (κQ : Kernel X Θ) [IsSFiniteKernel κQ]
    (hκQ : ∀ᵐ x ∂ν, κQ x = (μ : Measure Θ).withDensity (fun θ ↦ ENNReal.ofReal (Q (x, θ))))
    (hQ_int : Integrable (fun p : X × Θ ↦ Real.log (Q p)) (ν ⊗ₘ κQ)) :
    -(∫ p : X × Θ, Real.log (Q p) ∂(ν ⊗ₘ κQ)) ≤
      -(∫ p : X × Θ, Real.log (P p) ∂(ν ⊗ₘ κQ)) := by
  have hprob : IsProbabilityMeasure (ν ⊗ₘ κQ) := ⟨by
    rw [Measure.compProd_apply MeasurableSet.univ]
    have hae : (fun x ↦ κQ x (Prod.mk x ⁻¹' Set.univ)) =ᵐ[ν] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [hκQ, hQ_one] with x hx hx1
      rw [Set.preimage_univ, hx, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have hint : Integrable (fun θ ↦ Q (x, θ)) (μ : Measure Θ) := by
        by_contra hnot
        rw [integral_undef hnot] at hx1
        norm_num at hx1
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun θ ↦ hQ_nn (x, θ)), hx1, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul]⟩
  have hlogP_cont : Continuous (fun p : X × Θ ↦ Real.log (P p)) :=
    P.continuous.log fun p ↦ (hP_pos p).ne'
  have hlogP_int : Integrable (fun p : X × Θ ↦ Real.log (P p)) (ν ⊗ₘ κQ) :=
    hlogP_cont.integrable_of_compactSpace
  have hQ_pos_ae : ∀ᵐ p ∂(ν ⊗ₘ κQ), 0 < Q p := by
    rw [Measure.ae_compProd_iff (measurableSet_lt measurable_const hQ_meas)]
    filter_upwards [hκQ] with x hx
    have hmeas_x : Measurable (fun θ : Θ ↦ ENNReal.ofReal (Q (x, θ))) :=
      (hQ_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [hx, ae_withDensity_iff hmeas_x]
    filter_upwards with θ hθ
    rcases (hQ_nn (x, θ)).eq_or_lt with h0 | hpos
    · exact absurd (by simp [← h0]) hθ
    · exact hpos
  have hPQ_meas : Measurable (fun p : X × Θ ↦ P p / Q p) :=
    P.continuous.measurable.div hQ_meas
  have hPQ_lint : ∫⁻ p, ENNReal.ofReal (P p / Q p) ∂(ν ⊗ₘ κQ) ≤ 1 := by
    rw [Measure.lintegral_compProd hPQ_meas.ennreal_ofReal]
    calc
      ∫⁻ x, (∫⁻ θ, ENNReal.ofReal (P (x, θ) / Q (x, θ)) ∂κQ x) ∂ν
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hκQ, hP_one] with x hx hxP1
          have hm1 : AEMeasurable (fun θ : Θ ↦ ENNReal.ofReal (Q (x, θ))) (μ : Measure Θ) :=
            (hQ_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable
          have hm2 : AEMeasurable (fun θ : Θ ↦ ENNReal.ofReal (P (x, θ) / Q (x, θ)))
              (μ : Measure Θ) :=
            (hPQ_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable
          rw [hx, lintegral_withDensity_eq_lintegral_mul₀ hm1 hm2]
          have hpt : ∀ θ : Θ,
              ENNReal.ofReal (Q (x, θ)) * ENNReal.ofReal (P (x, θ) / Q (x, θ)) ≤
                ENNReal.ofReal (P (x, θ)) := fun θ ↦ by
            rcases (hQ_nn (x, θ)).eq_or_lt with h0 | hpos
            · simp [← h0]
            · rw [← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
          have hPx_int : Integrable (fun θ : Θ ↦ P (x, θ)) (μ : Measure Θ) :=
            (P.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
          calc
            ∫⁻ θ, ENNReal.ofReal (Q (x, θ)) * ENNReal.ofReal (P (x, θ) / Q (x, θ)) ∂(μ : Measure Θ)
              ≤ ∫⁻ θ, ENNReal.ofReal (P (x, θ)) ∂(μ : Measure Θ) := lintegral_mono hpt
            _ = ENNReal.ofReal (∫ θ, P (x, θ) ∂(μ : Measure Θ)) :=
                (ofReal_integral_eq_lintegral_ofReal hPx_int
                  (Eventually.of_forall fun θ ↦ (hP_pos (x, θ)).le)).symm
            _ = 1 := by rw [hxP1, ENNReal.ofReal_one]
      _ = 1 := by simp
  have hPQ_int : Integrable (fun p : X × Θ ↦ P p / Q p) (ν ⊗ₘ κQ) :=
    ⟨hPQ_meas.aestronglyMeasurable, by
      change ∫⁻ p, ‖P p / Q p‖ₑ ∂(ν ⊗ₘ κQ) < ⊤
      have heq : (∫⁻ p, ‖P p / Q p‖ₑ ∂(ν ⊗ₘ κQ)) =
          ∫⁻ p, ENNReal.ofReal (P p / Q p) ∂(ν ⊗ₘ κQ) :=
        lintegral_congr fun p ↦ by
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (div_nonneg (hP_pos p).le (hQ_nn p))]
      rw [heq]; exact hPQ_lint.trans_lt ENNReal.one_lt_top⟩
  have hPQ_int_le : ∫ p : X × Θ, P p / Q p ∂(ν ⊗ₘ κQ) ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hPQ_int
        (Eventually.of_forall fun p ↦ div_nonneg (hP_pos p).le (hQ_nn p)), ENNReal.ofReal_one]
    exact hPQ_lint
  have hae_le : (fun p : X × Θ ↦ Real.log (P p) - Real.log (Q p)) ≤ᵐ[ν ⊗ₘ κQ]
      fun p : X × Θ ↦ P p / Q p - 1 := by
    filter_upwards [hQ_pos_ae] with p hQp
    rw [← Real.log_div (hP_pos p).ne' hQp.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hP_pos p) hQp)
  have hint_sub : ∫ p : X × Θ, (Real.log (P p) - Real.log (Q p)) ∂(ν ⊗ₘ κQ) ≤
      ∫ p : X × Θ, (P p / Q p - 1) ∂(ν ⊗ₘ κQ) :=
    integral_mono_ae (hlogP_int.sub hQ_int) (hPQ_int.sub (integrable_const _)) hae_le
  rw [integral_sub hlogP_int hQ_int, integral_sub hPQ_int (integrable_const _),
    integral_const, probReal_univ, one_smul] at hint_sub
  linarith

/-- **Theorem 5.6 (`\label{entropy inequality ha hv}`, inequality)**: for every holonomic
probability measure $\hat{\nu} \in \mathcal{H}(\mathcal{R})$ with $(\nu_x) \ll_\nu \mu$,
$h_a^\mu(\hat{\nu}) \le h_v^\mu(\hat{\nu})$. -/
theorem averageEntropy_le_variationalEntropy [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {νHat : ProbabilityMeasure (X × Θ)}
    (hν : IsHolonomicProb τ νHat)
    (hac : IsAEAbsolutelyContinuous (fun x ↦ fstCondKernel νHat x) μ
      (fstMarginal νHat : Measure X)) :
    averageEntropy μ νHat ≤ variationalEntropy hτ μ νHat := by
  set Q := fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2
  set m := (νHat : Measure (X × Θ))
  have hneg_le := negLogLIntegral_kernelRadonNikodym_le (fstCondKernel νHat) μ
    (fstMarginal νHat : Measure X) hac
  rw [compProd_fstMarginal_fstCondKernel] at hneg_le
  have hneg_fin : negLogLIntegral Q m < ⊤ := hneg_le.trans_lt ENNReal.ofReal_lt_top
  by_cases hpos_top : posLogLIntegral Q m = ⊤
  · rw [averageEntropy_def]
    change ((negLogLIntegral Q m : ℝ≥0∞) : EReal) - ((posLogLIntegral Q m : ℝ≥0∞) : EReal) ≤ _
    rw [← ENNReal.ofReal_toReal hneg_fin.ne, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, hpos_top]
    exact bot_le
  · have hpos_fin : posLogLIntegral Q m < ⊤ := lt_top_iff_ne_top.mpr hpos_top
    have hQ_meas : Measurable Q := measurable_kernelRadonNikodym (fstCondKernel νHat) μ
    have hQ_int : Integrable (fun p : X × Θ ↦ Real.log (Q p)) m := by
      refine ⟨(Real.measurable_log.comp hQ_meas).aestronglyMeasurable, ?_⟩
      have hm_pos : Measurable (fun p : X × Θ ↦ ENNReal.ofReal (Real.log (Q p))) :=
        (Real.measurable_log.comp hQ_meas).ennreal_ofReal
      have hbd : (∫⁻ p, ‖Real.log (Q p)‖ₑ ∂m) ≤ posLogLIntegral Q m + negLogLIntegral Q m := by
        rw [posLogLIntegral_def, negLogLIntegral_def, ← lintegral_add_left hm_pos]
        refine lintegral_mono fun p ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs]
        rcases le_total 0 (Real.log (Q p)) with hle | hge
        · rw [abs_of_nonneg hle, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hle), add_zero]
        · rw [abs_of_nonpos hge, ENNReal.ofReal_of_nonpos hge, zero_add]
      exact hbd.trans_lt (ENNReal.add_lt_top.mpr ⟨hpos_fin, hneg_fin⟩)
    rw [averageEntropy_eq_neg_integral_log μ νHat hQ_int, le_variationalEntropy_iff]
    intro g hg
    rw [EReal.coe_le_coe_iff]
    have hBpos : ∀ x : X, 0 < ifsConstTransferOp hτ μ g x := ifsConstTransferOp_pos hτ μ hg
    let P : C(X × Θ, ℝ) :=
      ⟨fun p ↦ g (τ p.2 p.1) / ifsConstTransferOp hτ μ g p.1,
        (g.continuous.comp (hτ.continuous_uncurry.comp continuous_swap)).div
          ((ifsConstTransferOp hτ μ g).continuous.comp continuous_fst)
          fun p ↦ (hBpos p.1).ne'⟩
    have hP_pos : ∀ p : X × Θ, 0 < P p := fun p ↦ div_pos (hg (τ p.2 p.1)) (hBpos p.1)
    have hP_one : ∀ᵐ x ∂(fstMarginal νHat : Measure X),
        ∫ θ, P (x, θ) ∂(μ : Measure Θ) = 1 :=
      Eventually.of_forall fun x ↦ by
        change ∫ θ, g (τ θ x) / ifsConstTransferOp hτ μ g x ∂(μ : Measure Θ) = 1
        rw [integral_div, ← ifsConstTransferOp_apply hτ μ g x, div_self (hBpos x).ne']
    have hQ_one : ∀ᵐ x ∂(fstMarginal νHat : Measure X),
        ∫ θ, Q (x, θ) ∂(μ : Measure Θ) = 1 := by
      filter_upwards [hac] with x hx
      have hwd := withDensity_kernelRadonNikodym_eq (κ := fstCondKernel νHat) (μ := μ) hx
      have h1 : ((μ : Measure Θ).withDensity (fun θ ↦ ENNReal.ofReal (Q (x, θ)))).real
          Set.univ = 1 := by
        rw [hwd, probReal_univ]
      rw [Measure.real, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ENNReal.toReal_eq_one_iff] at h1
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun θ ↦ kernelRadonNikodym_nonneg _ _ x θ)
        (hQ_meas.comp measurable_prodMk_left).aestronglyMeasurable, h1, ENNReal.toReal_one]
    have hcomp := integral_neg_log_le_of_prob_densities μ (fstMarginal νHat : Measure X)
      hQ_meas (fun p ↦ kernelRadonNikodym_nonneg _ _ p.1 p.2) hQ_one hP_pos hP_one
      (fstCondKernel νHat) (hac.mono fun _ hx ↦ (withDensity_kernelRadonNikodym_eq hx).symm)
      (by rwa [compProd_fstMarginal_fstCondKernel])
    rw [compProd_fstMarginal_fstCondKernel] at hcomp
    let logg : C(X, ℝ) := ⟨fun x ↦ Real.log (g x), g.continuous.log fun x ↦ (hg x).ne'⟩
    let logBg : C(X, ℝ) := ⟨fun x ↦ Real.log (ifsConstTransferOp hτ μ g x),
      (ifsConstTransferOp hτ μ g).continuous.log fun x ↦ (hBpos x).ne'⟩
    have hhol_logg : ∫ p, logg (τ p.2 p.1) ∂m = ∫ p, logg p.1 ∂m :=
      (isHolonomicProb_iff_forall_integral_eq hτ).mp hν logg
    have hint_P : ∫ p, Real.log (P p) ∂m =
        ∫ x, logg x ∂(fstMarginal νHat : Measure X) -
          ∫ x, logBg x ∂(fstMarginal νHat : Measure X) := by
      have heq : (fun p : X × Θ ↦ Real.log (P p)) =
          fun p ↦ logg (τ p.2 p.1) - logBg p.1 :=
        funext fun p ↦ Real.log_div (hg (τ p.2 p.1)).ne' (hBpos p.1).ne'
      have hi1 : Integrable (fun p : X × Θ ↦ logg (τ p.2 p.1)) m :=
        (logg.continuous.comp
          (hτ.continuous_uncurry.comp continuous_swap)).integrable_of_compactSpace
      have hi2 : Integrable (fun p : X × Θ ↦ logBg p.1) m :=
        (logBg.continuous.comp continuous_fst).integrable_of_compactSpace
      rw [heq, integral_sub hi1 hi2, hhol_logg,
        ← integral_fstMarginal νHat logg.continuous.aestronglyMeasurable,
        ← integral_fstMarginal νHat logBg.continuous.aestronglyMeasurable]
    have hint_RHS : ∫ x, Real.log (ifsConstTransferOp hτ μ g x / g x)
          ∂(fstMarginal νHat : Measure X) =
        ∫ x, logBg x ∂(fstMarginal νHat : Measure X) -
          ∫ x, logg x ∂(fstMarginal νHat : Measure X) := by
      have heq : (fun x : X ↦ Real.log (ifsConstTransferOp hτ μ g x / g x)) =
          fun x ↦ logBg x - logg x := funext fun x ↦ Real.log_div (hBpos x).ne' (hg x).ne'
      rw [heq, integral_sub logBg.continuous.integrable_of_compactSpace
        logg.continuous.integrable_of_compactSpace]
    linarith

/-- **Theorem 5.6 (`\label{entropy inequality ha hv}`, optimal equality)**: if $\varphi \in
C(X, \mathbb{R})$ is an optimal function for $(\hat{\nu}, \mu)$ and $\hat{\nu}$ is holonomic,
then $h_a^\mu(\hat{\nu}) = h_v^\mu(\hat{\nu}) = \int_X \ln \frac{B_\mu(\varphi)}{\varphi}\, d\nu$.
-/
theorem averageEntropy_eq_variationalEntropy_of_isOptimalFunction [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {νHat : ProbabilityMeasure (X × Θ)}
    (hν : IsHolonomicProb τ νHat) {φ : C(X, ℝ)}
    (hopt : IsOptimalFunction hτ μ νHat φ) :
    averageEntropy μ νHat =
      ((∫ x, Real.log (ifsConstTransferOp hτ μ φ x / φ x)
        ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) ∧
    variationalEntropy hτ μ νHat =
      ((∫ x, Real.log (ifsConstTransferOp hτ μ φ x / φ x)
        ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) := by
  obtain ⟨hφ_pos, hopt_ae⟩ := hopt
  have hBpos : ∀ x : X, 0 < ifsConstTransferOp hτ μ φ x := ifsConstTransferOp_pos hτ μ hφ_pos
  have hac : IsAEAbsolutelyContinuous (fun x ↦ fstCondKernel νHat x) μ
      (fstMarginal νHat : Measure X) := by
    filter_upwards [hopt_ae] with x hx
    by_contra hnot
    obtain ⟨θ, hθ⟩ := hx.exists
    classical
    simp only [kernelRadonNikodym_def, hnot, ↓reduceIte] at hθ
    exact (div_pos (hφ_pos (τ θ x)) (hBpos x)).ne hθ
  set Q := fun p : X × Θ ↦ kernelRadonNikodym (fstCondKernel νHat) μ p.1 p.2
  let P : C(X × Θ, ℝ) :=
    ⟨fun p ↦ φ (τ p.2 p.1) / ifsConstTransferOp hτ μ φ p.1,
      (φ.continuous.comp (hτ.continuous_uncurry.comp continuous_swap)).div
        ((ifsConstTransferOp hτ μ φ).continuous.comp continuous_fst)
        fun p ↦ (hBpos p.1).ne'⟩
  have hP_pos : ∀ p : X × Θ, 0 < P p := fun p ↦ div_pos (hφ_pos (τ p.2 p.1)) (hBpos p.1)
  have hQP_ae : Q =ᵐ[(νHat : Measure (X × Θ))] fun p ↦ P p := by
    change ∀ᵐ p ∂(νHat : Measure (X × Θ)), Q p = P p
    rw [← compProd_fstMarginal_fstCondKernel νHat,
      Measure.ae_compProd_iff (measurableSet_eq_fun
        (measurable_kernelRadonNikodym (fstCondKernel νHat) μ) P.continuous.measurable)]
    filter_upwards [hac, hopt_ae] with x hx hopt_x
    have hmeas_x : Measurable
        (fun θ : Θ ↦ ENNReal.ofReal (kernelRadonNikodym (fstCondKernel νHat) μ x θ)) :=
      ((measurable_kernelRadonNikodym _ _).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [← withDensity_kernelRadonNikodym_eq (κ := fstCondKernel νHat) (μ := μ) hx,
      ae_withDensity_iff hmeas_x]
    filter_upwards [hopt_x] with θ hθ _
    exact hθ
  have hlogP_cont : Continuous (fun p : X × Θ ↦ Real.log (P p)) :=
    P.continuous.log fun p ↦ (hP_pos p).ne'
  have hlogQ_int : Integrable (fun p : X × Θ ↦ Real.log (Q p)) (νHat : Measure (X × Θ)) :=
    hlogP_cont.integrable_of_compactSpace.congr
      (hQP_ae.mono fun _ hp ↦ congrArg Real.log hp.symm)
  have hint_eq : ∫ p : X × Θ, Real.log (Q p) ∂(νHat : Measure (X × Θ)) =
      ∫ p : X × Θ, Real.log (P p) ∂(νHat : Measure (X × Θ)) :=
    integral_congr_ae (hQP_ae.mono fun _ hp ↦ congrArg Real.log hp)
  let logφ : C(X, ℝ) := ⟨fun x ↦ Real.log (φ x), φ.continuous.log fun x ↦ (hφ_pos x).ne'⟩
  let logBφ : C(X, ℝ) := ⟨fun x ↦ Real.log (ifsConstTransferOp hτ μ φ x),
    (ifsConstTransferOp hτ μ φ).continuous.log fun x ↦ (hBpos x).ne'⟩
  have hhol_logφ : ∫ p, logφ (τ p.2 p.1) ∂(νHat : Measure (X × Θ)) =
      ∫ p, logφ p.1 ∂(νHat : Measure (X × Θ)) :=
    (isHolonomicProb_iff_forall_integral_eq hτ).mp hν logφ
  have hint_P : ∫ p, Real.log (P p) ∂(νHat : Measure (X × Θ)) =
      ∫ x, logφ x ∂(fstMarginal νHat : Measure X) -
        ∫ x, logBφ x ∂(fstMarginal νHat : Measure X) := by
    have heq : (fun p : X × Θ ↦ Real.log (P p)) =
        fun p ↦ logφ (τ p.2 p.1) - logBφ p.1 :=
      funext fun p ↦ Real.log_div (hφ_pos (τ p.2 p.1)).ne' (hBpos p.1).ne'
    have hi1 : Integrable (fun p : X × Θ ↦ logφ (τ p.2 p.1)) (νHat : Measure (X × Θ)) :=
      (logφ.continuous.comp (hτ.continuous_uncurry.comp continuous_swap)).integrable_of_compactSpace
    have hi2 : Integrable (fun p : X × Θ ↦ logBφ p.1) (νHat : Measure (X × Θ)) :=
      (logBφ.continuous.comp continuous_fst).integrable_of_compactSpace
    rw [heq, integral_sub hi1 hi2, hhol_logφ,
      ← integral_fstMarginal νHat logφ.continuous.aestronglyMeasurable,
      ← integral_fstMarginal νHat logBφ.continuous.aestronglyMeasurable]
  have hint_RHS : ∫ x, Real.log (ifsConstTransferOp hτ μ φ x / φ x)
        ∂(fstMarginal νHat : Measure X) =
      ∫ x, logBφ x ∂(fstMarginal νHat : Measure X) -
        ∫ x, logφ x ∂(fstMarginal νHat : Measure X) := by
    have heq : (fun x : X ↦ Real.log (ifsConstTransferOp hτ μ φ x / φ x)) =
        fun x ↦ logBφ x - logφ x := funext fun x ↦ Real.log_div (hBpos x).ne' (hφ_pos x).ne'
    rw [heq, integral_sub logBφ.continuous.integrable_of_compactSpace
      logφ.continuous.integrable_of_compactSpace]
  have ha_eq : averageEntropy μ νHat =
      ((∫ x, Real.log (ifsConstTransferOp hτ μ φ x / φ x)
        ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) := by
    rw [averageEntropy_eq_neg_integral_log μ νHat hlogQ_int, hint_eq]
    congr 1; linarith
  refine ⟨ha_eq, le_antisymm (variationalEntropy_le_integral hτ μ νHat hφ_pos) ?_⟩
  rw [← ha_eq]; exact averageEntropy_le_variationalEntropy hτ μ hν hac

end EntropyComparison

end Papers.arxiv_2211_04919
