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

/-
Source paper attribution (adapted work):
Authors: Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Title: "Thermodynamic formalism for general iterated function systems with measures",
arXiv:2211.04919 (arXiv:2211.04919v1), https://arxiv.org/abs/2211.04919.
Copyright © 2022 Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of
Liability) of CC BY 4.0. This Lean 4 module is an AI-generated formalization adapted from
the source preprint. No endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2211_04919.MarkovOperator
import PaperLib.Topology.FixedPoint.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Mass Bounds and Existence of Probability Eigenmeasures for the Markov Operator

Formalization of mass bounds `(3)` and Theorem 3.2 from Section 3 (`\label{Markov_Operator}`,
lines 584–681) of
Jader E. Brasil, Elismar R. Oliveira, and Rafael Rigão Souza, *Thermodynamic formalism for general
iterated function systems with measures* (`arXiv:2211.04919v1`, https://arxiv.org/abs/2211.04919).

## Main declarations

- `infMass_le_ifsMarkovMeasure_real_univ`, `ifsMarkovMeasure_real_univ_le_supMass`: total-mass
  bounds $\inf q \le \mathcal{L}_q(\gamma)(X) \le \sup q$ for $\gamma \in \mathscr{M}_1(X)$.
- `ifsEigenprobSet`, `mem_ifsEigenprobSet_iff_forall_integral`,
  `mem_ifsEigenprobSet_iff_ifsMarkovMeasure`, `le_gelfandRadius_of_mem_ifsEigenprobSet`,
  `mem_spectrum_of_mem_ifsEigenprobSet`, `ofReal_le_spectralRadius_of_mem_ifsEigenprobSet`:
  probability eigenmeasure sets $\mathcal{G}^*(q, \rho)$ and spectral bounds.
- `ifsNormalizedMarkovProb`, `maxEigenprobValue`, `nonempty_ifsEigenprobSet_maxEigenprobValue`,
  `exists_eigenprob_ifsMarkovOp`, `exists_invariant_prob_of_normalized`: existence of eigenmeasures
  with $0 < \rho \le \rho(B_q)$ and normalized invariant probability measures.

## Source correspondence

- `arXiv:2211.04919v1`, Section 3:
  - Inequality `(3)`: `infMass_le_ifsMarkovMeasure_real_univ`,
    `ifsMarkovMeasure_real_univ_le_supMass`.
  - Theorem 3.2: `ifsEigenprobSet`,
    `mem_ifsEigenprobSet_iff_forall_integral`, `mem_ifsEigenprobSet_iff_ifsMarkovMeasure`,
    `le_gelfandRadius_of_mem_ifsEigenprobSet`, `mem_spectrum_of_mem_ifsEigenprobSet`,
    `ofReal_le_spectralRadius_of_mem_ifsEigenprobSet`, `ifsNormalizedMarkovProb`,
    `maxEigenprobValue`, `nonempty_ifsEigenprobSet_maxEigenprobValue`,
    `exists_eigenprob_ifsMarkovOp`, `exists_invariant_prob_of_normalized`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2211_04919

/-! ### 3. Mass Bounds, Eigenmeasure Sets, and Existence of Eigenmeasures -/

section Eigenmeasures

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {τ : Θ → X → X} {q : X → Measure Θ}

/-- Lower mass bound $\inf_{x \in X} q_x(\Theta) \le \mathcal{L}_q(\gamma)(X)$. -/
theorem infMass_le_ifsMarkovMeasure_real_univ (hR : IsMeasuredIFS τ q)
    (γ : ProbabilityMeasure X) :
    infMass q ≤ (ifsMarkovMeasure hR (γ : Measure X)).real Set.univ := by
  rw [ifsMarkovMeasure_real_univ]
  calc
    infMass q = ∫ _, infMass q ∂(γ : Measure X) := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x, (q x).real Set.univ ∂(γ : Measure X) :=
      integral_mono (integrable_const _) hR.continuous_mass.integrable_of_compactSpace
        fun x ↦ hR.infMass_le_mass x

/-- Upper mass bound $\mathcal{L}_q(\gamma)(X) \le \sup_{x \in X} q_x(\Theta)$. -/
theorem ifsMarkovMeasure_real_univ_le_supMass (hR : IsMeasuredIFS τ q)
    (γ : ProbabilityMeasure X) :
    (ifsMarkovMeasure hR (γ : Measure X)).real Set.univ ≤ supMass q := by
  rw [ifsMarkovMeasure_real_univ]
  calc
    ∫ x, (q x).real Set.univ ∂(γ : Measure X) ≤ ∫ _, supMass q ∂(γ : Measure X) :=
      integral_mono hR.continuous_mass.integrable_of_compactSpace (integrable_const _)
        fun x ↦ hR.mass_le_supMass x
    _ = supMass q := by rw [integral_const, probReal_univ, one_smul]

/-- Strict positivity of $\mathcal{L}_q(\gamma)(X)$ for $\gamma \in \mathscr{M}_1(X)$. -/
theorem ifsMarkovMeasure_real_univ_pos (hR : IsMeasuredIFS τ q) (γ : ProbabilityMeasure X) :
    0 < (ifsMarkovMeasure hR (γ : Measure X)).real Set.univ :=
  hR.infMass_pos.trans_le (infMass_le_ifsMarkovMeasure_real_univ hR γ)

/-- Nonvanishing of `ifsMarkovMeasure hR (γ : Measure X) Set.univ`. -/
theorem ifsMarkovMeasure_univ_ne_zero (hR : IsMeasuredIFS τ q) (γ : ProbabilityMeasure X) :
    ifsMarkovMeasure hR (γ : Measure X) Set.univ ≠ 0 := fun h0 ↦ by
  have hpos := ifsMarkovMeasure_real_univ_pos hR γ; simp [Measure.real, h0] at hpos

/-- Weak$^*$-continuity of $\gamma \mapsto \mathcal{L}_q(\gamma)(X)$ on `ProbabilityMeasure X`. -/
theorem continuous_ifsMarkovMeasure_real_univ (hR : IsMeasuredIFS τ q) :
    Continuous (fun γ : ProbabilityMeasure X ↦
      (ifsMarkovMeasure hR (γ : Measure X)).real Set.univ) := by
  have heq : (fun γ : ProbabilityMeasure X ↦
      (ifsMarkovMeasure hR (γ : Measure X)).real Set.univ) =
      fun γ : ProbabilityMeasure X ↦ ∫ x, ifsTransferOp hR 1 x ∂(γ : Measure X) := by
    ext γ; rw [ifsMarkovMeasure_real_univ]; simp_rw [ifsTransferOp_one_apply]
  rw [heq]; exact ProbabilityMeasure.continuous_integral_continuousMap (ifsTransferOp hR 1)

/-- Probability eigenmeasure set $\mathcal{G}^*(q, \rho) = \{\nu \in \mathscr{M}_1(X) :
\mathcal{L}_q \nu = \rho \nu\}$. -/
noncomputable def ifsEigenprobSet (hR : IsMeasuredIFS τ q) (ρ : ℝ) : Set (ProbabilityMeasure X) :=
  {ν : ProbabilityMeasure X | ifsMarkovOp hR (probToRegular ν) = ρ • probToRegular ν}

theorem ifsEigenprobSet_def (hR : IsMeasuredIFS τ q) (ρ : ℝ) :
    ifsEigenprobSet hR ρ =
      {ν : ProbabilityMeasure X | ifsMarkovOp hR (probToRegular ν) = ρ • probToRegular ν} := by rfl

@[simp, grind =]
theorem mem_ifsEigenprobSet_iff (hR : IsMeasuredIFS τ q) {ρ : ℝ} {ν : ProbabilityMeasure X} :
    ν ∈ ifsEigenprobSet hR ρ ↔ ifsMarkovOp hR (probToRegular ν) = ρ • probToRegular ν := by rfl

/-- Integral characterization of probability eigenmeasures: $\nu \in \mathcal{G}^*(q, \rho)$ if
and only if $\int_X (B_q f) \, d\nu = \rho \int_X f \, d\nu$ for all $f \in C(X, \mathbb{R})$. -/
theorem mem_ifsEigenprobSet_iff_forall_integral (hR : IsMeasuredIFS τ q) {ρ : ℝ}
    {ν : ProbabilityMeasure X} :
    ν ∈ ifsEigenprobSet hR ρ ↔
      ∀ f : C(X, ℝ), ∫ x, ifsTransferOp hR f x ∂(ν : Measure X) =
        ρ * ∫ x, f x ∂(ν : Measure X) := by
  rw [mem_ifsEigenprobSet_iff, ← (VectorMeasure.regularSubmodule.toDual_injective (X := X)
    (𝕜 := ℝ)).eq_iff, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun f ↦ ?_
  rw [toDual_ifsMarkovOp_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, toDual_probToRegular_apply, toDual_probToRegular_apply]

/-- Measure-level characterization of probability eigenmeasures for $\rho \ge 0$. -/
theorem mem_ifsEigenprobSet_iff_ifsMarkovMeasure (hR : IsMeasuredIFS τ q) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {ν : ProbabilityMeasure X} :
    ν ∈ ifsEigenprobSet hR ρ ↔
      ifsMarkovMeasure hR (ν : Measure X) = ENNReal.ofReal ρ • (ν : Measure X) := by
  have hfin : IsFiniteMeasure (ENNReal.ofReal ρ • (ν : Measure X)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hsmul : measureToRegular (ENNReal.ofReal ρ • (ν : Measure X)) =
      ρ • measureToRegular (ν : Measure X) := by
    apply Subtype.ext
    ext A hA
    simp [Measure.toSignedMeasure_apply_measurable hA, Measure.real, ENNReal.toReal_ofReal hρ]
  rw [mem_ifsEigenprobSet_iff, probToRegular_def, ifsMarkovOp_measureToRegular, ← hsmul,
    measureToRegular_eq_iff]

/-- Invariant probability-measure characterization at $\rho = 1$. -/
theorem mem_ifsEigenprobSet_one_iff_ifsMarkovMeasure (hR : IsMeasuredIFS τ q)
    {ν : ProbabilityMeasure X} :
    ν ∈ ifsEigenprobSet hR 1 ↔ ifsMarkovMeasure hR (ν : Measure X) = (ν : Measure X) := by
  simpa using mem_ifsEigenprobSet_iff_ifsMarkovMeasure hR zero_le_one (ν := ν)

/-- If $\nu \in \mathcal{G}^*(q, \rho)$, then $\rho = \mathcal{L}_q(\nu)(X)$. -/
theorem eq_ifsMarkovMeasure_real_univ_of_mem_ifsEigenprobSet (hR : IsMeasuredIFS τ q) {ρ : ℝ}
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR ρ) :
    ρ = (ifsMarkovMeasure hR (ν : Measure X)).real Set.univ := by
  have h1 := (mem_ifsEigenprobSet_iff_forall_integral hR).mp hν 1
  have hnu1 : ∫ x, (1 : C(X, ℝ)) x ∂(ν : Measure X) = 1 := by simp [integral_const, probReal_univ]
  rw [hnu1, mul_one, ← integral_ifsMarkovMeasure] at h1
  simpa [integral_const] using h1.symm

/-- Every probability eigenvalue $\rho$ with $\nu \in \mathcal{G}^*(q, \rho)$ satisfies
$\inf_{x \in X} q_x(\Theta) \le \rho$. -/
theorem infMass_le_of_mem_ifsEigenprobSet (hR : IsMeasuredIFS τ q) {ρ : ℝ}
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR ρ) : infMass q ≤ ρ :=
  (eq_ifsMarkovMeasure_real_univ_of_mem_ifsEigenprobSet hR hν) ▸
    infMass_le_ifsMarkovMeasure_real_univ hR ν

/-- Every probability eigenvalue $\rho$ with $\nu \in \mathcal{G}^*(q, \rho)$ satisfies
$\rho \le \sup_{x \in X} q_x(\Theta)$. -/
theorem le_supMass_of_mem_ifsEigenprobSet (hR : IsMeasuredIFS τ q) {ρ : ℝ}
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR ρ) : ρ ≤ supMass q :=
  (eq_ifsMarkovMeasure_real_univ_of_mem_ifsEigenprobSet hR hν) ▸
    ifsMarkovMeasure_real_univ_le_supMass hR ν

/-- Every probability eigenvalue $\rho$ with $\nu \in \mathcal{G}^*(q, \rho)$ is positive. -/
theorem pos_of_mem_ifsEigenprobSet (hR : IsMeasuredIFS τ q) {ρ : ℝ} {ν : ProbabilityMeasure X}
    (hν : ν ∈ ifsEigenprobSet hR ρ) : 0 < ρ :=
  hR.infMass_pos.trans_le (infMass_le_of_mem_ifsEigenprobSet hR hν)

/-- Iterated integral identity $\int_X (B_q^N f) \, d\nu = \rho^N \int_X f \, d\nu$ for
$\nu \in \mathcal{G}^*(q, \rho)$. -/
theorem integral_ifsTransferOp_pow_of_mem_ifsEigenprobSet (hR : IsMeasuredIFS τ q) {ρ : ℝ}
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR ρ) (N : ℕ) (f : C(X, ℝ)) :
    ∫ x, ((ifsTransferOp hR ^ N) f) x ∂(ν : Measure X) = ρ ^ N * ∫ x, f x ∂(ν : Measure X) := by
  have hint := (mem_ifsEigenprobSet_iff_forall_integral hR).mp hν
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    have hpow : (ifsTransferOp hR ^ (N + 1)) f = (ifsTransferOp hR ^ N) (ifsTransferOp hR f) := by
      rw [pow_succ, mul_apply_eq_comp]
    simp_rw [hpow]
    rw [ih (ifsTransferOp hR f), hint f, pow_succ, mul_assoc]

/-- For $\nu \in \mathcal{G}^*(q, \rho)$ and $N \in \mathbb{N}$, $\rho^N \le \|B_q^N\|$. -/
theorem pow_le_norm_ifsTransferOp_pow_of_mem_ifsEigenprobSet (hR : IsMeasuredIFS τ q) {ρ : ℝ}
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR ρ) (N : ℕ) :
    ρ ^ N ≤ ‖ifsTransferOp hR ^ N‖ := by
  have h1 := integral_ifsTransferOp_pow_of_mem_ifsEigenprobSet hR hν N 1
  have hnu1 : ∫ x, (1 : C(X, ℝ)) x ∂(ν : Measure X) = 1 := by simp [integral_const, probReal_univ]
  rw [hnu1, mul_one] at h1
  calc
    ρ ^ N = ∫ x, ((ifsTransferOp hR ^ N) 1) x ∂(ν : Measure X) := h1.symm
    _ ≤ ‖∫ x, ((ifsTransferOp hR ^ N) 1) x ∂(ν : Measure X)‖ := Real.le_norm_self _
    _ ≤ ‖(ifsTransferOp hR ^ N) 1‖ * (ν : Measure X).real Set.univ :=
          norm_integral_le_of_norm_le_const
            (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm _ x)
    _ = ‖ifsTransferOp hR ^ N‖ := by rw [probReal_univ, mul_one, norm_ifsTransferOp_pow]

/-- Every probability eigenvalue $\rho$ with $\nu \in \mathcal{G}^*(q, \rho)$ satisfies
$\rho \le \rho(B_q)$ via Gelfand's formula. -/
theorem le_gelfandRadius_of_mem_ifsEigenprobSet (hR : IsMeasuredIFS τ q) {ρ : ℝ}
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR ρ) :
    ρ ≤ gelfandRadius (ifsTransferOp hR) := by
  have hρ : 0 ≤ ρ := (pos_of_mem_ifsEigenprobSet hR hν).le
  refine ge_of_tendsto (tendsto_gelfandRadius (ifsTransferOp hR)) ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  calc
    ρ = (ρ ^ N) ^ (N : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hρ hN).symm
    _ ≤ ‖ifsTransferOp hR ^ N‖ ^ (N : ℝ)⁻¹ :=
      Real.rpow_le_rpow (pow_nonneg hρ N)
        (pow_le_norm_ifsTransferOp_pow_of_mem_ifsEigenprobSet hR hν N) (by positivity)

/-- Every probability eigenvalue $\rho$ with $\nu \in \mathcal{G}^*(q, \rho)$ belongs to
`spectrum ℝ (ifsTransferOp hR)`. -/
theorem mem_spectrum_of_mem_ifsEigenprobSet (hR : IsMeasuredIFS τ q) {ρ : ℝ}
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR ρ) :
    ρ ∈ spectrum ℝ (ifsTransferOp hR) := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  let g : C(X, ℝ) := (↑u⁻¹ : C(X, ℝ) →L[ℝ] C(X, ℝ)) 1
  have hg : ρ • g - ifsTransferOp hR g = 1 := by
    have hmul : (algebraMap ℝ (C(X, ℝ) →L[ℝ] C(X, ℝ)) ρ - ifsTransferOp hR) * ↑u⁻¹ = 1 := by
      rw [← hu, Units.mul_inv]
    simpa [g, Algebra.algebraMap_eq_smul_one] using congr($hmul 1)
  have hint_one : ∫ x, (1 : C(X, ℝ)) x ∂(ν : Measure X) = 1 := by
    simp [integral_const, probReal_univ]
  have hint_lhs : ∫ x, (ρ • g - ifsTransferOp hR g) x ∂(ν : Measure X) = 0 := by
    change ∫ x, (ρ * g x - ifsTransferOp hR g x) ∂(ν : Measure X) = 0
    rw [integral_sub ((g.integrable (ν : Measure X)).const_mul ρ)
      ((ifsTransferOp hR g).integrable (ν : Measure X)), integral_const_mul,
      (mem_ifsEigenprobSet_iff_forall_integral hR).mp hν g, sub_self]
  rw [hg, hint_one] at hint_lhs
  exact one_ne_zero hint_lhs

/-- Every probability eigenvalue $\rho$ with $\nu \in \mathcal{G}^*(q, \rho)$ satisfies
`ENNReal.ofReal ρ ≤ spectralRadius ℝ (ifsTransferOp hR)`. -/
theorem ofReal_le_spectralRadius_of_mem_ifsEigenprobSet (hR : IsMeasuredIFS τ q) {ρ : ℝ}
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR ρ) :
    ENNReal.ofReal ρ ≤ spectralRadius ℝ (ifsTransferOp hR) := by
  have hρ : 0 ≤ ρ := (pos_of_mem_ifsEigenprobSet hR hν).le
  rw [spectralRadius_eq_of_unital, ← Real.eNorm_of_nonneg hρ, eNorm_eq_nnNorm]
  exact le_iSup₂_of_le ρ (mem_spectrum_of_mem_ifsEigenprobSet hR hν) le_rfl

/-- Weak closedness of $\mathcal{G}^*(q, \rho)$ in `ProbabilityMeasure X`. -/
theorem isClosed_ifsEigenprobSet (hR : IsMeasuredIFS τ q) (ρ : ℝ) :
    IsClosed (ifsEigenprobSet hR ρ) := by
  have heq : ifsEigenprobSet hR ρ =
      ⋂ f : C(X, ℝ), {ν : ProbabilityMeasure X |
        ∫ x, ifsTransferOp hR f x ∂(ν : Measure X) = ρ * ∫ x, f x ∂(ν : Measure X)} := by
    ext ν
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_ifsEigenprobSet_iff_forall_integral]
  rw [heq]
  exact isClosed_iInter fun f ↦ isClosed_eq
    (ProbabilityMeasure.continuous_integral_continuousMap (ifsTransferOp hR f))
    (continuous_const.mul (ProbabilityMeasure.continuous_integral_continuousMap f))

/-- Weak compactness of $\mathcal{G}^*(q, \rho)$ in `ProbabilityMeasure X`. -/
theorem isCompact_ifsEigenprobSet (hR : IsMeasuredIFS τ q) (ρ : ℝ) :
    IsCompact (ifsEigenprobSet hR ρ) :=
  (isClosed_ifsEigenprobSet hR ρ).isCompact

/-- Normalized Markov map $\gamma \mapsto \mathcal{L}_q(\gamma) / \mathcal{L}_q(\gamma)(X)$ on
`ProbabilityMeasure X`. -/
noncomputable def ifsNormalizedMarkovProb (hR : IsMeasuredIFS τ q)
    (γ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨(ifsMarkovMeasure hR (γ : Measure X) Set.univ)⁻¹ • ifsMarkovMeasure hR (γ : Measure X), ⟨by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ifsMarkovMeasure_univ_ne_zero hR γ)
      (measure_ne_top (ifsMarkovMeasure hR (γ : Measure X)) Set.univ)⟩⟩

theorem ifsNormalizedMarkovProb_def (hR : IsMeasuredIFS τ q) (γ : ProbabilityMeasure X) :
    (ifsNormalizedMarkovProb hR γ : Measure X) =
      (ifsMarkovMeasure hR (γ : Measure X) Set.univ)⁻¹ • ifsMarkovMeasure hR (γ : Measure X) := by
  rfl

/-- Integral formula for `ifsNormalizedMarkovProb`. -/
theorem integral_ifsNormalizedMarkovProb (hR : IsMeasuredIFS τ q) (γ : ProbabilityMeasure X)
    (f : C(X, ℝ)) :
    ∫ x, f x ∂(ifsNormalizedMarkovProb hR γ : Measure X) =
      (∫ x, ifsTransferOp hR f x ∂(γ : Measure X)) /
        (ifsMarkovMeasure hR (γ : Measure X)).real Set.univ := by
  rw [ifsNormalizedMarkovProb_def, integral_smul_measure, integral_ifsMarkovMeasure, smul_eq_mul,
    ENNReal.toReal_inv, ← Measure.real, inv_mul_eq_div]

/-- Weak$^*$-continuity of `ifsNormalizedMarkovProb` on `ProbabilityMeasure X`. -/
theorem continuous_ifsNormalizedMarkovProb (hR : IsMeasuredIFS τ q) :
    Continuous (ifsNormalizedMarkovProb hR) := by
  refine ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr fun f ↦ ?_
  simp_rw [integral_ifsNormalizedMarkovProb]
  exact (ProbabilityMeasure.continuous_integral_continuousMap (ifsTransferOp hR f)).div
    (continuous_ifsMarkovMeasure_real_univ hR) fun γ ↦ (ifsMarkovMeasure_real_univ_pos hR γ).ne'

/-- Fixed-point characterization of `ifsNormalizedMarkovProb`. -/
theorem isFixedPt_ifsNormalizedMarkovProb_iff (hR : IsMeasuredIFS τ q)
    {ν : ProbabilityMeasure X} :
    Function.IsFixedPt (ifsNormalizedMarkovProb hR) ν ↔
      ν ∈ ifsEigenprobSet hR ((ifsMarkovMeasure hR (ν : Measure X)).real Set.univ) := by
  rw [Function.IsFixedPt, ← ProbabilityMeasure.toMeasure_injective.eq_iff,
    ifsNormalizedMarkovProb_def, mem_ifsEigenprobSet_iff_ifsMarkovMeasure hR measureReal_nonneg,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  set c := ifsMarkovMeasure hR (ν : Measure X) Set.univ
  have hc0 : c ≠ 0 := ifsMarkovMeasure_univ_ne_zero hR ν
  have hctop : c ≠ ⊤ := measure_ne_top (ifsMarkovMeasure hR (ν : Measure X)) Set.univ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      ifsMarkovMeasure hR (ν : Measure X)
        = (c * c⁻¹) • ifsMarkovMeasure hR (ν : Measure X) := by
            rw [ENNReal.mul_inv_cancel hc0 hctop, one_smul]
      _ = c • (c⁻¹ • ifsMarkovMeasure hR (ν : Measure X)) := mul_smul c c⁻¹ _
      _ = c • (ν : Measure X) := by rw [h]
  · rw [h, ← mul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]

private lemma exists_fixedPt_ifsNormalizedMarkovProb (hR : IsMeasuredIFS τ q) :
    ∃ ν : ProbabilityMeasure X,
      ν ∈ ifsEigenprobSet hR ((ifsMarkovMeasure hR (ν : Measure X)).real Set.univ) := by
  obtain ⟨x₀⟩ := hR.nonempty
  have hne : (Set.univ : Set (ProbabilityMeasure X)).Nonempty :=
    ⟨⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩, Set.mem_univ _⟩
  have hconv : Convex ℝ≥0 (((↑) : ProbabilityMeasure X → Measure X) '' Set.univ) := by
    rintro _ ⟨ν₁, -, rfl⟩ _ ⟨ν₂, -, rfl⟩ a b _ _ hab
    exact ⟨⟨a • (ν₁ : Measure X) + b • (ν₂ : Measure X), ⟨by simp [← ENNReal.coe_add, hab]⟩⟩,
      Set.mem_univ _, rfl⟩
  obtain ⟨ν, -, hfix⟩ := exists_isFixedPt_probabilityMeasure hne isCompact_univ hconv
    (continuous_ifsNormalizedMarkovProb hR).continuousOn (Set.mapsTo_univ _ _)
  exact ⟨ν, (isFixedPt_ifsNormalizedMarkovProb_iff hR).mp hfix⟩

/-- Supremal probability eigenvalue $\sup \{r \in \mathbb{R} : \mathcal{G}^*(q, r) \ne \emptyset\}$
of `ifsMarkovOp hR`. -/
noncomputable def maxEigenprobValue (hR : IsMeasuredIFS τ q) : ℝ :=
  sSup {r : ℝ | (ifsEigenprobSet hR r).Nonempty}

theorem maxEigenprobValue_def (hR : IsMeasuredIFS τ q) :
    maxEigenprobValue hR = sSup {r : ℝ | (ifsEigenprobSet hR r).Nonempty} := by rfl

/-- Attainment of the supremal probability eigenvalue in $\mathcal{G}^*(q, \rho_{\max})$. -/
theorem nonempty_ifsEigenprobSet_maxEigenprobValue (hR : IsMeasuredIFS τ q) :
    (ifsEigenprobSet hR (maxEigenprobValue hR)).Nonempty := by
  let massFun : ProbabilityMeasure X → ℝ :=
    fun ν ↦ (ifsMarkovMeasure hR (ν : Measure X)).real Set.univ
  let E : Set (ProbabilityMeasure X) := {ν | ν ∈ ifsEigenprobSet hR (massFun ν)}
  have hE_ne : E.Nonempty := exists_fixedPt_ifsNormalizedMarkovProb hR
  have hE_closed : IsClosed E := by
    have hEq : E = ⋂ f : C(X, ℝ), {ν : ProbabilityMeasure X |
        ∫ x, ifsTransferOp hR f x ∂(ν : Measure X) = massFun ν * ∫ x, f x ∂(ν : Measure X)} := by
      ext ν
      change ν ∈ ifsEigenprobSet hR (massFun ν) ↔ _
      rw [Set.mem_iInter, mem_ifsEigenprobSet_iff_forall_integral]
      rfl
    rw [hEq]
    exact isClosed_iInter fun f ↦ isClosed_eq
      (ProbabilityMeasure.continuous_integral_continuousMap (ifsTransferOp hR f))
      ((continuous_ifsMarkovMeasure_real_univ hR).mul
        (ProbabilityMeasure.continuous_integral_continuousMap f))
  obtain ⟨ν₀, hν₀E, hν₀_max⟩ := hE_closed.isCompact.exists_isMaxOn hE_ne
    (continuous_ifsMarkovMeasure_real_univ hR).continuousOn
  have himg : {r : ℝ | (ifsEigenprobSet hR r).Nonempty} = massFun '' E := by
    ext r
    refine ⟨?_, fun ⟨ν, hνE, hr⟩ ↦ ⟨ν, hr ▸ hνE⟩⟩
    rintro ⟨ν, hν⟩
    have hr : r = massFun ν := eq_ifsMarkovMeasure_real_univ_of_mem_ifsEigenprobSet hR hν
    rw [hr] at hν
    exact ⟨ν, hν, hr.symm⟩
  have hsup : maxEigenprobValue hR = massFun ν₀ := by
    rw [maxEigenprobValue_def, himg]
    refine le_antisymm (csSup_le (hE_ne.image massFun) ?_) ?_
    · rintro _ ⟨ν, hνE, rfl⟩
      exact hν₀_max hνE
    · exact le_csSup ⟨supMass q, fun _ ⟨ν, _, h⟩ ↦ h ▸ ifsMarkovMeasure_real_univ_le_supMass hR ν⟩
        ⟨ν₀, hν₀E, rfl⟩
  exact ⟨ν₀, hsup ▸ hν₀E⟩

/-- Every nonempty $\mathcal{G}^*(q, r)$ satisfies $r \le \mathrm{maxEigenprobValue}\,hR$. -/
theorem le_maxEigenprobValue_of_nonempty (hR : IsMeasuredIFS τ q) {r : ℝ}
    (hr : (ifsEigenprobSet hR r).Nonempty) : r ≤ maxEigenprobValue hR :=
  le_csSup ⟨supMass q, fun _ ⟨_, hν⟩ ↦ le_supMass_of_mem_ifsEigenprobSet hR hν⟩ hr

/-- Lower bound $\inf_{x \in X} q_x(\Theta) \le \mathrm{maxEigenprobValue}\,hR$. -/
theorem infMass_le_maxEigenprobValue (hR : IsMeasuredIFS τ q) :
    infMass q ≤ maxEigenprobValue hR :=
  let ⟨_, hν⟩ := nonempty_ifsEigenprobSet_maxEigenprobValue hR
  infMass_le_of_mem_ifsEigenprobSet hR hν

/-- Strict positivity $0 < \mathrm{maxEigenprobValue}\,hR$. -/
theorem maxEigenprobValue_pos (hR : IsMeasuredIFS τ q) : 0 < maxEigenprobValue hR :=
  let ⟨_, hν⟩ := nonempty_ifsEigenprobSet_maxEigenprobValue hR
  pos_of_mem_ifsEigenprobSet hR hν

/-- Spectral radius bound $\mathrm{maxEigenprobValue}\,hR \le \rho(B_q)$. -/
theorem maxEigenprobValue_le_gelfandRadius (hR : IsMeasuredIFS τ q) :
    maxEigenprobValue hR ≤ gelfandRadius (ifsTransferOp hR) :=
  let ⟨_, hν⟩ := nonempty_ifsEigenprobSet_maxEigenprobValue hR
  le_gelfandRadius_of_mem_ifsEigenprobSet hR hν

/-- Existence of probability eigenmeasures: there exists $\rho > 0$ with $\rho \le \rho(B_q)$ and
$\mathcal{G}^*(q, \rho) \ne \emptyset$. -/
theorem exists_eigenprob_ifsMarkovOp (hR : IsMeasuredIFS τ q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ gelfandRadius (ifsTransferOp hR) ∧ (ifsEigenprobSet hR ρ).Nonempty :=
  ⟨maxEigenprobValue hR, maxEigenprobValue_pos hR, maxEigenprobValue_le_gelfandRadius hR,
    nonempty_ifsEigenprobSet_maxEigenprobValue hR⟩

/-- For a normalized `IFSm`, every probability eigenmeasure has eigenvalue $\rho = 1$. -/
theorem eq_one_of_mem_ifsEigenprobSet_of_normalized (hR : IsNormalizedMeasuredIFS τ q) {ρ : ℝ}
    {ν : ProbabilityMeasure X} (hν : ν ∈ ifsEigenprobSet hR.isMeasuredIFS ρ) : ρ = 1 :=
  le_antisymm
    ((le_supMass_of_mem_ifsEigenprobSet hR.isMeasuredIFS hν).trans_eq hR.supMass_eq_one)
    (hR.infMass_eq_one.symm.trans_le (infMass_le_of_mem_ifsEigenprobSet hR.isMeasuredIFS hν))

/-- For a normalized `IFSm`, $\nu \in \mathcal{G}^*(q, 1)$ iff `ifsMarkovProb hR ν = ν`. -/
@[grind =]
theorem mem_ifsEigenprobSet_one_iff_ifsMarkovProb (hR : IsNormalizedMeasuredIFS τ q)
    {ν : ProbabilityMeasure X} :
    ν ∈ ifsEigenprobSet hR.isMeasuredIFS 1 ↔ ifsMarkovProb hR ν = ν := by
  rw [mem_ifsEigenprobSet_iff, ifsMarkovOp_probToRegular_of_normalized, one_smul,
    probToRegular_injective.eq_iff]

/-- For a normalized `IFSm`, `maxEigenprobValue hR.isMeasuredIFS = 1`. -/
@[grind =]
theorem maxEigenprobValue_of_normalized (hR : IsNormalizedMeasuredIFS τ q) :
    maxEigenprobValue hR.isMeasuredIFS = 1 :=
  let ⟨_, hν⟩ := nonempty_ifsEigenprobSet_maxEigenprobValue hR.isMeasuredIFS
  eq_one_of_mem_ifsEigenprobSet_of_normalized hR hν

/-- For a normalized `IFSm`, $\mathcal{G}^*(q, 1)$ is nonempty. -/
theorem nonempty_ifsEigenprobSet_one_of_normalized (hR : IsNormalizedMeasuredIFS τ q) :
    (ifsEigenprobSet hR.isMeasuredIFS 1).Nonempty := by
  simpa [maxEigenprobValue_of_normalized hR] using
    nonempty_ifsEigenprobSet_maxEigenprobValue hR.isMeasuredIFS

/-- Every normalized `IFSm` admits an invariant Borel probability measure $\nu$ with
$\mathcal{L}_q(\nu) = \nu$. -/
theorem exists_invariant_prob_of_normalized (hR : IsNormalizedMeasuredIFS τ q) :
    (ifsEigenprobSet hR.isMeasuredIFS 1).Nonempty ∧
      ∃ ν : ProbabilityMeasure X, ifsMarkovProb hR ν = ν := by
  obtain ⟨ν, hν⟩ := nonempty_ifsEigenprobSet_one_of_normalized hR
  exact ⟨⟨ν, hν⟩, ⟨ν, (mem_ifsEigenprobSet_one_iff_ifsMarkovProb hR).mp hν⟩⟩

end Eigenmeasures

end Papers.arxiv_2211_04919
