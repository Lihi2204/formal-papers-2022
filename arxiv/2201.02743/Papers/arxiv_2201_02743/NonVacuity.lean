module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Maullin-Sapey, Armin Schwartzman,
   Thomas E. Nichols, "Spatial Confidence Regions for Combinations of Excursion Sets in Image
   Analysis", arXiv:2201.02743 (v1), https://arxiv.org/abs/2201.02743. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2201_02743.DisjunctionCorollaries

/-!
# Stochastic Intended-Domain Non-Vacuity and Standing-Hypothesis Disproofs

This module provides:

1. **Genuine Stochastic $M = 2$ Gaussian Non-Vacuity Witnesses** for Theorem 2.1, Corollary 2.1
   (Example 2.1), and Corollary 2.2 (Example 2.2) of Thomas Maullin-Sapey, Armin Schwartzman, and
   Thomas E. Nichols, *"Spatial Confidence Regions for Combinations of Excursion Sets in Image
   Analysis"* (`arXiv:2201.02743v1`):
   * compact spatial domain $S = \overline{B(0, 2)} = [-2, 2] \subset \mathbb{R}^1$
     (`witnessDomain`),
   * two distinct linear ramp target fields $\mu^0(s) = s_0 + 1$ and $\mu^1(s) = 1 - s_0$ at
     threshold $c = 0$ (`witnessTarget`), with $\mathcal{F}_0 = [-1, 1] \subset B(0, 2) \subset S$
     and two distinct non-empty boundary segments $\partial^{\{0\}} \mathcal{F}_0 = \{-1\}$ and
     $\partial^{\{1\}} \mathcal{F}_0 = \{+1\}$,
   * standard Gaussian probability space $(\mathbb{R}, \mathcal{N}(0, 1))$
     (`ProbabilityTheory.gaussianReal 0 1`), vanishing-bias estimator sequence
     $\hat{\mu}_n^i(\omega, s) = \mu^i(s) + \tau_n(\omega + \tau_n)$ with $\tau_n = (n+1)^{-1}$,
     and limiting Gaussian field $G(\omega)(s, i) = \omega$, so that $H(G(\omega)) = |\omega|$
     satisfies $\mathbb{P}[H = a] = 0$ and $0 < \mathbb{P}[H \leq a] < 1$ for every $a > 0$,
   * joint instantiations of Theorem 2.1 (`tendsto_prob_confRegion_inclusion_witness`),
     Corollary 2.1 with $\delta = (1, -1)$ (`tendsto_prob_signedConfRegion_inclusion_witness`),
     and Corollary 2.2 with $\delta = (1, 1)$ (`tendsto_prob_disjConfRegion_inclusion_witness`).
2. **Full Standing-Hypothesis Asymptotic Disproofs of the Literal Printed Formulas** in
   Corollary 2.1 (line 250) and Corollary 2.2 (line 273) of `JASA-template.tex`:
   * on the exact same Gaussian $M = 2$ spatial model (satisfying ALL hypotheses of Corollaries
     2.1 and 2.2 with $0 < \mathbb{P}[H \leq 1] < 1$), the coverage probabilities of the literal
     printed formulas converge to $0$ rather than $\mathbb{P}[H \leq 1]$
     (`literalCorr1_asymptotic_failure`, `literalCorr2_asymptotic_failure`).

## Main declarations

* `Papers.arxiv_2201_02743.witnessDomain`, `Papers.arxiv_2201_02743.witnessTarget`,
  `Papers.arxiv_2201_02743.witnessEst`, `Papers.arxiv_2201_02743.witnessLimitField`:
  the stochastic $M = 2$ Gaussian witness system.
* `Papers.arxiv_2201_02743.witnessExcursionCLT`,
  `Papers.arxiv_2201_02743.witnessExcursionContinuity`,
  `Papers.arxiv_2201_02743.witnessExcursionBoundaryRegularity`: joint inhabitants of
  Assumptions 2.2.1–2.2.3.
* `Papers.arxiv_2201_02743.tendsto_prob_confRegion_inclusion_witness`,
  `Papers.arxiv_2201_02743.tendsto_prob_signedConfRegion_inclusion_witness`,
  `Papers.arxiv_2201_02743.tendsto_prob_disjConfRegion_inclusion_witness`: non-degenerate
  stochastic instantiations of Theorem 2.1, Corollary 2.1, and Corollary 2.2 with
  $0 < \mathbb{P}[H \leq a] < 1$.
* `Papers.arxiv_2201_02743.literalCorr1_asymptotic_failure`,
  `Papers.arxiv_2201_02743.literalCorr2_asymptotic_failure`: standing-hypothesis disproofs of
  the literal printed formulas in Corollary 2.1 (line 250) and Corollary 2.2 (line 273).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2201_02743

/-! ### 1D Euclidean geometry and the $M = 2$ Gaussian witness system -/

section WitnessSystem

/-- The compact 1D spatial domain $S = \overline{B(0, 2)} = [-2, 2] \subset \mathbb{R}^1$. -/
noncomputable def witnessDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  Metric.closedBall 0 2

/-- Compactness of the witness spatial domain `witnessDomain = Metric.closedBall 0 2`. -/
local instance instCompactSpaceWitnessDomain : CompactSpace witnessDomain :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall 0 2)

/-- The unit basis vector $e_0 \in \mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`). -/
noncomputable def basisVec1D : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

private lemma basisVec1D_apply_zero : basisVec1D 0 = 1 := by
  simp [basisVec1D]

private lemma norm_basisVec1D : ‖basisVec1D‖ = 1 := by
  simp [basisVec1D]

private lemma eq_smul_basisVec1D (u : EuclideanSpace ℝ (Fin 1)) :
    u = u 0 • basisVec1D := by
  ext i; fin_cases i; simp [basisVec1D]

private lemma norm_euclideanSpace_fin_one (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ = |u 0| := by
  conv_lhs => rw [eq_smul_basisVec1D u]
  rw [norm_smul, Real.norm_eq_abs, norm_basisVec1D, mul_one]

/-- The continuous linear coordinate projection $\pi_0 : \mathbb{R}^1 \to \mathbb{R}$,
$u \mapsto u_0$. -/
noncomputable def coordProj1D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private lemma coordProj1D_apply (u : EuclideanSpace ℝ (Fin 1)) :
    coordProj1D u = u 0 := rfl

private lemma coordProj1D_ne_zero : coordProj1D ≠ 0 := by
  intro h
  have h1 : coordProj1D basisVec1D = 0 := by simp [h]
  simp [coordProj1D_apply, basisVec1D_apply_zero] at h1

/-- Embedding of $x \in [-2, 2]$ into `witnessDomain`. -/
noncomputable def mkWitnessPt (x : ℝ) (hx : |x| ≤ 2) : witnessDomain :=
  ⟨x • basisVec1D, by
    rw [witnessDomain, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, norm_basisVec1D,
      mul_one]
    exact hx⟩

private lemma mkWitnessPt_apply_zero (x : ℝ) (hx : |x| ≤ 2) :
    ((mkWitnessPt x hx : witnessDomain) : EuclideanSpace ℝ (Fin 1)) 0 = x := by
  simp [mkWitnessPt, basisVec1D_apply_zero]

private lemma dist_witnessPt (s t : witnessDomain) :
    dist s t = |(s : EuclideanSpace ℝ (Fin 1)) 0 - (t : EuclideanSpace ℝ (Fin 1)) 0| := by
  change dist (s : EuclideanSpace ℝ (Fin 1)) (t : EuclideanSpace ℝ (Fin 1)) = _
  rw [dist_eq_norm, norm_euclideanSpace_fin_one, PiLp.sub_apply]

/-- The boundary point $-e_0 \in S = \overline{B(0, 2)}$. -/
noncomputable def negOneWitnessPt : witnessDomain :=
  mkWitnessPt (-1) (by norm_num)

/-- The boundary point $+e_0 \in S = \overline{B(0, 2)}$. -/
noncomputable def posOneWitnessPt : witnessDomain :=
  mkWitnessPt 1 (by norm_num)

/-- The midpoint $0 \in S = \overline{B(0, 2)}$. -/
noncomputable def zeroWitnessPt : witnessDomain :=
  mkWitnessPt 0 (by norm_num)

private lemma negOneWitnessPt_apply :
    ((negOneWitnessPt : witnessDomain) : EuclideanSpace ℝ (Fin 1)) 0 = -1 :=
  mkWitnessPt_apply_zero (-1) (by norm_num)

private lemma posOneWitnessPt_apply :
    ((posOneWitnessPt : witnessDomain) : EuclideanSpace ℝ (Fin 1)) 0 = 1 :=
  mkWitnessPt_apply_zero 1 (by norm_num)

private lemma zeroWitnessPt_apply :
    ((zeroWitnessPt : witnessDomain) : EuclideanSpace ℝ (Fin 1)) 0 = 0 :=
  mkWitnessPt_apply_zero 0 (by norm_num)

/-- Two distinct linear ramp target fields on `witnessDomain`:
$\mu^0(s) = s_0 + 1$ and $\mu^1(s) = 1 - s_0$, giving $\mathcal{F}_0 = [-1, 1]$ with two
non-empty boundary segments $\partial^{\{0\}} \mathcal{F}_0 = \{-1\}$ and
$\partial^{\{1\}} \mathcal{F}_0 = \{+1\}$. -/
noncomputable def witnessTarget : Fin 2 → witnessDomain → ℝ
  | 0, s => coordProj1D (s : EuclideanSpace ℝ (Fin 1)) + 1
  | 1, s => 1 - coordProj1D (s : EuclideanSpace ℝ (Fin 1))

/-- Unit scale field $\sigma^i(s) = 1$ on `witnessDomain`. -/
def witnessScale : Fin 2 → witnessDomain → ℝ := fun _ _ ↦ 1

/-- Standard rate sequence $\tau_n = (n + 1)^{-1}$. -/
noncomputable def witnessRate (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- Stochastic estimator sequence $\hat{\mu}_n^i(\omega, s) = \mu^i(s) + \tau_n(\omega + \tau_n)$
on the probability space $(\mathbb{R}, \mathcal{N}(0, 1))$. -/
noncomputable def witnessEst (n : ℕ) (ω : ℝ) (i : Fin 2) (s : witnessDomain) : ℝ :=
  witnessTarget i s + witnessRate n * (ω + witnessRate n)

/-- Constant spatial field $s \mapsto (x, x)$ in $C(\mathrm{witnessDomain}, \mathrm{Fin}\ 2 \to
\mathbb{R})$. -/
noncomputable def constField2 (x : ℝ) : C(witnessDomain, Fin 2 → ℝ) :=
  ContinuousMap.const witnessDomain (fun _ ↦ x)

private lemma continuous_constField2 : Continuous constField2 := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro s
  rw [dist_pi_lt_iff hε]
  intro i
  simpa [constField2] using hy

/-- Standardized CLT error field $\mathcal{G}_n(\omega)(s, i) = \omega + (n + 1)^{-1}$. -/
noncomputable def witnessErrorField (n : ℕ) (ω : ℝ) : C(witnessDomain, Fin 2 → ℝ) :=
  constField2 (ω + witnessRate n)

/-- Limiting standard Gaussian spatial field $G(\omega)(s, i) = \omega$. -/
noncomputable def witnessLimitField (ω : ℝ) : C(witnessDomain, Fin 2 → ℝ) :=
  constField2 ω

/-- Sign vector $\delta = (1, -1)$ for Example 2.1 / Corollary 2.1. -/
def ex21Sign : Fin 2 → ℤ := ![1, -1]

/-- Sign vector $\delta = (1, 1)$ for Example 2.2 / Corollary 2.2. -/
def ex22Sign : Fin 2 → ℤ := ![1, 1]

/-- Sign vector $-\delta = (-1, -1)$ reflecting `witnessTarget` into the Example 2.2 disjunction
model. -/
def negEx22Sign : Fin 2 → ℤ := ![-1, -1]

private lemma ex21Sign_dichotomy (i : Fin 2) : ex21Sign i = 1 ∨ ex21Sign i = -1 := by
  fin_cases i <;> simp [ex21Sign]

private lemma ex22Sign_dichotomy (i : Fin 2) : ex22Sign i = 1 ∨ ex22Sign i = -1 := by
  fin_cases i <;> simp [ex22Sign]

private lemma witnessDomain_ext {s t : witnessDomain}
    (h : (s : EuclideanSpace ℝ (Fin 1)) 0 = (t : EuclideanSpace ℝ (Fin 1)) 0) : s = t := by
  ext j
  match j with
  | 0 => exact h

private lemma mem_interior_excursionSet_of_gt {μ σ : Fin 2 → witnessDomain → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ∀ i, Continuous (stdField μ σ c i))
    {j : Fin 2} {z : witnessDomain} (hz : c < μ j z) :
    z ∈ interior (excursionSet μ c j) := by
  have hsub := subset_interior_biInter_excursionSet hσ hcont ({j} : Finset (Fin 2))
  simp only [Finset.mem_singleton, forall_eq, iInter_iInter_eq_left] at hsub
  exact hsub hz

private lemma fderiv_coordProj1D_add (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y ↦ coordProj1D y + c) x = coordProj1D :=
  (coordProj1D.hasFDerivAt.add_const c).fderiv

private lemma fderiv_sub_coordProj1D (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y ↦ c - coordProj1D y) x = -coordProj1D :=
  (coordProj1D.hasFDerivAt.const_sub c).fderiv

private lemma fderiv_coordProj1D_add_add (c d : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y ↦ coordProj1D y + c + d) x = coordProj1D :=
  ((coordProj1D.hasFDerivAt.add_const c).add_const d).fderiv

private lemma fderiv_sub_coordProj1D_add (c d : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y ↦ c - coordProj1D y + d) x = -coordProj1D :=
  ((coordProj1D.hasFDerivAt.const_sub c).add_const d).fderiv

private lemma fderiv_coordProj1D_sub (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y ↦ coordProj1D y - c) x = coordProj1D :=
  (coordProj1D.hasFDerivAt.sub_const c).fderiv

private lemma fderiv_coordProj1D_sub_sub (c d : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun y ↦ coordProj1D y - c - d) x = coordProj1D :=
  ((coordProj1D.hasFDerivAt.sub_const c).sub_const d).fderiv

/-- Gaussian measure of any finite set $\{a, -a\}$ is zero. -/
private lemma gaussianReal_abs_eq_zero (a : ℝ) :
    ProbabilityTheory.gaussianReal 0 1 {ω : ℝ | |ω| = a} = 0 := by
  have hsub : {ω : ℝ | |ω| = a} ⊆ ({a, -a} : Set ℝ) := by
    intro ω hω
    change |ω| = a at hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases abs_cases ω with ⟨h, _⟩ | ⟨h, _⟩
    · left; linarith
    · right; linarith
  refine measure_mono_null hsub ?_
  rw [ProbabilityTheory.gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hvol : (volume : Measure ℝ) ({a, -a} : Set ℝ) = 0 :=
    (Set.toFinite ({a, -a} : Set ℝ)).measure_zero volume
  rw [Measure.restrict_eq_zero.2 hvol, lintegral_zero_measure]

/-- For $a > 0$, the standard Gaussian probability $\mathbb{P}[|\omega| \leq a]$ lies strictly
between $0$ and $1$. -/
theorem gaussianReal_abs_le_mem_Ioo {a : ℝ} (ha : 0 < a) :
    0 < ProbabilityTheory.gaussianReal 0 1 {ω : ℝ | |ω| ≤ a} ∧
      ProbabilityTheory.gaussianReal 0 1 {ω : ℝ | |ω| ≤ a} < 1 := by
  have hv : (1 : ℝ≥0) ≠ 0 := by norm_num
  have hpos_int : ∀ s : Set ℝ, MeasurableSet s → 0 < volume s →
      0 < ProbabilityTheory.gaussianReal 0 1 s := by
    intro s _ hvs
    rw [ProbabilityTheory.gaussianReal_apply 0 hv,
      lintegral_pos_iff_support (ProbabilityTheory.measurable_gaussianPDF 0 1)]
    have hsupp : Function.support (ProbabilityTheory.gaussianPDF 0 1) = univ := by
      ext x
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (ProbabilityTheory.gaussianPDF_pos 0 hv x).ne'
    rw [hsupp, Measure.restrict_apply_univ]
    exact hvs
  constructor
  · have hsub : Ioo (-a) a ⊆ {ω : ℝ | |ω| ≤ a} := fun x hx ↦
      abs_le.2 ⟨hx.1.le, hx.2.le⟩
    have hvol : 0 < volume (Ioo (-a) a) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (by linarith)
    exact (hpos_int _ measurableSet_Ioo hvol).trans_le (measure_mono hsub)
  · have hsub : Ioo a (a + 1) ⊆ {ω : ℝ | |ω| ≤ a}ᶜ := by
      intro x hx hle
      have : x ≤ a := (abs_le.1 hle).2
      linarith [hx.1]
    have hvol : 0 < volume (Ioo a (a + 1)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (by linarith)
    have hcompl_pos : 0 < ProbabilityTheory.gaussianReal 0 1 {ω : ℝ | |ω| ≤ a}ᶜ :=
      (hpos_int _ measurableSet_Ioo hvol).trans_le (measure_mono hsub)
    have hmeas : MeasurableSet {ω : ℝ | |ω| ≤ a} :=
      isClosed_le continuous_abs continuous_const |>.measurableSet
    have hsum : ProbabilityTheory.gaussianReal 0 1 {ω : ℝ | |ω| ≤ a} +
        ProbabilityTheory.gaussianReal 0 1 {ω : ℝ | |ω| ≤ a}ᶜ = 1 := by
      rw [measure_add_measure_compl hmeas, measure_univ]
    by_contra hge
    have h1 : ProbabilityTheory.gaussianReal 0 1 {ω : ℝ | |ω| ≤ a} = 1 :=
      le_antisymm prob_le_one (not_lt.1 hge)
    rw [h1] at hsum
    have h0 : ProbabilityTheory.gaussianReal 0 1 {ω : ℝ | |ω| ≤ a}ᶜ = 0 := by
      have := ENNReal.add_left_inj (a := (1 : ℝ≥0∞)) (by norm_num) |>.1 (by simpa using hsum)
      exact this
    exact hcompl_pos.ne' h0

/-! ### Assumptions 2.2.1–2.2.3 on `witnessTarget` and its Example 2.1 reflection -/

/-- Assumption 2.2.1 (`ExcursionCLT`) on the stochastic Gaussian $M = 2$ model. -/
theorem witnessExcursionCLT :
    ExcursionCLT witnessDomain
      (fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal 0 1)
      witnessTarget witnessScale witnessRate witnessEst witnessErrorField witnessLimitField where
  sigma_pos _ _ := zero_lt_one
  sigma_bdd := ⟨1, fun _ _ ↦ le_rfl⟩
  tau_pos n := by dsimp [witnessRate]; positivity
  tau_tendsto :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  stdError_eq := Eventually.of_forall fun n ω i s ↦ by
    have hτ : witnessRate n ≠ 0 := by dsimp [witnessRate]; positivity
    simp only [witnessErrorField, constField2, ContinuousMap.const_apply, stdErrorField_def,
      witnessEst, witnessScale, mul_one, add_sub_cancel_left]
    field_simp [hτ]
  tendstoInDistribution := by
    let _ : MeasurableSpace C(witnessDomain, Fin 2 → ℝ) :=
      borel C(witnessDomain, Fin 2 → ℝ)
    have _ : BorelSpace C(witnessDomain, Fin 2 → ℝ) := ⟨rfl⟩
    have hmeas_n : ∀ n, AEMeasurable (witnessErrorField n)
        (ProbabilityTheory.gaussianReal 0 1) := fun n ↦
      (continuous_constField2.comp (continuous_id.add continuous_const)).measurable.aemeasurable
    have hmeas_lim : AEMeasurable witnessLimitField (ProbabilityTheory.gaussianReal 0 1) :=
      continuous_constField2.measurable.aemeasurable
    refine MeasureTheory.tendstoInDistribution_of_ae_tendsto hmeas_n hmeas_lim ?_
    refine Eventually.of_forall fun ω ↦ ?_
    have hrate : Tendsto (fun n : ℕ ↦ ω + witnessRate n) atTop (𝓝 (ω + 0)) :=
      tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at hrate
    exact continuous_constField2.continuousAt.tendsto.comp hrate

/-- Assumption 2.2.2 (`ExcursionContinuity`) on the stochastic Gaussian $M = 2$ model. -/
theorem witnessExcursionContinuity :
    ExcursionContinuity witnessDomain witnessTarget witnessScale witnessEst 0 where
  continuous_stdTarget i := by
    match i with
    | 0 =>
      have heq : stdField witnessTarget witnessScale 0 0 =
          fun s : witnessDomain ↦ coordProj1D (s : EuclideanSpace ℝ (Fin 1)) + 1 := by
        ext s; simp [stdField_def, witnessTarget, witnessScale]
      rw [heq]
      exact (coordProj1D.continuous.comp continuous_subtype_val).add continuous_const
    | 1 =>
      have heq : stdField witnessTarget witnessScale 0 1 =
          fun s : witnessDomain ↦ 1 - coordProj1D (s : EuclideanSpace ℝ (Fin 1)) := by
        ext s; simp [stdField_def, witnessTarget, witnessScale]
      rw [heq]
      exact continuous_const.sub (coordProj1D.continuous.comp continuous_subtype_val)
  eventually_continuous_stdEst := Eventually.of_forall fun n ω i ↦ by
    match i with
    | 0 =>
      have heq : stdField (witnessEst n ω) witnessScale 0 0 =
          fun s : witnessDomain ↦ (coordProj1D (s : EuclideanSpace ℝ (Fin 1)) + 1) +
            witnessRate n * (ω + witnessRate n) := by
        ext s; simp [stdField_def, witnessEst, witnessTarget, witnessScale]
      rw [heq]
      exact ((coordProj1D.continuous.comp continuous_subtype_val).add continuous_const).add
        continuous_const
    | 1 =>
      have heq : stdField (witnessEst n ω) witnessScale 0 1 =
          fun s : witnessDomain ↦ (1 - coordProj1D (s : EuclideanSpace ℝ (Fin 1))) +
            witnessRate n * (ω + witnessRate n) := by
        ext s; simp [stdField_def, witnessEst, witnessTarget, witnessScale]
      rw [heq]
      exact (continuous_const.sub (coordProj1D.continuous.comp continuous_subtype_val)).add
        continuous_const

private noncomputable def clampWitness (x : ℝ) : witnessDomain :=
  mkWitnessPt (max (-2) (min 2 x)) (by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)

private lemma continuous_clampWitness : Continuous clampWitness :=
  Continuous.subtype_mk
    ((continuous_const.max (continuous_const.min continuous_id)).smul continuous_const) _

private lemma clampWitness_apply {x : ℝ} (hx : |x| ≤ 2) :
    ((clampWitness x : witnessDomain) : EuclideanSpace ℝ (Fin 1)) 0 = x := by
  have h := abs_le.1 hx
  rw [clampWitness, mkWitnessPt_apply_zero, min_eq_right h.2, max_eq_right h.1]

private lemma mem_conjLevelSet_witnessTarget_iff (s : witnessDomain) :
    s ∈ conjLevelSet witnessTarget 0 ↔ s = negOneWitnessPt ∨ s = posOneWitnessPt := by
  rw [mem_conjLevelSet_iff]
  constructor
  · rintro ⟨_, ⟨i, hi⟩⟩
    match i with
    | 0 =>
      left
      refine witnessDomain_ext ?_
      rw [negOneWitnessPt_apply]
      simp only [witnessTarget, coordProj1D_apply] at hi
      linarith
    | 1 =>
      right
      refine witnessDomain_ext ?_
      rw [posOneWitnessPt_apply]
      simp only [witnessTarget, coordProj1D_apply] at hi
      linarith
  · rintro (rfl | rfl)
    · refine ⟨fun i ↦ ?_, ⟨0, ?_⟩⟩
      · match i with
        | 0 => simp [witnessTarget, coordProj1D_apply, negOneWitnessPt_apply]
        | 1 => simp [witnessTarget, coordProj1D_apply, negOneWitnessPt_apply]
      · simp [witnessTarget, coordProj1D_apply, negOneWitnessPt_apply]
    · refine ⟨fun i ↦ ?_, ⟨1, ?_⟩⟩
      · match i with
        | 0 => simp [witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
        | 1 => simp [witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
      · simp [witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]

/-- Both boundary segments $\partial^{\{0\}} \mathcal{F}_0 = \{-1\}$ and
$\partial^{\{1\}} \mathcal{F}_0 = \{+1\}$ of `witnessTarget` are non-empty. -/
theorem witnessTarget_boundarySegments_nonempty :
    negOneWitnessPt ∈ boundarySegment witnessTarget 0 ({0} : Finset (Fin 2)) ∧
      posOneWitnessPt ∈ boundarySegment witnessTarget 0 ({1} : Finset (Fin 2)) := by
  constructor
  · rw [mem_boundarySegment_iff (Finset.singleton_nonempty 0)]
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [Finset.mem_singleton.1 hi]
      simp [witnessTarget, coordProj1D_apply, negOneWitnessPt_apply]
    · match j with
      | 0 => exact (hj (Finset.mem_singleton_self 0)).elim
      | 1 => simp [witnessTarget, coordProj1D_apply, negOneWitnessPt_apply]
  · rw [mem_boundarySegment_iff (Finset.singleton_nonempty 1)]
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [Finset.mem_singleton.1 hi]
      simp [witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
    · match j with
      | 0 => simp [witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
      | 1 => exact (hj (Finset.mem_singleton_self 1)).elim

private lemma open_inter_isPathConnected_of_Ioo
    {a b : ℝ} (hab : a < b) (ha : -2 ≤ a) (hb : b ≤ 2) {A : Set witnessDomain}
    (hA : ∀ z : witnessDomain, z ∈ A ↔ a < (z : EuclideanSpace ℝ (Fin 1)) 0 ∧
      (z : EuclideanSpace ℝ (Fin 1)) 0 < b) :
    IsPathConnected A := by
  have h_img : clampWitness '' Ioo a b = A := by
    ext z
    simp only [mem_image, mem_Ioo, hA]
    constructor
    · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
      have hx : |x| ≤ 2 := abs_le.2 ⟨ha.trans hax.le, hxb.le.trans hb⟩
      rw [clampWitness_apply hx]
      exact ⟨hax, hxb⟩
    · rintro ⟨haz, hzb⟩
      set x := (z : EuclideanSpace ℝ (Fin 1)) 0
      have hx : |x| ≤ 2 := abs_le.2 ⟨ha.trans haz.le, hzb.le.trans hb⟩
      refine ⟨x, ⟨haz, hzb⟩, witnessDomain_ext ?_⟩
      exact clampWitness_apply hx
  rw [← h_img]
  exact ((convex_Ioo a b).isPathConnected (nonempty_Ioo.2 hab)).image continuous_clampWitness

/-- Assumption 2.2.3 (`ExcursionBoundaryRegularity`) on the stochastic Gaussian $M = 2$ model. -/
theorem witnessExcursionBoundaryRegularity :
    ExcursionBoundaryRegularity witnessDomain witnessTarget witnessScale witnessEst 0 where
  ball_inter_interior_nonempty s hs r hr := by
    have hsub_int := strictSuperLevel_subset_interior_conjExcursionSet
      witnessExcursionCLT.sigma_pos witnessExcursionContinuity.continuous_stdTarget
    rcases (mem_conjLevelSet_witnessTarget_iff s).1 hs with rfl | rfl
    · set δ := min (r / 2) 1
      have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
      have hδ1 : δ ≤ 1 := min_le_right _ _
      have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      have hx_abs : |-1 + δ| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      refine ⟨mkWitnessPt (-1 + δ) hx_abs, ⟨?_, hsub_int fun i ↦ ?_⟩⟩
      · rw [Metric.mem_ball, dist_witnessPt, mkWitnessPt_apply_zero, negOneWitnessPt_apply]
        have : -1 + δ - -1 = δ := by ring
        rw [this, abs_of_pos hδ]
        exact hδr
      · match i with
        | 0 => simp only [witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]; linarith
        | 1 => simp only [witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]; linarith
    · set δ := min (r / 2) 1
      have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
      have hδ1 : δ ≤ 1 := min_le_right _ _
      have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      have hx_abs : |1 - δ| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      refine ⟨mkWitnessPt (1 - δ) hx_abs, ⟨?_, hsub_int fun i ↦ ?_⟩⟩
      · rw [Metric.mem_ball, dist_witnessPt, mkWitnessPt_apply_zero, posOneWitnessPt_apply]
        have : 1 - δ - 1 = -δ := by ring
        rw [this, abs_neg, abs_of_pos hδ]
        exact hδr
      · match i with
        | 0 => simp only [witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]; linarith
        | 1 => simp only [witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]; linarith
  ball_inter_exteriorRegion_nonempty α hα s hs r hr := by
    have hs_lvl := boundarySegment_subset_conjLevelSet witnessTarget 0 α hs
    have hα_eq : α = activeIndices witnessTarget 0 s :=
      ((mem_boundarySegment_iff_activeIndices_eq hs_lvl).1 hs).symm
    rcases (mem_conjLevelSet_witnessTarget_iff s).1 hs_lvl with rfl | rfl
    · have hα0 : α = {0} := by
        rw [hα_eq]; ext i; match i with
        | 0 => simp [mem_activeIndices_iff, witnessTarget, coordProj1D_apply, negOneWitnessPt_apply]
        | 1 => simp [mem_activeIndices_iff, witnessTarget, coordProj1D_apply, negOneWitnessPt_apply]
      subst hα0
      set δ := min (r / 2) 1
      have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
      have hδ1 : δ ≤ 1 := min_le_right _ _
      have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      have hx_abs : |-1 - δ| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      refine ⟨mkWitnessPt (-1 - δ) hx_abs, ⟨?_, ?_⟩⟩
      · rw [Metric.mem_ball, dist_witnessPt, mkWitnessPt_apply_zero, negOneWitnessPt_apply]
        have : -1 - δ - -1 = -δ := by ring
        rw [this, abs_neg, abs_of_pos hδ]
        exact hδr
      · rw [mem_exteriorRegion_iff]
        refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · rw [Finset.mem_singleton.1 hi]
          simp only [witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]; linarith
        · match j with
          | 0 => exact (hj (Finset.mem_singleton_self 0)).elim
          | 1 =>
            refine mem_interior_excursionSet_of_gt witnessExcursionCLT.sigma_pos
              witnessExcursionContinuity.continuous_stdTarget ?_
            simp only [witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]; linarith
    · have hα1 : α = {1} := by
        rw [hα_eq]; ext i; match i with
        | 0 => simp [mem_activeIndices_iff, witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
        | 1 => simp [mem_activeIndices_iff, witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
      subst hα1
      set δ := min (r / 2) 1
      have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
      have hδ1 : δ ≤ 1 := min_le_right _ _
      have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      have hx_abs : |1 + δ| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      refine ⟨mkWitnessPt (1 + δ) hx_abs, ⟨?_, ?_⟩⟩
      · rw [Metric.mem_ball, dist_witnessPt, mkWitnessPt_apply_zero, posOneWitnessPt_apply]
        have : 1 + δ - 1 = δ := by ring
        rw [this, abs_of_pos hδ]
        exact hδr
      · rw [mem_exteriorRegion_iff]
        refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · rw [Finset.mem_singleton.1 hi]
          simp only [witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]; linarith
        · match j with
          | 0 =>
            refine mem_interior_excursionSet_of_gt witnessExcursionCLT.sigma_pos
              witnessExcursionContinuity.continuous_stdTarget ?_
            simp only [witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]; linarith
          | 1 => exact (hj (Finset.mem_singleton_self 1)).elim
  exists_c1_nhds := by
    refine ⟨Metric.ball 0 2, isOpen_ball, ?_, ball_subset_closedBall, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      rcases (mem_conjLevelSet_witnessTarget_iff s).1 hs with rfl | rfl
      · rw [mem_ball_zero_iff, norm_euclideanSpace_fin_one, negOneWitnessPt_apply]; norm_num
      · rw [mem_ball_zero_iff, norm_euclideanSpace_fin_one, posOneWitnessPt_apply]; norm_num
    · refine ⟨fun i x ↦ match i with | 0 => coordProj1D x + 1 | 1 => 1 - coordProj1D x, fun i ↦ ?_⟩
      match i with
      | 0 =>
        refine ⟨(coordProj1D.contDiff.add contDiff_const).contDiffOn,
          fun s _ ↦ by simp [stdField_def, witnessTarget, witnessScale], fun x _ ↦ ?_⟩
        rw [fderiv_coordProj1D_add 1 x]
        exact coordProj1D_ne_zero
      | 1 =>
        refine ⟨(contDiff_const.sub coordProj1D.contDiff).contDiffOn,
          fun s _ ↦ by simp [stdField_def, witnessTarget, witnessScale], fun x _ ↦ ?_⟩
        rw [fderiv_sub_coordProj1D 1 x]
        exact neg_ne_zero.2 coordProj1D_ne_zero
    · refine Eventually.of_forall fun n ω ↦ ⟨fun i x ↦ match i with
        | 0 => coordProj1D x + 1 + witnessRate n * (ω + witnessRate n)
        | 1 => 1 - coordProj1D x + witnessRate n * (ω + witnessRate n), fun i ↦ ?_⟩
      match i with
      | 0 =>
        refine ⟨((coordProj1D.contDiff.add contDiff_const).add contDiff_const).contDiffOn,
          fun s _ ↦ by simp [stdField_def, witnessEst, witnessTarget, witnessScale], fun x _ ↦ ?_⟩
        rw [fderiv_coordProj1D_add_add 1 _ x]
        exact coordProj1D_ne_zero
      | 1 =>
        refine ⟨((contDiff_const.sub coordProj1D.contDiff).add contDiff_const).contDiffOn,
          fun s _ ↦ by simp [stdField_def, witnessEst, witnessTarget, witnessScale], fun x _ ↦ ?_⟩
        rw [fderiv_sub_coordProj1D_add 1 _ x]
        exact neg_ne_zero.2 coordProj1D_ne_zero
  local_two_component_partition s hs α hα hs_fr := by
    have hsub_int := subset_interior_biInter_excursionSet
      witnessExcursionCLT.sigma_pos witnessExcursionContinuity.continuous_stdTarget α
    rcases (mem_conjLevelSet_witnessTarget_iff s).1 hs with rfl | rfl
    · have h0_mem : (0 : Fin 2) ∈ α := by
        by_contra h0
        have hgt : ∀ i ∈ α, (0 : ℝ) < witnessTarget i negOneWitnessPt := by
          intro i hi
          match i with
          | 0 => exact (h0 hi).elim
          | 1 => simp [witnessTarget, coordProj1D_apply, negOneWitnessPt_apply]
        exact hs_fr.2 (hsub_int hgt)
      refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
      have hball_lt1 (z : witnessDomain) (hz : z ∈ Metric.ball negOneWitnessPt r) :
          (z : EuclideanSpace ℝ (Fin 1)) 0 < 1 := by
        rw [Metric.mem_ball, dist_witnessPt, negOneWitnessPt_apply] at hz
        have := (abs_lt.1 hz).2
        linarith [hr.2]
      constructor
      · refine open_inter_isPathConnected_of_Ioo
          (a := -1) (b := -1 + r) (by linarith [hr.1]) (by norm_num) (by linarith [hr.2])
          fun z ↦ ?_
        simp only [mem_inter_iff, Metric.mem_ball, dist_witnessPt, negOneWitnessPt_apply]
        constructor
        · rintro ⟨hzb, hzi⟩
          have hz0 : -1 ≤ (z : EuclideanSpace ℝ (Fin 1)) 0 := by
            have := mem_iInter₂.1 (interior_subset hzi) 0 h0_mem
            simp only [mem_excursionSet_iff, witnessTarget, coordProj1D_apply] at this
            linarith
          have hne : (z : EuclideanSpace ℝ (Fin 1)) 0 ≠ -1 := by
            intro heq
            have hzeq : z = negOneWitnessPt :=
              witnessDomain_ext (by rw [negOneWitnessPt_apply]; exact heq)
            subst hzeq
            exact hs_fr.2 hzi
          exact ⟨lt_of_le_of_ne hz0 hne.symm, by linarith [(abs_lt.1 hzb).2]⟩
        · rintro ⟨hz1, hz2⟩
          have hzb : |(z : EuclideanSpace ℝ (Fin 1)) 0 - -1| < r :=
            abs_lt.2 ⟨by linarith [hr.1], by linarith⟩
          refine ⟨hzb, hsub_int fun i hi ↦ ?_⟩
          match i with
          | 0 => simp only [witnessTarget, coordProj1D_apply]; linarith
          | 1 =>
            have := hball_lt1 z (by
              rw [Metric.mem_ball, dist_witnessPt, negOneWitnessPt_apply]; exact hzb)
            simp only [witnessTarget, coordProj1D_apply]; linarith
      · refine open_inter_isPathConnected_of_Ioo
          (a := -1 - r) (b := -1) (by linarith [hr.1]) (by linarith [hr.2]) (by norm_num)
          fun z ↦ ?_
        simp only [Set.mem_sdiff, Metric.mem_ball, dist_witnessPt, negOneWitnessPt_apply,
          mem_iInter, mem_excursionSet_iff]
        constructor
        · rintro ⟨hzb, hnot⟩
          push Not at hnot
          obtain ⟨i, hi, hlt⟩ := hnot
          match i with
          | 0 =>
            simp only [witnessTarget, coordProj1D_apply] at hlt
            exact ⟨by linarith [(abs_lt.1 hzb).1], by linarith⟩
          | 1 =>
            have h1 := hball_lt1 z (by
              rw [Metric.mem_ball, dist_witnessPt, negOneWitnessPt_apply]; exact hzb)
            simp only [witnessTarget, coordProj1D_apply] at hlt
            linarith
        · rintro ⟨hz1, hz2⟩
          refine ⟨abs_lt.2 ⟨by linarith, by linarith [hr.1]⟩, fun hall ↦ ?_⟩
          have h0 := hall 0 h0_mem
          simp only [witnessTarget, coordProj1D_apply] at h0
          linarith
    · have h1_mem : (1 : Fin 2) ∈ α := by
        by_contra h1
        have hgt : ∀ i ∈ α, (0 : ℝ) < witnessTarget i posOneWitnessPt := by
          intro i hi
          match i with
          | 0 => simp [witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
          | 1 => exact (h1 hi).elim
        exact hs_fr.2 (hsub_int hgt)
      refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
      have hball_gt (z : witnessDomain) (hz : z ∈ Metric.ball posOneWitnessPt r) :
          -1 < (z : EuclideanSpace ℝ (Fin 1)) 0 := by
        rw [Metric.mem_ball, dist_witnessPt, posOneWitnessPt_apply] at hz
        have := (abs_lt.1 hz).1
        linarith [hr.2]
      constructor
      · refine open_inter_isPathConnected_of_Ioo
          (a := 1 - r) (b := 1) (by linarith [hr.1]) (by linarith [hr.2]) (by norm_num)
          fun z ↦ ?_
        simp only [mem_inter_iff, Metric.mem_ball, dist_witnessPt, posOneWitnessPt_apply]
        constructor
        · rintro ⟨hzb, hzi⟩
          have hz1 : (z : EuclideanSpace ℝ (Fin 1)) 0 ≤ 1 := by
            have := mem_iInter₂.1 (interior_subset hzi) 1 h1_mem
            simp only [mem_excursionSet_iff, witnessTarget, coordProj1D_apply] at this
            linarith
          have hne : (z : EuclideanSpace ℝ (Fin 1)) 0 ≠ 1 := by
            intro heq
            have hzeq : z = posOneWitnessPt :=
              witnessDomain_ext (by rw [posOneWitnessPt_apply]; exact heq)
            subst hzeq
            exact hs_fr.2 hzi
          exact ⟨by linarith [(abs_lt.1 hzb).1], lt_of_le_of_ne hz1 hne⟩
        · rintro ⟨hz1, hz2⟩
          have hzb : |(z : EuclideanSpace ℝ (Fin 1)) 0 - 1| < r :=
            abs_lt.2 ⟨by linarith, by linarith [hr.1]⟩
          refine ⟨hzb, hsub_int fun i hi ↦ ?_⟩
          match i with
          | 0 =>
            have := hball_gt z (by
              rw [Metric.mem_ball, dist_witnessPt, posOneWitnessPt_apply]; exact hzb)
            simp only [witnessTarget, coordProj1D_apply]; linarith
          | 1 => simp only [witnessTarget, coordProj1D_apply]; linarith
      · refine open_inter_isPathConnected_of_Ioo
          (a := 1) (b := 1 + r) (by linarith [hr.1]) (by norm_num) (by linarith [hr.2])
          fun z ↦ ?_
        simp only [Set.mem_sdiff, Metric.mem_ball, dist_witnessPt, posOneWitnessPt_apply,
          mem_iInter, mem_excursionSet_iff]
        constructor
        · rintro ⟨hzb, hnot⟩
          push Not at hnot
          obtain ⟨i, hi, hlt⟩ := hnot
          match i with
          | 0 =>
            have h0 := hball_gt z (by
              rw [Metric.mem_ball, dist_witnessPt, posOneWitnessPt_apply]; exact hzb)
            simp only [witnessTarget, coordProj1D_apply] at hlt
            linarith
          | 1 =>
            simp only [witnessTarget, coordProj1D_apply] at hlt
            exact ⟨by linarith, by linarith [(abs_lt.1 hzb).2]⟩
        · rintro ⟨hz1, hz2⟩
          refine ⟨abs_lt.2 ⟨by linarith [hr.1], by linarith⟩, fun hall ↦ ?_⟩
          have h1 := hall 1 h1_mem
          simp only [witnessTarget, coordProj1D_apply] at h1
          linarith

/-- Evaluating `boundaryMaxStat` on `witnessLimitField ω` gives $|\omega|$. -/
theorem boundaryMaxStat_witnessLimitField (ω : ℝ) :
    boundaryMaxStat witnessTarget 0 (witnessLimitField ω) = |ω| := by
  refine le_antisymm ?_ ?_
  · rw [boundaryMaxStat_le_iff witnessTarget 0 (witnessLimitField ω) (abs_nonneg ω)]
    intro α hα s _
    have hinf : α.inf' hα (fun i ↦ witnessLimitField ω s i) = ω := by
      simp [witnessLimitField, constField2]
    rw [minAbsOn_def, hinf]
  · have hle := (boundaryMaxStat_le_iff witnessTarget 0 (witnessLimitField ω)
      (boundaryMaxStat_nonneg witnessTarget 0 (witnessLimitField ω))).1 le_rfl
      ({0} : Finset (Fin 2)) (Finset.singleton_nonempty 0) negOneWitnessPt
      witnessTarget_boundarySegments_nonempty.1
    simpa [minAbsOn_def, witnessLimitField, constField2] using hle

/-- **Genuine Stochastic $M = 2$ Gaussian Non-Vacuity of Theorem 2.1.**
For every threshold $a > 0$, all hypotheses of Theorem 2.1 hold simultaneously on the Gaussian
two-ramp model on $S = [-2, 2] \subset \mathbb{R}^1$ with two non-empty boundary segments,
giving asymptotic coverage convergence to $\mathbb{P}[|\omega| \leq a] \in (0, 1)$. -/
theorem tendsto_prob_confRegion_inclusion_witness {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        lowerConfRegion (witnessEst n ω) witnessScale 0 (witnessRate n) a ⊆
          conjExcursionSet witnessTarget 0 ∧
        conjExcursionSet witnessTarget 0 ⊆
          upperConfRegion (witnessEst n ω) witnessScale 0 (witnessRate n) a})
      atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1) {ω' |
        boundaryMaxStat witnessTarget 0 (witnessLimitField ω') ≤ a})) ∧
    0 < (ProbabilityTheory.gaussianReal 0 1) {ω' |
        boundaryMaxStat witnessTarget 0 (witnessLimitField ω') ≤ a} ∧
    (ProbabilityTheory.gaussianReal 0 1) {ω' |
        boundaryMaxStat witnessTarget 0 (witnessLimitField ω') ≤ a} < 1 := by
  have hconv : Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        lowerConfRegion (witnessEst n ω) witnessScale 0 (witnessRate n) a ⊆
          conjExcursionSet witnessTarget 0 ∧
        conjExcursionSet witnessTarget 0 ⊆
          upperConfRegion (witnessEst n ω) witnessScale 0 (witnessRate n) a})
      atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1) {ω' |
        boundaryMaxStat witnessTarget 0 (witnessLimitField ω') ≤ a})) := by
    refine tendsto_prob_confRegion_inclusion witnessExcursionCLT witnessExcursionContinuity
      witnessExcursionBoundaryRegularity ha.le ?_
    simp_rw [boundaryMaxStat_witnessLimitField]
    exact gaussianReal_abs_eq_zero a
  refine ⟨hconv, ?_⟩
  simp_rw [boundaryMaxStat_witnessLimitField]
  exact gaussianReal_abs_le_mem_Ioo ha

/-! ### Example 2.1 / Corollary 2.1 stochastic instantiation ($\delta = (1, -1)$) -/

private lemma mem_conjLevelSet_ex21_iff (s : witnessDomain) :
    s ∈ conjLevelSet (signedField witnessTarget 0 ex21Sign) 0 ↔ s = posOneWitnessPt := by
  rw [mem_conjLevelSet_iff]
  constructor
  · rintro ⟨hge, ⟨i, hi⟩⟩
    have h1_ge := hge 1
    simp only [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
      mul_zero, zero_sub, witnessTarget, coordProj1D_apply] at h1_ge
    match i with
    | 0 =>
      simp only [signedField_one witnessTarget 0 ex21Sign (i := 0) (by decide),
        witnessTarget, coordProj1D_apply] at hi
      linarith
    | 1 =>
      simp only [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
        mul_zero, zero_sub, witnessTarget, coordProj1D_apply] at hi
      exact witnessDomain_ext (by rw [posOneWitnessPt_apply]; linarith)
  · rintro rfl
    refine ⟨fun i ↦ ?_, ⟨1, ?_⟩⟩
    · match i with
      | 0 =>
        simp [signedField_one witnessTarget 0 ex21Sign (i := 0) (by decide),
          witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
      | 1 =>
        simp [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
          witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
    · simp [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
        witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]

/-- Assumption 2.2.3 (`ExcursionBoundaryRegularity`) for the Example 2.1 reflected field
$\tilde{\mu} = \mathrm{signedField}(\mu, 0, (1, -1))$. -/
theorem witnessExcursionBoundaryRegularity_ex21 :
    ExcursionBoundaryRegularity witnessDomain
      (signedField witnessTarget 0 ex21Sign) witnessScale
      (fun n ω ↦ signedField (witnessEst n ω) 0 ex21Sign) 0 where
  ball_inter_interior_nonempty s hs r hr := by
    rw [mem_conjLevelSet_ex21_iff] at hs
    subst hs
    have hsub_int := strictSuperLevel_subset_interior_conjExcursionSet
      witnessExcursionCLT.sigma_pos
      (witnessExcursionContinuity.signed ex21Sign).continuous_stdTarget
    set δ := min (r / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hx_abs : |1 + δ| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨mkWitnessPt (1 + δ) hx_abs, ⟨?_, hsub_int fun i ↦ ?_⟩⟩
    · rw [Metric.mem_ball, dist_witnessPt, mkWitnessPt_apply_zero, posOneWitnessPt_apply]
      have : 1 + δ - 1 = δ := by ring
      rw [this, abs_of_pos hδ]
      exact hδr
    · match i with
      | 0 =>
        simp only [signedField_one witnessTarget 0 ex21Sign (i := 0) (by decide),
          witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]
        linarith
      | 1 =>
        simp only [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
          mul_zero, zero_sub, witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]
        linarith
  ball_inter_exteriorRegion_nonempty α hα s hs r hr := by
    have hs_lvl := boundarySegment_subset_conjLevelSet
      (signedField witnessTarget 0 ex21Sign) 0 α hs
    have hα_eq : α = activeIndices (signedField witnessTarget 0 ex21Sign) 0 s :=
      ((mem_boundarySegment_iff_activeIndices_eq hs_lvl).1 hs).symm
    rw [mem_conjLevelSet_ex21_iff] at hs_lvl
    subst hs_lvl
    have hα1 : α = {1} := by
      rw [hα_eq]; ext i
      match i with
      | 0 =>
        simp [mem_activeIndices_iff,
          signedField_one witnessTarget 0 ex21Sign (i := 0) (by decide),
          witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
      | 1 =>
        simp [mem_activeIndices_iff,
          signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
          witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
    subst hα1
    set δ := min (r / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hx_abs : |1 - δ| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨mkWitnessPt (1 - δ) hx_abs, ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_witnessPt, mkWitnessPt_apply_zero, posOneWitnessPt_apply]
      have : 1 - δ - 1 = -δ := by ring
      rw [this, abs_neg, abs_of_pos hδ]
      exact hδr
    · rw [mem_exteriorRegion_iff]
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · rw [Finset.mem_singleton.1 hi]
        simp only [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
          mul_zero, zero_sub, witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]
        linarith
      · match j with
        | 0 =>
          refine mem_interior_excursionSet_of_gt witnessExcursionCLT.sigma_pos
            (witnessExcursionContinuity.signed ex21Sign).continuous_stdTarget ?_
          simp only [signedField_one witnessTarget 0 ex21Sign (i := 0) (by decide),
            witnessTarget, coordProj1D_apply, mkWitnessPt_apply_zero]
          linarith
        | 1 => exact (hj (Finset.mem_singleton_self 1)).elim
  exists_c1_nhds := by
    refine ⟨Metric.ball 0 2, isOpen_ball, ?_, ball_subset_closedBall, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      rw [mem_conjLevelSet_ex21_iff] at hs; subst hs
      rw [mem_ball_zero_iff, norm_euclideanSpace_fin_one, posOneWitnessPt_apply]; norm_num
    · refine ⟨fun i x ↦ match i with | 0 => coordProj1D x + 1 | 1 => coordProj1D x - 1, fun i ↦ ?_⟩
      match i with
      | 0 =>
        refine ⟨(coordProj1D.contDiff.add contDiff_const).contDiffOn, fun s _ ↦ ?_, fun x _ ↦ ?_⟩
        · simp [stdField_def, signedField_one witnessTarget 0 ex21Sign (i := 0) (by decide),
            witnessTarget, witnessScale]
        · rw [fderiv_coordProj1D_add]; exact coordProj1D_ne_zero
      | 1 =>
        refine ⟨(coordProj1D.contDiff.sub contDiff_const).contDiffOn, fun s _ ↦ ?_, fun x _ ↦ ?_⟩
        · simp only [stdField_def,
            signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
            witnessTarget, witnessScale, sub_zero, div_one, mul_zero, zero_sub]
          ring
        · rw [fderiv_coordProj1D_sub]; exact coordProj1D_ne_zero
    · refine Eventually.of_forall fun n ω ↦ ⟨fun i x ↦ match i with
        | 0 => coordProj1D x + 1 + witnessRate n * (ω + witnessRate n)
        | 1 => coordProj1D x - 1 - witnessRate n * (ω + witnessRate n), fun i ↦ ?_⟩
      match i with
      | 0 =>
        refine ⟨((coordProj1D.contDiff.add contDiff_const).add contDiff_const).contDiffOn,
          fun s _ ↦ ?_, fun x _ ↦ ?_⟩
        · simp [stdField_def, signedField_one (witnessEst n ω) 0 ex21Sign (i := 0) (by decide),
            witnessEst, witnessTarget, witnessScale]
        · rw [fderiv_coordProj1D_add_add]; exact coordProj1D_ne_zero
      | 1 =>
        refine ⟨((coordProj1D.contDiff.sub contDiff_const).sub contDiff_const).contDiffOn,
          fun s _ ↦ ?_, fun x _ ↦ ?_⟩
        · simp only [stdField_def,
            signedField_neg_one (witnessEst n ω) 0 ex21Sign (i := 1) (by decide),
            witnessEst, witnessTarget, witnessScale, sub_zero, div_one, mul_zero, zero_sub]
          ring
        · rw [fderiv_coordProj1D_sub_sub]; exact coordProj1D_ne_zero
  local_two_component_partition s hs α hα hs_fr := by
    rw [mem_conjLevelSet_ex21_iff] at hs
    subst hs
    have hsub_int := subset_interior_biInter_excursionSet
      witnessExcursionCLT.sigma_pos
      (witnessExcursionContinuity.signed ex21Sign).continuous_stdTarget α
    have h1_mem : (1 : Fin 2) ∈ α := by
      by_contra h1
      have hgt : ∀ i ∈ α, (0 : ℝ) < signedField witnessTarget 0 ex21Sign i posOneWitnessPt := by
        intro i hi
        match i with
        | 0 =>
          simp [signedField_one witnessTarget 0 ex21Sign (i := 0) (by decide),
            witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
        | 1 => exact (h1 hi).elim
      exact hs_fr.2 (hsub_int hgt)
    refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
    have hball_gt (z : witnessDomain) (hz : z ∈ Metric.ball posOneWitnessPt r) :
        -1 < (z : EuclideanSpace ℝ (Fin 1)) 0 := by
      rw [Metric.mem_ball, dist_witnessPt, posOneWitnessPt_apply] at hz
      linarith [(abs_lt.1 hz).1, hr.2]
    constructor
    · refine open_inter_isPathConnected_of_Ioo
        (a := 1) (b := 1 + r) (by linarith [hr.1]) (by norm_num) (by linarith [hr.2]) fun z ↦ ?_
      simp only [mem_inter_iff, Metric.mem_ball, dist_witnessPt, posOneWitnessPt_apply]
      constructor
      · rintro ⟨hzb, hzi⟩
        have hz1 : 1 ≤ (z : EuclideanSpace ℝ (Fin 1)) 0 := by
          have := mem_iInter₂.1 (interior_subset hzi) 1 h1_mem
          simp only [mem_excursionSet_iff,
            signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
            mul_zero, zero_sub, witnessTarget, coordProj1D_apply] at this
          linarith
        have hne : (z : EuclideanSpace ℝ (Fin 1)) 0 ≠ 1 := by
          intro heq
          have hzeq : z = posOneWitnessPt :=
            witnessDomain_ext (by rw [posOneWitnessPt_apply]; exact heq)
          subst hzeq
          exact hs_fr.2 hzi
        exact ⟨lt_of_le_of_ne hz1 hne.symm, by linarith [(abs_lt.1 hzb).2]⟩
      · rintro ⟨hz1, hz2⟩
        have hzb : |(z : EuclideanSpace ℝ (Fin 1)) 0 - 1| < r :=
          abs_lt.2 ⟨by linarith [hr.1], by linarith⟩
        refine ⟨hzb, hsub_int fun i hi ↦ ?_⟩
        match i with
        | 0 =>
          have := hball_gt z (by
            rw [Metric.mem_ball, dist_witnessPt, posOneWitnessPt_apply]; exact hzb)
          simp only [signedField_one witnessTarget 0 ex21Sign (i := 0) (by decide),
            witnessTarget, coordProj1D_apply]
          linarith
        | 1 =>
          simp only [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
            mul_zero, zero_sub, witnessTarget, coordProj1D_apply]
          linarith
    · refine open_inter_isPathConnected_of_Ioo
        (a := 1 - r) (b := 1) (by linarith [hr.1]) (by linarith [hr.2]) (by norm_num) fun z ↦ ?_
      simp only [Set.mem_sdiff, Metric.mem_ball, dist_witnessPt, posOneWitnessPt_apply,
        mem_iInter, mem_excursionSet_iff]
      constructor
      · rintro ⟨hzb, hnot⟩
        push Not at hnot
        obtain ⟨i, hi, hlt⟩ := hnot
        match i with
        | 0 =>
          have h0 := hball_gt z (by
            rw [Metric.mem_ball, dist_witnessPt, posOneWitnessPt_apply]; exact hzb)
          simp only [signedField_one witnessTarget 0 ex21Sign (i := 0) (by decide),
            witnessTarget, coordProj1D_apply] at hlt
          linarith
        | 1 =>
          simp only [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
            mul_zero, zero_sub, witnessTarget, coordProj1D_apply] at hlt
          exact ⟨by linarith [(abs_lt.1 hzb).1], by linarith⟩
      · rintro ⟨hz1, hz2⟩
        refine ⟨abs_lt.2 ⟨by linarith, by linarith [hr.1]⟩, fun hall ↦ ?_⟩
        have h1 := hall 1 h1_mem
        simp only [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
          mul_zero, zero_sub, witnessTarget, coordProj1D_apply] at h1
        linarith

/-- Evaluating `signedBoundaryMaxStat` on `witnessLimitField ω` with $\delta = (1, -1)$ gives
$|\omega|$. -/
theorem signedBoundaryMaxStat_witnessLimitField_ex21 (ω : ℝ) :
    signedBoundaryMaxStat witnessTarget 0 ex21Sign (witnessLimitField ω) = |ω| := by
  rw [signedBoundaryMaxStat_def]
  have hseg : posOneWitnessPt ∈
      boundarySegment (signedField witnessTarget 0 ex21Sign) 0 ({1} : Finset (Fin 2)) := by
    rw [mem_boundarySegment_iff (Finset.singleton_nonempty 1)]
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [Finset.mem_singleton.1 hi]
      simp [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
        witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
    · match j with
      | 0 =>
        simp [signedField_one witnessTarget 0 ex21Sign (i := 0) (by decide),
          witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
      | 1 => exact (hj (Finset.mem_singleton_self 1)).elim
  refine le_antisymm ?_ ?_
  · rw [boundaryMaxStat_le_iff _ 0 _ (abs_nonneg ω)]
    intro α hα s _
    rw [minAbsOn_def, abs_le]
    have hpoint (i : Fin 2) : -|ω| ≤ signedCtsField ex21Sign (witnessLimitField ω) s i ∧
        signedCtsField ex21Sign (witnessLimitField ω) s i ≤ |ω| := by
      match i with
      | 0 =>
        simp only [signedCtsField_apply, ex21Sign, Matrix.cons_val_zero, Int.cast_one, one_mul,
          witnessLimitField, constField2, ContinuousMap.const_apply]
        exact ⟨neg_abs_le ω, le_abs_self ω⟩
      | 1 =>
        simp only [signedCtsField_apply, ex21Sign, Matrix.cons_val_one, Matrix.cons_val_zero,
          Int.cast_neg, Int.cast_one, neg_one_mul, witnessLimitField, constField2,
          ContinuousMap.const_apply]
        exact ⟨by linarith [le_abs_self ω], by linarith [neg_abs_le ω]⟩
    refine ⟨(Finset.le_inf'_iff _ _).2 fun i _ ↦ (hpoint i).1, ?_⟩
    obtain ⟨i₀, hi₀⟩ := hα
    exact (Finset.inf'_le _ hi₀).trans (hpoint i₀).2
  · have hle := (boundaryMaxStat_le_iff (signedField witnessTarget 0 ex21Sign) 0
      (signedCtsField ex21Sign (witnessLimitField ω))
      (boundaryMaxStat_nonneg _ 0 _)).1 le_rfl
      ({1} : Finset (Fin 2)) (Finset.singleton_nonempty 1) posOneWitnessPt hseg
    simpa [minAbsOn_def, signedCtsField_apply, ex21Sign, witnessLimitField, constField2,
      abs_neg] using hle

/-- **Genuine Stochastic $M = 2$ Gaussian Non-Vacuity of Corollary 2.1 (Example 2.1).**
For every threshold $a > 0$, all hypotheses of Corollary 2.1 hold simultaneously with
$\delta = (1, -1)$ on the Gaussian two-ramp model, giving asymptotic coverage convergence to
$\mathbb{P}[|\omega| \leq a] \in (0, 1)$. -/
theorem tendsto_prob_signedConfRegion_inclusion_witness {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        signedLowerConfRegion (witnessEst n ω) witnessScale 0 (witnessRate n) a ex21Sign ⊆
          signedConjExcursionSet witnessTarget 0 ex21Sign ∧
        signedConjExcursionSet witnessTarget 0 ex21Sign ⊆
          signedUpperConfRegion (witnessEst n ω) witnessScale 0 (witnessRate n) a ex21Sign})
      atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1) {ω' |
        signedBoundaryMaxStat witnessTarget 0 ex21Sign (witnessLimitField ω') ≤ a})) ∧
    0 < (ProbabilityTheory.gaussianReal 0 1) {ω' |
        signedBoundaryMaxStat witnessTarget 0 ex21Sign (witnessLimitField ω') ≤ a} ∧
    (ProbabilityTheory.gaussianReal 0 1) {ω' |
        signedBoundaryMaxStat witnessTarget 0 ex21Sign (witnessLimitField ω') ≤ a} < 1 := by
  have hconv : Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        signedLowerConfRegion (witnessEst n ω) witnessScale 0 (witnessRate n) a ex21Sign ⊆
          signedConjExcursionSet witnessTarget 0 ex21Sign ∧
        signedConjExcursionSet witnessTarget 0 ex21Sign ⊆
          signedUpperConfRegion (witnessEst n ω) witnessScale 0 (witnessRate n) a ex21Sign})
      atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1) {ω' |
        signedBoundaryMaxStat witnessTarget 0 ex21Sign (witnessLimitField ω') ≤ a})) := by
    refine tendsto_prob_signedConfRegion_inclusion witnessExcursionCLT witnessExcursionContinuity
      ex21Sign_dichotomy witnessExcursionBoundaryRegularity_ex21 ha.le ?_
    simp_rw [signedBoundaryMaxStat_witnessLimitField_ex21]
    exact gaussianReal_abs_eq_zero a
  refine ⟨hconv, ?_⟩
  simp_rw [signedBoundaryMaxStat_witnessLimitField_ex21]
  exact gaussianReal_abs_le_mem_Ioo ha

/-! ### Example 2.2 / Corollary 2.2 stochastic instantiation ($\delta = (1, 1)$) -/

/-- The reflected two-ramp target $\mu_{\mathrm{disj}}^i = -\mu^i$ for Example 2.2, whose
primary disjunction $\mathcal{G}_0((1, 1)) = \mathcal{A}_0^0 \cup \mathcal{A}_0^1 =
[-2, -1] \cup [1, 2]$ satisfies $(\mathcal{F}_0((-1, -1)))^{-1} = \mathcal{G}_0((1, 1))$. -/
noncomputable def witnessDisjTarget : Fin 2 → witnessDomain → ℝ :=
  signedField witnessTarget 0 negEx22Sign

/-- Stochastic estimator sequence for Example 2.2. -/
noncomputable def witnessDisjEst (n : ℕ) (ω : ℝ) : Fin 2 → witnessDomain → ℝ :=
  signedField (witnessEst n ω) 0 negEx22Sign

/-- Error field sequence for Example 2.2. -/
noncomputable def witnessDisjErrorField (n : ℕ) (ω : ℝ) : C(witnessDomain, Fin 2 → ℝ) :=
  signedCtsField negEx22Sign (witnessErrorField n ω)

/-- Limiting Gaussian field for Example 2.2. -/
noncomputable def witnessDisjLimitField (ω : ℝ) : C(witnessDomain, Fin 2 → ℝ) :=
  signedCtsField negEx22Sign (witnessLimitField ω)

private lemma neg_ex22Sign_eq : -ex22Sign = negEx22Sign := by
  ext i
  match i with
  | 0 => decide
  | 1 => decide

private lemma signedField_neg_involution (μ : Fin 2 → witnessDomain → ℝ) :
    signedField (signedField μ 0 negEx22Sign) 0 (-ex22Sign) = μ := by
  ext i s
  rw [neg_ex22Sign_eq]
  match i with
  | 0 => simp [signedField_neg_one _ 0 negEx22Sign (i := 0) (by decide)]
  | 1 => simp [signedField_neg_one _ 0 negEx22Sign (i := 1) (by decide)]

/-- Assumption 2.2.3 (`ExcursionBoundaryRegularity`) for the Example 2.2 reflected system. -/
theorem witnessExcursionBoundaryRegularity_ex22 :
    ExcursionBoundaryRegularity witnessDomain
      (signedField witnessDisjTarget 0 (-ex22Sign)) witnessScale
      (fun n ω ↦ signedField (witnessDisjEst n ω) 0 (-ex22Sign)) 0 := by
  have h1 : signedField witnessDisjTarget 0 (-ex22Sign) = witnessTarget :=
    signedField_neg_involution witnessTarget
  have h2 : (fun n ω ↦ signedField (witnessDisjEst n ω) 0 (-ex22Sign)) = witnessEst := by
    ext n ω i s
    exact congrFun (congrFun (signedField_neg_involution (witnessEst n ω)) i) s
  rw [h1, h2]
  exact witnessExcursionBoundaryRegularity

/-- Evaluating `disjBoundaryMaxStat` on `witnessDisjLimitField ω` gives $|\omega|$. -/
theorem disjBoundaryMaxStat_witnessDisjLimitField (ω : ℝ) :
    disjBoundaryMaxStat witnessDisjTarget 0 ex22Sign (witnessDisjLimitField ω) = |ω| := by
  have hclt := witnessExcursionCLT.signed 0 negEx22Sign
  have hcont := witnessExcursionContinuity.signed negEx22Sign
  have heq := disjBoundaryMaxStat_eq_signedBoundaryMaxStat_neg ex22Sign_dichotomy hclt.sigma_pos
    hcont witnessExcursionBoundaryRegularity_ex22 (witnessDisjLimitField ω)
  rw [witnessDisjTarget, heq, signedBoundaryMaxStat_def, signedField_neg_involution]
  have hf : signedCtsField (-ex22Sign) (witnessDisjLimitField ω) = witnessLimitField ω := by
    ext s i
    rw [neg_ex22Sign_eq, witnessDisjLimitField, signedCtsField_apply, signedCtsField_apply]
    match i with
    | 0 => simp [negEx22Sign]
    | 1 => simp [negEx22Sign]
  rw [hf]
  exact boundaryMaxStat_witnessLimitField ω

/-- **Genuine Stochastic $M = 2$ Gaussian Non-Vacuity of Corollary 2.2 (Example 2.2).**
For every threshold $a > 0$, all hypotheses of Corollary 2.2 hold simultaneously for the primary
disjunction $\mathcal{G}_0((1, 1)) = \mathcal{A}_0^0 \cup \mathcal{A}_0^1$ on the Gaussian
two-ramp model, giving asymptotic coverage convergence to
$\mathbb{P}[|\omega| \leq a] \in (0, 1)$. -/
theorem tendsto_prob_disjConfRegion_inclusion_witness {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        disjLowerConfRegion (witnessDisjEst n ω) witnessScale 0 (witnessRate n) a ex22Sign ⊆
          signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ∧
        signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ⊆
          disjUpperConfRegion (witnessDisjEst n ω) witnessScale 0 (witnessRate n) a ex22Sign})
      atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1) {ω' |
        disjBoundaryMaxStat witnessDisjTarget 0 ex22Sign (witnessDisjLimitField ω') ≤ a})) ∧
    0 < (ProbabilityTheory.gaussianReal 0 1) {ω' |
        disjBoundaryMaxStat witnessDisjTarget 0 ex22Sign (witnessDisjLimitField ω') ≤ a} ∧
    (ProbabilityTheory.gaussianReal 0 1) {ω' |
        disjBoundaryMaxStat witnessDisjTarget 0 ex22Sign (witnessDisjLimitField ω') ≤ a} < 1 := by
  have hclt := witnessExcursionCLT.signed 0 negEx22Sign
  have hcont := witnessExcursionContinuity.signed negEx22Sign
  have hconv : Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        disjLowerConfRegion (witnessDisjEst n ω) witnessScale 0 (witnessRate n) a ex22Sign ⊆
          signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ∧
        signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ⊆
          disjUpperConfRegion (witnessDisjEst n ω) witnessScale 0 (witnessRate n) a ex22Sign})
      atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1) {ω' |
        disjBoundaryMaxStat witnessDisjTarget 0 ex22Sign (witnessDisjLimitField ω') ≤ a})) := by
    refine tendsto_prob_disjConfRegion_inclusion hclt hcont ex22Sign_dichotomy
      witnessExcursionBoundaryRegularity_ex22 ha.le ?_
    simp_rw [disjBoundaryMaxStat_witnessDisjLimitField]
    exact gaussianReal_abs_eq_zero a
  refine ⟨hconv, ?_⟩
  simp_rw [disjBoundaryMaxStat_witnessDisjLimitField]
  exact gaussianReal_abs_le_mem_Ioo ha

/-! ### Full standing-hypothesis disproofs of literal Corollary 2.1 (line 250) and 2.2 (line 273) -/

private lemma tendsto_gaussianReal_Iio_neg_two_mul :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.gaussianReal 0 1 (Iio (-(2 * (n : ℝ)))))
      atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ ↦ Iio (-(2 * (n : ℝ)))) := fun m n hmn x hx ↦ by
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
    exact lt_of_lt_of_le hx (by linarith)
  have hempty : (⋂ n : ℕ, Iio (-(2 * (n : ℝ)))) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iio, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x / 2)
    exact ⟨n, by linarith⟩
  have ht := MeasureTheory.tendsto_measure_iInter_atTop
    (μ := ProbabilityTheory.gaussianReal 0 1)
    (fun n : ℕ ↦ (measurableSet_Iio : MeasurableSet (Iio (-(2 * (n : ℝ))))).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rwa [hempty, measure_empty] at ht

private lemma tendsto_gaussianReal_Iic_neg :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.gaussianReal 0 1 (Iic (-(n : ℝ))))
      atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ ↦ Iic (-(n : ℝ))) := fun m n hmn x hx ↦ by
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
    have hx' : x ≤ -(n : ℝ) := hx
    change x ≤ -(m : ℝ)
    linarith
  have hempty : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by linarith⟩
  have ht := MeasureTheory.tendsto_measure_iInter_atTop
    (μ := ProbabilityTheory.gaussianReal 0 1)
    (fun n : ℕ ↦ (measurableSet_Iic : MeasurableSet (Iic (-(n : ℝ)))).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rwa [hempty, measure_empty] at ht

/-- **Standing-Hypothesis Disproof of Literal Corollary 2.1 (line 250 of `JASA-template.tex`).**
On the stochastic $M = 2$ Gaussian witness satisfying ALL hypotheses of Corollary 2.1
(`witnessExcursionCLT`, `witnessExcursionContinuity`, `witnessExcursionBoundaryRegularity_ex21`,
$a = 1 \geq 0$, $\mathbb{P}[H_\delta = 1] = 0$) with $\delta = (1, -1)$ and
$0 < \mathbb{P}[H_\delta \leq 1] < 1$, the inclusion probability of the literal printed sets
(`literalCorr1Lower`, `literalCorr1Upper`) converges to $0$ rather than
$\mathbb{P}[H_\delta \leq 1]$. -/
theorem literalCorr1_asymptotic_failure :
    Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        literalCorr1Lower (witnessEst n ω) witnessScale 0 (witnessRate n) 1 ex21Sign ⊆
          signedConjExcursionSet witnessTarget 0 ex21Sign ∧
        signedConjExcursionSet witnessTarget 0 ex21Sign ⊆
          literalCorr1Upper (witnessEst n ω) witnessScale 0 (witnessRate n) 1 ex21Sign})
      atTop (𝓝 0) ∧
    ¬ Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        literalCorr1Lower (witnessEst n ω) witnessScale 0 (witnessRate n) 1 ex21Sign ⊆
          signedConjExcursionSet witnessTarget 0 ex21Sign ∧
        signedConjExcursionSet witnessTarget 0 ex21Sign ⊆
          literalCorr1Upper (witnessEst n ω) witnessScale 0 (witnessRate n) 1 ex21Sign})
      atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1) {ω' |
        signedBoundaryMaxStat witnessTarget 0 ex21Sign (witnessLimitField ω') ≤ 1})) := by
  have hF_eq : signedConjExcursionSet witnessTarget 0 ex21Sign =
      conjExcursionSet (signedField witnessTarget 0 ex21Sign) 0 :=
    signedConjExcursionSet_eq_conjExcursionSet_signedField_of_regularity
      ex21Sign_dichotomy witnessExcursionCLT.sigma_pos witnessExcursionContinuity
      witnessExcursionBoundaryRegularity_ex21
  have hsub (n : ℕ) (hn : 1 ≤ n) :
      {ω : ℝ |
        literalCorr1Lower (witnessEst n ω) witnessScale 0 (witnessRate n) 1 ex21Sign ⊆
          signedConjExcursionSet witnessTarget 0 ex21Sign ∧
        signedConjExcursionSet witnessTarget 0 ex21Sign ⊆
          literalCorr1Upper (witnessEst n ω) witnessScale 0 (witnessRate n) 1 ex21Sign} ⊆
      Iio (-(2 * (n : ℝ))) := by
    intro ω ⟨h_low, h_up⟩
    rw [mem_Iio]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv : (witnessRate n)⁻¹ = (n : ℝ) + 1 := by simp [witnessRate]
    -- Step 1: from `posOneWitnessPt ∈ literalCorr1Upper`, deduce `ω ≤ -1`.
    have hpos_in_F : posOneWitnessPt ∈ signedConjExcursionSet witnessTarget 0 ex21Sign := by
      rw [hF_eq, mem_conjExcursionSet_iff]
      intro i
      match i with
      | 0 =>
        simp [signedField_one witnessTarget 0 ex21Sign (i := 0) (by decide),
          witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
      | 1 =>
        simp [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
          witnessTarget, coordProj1D_apply, posOneWitnessPt_apply]
    have hpos_up : posOneWitnessPt ∈
        closure {s : witnessDomain |
          -1 ≤ (witnessRate n)⁻¹ * stdField (witnessEst n ω) witnessScale 0 1 s}ᶜ := by
      have hpos_up' := h_up hpos_in_F
      rw [literalCorr1Upper_def] at hpos_up'
      have h1 := mem_iInter.1 hpos_up' 1
      have hsign : ex21Sign 1 = -1 := by decide
      rwa [hsign, signedSet_neg_one] at h1
    have hcont_std1 : Continuous (stdField (witnessEst n ω) witnessScale 0 1) := by
      have heq : stdField (witnessEst n ω) witnessScale 0 1 =
          fun z : witnessDomain ↦ 1 - coordProj1D z + witnessRate n * (ω + witnessRate n) := by
        ext z; simp [stdField_def, witnessEst, witnessTarget, witnessScale]
      rw [heq]
      exact (continuous_const.sub (coordProj1D.continuous.comp continuous_subtype_val)).add
        continuous_const
    have hclosed_up : IsClosed {z : witnessDomain |
        (witnessRate n)⁻¹ * stdField (witnessEst n ω) witnessScale 0 1 z ≤ -1} :=
      isClosed_le (continuous_const.mul hcont_std1) continuous_const
    have hsub_up : {z : witnessDomain |
        -1 ≤ (witnessRate n)⁻¹ * stdField (witnessEst n ω) witnessScale 0 1 z}ᶜ ⊆
        {z : witnessDomain |
          (witnessRate n)⁻¹ * stdField (witnessEst n ω) witnessScale 0 1 z ≤ -1} := by
      intro z hz
      simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      exact hz.le
    have hle_neg1 : (witnessRate n)⁻¹ *
        stdField (witnessEst n ω) witnessScale 0 1 posOneWitnessPt ≤ -1 :=
      (hclosed_up.closure_subset_iff.2 hsub_up) hpos_up
    have hω_le : ω ≤ -1 := by
      simp only [stdField_def, witnessEst, witnessTarget, witnessScale, coordProj1D_apply,
        posOneWitnessPt_apply, sub_self, zero_add, sub_zero, div_one, hinv] at hle_neg1
      have hcancel : ((n : ℝ) + 1) * (witnessRate n * (ω + witnessRate n)) =
          ω + witnessRate n := by
        dsimp [witnessRate]; field_simp
      rw [hcancel] at hle_neg1
      have hrpos : 0 < witnessRate n := by dsimp [witnessRate]; positivity
      linarith
    -- Step 2: test `s_n = 1 - (n + 1)⁻¹ ∉ F` against `literalCorr1Lower ⊆ F`.
    by_contra hω_ge
    push Not at hω_ge
    set x : ℝ := 1 - ((n : ℝ) + 1)⁻¹
    have hx_abs : |x| ≤ 2 := by
      have h0 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ hn_pos]; linarith
      exact abs_le.2 ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    let s : witnessDomain := mkWitnessPt x hx_abs
    have hs_apply : (s : EuclideanSpace ℝ (Fin 1)) 0 = x := mkWitnessPt_apply_zero x hx_abs
    have hs_in_low : s ∈ literalCorr1Lower (witnessEst n ω) witnessScale 0 (witnessRate n) 1
        ex21Sign := by
      rw [literalCorr1Lower_def]
      refine mem_iInter.2 fun i ↦ ?_
      match i with
      | 0 =>
        have hsign : ex21Sign 0 = 1 := by decide
        rw [hsign, signedSet_one, Set.mem_ofPred_eq, stdField_def, witnessEst, witnessTarget,
          witnessScale, coordProj1D_apply, hs_apply, sub_zero, div_one, hinv]
        have hval : ((n : ℝ) + 1) * (x + 1 + witnessRate n * (ω + witnessRate n)) =
            2 * (n : ℝ) + 1 + ω + witnessRate n := by
          dsimp [x, witnessRate]; field_simp; ring
        rw [hval]
        have hrpos : 0 < witnessRate n := by dsimp [witnessRate]; positivity
        linarith
      | 1 =>
        have hsign : ex21Sign 1 = -1 := by decide
        rw [hsign, signedSet_neg_one]
        refine subset_closure ?_
        simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le, stdField_def, witnessEst,
          witnessTarget, witnessScale, coordProj1D_apply, hs_apply, sub_zero, div_one, hinv]
        have hval : ((n : ℝ) + 1) * (1 - x + witnessRate n * (ω + witnessRate n)) =
            1 + ω + witnessRate n := by
          dsimp [x, witnessRate]; field_simp; ring
        rw [hval]
        have hrlt : witnessRate n < 1 := by
          dsimp [witnessRate]
          rw [inv_lt_one₀ hn_pos]
          have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
          linarith
        linarith
    have hs_in_F := h_low hs_in_low
    rw [hF_eq, mem_conjExcursionSet_iff] at hs_in_F
    have h1 := hs_in_F 1
    simp only [signedField_neg_one witnessTarget 0 ex21Sign (i := 1) (by decide),
      mul_zero, zero_sub, witnessTarget, coordProj1D_apply, hs_apply] at h1
    have h0 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    dsimp [x] at h1
    linarith
  have hzero : Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        literalCorr1Lower (witnessEst n ω) witnessScale 0 (witnessRate n) 1 ex21Sign ⊆
          signedConjExcursionSet witnessTarget 0 ex21Sign ∧
        signedConjExcursionSet witnessTarget 0 ex21Sign ⊆
          literalCorr1Upper (witnessEst n ω) witnessScale 0 (witnessRate n) 1 ex21Sign})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_gaussianReal_Iio_neg_two_mul
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact measure_mono (hsub n hn)
  refine ⟨hzero, fun hlim ↦ ?_⟩
  have heq : (0 : ℝ≥0∞) = (ProbabilityTheory.gaussianReal 0 1) {ω' |
      signedBoundaryMaxStat witnessTarget 0 ex21Sign (witnessLimitField ω') ≤ 1} :=
    tendsto_nhds_unique hzero hlim
  simp_rw [signedBoundaryMaxStat_witnessLimitField_ex21] at heq
  exact (gaussianReal_abs_le_mem_Ioo zero_lt_one).1.ne heq

/-- **Standing-Hypothesis Disproof of Literal Corollary 2.2 (line 273 of `JASA-template.tex`).**
On the stochastic $M = 2$ Gaussian witness satisfying ALL hypotheses of Corollary 2.2
(`witnessExcursionCLT.signed 0 negEx22Sign`, `witnessExcursionContinuity.signed negEx22Sign`,
`witnessExcursionBoundaryRegularity_ex22`, $a = 1 \geq 0$,
$\mathbb{P}[H_\delta^{\mathrm{disj}} = 1] = 0$) with $\delta = (1, 1)$ and
$0 < \mathbb{P}[H_\delta^{\mathrm{disj}} \leq 1] < 1$, the inclusion probability of the literal
printed sets (`literalCorr2Lower`, `literalCorr2Upper`) converges to $0$ rather than
$\mathbb{P}[H_\delta^{\mathrm{disj}} \leq 1]$. -/
theorem literalCorr2_asymptotic_failure :
    Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        literalCorr2Lower (witnessDisjEst n ω) witnessScale 0 (witnessRate n) 1 ex22Sign ⊆
          signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ∧
        signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ⊆
          literalCorr2Upper (witnessDisjEst n ω) witnessScale 0 (witnessRate n) 1 ex22Sign})
      atTop (𝓝 0) ∧
    ¬ Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        literalCorr2Lower (witnessDisjEst n ω) witnessScale 0 (witnessRate n) 1 ex22Sign ⊆
          signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ∧
        signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ⊆
          literalCorr2Upper (witnessDisjEst n ω) witnessScale 0 (witnessRate n) 1 ex22Sign})
      atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 1) {ω' |
        disjBoundaryMaxStat witnessDisjTarget 0 ex22Sign (witnessDisjLimitField ω') ≤ 1})) := by
  have hsub (n : ℕ) :
      {ω : ℝ |
        literalCorr2Lower (witnessDisjEst n ω) witnessScale 0 (witnessRate n) 1 ex22Sign ⊆
          signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ∧
        signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ⊆
          literalCorr2Upper (witnessDisjEst n ω) witnessScale 0 (witnessRate n) 1 ex22Sign} ⊆
      Iic (-(n : ℝ)) := by
    intro ω ⟨h_low, _⟩
    rw [mem_Iic]
    by_contra hω_gt
    push Not at hω_gt
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv : (witnessRate n)⁻¹ = (n : ℝ) + 1 := by simp [witnessRate]
    have h0_in_low : zeroWitnessPt ∈
        literalCorr2Lower (witnessDisjEst n ω) witnessScale 0 (witnessRate n) 1 ex22Sign := by
      rw [literalCorr2Lower_def, signedSet_neg_one]
      refine subset_closure ?_
      simp only [mem_compl_iff, mem_iInter, not_forall]
      refine ⟨0, ?_⟩
      have hsign : ex22Sign 0 = 1 := by decide
      rw [hsign, signedSet_one, Set.mem_ofPred_eq, not_le, stdField_def, witnessDisjEst,
        signedField_neg_one (witnessEst n ω) 0 negEx22Sign (i := 0) (by decide),
        witnessEst, witnessTarget, witnessScale, coordProj1D_apply, zeroWitnessPt_apply,
        mul_zero, zero_sub, sub_zero, div_one, hinv]
      have hval : ((n : ℝ) + 1) * -(0 + 1 + witnessRate n * (ω + witnessRate n)) =
          -((n : ℝ) + 1) - ω - witnessRate n := by
        dsimp [witnessRate]; field_simp; ring
      rw [hval]
      have hrpos : 0 < witnessRate n := by dsimp [witnessRate]; positivity
      linarith
    have h0_in_G := h_low h0_in_low
    rw [signedDisjExcursionSet_def] at h0_in_G
    obtain ⟨i, hi⟩ := mem_iUnion.1 h0_in_G
    match i with
    | 0 =>
      have hsign : ex22Sign 0 = 1 := by decide
      rw [hsign, signedSet_one, mem_excursionSet_iff, witnessDisjTarget,
        signedField_neg_one witnessTarget 0 negEx22Sign (i := 0) (by decide),
        witnessTarget, coordProj1D_apply, zeroWitnessPt_apply] at hi
      linarith
    | 1 =>
      have hsign : ex22Sign 1 = 1 := by decide
      rw [hsign, signedSet_one, mem_excursionSet_iff, witnessDisjTarget,
        signedField_neg_one witnessTarget 0 negEx22Sign (i := 1) (by decide),
        witnessTarget, coordProj1D_apply, zeroWitnessPt_apply] at hi
      linarith
  have hzero : Tendsto (fun n : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1) {ω |
        literalCorr2Lower (witnessDisjEst n ω) witnessScale 0 (witnessRate n) 1 ex22Sign ⊆
          signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ∧
        signedDisjExcursionSet witnessDisjTarget 0 ex22Sign ⊆
          literalCorr2Upper (witnessDisjEst n ω) witnessScale 0 (witnessRate n) 1 ex22Sign})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_gaussianReal_Iic_neg
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    exact Eventually.of_forall fun n ↦ measure_mono (hsub n)
  refine ⟨hzero, fun hlim ↦ ?_⟩
  have heq : (0 : ℝ≥0∞) = (ProbabilityTheory.gaussianReal 0 1) {ω' |
      disjBoundaryMaxStat witnessDisjTarget 0 ex22Sign (witnessDisjLimitField ω') ≤ 1} :=
    tendsto_nhds_unique hzero hlim
  simp_rw [disjBoundaryMaxStat_witnessDisjLimitField] at heq
  exact (gaussianReal_abs_le_mem_Ioo zero_lt_one).1.ne heq

end WitnessSystem

end Papers.arxiv_2201_02743
