module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Piergiacomo Sabino,
   "Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes", arXiv:2203.00635,
   https://arxiv.org/abs/2203.00635. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00635.OUProcesses
public import Papers.arxiv_2203_00635.IncompleteBetaGammaMix
public import Papers.arxiv_2203_00635.IncompleteBetaGammaAlgo

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# OUTS Process Transition Distribution (Lemma 6.1 and Theorem 4.2)

Formalization under standard Lean axioms of Lemma 6.1 (, L1040–1095)
and Theorem 4.2 (, eq. (17), L581–608) of `arXiv:2203.00635v1`:
- the truncation index $\gamma$, scaled Rosiński measures $R^*_0$ and $R^*_n$, IBGM jump law,
  Poisson rate, and drift shifts $b^*_0, b^*_n$ for OUTS processes with BDLP
  $\mathrm{TS}^p_\alpha(\lambda R, \lambda b)$ ($\alpha \in (-\infty, 2)$, $p > 0$, $R \ne 0$);
- Lemma 6.1 (`lemma_6_1`): characteristic exponent `outsCharExp` of the OUTS transition kernel
  (noting the minor typographical slip $b_n$ for $b^*_n$ in L586 and L1045 of the source);
- Theorem 4.2 (`theorem_4_2`): exact finite-sum plus compound-Poisson transition law
  `outsTransitionDecompMeasure` of $Y_{s+t}$ given $Y_s = y$.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real InnerProductSpace Topology ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: OUTS Decomposition Parameters and Transition Measure (Theorem 4.2) -/

/-- Truncation index $\gamma = 1 + \lfloor \alpha / p \rfloor$ if $\alpha > 0$, else $1$
(Theorem 4.2, L582). -/
@[expose] def outsGamma (α p : ℝ) : ℕ :=
  if 0 < α then 1 + ⌊α / p⌋₊ else 1

theorem outsGamma_def (α p : ℝ) :
    outsGamma α p = if 0 < α then 1 + ⌊α / p⌋₊ else 1 := rfl

theorem one_le_outsGamma (α p : ℝ) : 1 ≤ outsGamma α p := by
  rw [outsGamma_def]; split_ifs
  · exact Nat.le_add_right 1 _
  · exact le_rfl

theorem alpha_lt_mul_outsGamma {α p : ℝ} (hp : 0 < p) : α < p * (outsGamma α p : ℝ) := by
  rw [outsGamma_def]; split_ifs with hα
  · rw [Nat.cast_add, Nat.cast_one, add_comm 1, mul_comm, ← div_lt_iff₀ hp]
    exact Nat.lt_floor_add_one (α / p)
  · push Not at hα; simp only [Nat.cast_one, mul_one]; linarith

/-- Scaled Rosiński measure $R^*_0(dx) = \frac{e^{\alpha\lambda t} - 1}{\alpha} R(dx)$
(with limiting factor $\lambda t$ at $\alpha = 0$) in Theorem 4.2 (L587, L608). -/
@[expose] def outsRosinski0 {d : ℕ} (lam α t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (expQuot (lam * t) α) • R

theorem outsRosinski0_def {d : ℕ} (lam α t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    outsRosinski0 lam α t R = ENNReal.ofReal (expQuot (lam * t) α) • R := rfl

/-- Weight $\kappa_{\lambda,t,n} = \int_{e^{-\lambda t}}^1 \frac{(1 - u^p)^n}{n!} u^{-1-\alpha}\,du$
in Theorem 4.2 (L588). -/
@[expose] def outsKappa (lam α p t : ℝ) (n : ℕ) : ℝ :=
  ∫ u in Ioo (Real.exp (-lam * t)) 1,
    ((1 - u ^ p) ^ n / (Nat.factorial n : ℝ)) * u ^ (-1 - α)

theorem outsKappa_def (lam α p t : ℝ) (n : ℕ) :
    outsKappa lam α p t n =
      ∫ u in Ioo (Real.exp (-lam * t)) 1,
        ((1 - u ^ p) ^ n / (Nat.factorial n : ℝ)) * u ^ (-1 - α) := rfl

theorem outsKappa_nonneg {lam α p t : ℝ} (hp : 0 < p) (n : ℕ) :
    0 ≤ outsKappa lam α p t n := by
  rw [outsKappa_def]
  refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := (Real.exp_pos _).trans hu.1
  have hup : u ^ p ≤ 1 := by simpa using Real.rpow_le_rpow hu0.le hu.2.le hp.le
  exact mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hup) n) (Nat.cast_nonneg _))
    (Real.rpow_nonneg hu0.le _)

/-- Scaled Rosiński measure $R^*_n(dx) = \kappa_{\lambda,t,n} R(dx)$ in Theorem 4.2 (L588). -/
@[expose] def outsRosinskiN {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ)
  :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (outsKappa lam α p t n) • R

theorem outsRosinskiN_def {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) :
    outsRosinskiN lam α p t R n = ENNReal.ofReal (outsKappa lam α p t n) • R := rfl

/-- Compound Poisson jump law of $V_1 \cdot W_1$ with $V_1 \sim R^1$ and
$W_1 \sim \mathrm{IBGM}(\alpha, \gamma, p, e^{\lambda t})$ in Theorem 4.2 (L589–590). -/
@[expose] def outsJumpMeasure {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((normalizedMeasure R).prod
    (ibgmMeasure α (outsGamma α p : ℝ) p (Real.exp (lam * t)))).map fun q ↦ q.2 • q.1

theorem outsJumpMeasure_def {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    outsJumpMeasure lam α p t R =
      ((normalizedMeasure R).prod
        (ibgmMeasure α (outsGamma α p : ℝ) p (Real.exp (lam * t)))).map fun q ↦ q.2 • q.1 := rfl

/-- Compound Poisson intensity
$\frac{p C_{\alpha,\gamma,p,e^{\lambda t}} R(\mathbb{R}^d)}{(\gamma - 1)!}$
in Theorem 4.2 (L591). -/
@[expose] def outsPoissonRate {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
  : ℝ :=
  p * ibgmConstC α (outsGamma α p : ℝ) p (Real.exp (lam * t)) * R.real univ /
    (Nat.factorial (outsGamma α p - 1) : ℝ)

theorem outsPoissonRate_def {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    outsPoissonRate lam α p t R =
      p * ibgmConstC α (outsGamma α p : ℝ) p (Real.exp (lam * t)) * R.real univ /
        (Nat.factorial (outsGamma α p - 1) : ℝ) := rfl

theorem outsPoissonRate_pos {d : ℕ} {lam α p t : ℝ} (hlam : 0 < lam) (hp : 0 < p) (ht : 0 < t)
    {R : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure R] (hR0 : R ≠ 0) :
    0 < outsPoissonRate lam α p t R := by
  rw [outsPoissonRate_def]
  have hγpos : (0 : ℝ) < (outsGamma α p : ℝ) := Nat.cast_pos.mpr (one_le_outsGamma α p)
  have hη1 : 1 < Real.exp (lam * t) := Real.one_lt_exp_iff.mpr (mul_pos hlam ht)
  have hCpos : 0 < ibgmConstC α (outsGamma α p : ℝ) p (Real.exp (lam * t)) :=
    ibgmConstC_pos hγpos hp hη1 (alpha_lt_mul_outsGamma hp)
  have hRuniv : 0 < R.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hR0) (measure_ne_top R univ)
  have hfac : (0 : ℝ) < (Nat.factorial (outsGamma α p - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- Deterministic drift correction $b^*_0$ in Theorem 4.2 (L594–597). -/
@[expose] def outsDriftShift0 {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  if 1 ≤ α then
    (outsPoissonRate lam α p t R *
      ∫ w, w ∂ibgmMeasure α (outsGamma α p : ℝ) p (Real.exp (lam * t))) •
      ∫ v, v ∂normalizedMeasure R
  else 0

theorem outsDriftShift0_def {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d))) :
    outsDriftShift0 lam α p t R =
      if 1 ≤ α then
        (outsPoissonRate lam α p t R *
          ∫ w, w ∂ibgmMeasure α (outsGamma α p : ℝ) p (Real.exp (lam * t))) •
          ∫ v, v ∂normalizedMeasure R
      else 0 := rfl

/-- Deterministic drift correction $b^*_n$ ($1 \le n \le \gamma - 1$) in Theorem 4.2 (L601–604). -/
@[expose] def outsDriftShiftN {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if 1 ≤ α ∧ α < 1 + (n : ℝ) * p then
    (Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p)) •
      ∫ x, x ∂(outsRosinskiN lam α p t R n)
  else 0

theorem outsDriftShiftN_def {d : ℕ} (lam α p t : ℝ) (R : Measure (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) :
    outsDriftShiftN lam α p t R n =
      if 1 ≤ α ∧ α < 1 + (n : ℝ) * p then
        (Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p)) •
          ∫ x, x ∂(outsRosinskiN lam α p t R n)
      else 0 := rfl

/-- Exact transition distribution (17) of a $d$-dimensional OUTS
process with BDLP $\mathrm{TS}^p_\alpha(\lambda R, \lambda b)$ in Theorem 4.2 (L584). -/
@[expose] def outsTransitionDecompMeasure {d : ℕ} (lam α p : ℝ)
    (R : Measure (EuclideanSpace ℝ (Fin d))) (b : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let γ := outsGamma α p
  let shift : EuclideanSpace ℝ (Fin d) :=
    Real.exp (-lam * t) • y + (1 - Real.exp (-lam * t)) • b -
      outsDriftShift0 lam α p t R - ∑ n ∈ Finset.Icc 1 (γ - 1), outsDriftShiftN lam α p t R n
  let rate : ℝ≥0 := Real.toNNReal (outsPoissonRate lam α p t R)
  let x0Part : Measure (EuclideanSpace ℝ (Fin d)) :=
    (tsMeasure α p (outsRosinski0 lam α t R) 0).map (fun x ↦ Real.exp (-lam * t) • x)
  let seriesPart : Measure (EuclideanSpace ℝ (Fin d)) :=
    ((List.range (γ - 1)).map fun i ↦
      (tsMeasure (α - ((i + 1 : ℕ) : ℝ) * p) p (outsRosinskiN lam α p t R (i + 1)) 0).map
        (fun x ↦ Real.exp (-lam * t) • x)).foldr (· ∗ ·) (Measure.dirac 0)
  Measure.dirac shift ∗ x0Part ∗ seriesPart ∗
    TauCeti.Probability.compoundPoissonMeasure rate (outsJumpMeasure lam α p t R)

theorem outsTransitionDecompMeasure_def {d : ℕ} (lam α p : ℝ)
    (R : Measure (EuclideanSpace ℝ (Fin d))) (b : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    outsTransitionDecompMeasure lam α p R b t y =
      let γ := outsGamma α p
      let shift : EuclideanSpace ℝ (Fin d) :=
        Real.exp (-lam * t) • y + (1 - Real.exp (-lam * t)) • b -
          outsDriftShift0 lam α p t R -
          ∑ n ∈ Finset.Icc 1 (γ - 1), outsDriftShiftN lam α p t R n
      let rate : ℝ≥0 := Real.toNNReal (outsPoissonRate lam α p t R)
      let x0Part : Measure (EuclideanSpace ℝ (Fin d)) :=
        (tsMeasure α p (outsRosinski0 lam α t R) 0).map (fun x ↦ Real.exp (-lam * t) • x)
      let seriesPart : Measure (EuclideanSpace ℝ (Fin d)) :=
        ((List.range (γ - 1)).map fun i ↦
          (tsMeasure (α - ((i + 1 : ℕ) : ℝ) * p) p (outsRosinskiN lam α p t R (i + 1)) 0).map
            (fun x ↦ Real.exp (-lam * t) • x)).foldr (· ∗ ·) (Measure.dirac 0)
      Measure.dirac shift ∗ x0Part ∗ seriesPart ∗
        TauCeti.Probability.compoundPoissonMeasure rate (outsJumpMeasure lam α p t R) := rfl

/-- Characteristic exponent $C_t(y, z)$ of the OUTS transition kernel in Lemma 6.1
(, L1045–1048). Note: the source TeX writes $b_n$ in L586 and L1045
as a minor typographical slip for the drift constants $b^*_n$ defined in L594–604. -/
@[expose] def outsCharExp {d : ℕ} (lam α p : ℝ)
    (R : Measure (EuclideanSpace ℝ (Fin d))) (b : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y z : EuclideanSpace ℝ (Fin d)) : ℂ :=
  let γ := outsGamma α p
  (⟪Real.exp (-lam * t) • y, z⟫_ℝ : ℂ) * Complex.I +
    (⟪(1 - Real.exp (-lam * t)) • b, z⟫_ℝ : ℂ) * Complex.I -
    (⟪outsDriftShift0 lam α p t R, z⟫_ℝ : ℂ) * Complex.I -
    (∑ n ∈ Finset.Icc 1 (γ - 1),
      (⟪outsDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I) +
    (∫ x, (∫ v in Ioi (0 : ℝ),
      tsPsi α (Real.exp (-lam * t) • z) (v • x) *
        ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) ∂(outsRosinski0 lam α t R)) +
    (∑ n ∈ Finset.Icc 1 (γ - 1),
      ∫ x, (∫ v in Ioi (0 : ℝ),
        tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (v • x) *
          ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ))
        ∂(outsRosinskiN lam α p t R n)) +
    ((outsPoissonRate lam α p t R : ℝ) : ℂ) *
      ∫ x, (∫ v in Ioi (0 : ℝ),
        tsPsi 0 z (v • x) *
          ((ibgmPDF α (γ : ℝ) p (Real.exp (lam * t)) v : ℝ) : ℂ))
        ∂(normalizedMeasure R)

theorem outsCharExp_def {d : ℕ} (lam α p : ℝ)
    (R : Measure (EuclideanSpace ℝ (Fin d))) (b : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    outsCharExp lam α p R b t y = fun z ↦
      let γ := outsGamma α p
      (⟪Real.exp (-lam * t) • y, z⟫_ℝ : ℂ) * Complex.I +
        (⟪(1 - Real.exp (-lam * t)) • b, z⟫_ℝ : ℂ) * Complex.I -
        (⟪outsDriftShift0 lam α p t R, z⟫_ℝ : ℂ) * Complex.I -
        (∑ n ∈ Finset.Icc 1 (γ - 1),
          (⟪outsDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I) +
        (∫ x, (∫ v in Ioi (0 : ℝ),
          tsPsi α (Real.exp (-lam * t) • z) (v • x) *
            ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) ∂(outsRosinski0 lam α t R)) +
        (∑ n ∈ Finset.Icc 1 (γ - 1),
          ∫ x, (∫ v in Ioi (0 : ℝ),
            tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (v • x) *
              ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ))
            ∂(outsRosinskiN lam α p t R n)) +
        ((outsPoissonRate lam α p t R : ℝ) : ℂ) *
          ∫ x, (∫ v in Ioi (0 : ℝ),
            tsPsi 0 z (v • x) *
              ((ibgmPDF α (γ : ℝ) p (Real.exp (lam * t)) v : ℝ) : ℂ))
            ∂(normalizedMeasure R) := rfl

@[simp, grind =]
theorem outsCharExp_apply {d : ℕ} (lam α p : ℝ)
    (R : Measure (EuclideanSpace ℝ (Fin d))) (b : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (y z : EuclideanSpace ℝ (Fin d)) :
    outsCharExp lam α p R b t y z =
      let γ := outsGamma α p
      (⟪Real.exp (-lam * t) • y, z⟫_ℝ : ℂ) * Complex.I +
        (⟪(1 - Real.exp (-lam * t)) • b, z⟫_ℝ : ℂ) * Complex.I -
        (⟪outsDriftShift0 lam α p t R, z⟫_ℝ : ℂ) * Complex.I -
        (∑ n ∈ Finset.Icc 1 (γ - 1),
          (⟪outsDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I) +
        (∫ x, (∫ v in Ioi (0 : ℝ),
          tsPsi α (Real.exp (-lam * t) • z) (v • x) *
            ((v ^ (-1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) ∂(outsRosinski0 lam α t R)) +
        (∑ n ∈ Finset.Icc 1 (γ - 1),
          ∫ x, (∫ v in Ioi (0 : ℝ),
            tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (v • x) *
              ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ))
            ∂(outsRosinskiN lam α p t R n)) +
        ((outsPoissonRate lam α p t R : ℝ) : ℂ) *
          ∫ x, (∫ v in Ioi (0 : ℝ),
            tsPsi 0 z (v • x) *
              ((ibgmPDF α (γ : ℝ) p (Real.exp (lam * t)) v : ℝ) : ℂ))
            ∂(normalizedMeasure R) := rfl

/-! ### Section 2: Private Radial Kernel Decomposition Helpers (L1069–1094) -/

theorem expQuot_pos {r : ℝ} (hr : 0 < r) (α : ℝ) : 0 < expQuot r α := by
  rw [expQuot_def]; split_ifs with hα
  · exact hr
  · rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos hneg hr))) hneg
    · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hpos hr))) hpos

private lemma setIntegral_Ioo_rpow_mul_exp_neg : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
    ∫ u in Ioo (0 : ℝ) x, u ^ n * Real.exp (-u) =
      (Nat.factorial n : ℝ) * (1 - Real.exp (-x) * ∑ j ∈ Finset.range (n + 1),
        x ^ j / (Nat.factorial j : ℝ))
  | 0, x, hx => by
    have hd : ∀ u ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ -(Real.exp (-t))) (u ^ 0 * Real.exp (-u)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      convert h1.neg using 1; simp
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 0 * Real.exp (-t)).intervalIntegrable 0 x)]
    simp; ring
  | n + 1, x, hx => by
    have hd : ∀ u ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ -t ^ (n + 1) * Real.exp (-t))
          (u ^ (n + 1) * Real.exp (-u) - ((n + 1 : ℕ) : ℝ) * (u ^ n * Real.exp (-u))) u :=
            fun u _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(t ^ (n + 1))) (-((n + 1 : ℕ) : ℝ) * u ^ n) u :=
        (hasDerivAt_pow (n + 1) u).neg.congr_deriv (by rw [Nat.add_sub_cancel]; ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      convert hd1.mul hd2 using 1; ring
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (n + 1) * Real.exp (-u)) volume 0 x :=
      (by fun_prop : Continuous fun u : ℝ ↦ u ^ (n + 1) * Real.exp (-u)).intervalIntegrable 0 x
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ ((n + 1 : ℕ) : ℝ) * (u ^ n * Real.exp (-u)))
        volume 0 x :=
      (by fun_prop : Continuous fun u : ℝ ↦
        ((n + 1 : ℕ) : ℝ) * (u ^ n * Real.exp (-u))).intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint1.sub hint2)
    have hih := setIntegral_Ioo_rpow_mul_exp_neg n x hx
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    simp only [intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo, hih, ne_eq,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, neg_zero,
      zero_mul, sub_zero] at hftc
    rw [show ∫ u in Ioo (0 : ℝ) x, u ^ (n + 1) * Real.exp (-u) =
        -x ^ (n + 1) * Real.exp (-x) + ((n + 1 : ℕ) : ℝ) * ((Nat.factorial n : ℝ) *
          (1 - Real.exp (-x) * ∑ j ∈ Finset.range (n + 1), x ^ j / (Nat.factorial j : ℝ)))
        by linarith, Finset.sum_range_succ _ (n + 1)]
    have hfac1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hfac2 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [Nat.factorial_succ, Nat.cast_mul]; field_simp [hfac1, hfac2]; ring

private lemma exp_sub_exp_add_eq_sum {a d : ℝ} (hd : 0 ≤ d) {γ : ℕ} (hγ : 1 ≤ γ) :
    Real.exp (-a) =
      Real.exp (-(a + d)) +
      (∑ n ∈ Finset.Icc 1 (γ - 1), d ^ n / (Nat.factorial n : ℝ) * Real.exp (-(a + d))) +
      (Nat.factorial (γ - 1) : ℝ)⁻¹ *
        ∫ x in Ioo (0 : ℝ) d, x ^ (γ - 1) * Real.exp (-(x + a)) := by
  have hint : ∫ x in Ioo (0 : ℝ) d, x ^ (γ - 1) * Real.exp (-(x + a)) =
      Real.exp (-a) * ∫ x in Ioo (0 : ℝ) d, x ^ (γ - 1) * Real.exp (-x) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [show -(x + a) = -a + -x by ring, Real.exp_add]; ring
  rw [hint, setIntegral_Ioo_rpow_mul_exp_neg (γ - 1) d hd, show γ - 1 + 1 = γ by omega]
  have hfac : (Nat.factorial (γ - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hexp : Real.exp (-a) * Real.exp (-d) = Real.exp (-(a + d)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsum_eq : ∑ j ∈ Finset.range γ, d ^ j / (Nat.factorial j : ℝ) =
      1 + ∑ n ∈ Finset.Icc 1 (γ - 1), d ^ n / (Nat.factorial n : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, γ = m + 1 := ⟨γ - 1, by omega⟩
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, Finset.range_eq_Ico, add_comm]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; congr 1
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_Ico.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega) (fun n hn ↦ ⟨n - 1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by
        have := Finset.mem_Icc.mp hn; omega⟩, by have := Finset.mem_Icc.mp hn; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq, ← hexp]
  have hcancel : (Nat.factorial (γ - 1) : ℝ)⁻¹ * (Real.exp (-a) * ((Nat.factorial (γ - 1) : ℝ) *
      (1 - Real.exp (-d) * (1 + ∑ n ∈ Finset.Icc 1 (γ - 1), d ^ n / (Nat.factorial n : ℝ))))) =
      Real.exp (-a) * (1 - Real.exp (-d) *
        (1 + ∑ n ∈ Finset.Icc 1 (γ - 1), d ^ n / (Nat.factorial n : ℝ))) := by field_simp [hfac]
  rw [hcancel, ← Finset.sum_mul]; ring

private lemma setIntegral_Ioo_one_exp_rpow {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (α : ℝ) :
    ∫ w in Ioo (1 : ℝ) (Real.exp (lam * t)), w ^ (-1 - α) =
      Real.exp (-α * lam * t) * expQuot (lam * t) α := by
  have hη : 1 < Real.exp (lam * t) := Real.one_lt_exp_iff.mpr (mul_pos hlam ht)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη.le]
  by_cases hα : α = 0
  · subst hα
    simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, expQuot_zero]
    rw [intervalIntegral.integral_congr fun w _ ↦ Real.rpow_neg_one w,
      integral_inv_of_pos one_pos (Real.exp_pos _), div_one, Real.log_exp]
  · have h0 : (0 : ℝ) ∉ uIcc (1 : ℝ) (Real.exp (lam * t)) := by
      rw [uIcc_of_le hη.le, mem_Icc]; intro h; linarith [h.1]
    have hne : -1 - α ≠ -1 := fun h ↦ hα (by linarith)
    rw [integral_rpow (Or.inr ⟨hne, h0⟩), show -1 - α + 1 = -α by ring, ← Real.exp_mul,
      Real.one_rpow, expQuot_of_ne_zero _ hα]
    have hexp : Real.exp (-α * lam * t) * Real.exp (α * lam * t) = 1 := by
      rw [← Real.exp_add, show -α * lam * t + α * lam * t = 0 by ring, Real.exp_zero]
    rw [show lam * t * -α = -α * lam * t by ring, show α * (lam * t) = α * lam * t by ring]
    field_simp [hα]; rw [show -(α * lam * t) = -α * lam * t by ring, mul_sub, hexp]; ring

private lemma outsKappa_scale {lam α p t : ℝ} (n : ℕ) :
    ∫ w in Ioo (1 : ℝ) (Real.exp (lam * t)),
      ((Real.exp (lam * t * p) - w ^ p) ^ n / (Nat.factorial n : ℝ)) * w ^ (-1 - α) =
      Real.exp (lam * t * ((n : ℝ) * p - α)) * outsKappa lam α p t n := by
  set η := Real.exp (lam * t)
  have hη0 : 0 < η := Real.exp_pos _
  have hinv_eq : Real.exp (-lam * t) = η⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  have himg : (fun s : ℝ ↦ η * s) '' Ioo (Real.exp (-lam * t)) 1 = Ioo 1 η := by
    ext w; constructor
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      rw [hinv_eq] at h1
      exact ⟨by simpa [mul_inv_cancel₀ hη0.ne'] using mul_lt_mul_of_pos_left h1 hη0,
        by simpa using mul_lt_mul_of_pos_left h2 hη0⟩
    · rintro ⟨h1, h2⟩
      refine ⟨η⁻¹ * w, ⟨?_, ?_⟩, by simp [mul_inv_cancel_left₀ hη0.ne']⟩
      · rw [hinv_eq]; simpa using mul_lt_mul_of_pos_left h1 (inv_pos.mpr hη0)
      · simpa [inv_mul_cancel₀ hη0.ne'] using mul_lt_mul_of_pos_left h2 (inv_pos.mpr hη0)
  have hderiv : ∀ s ∈ Ioo (Real.exp (-lam * t)) 1,
      HasDerivWithinAt (fun x : ℝ ↦ η * x) η (Ioo (Real.exp (-lam * t)) 1) s := fun s _ ↦ by
    simpa [mul_one] using ((hasDerivAt_id s).const_mul η).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ η * x) (Ioo (Real.exp (-lam * t)) 1) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hη0.ne' h
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    outsKappa_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs0 : 0 < s := (Real.exp_pos _).trans hs.1
  rw [abs_of_pos hη0, smul_eq_mul, Real.mul_rpow hη0.le hs0.le, Real.mul_rpow hη0.le hs0.le]
  have hηp : η ^ p = Real.exp (lam * t * p) := by dsimp [η]; rw [← Real.exp_mul]
  have hηn : (η ^ p) ^ n = Real.exp (lam * t * ((n : ℝ) * p)) := by
    rw [hηp, ← Real.exp_nat_mul]; congr 1; ring
  have hηa : η * η ^ (-1 - α) = Real.exp (lam * t * (-α)) := by
    dsimp [η]; rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hsub : Real.exp (lam * t * p) - η ^ p * s ^ p = η ^ p * (1 - s ^ p) := by rw [hηp]; ring
  have hcomb : Real.exp (lam * t * ((n : ℝ) * p)) * Real.exp (lam * t * (-α)) =
      Real.exp (lam * t * ((n : ℝ) * p - α)) := by rw [← Real.exp_add]; congr 1; ring
  rw [hsub, mul_pow, hηn]
  have hmul : η * (Real.exp (lam * t * ((n : ℝ) * p)) * (1 - s ^ p) ^ n / (Nat.factorial n : ℝ) *
        (η ^ (-1 - α) * s ^ (-1 - α))) =
      (Real.exp (lam * t * ((n : ℝ) * p)) * (η * η ^ (-1 - α))) *
        (((1 - s ^ p) ^ n / (Nat.factorial n : ℝ)) * s ^ (-1 - α)) := by ring
  rw [hmul, hηa, hcomb]

private lemma inner_x_to_y_change_var {α p v w η : ℝ} (hp : 0 < p) (hv : 0 < v)
    (hw1 : 1 < w) (hwη : w < η) {γ : ℕ} (hγ : 1 ≤ γ) :
    (v * w) ^ (-1 - α) *
        ∫ x in Ioo (0 : ℝ) (v ^ p * (η ^ p - w ^ p)),
          x ^ (γ - 1) * Real.exp (-(x + (v * w) ^ p)) =
      p * v ^ (p * (γ : ℝ) - α - 1) *
        ∫ y in Ioo w η,
          w ^ (-1 - α) * (y ^ (p - 1) * Real.exp (-(v ^ p * y ^ p)) * (y ^ p - w ^ p) ^ (γ -
            1)) := by
  have hw0 : 0 < w := zero_lt_one.trans hw1
  have hvp : 0 < v ^ p := Real.rpow_pos_of_pos hv p
  let φ : ℝ → ℝ := fun y ↦ v ^ p * (y ^ p - w ^ p)
  have himg : φ '' Ioo w η = Ioo (0 : ℝ) (v ^ p * (η ^ p - w ^ p)) := by
    ext x; constructor
    · rintro ⟨y, ⟨hwy, hyη⟩, rfl⟩
      exact ⟨mul_pos hvp (sub_pos.mpr (Real.rpow_lt_rpow hw0.le hwy hp)),
        mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.rpow_lt_rpow (hw0.trans hwy).le hyη hp) _)
          hvp⟩
    · rintro ⟨hx0, hx1⟩
      have hdiv_pos : 0 < x / v ^ p := div_pos hx0 hvp
      have hdiv_lt : x / v ^ p < η ^ p - w ^ p := (div_lt_iff₀' hvp).mpr hx1
      have hsum_gt : w ^ p < x / v ^ p + w ^ p := by linarith
      have hsum_lt : x / v ^ p + w ^ p < η ^ p := by linarith
      have hsum_pos : 0 < x / v ^ p + w ^ p := (Real.rpow_pos_of_pos hw0 p).trans hsum_gt
      refine ⟨(x / v ^ p + w ^ p) ^ (1 / p), ⟨?_, ?_⟩, ?_⟩
      · have hw_eq : w = (w ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hw0.le, mul_one_div_cancel hp.ne', Real.rpow_one]
        conv_lhs => rw [hw_eq]
        exact Real.rpow_lt_rpow (Real.rpow_nonneg hw0.le p) hsum_gt (one_div_pos.mpr hp)
      · have hη_eq : η = (η ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (hw0.trans hwη).le, mul_one_div_cancel hp.ne', Real.rpow_one]
        rw [hη_eq]
        exact Real.rpow_lt_rpow hsum_pos.le hsum_lt (one_div_pos.mpr hp)
      · dsimp only [φ]
        rw [← Real.rpow_mul hsum_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one,
          add_sub_cancel_right, mul_div_cancel₀ _ hvp.ne']
  have hderiv : ∀ y ∈ Ioo w η, HasDerivWithinAt φ (v ^ p * p * y ^ (p - 1)) (Ioo w η) y :=
    fun y hy ↦ (((Real.hasDerivAt_rpow_const (p := p) (Or.inl (hw0.trans hy.1).ne')).sub_const
      (w ^ p)).const_mul (v ^ p)).congr_deriv (by ring) |>.hasDerivWithinAt
  have hinj : InjOn φ (Ioo w η) := fun y₁ hy₁ y₂ hy₂ h ↦ by
    dsimp only [φ] at h
    have h1 : y₁ ^ p = y₂ ^ p := by have := mul_left_cancel₀ hvp.ne' h; linarith
    have := congrArg (fun t : ℝ ↦ t ^ (1 / p)) h1
    rwa [← Real.rpow_mul (hw0.trans hy₁.1).le, ← Real.rpow_mul (hw0.trans hy₂.1).le,
      mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at this
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hy0 : 0 < y := hw0.trans hy.1
  rw [abs_of_pos (mul_pos (mul_pos hvp hp) (Real.rpow_pos_of_pos hy0 _)), smul_eq_mul,
    Real.mul_rpow hv.le hw0.le, Real.mul_rpow hv.le hw0.le]
  dsimp only [φ]
  rw [mul_pow, show v ^ p * (y ^ p - w ^ p) + v ^ p * w ^ p = v ^ p * y ^ p by ring]
  have hvpow : v ^ (-1 - α) * (v ^ p * (v ^ p) ^ (γ - 1)) = v ^ (p * (γ : ℝ) - α - 1) := by
    rw [← Real.rpow_natCast (v ^ p) (γ - 1), ← Real.rpow_mul hv.le, ← Real.rpow_add hv,
      ← Real.rpow_add hv, Nat.cast_sub hγ, Nat.cast_one]
    congr 1; ring
  have hmul : v ^ (-1 - α) * w ^ (-1 - α) * (v ^ p * p * y ^ (p - 1) *
        ((v ^ p) ^ (γ - 1) * (y ^ p - w ^ p) ^ (γ - 1) * Real.exp (-(v ^ p * y ^ p)))) =
      p * (v ^ (-1 - α) * (v ^ p * (v ^ p) ^ (γ - 1))) *
        (w ^ (-1 - α) * (y ^ (p - 1) * Real.exp (-(v ^ p * y ^ p)) * (y ^ p - w ^ p) ^ (γ -
          1))) :=
    by ring
  rw [hmul, hvpow]

private lemma ibgmPDF_remainder_eq {α p v η : ℝ} (hp : 0 < p) (hv : 0 < v) (hη : 1 < η)
    {γ : ℕ} (hγ : 1 ≤ γ) (hβ : α < p * (γ : ℝ)) :
    (Nat.factorial (γ - 1) : ℝ)⁻¹ *
        ∫ w in Ioo (1 : ℝ) η, (v * w) ^ (-1 - α) *
          ∫ x in Ioo (0 : ℝ) (v ^ p * (η ^ p - w ^ p)),
            x ^ (γ - 1) * Real.exp (-(x + (v * w) ^ p)) =
      p * ibgmConstC α (γ : ℝ) p η / (Nat.factorial (γ - 1) : ℝ) *
        ibgmPDF α (γ : ℝ) p η v := by
  have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCpos : 0 < ibgmConstC α (γ : ℝ) p η := ibgmConstC_pos hγpos hp hη hβ
  have hstep1 : ∫ w in Ioo (1 : ℝ) η, (v * w) ^ (-1 - α) *
        ∫ x in Ioo (0 : ℝ) (v ^ p * (η ^ p - w ^ p)),
          x ^ (γ - 1) * Real.exp (-(x + (v * w) ^ p)) =
      p * v ^ (p * (γ : ℝ) - α - 1) * ∫ w in Ioo (1 : ℝ) η, ∫ y in Ioo w η,
        w ^ (-1 - α) * (y ^ (p - 1) * Real.exp (-(v ^ p * y ^ p)) * (y ^ p - w ^ p) ^ (γ - 1)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun w hw ↦
      inner_x_to_y_change_var hp hv hw.1 hw.2 hγ
  let T : Set (ℝ × ℝ) := {q | 1 < q.1 ∧ q.1 < q.2 ∧ q.2 < η}
  have hT : MeasurableSet T := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))
  let F : ℝ × ℝ → ℝ := fun q ↦
    q.1 ^ (-1 - α) * (q.2 ^ (p - 1) * Real.exp (-(v ^ p * q.2 ^ p)) * (q.2 ^ p - q.1 ^ p) ^ (γ - 1))
  have hF_cont : ContinuousOn F (Icc 1 η ×ˢ Icc 1 η) := by
    have hne1 : ∀ q ∈ Icc (1 : ℝ) η ×ˢ Icc (1 : ℝ) η, q.1 ≠ 0 :=
      fun _ hq ↦ (zero_lt_one.trans_le hq.1.1).ne'
    have hne2 : ∀ q ∈ Icc (1 : ℝ) η ×ˢ Icc (1 : ℝ) η, q.2 ≠ 0 :=
      fun _ hq ↦ (zero_lt_one.trans_le hq.2.1).ne'
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ q.1 ^ (-1 - α)) (Icc 1 η ×ˢ Icc 1 η) :=
      ContinuousOn.rpow_const continuousOn_fst fun q hq ↦ Or.inl (hne1 q hq)
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ (p - 1)) (Icc 1 η ×ˢ Icc 1 η) :=
      ContinuousOn.rpow_const continuousOn_snd fun q hq ↦ Or.inl (hne2 q hq)
    have h3 : ContinuousOn (fun q : ℝ × ℝ ↦ Real.exp (-(v ^ p * q.2 ^ p)))
        (Icc 1 η ×ˢ Icc 1 η) :=
      Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_snd fun q hq ↦ Or.inl (hne2 q hq))).neg)
    have h4 : ContinuousOn (fun q : ℝ × ℝ ↦ (q.2 ^ p - q.1 ^ p) ^ (γ - 1))
        (Icc 1 η ×ˢ Icc 1 η) :=
      ((ContinuousOn.rpow_const continuousOn_snd fun q hq ↦ Or.inl (hne2 q hq)).sub
        (ContinuousOn.rpow_const continuousOn_fst fun q hq ↦ Or.inl (hne1 q hq))).pow (γ - 1)
    exact h1.mul ((h2.mul h3).mul h4)
  have hTF_int : Integrable (Function.uncurry fun w y : ℝ ↦ T.indicator F (w, y))
      (volume.prod volume) := by
    have hsub : T ⊆ Icc 1 η ×ˢ Icc 1 η := fun q hq ↦
      ⟨⟨hq.1.le, (hq.2.1.trans hq.2.2).le⟩, ⟨(hq.1.trans hq.2.1).le, hq.2.2.le⟩⟩
    exact ((hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      hsub).integrable_indicator hT
  have hswap : (∫ w in Ioo (1 : ℝ) η, ∫ y in Ioo w η, F (w, y)) =
      ∫ y in Ioo (1 : ℝ) η, ∫ w in Ioo (1 : ℝ) y, F (w, y) := by
    have hl : (∫ w in Ioo (1 : ℝ) η, ∫ y in Ioo w η, F (w, y)) =
      ∫ w, ∫ y, T.indicator F (w, y) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ Ioo (1 : ℝ) η
      · rw [indicator_of_mem hw, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Ioo w η
        · rw [indicator_of_mem hy]; exact (indicator_of_mem (⟨hw.1, hy.1, hy.2⟩ : (w,
          y) ∈ T) F).symm
        · rw [indicator_of_notMem hy]
          exact (indicator_of_notMem (fun (h : (w, y) ∈ T) ↦ hy ⟨h.2.1, h.2.2⟩) F).symm
      · rw [indicator_of_notMem hw]; symm
        exact integral_eq_zero_of_ae (Eventually.of_forall fun y ↦
          indicator_of_notMem (fun (h : (w, y) ∈ T) ↦ hw ⟨h.1, h.2.1.trans h.2.2⟩) F)
    have hr : (∫ y in Ioo (1 : ℝ) η, ∫ w in Ioo (1 : ℝ) y, F (w, y)) =
      ∫ y, ∫ w, T.indicator F (w, y) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Ioo (1 : ℝ) η
      · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        by_cases hw : w ∈ Ioo (1 : ℝ) y
        · rw [indicator_of_mem hw]; exact (indicator_of_mem (⟨hw.1, hw.2, hy.2⟩ : (w,
          y) ∈ T) F).symm
        · rw [indicator_of_notMem hw]
          exact (indicator_of_notMem (fun (h : (w, y) ∈ T) ↦ hw ⟨h.1, h.2.1⟩) F).symm
      · rw [indicator_of_notMem hy]; symm
        exact integral_eq_zero_of_ae (Eventually.of_forall fun w ↦
          indicator_of_notMem (fun (h : (w, y) ∈ T) ↦ hy ⟨h.1.trans h.2.1, h.2.2⟩) F)
    rw [hl, hr, integral_integral_swap hTF_int]
  have hinner_y : ∀ y ∈ Ioo (1 : ℝ) η,
      (∫ w in Ioo (1 : ℝ) y, F (w, y)) =
        y ^ (p * (γ : ℝ) - α - 1) * Real.exp (-(v ^ p * y ^ p)) *
          ∫ s in Ioo (1 / y) 1, (1 - s ^ p) ^ ((γ : ℝ) - 1) * s ^ (-1 - α) := by
    intro y hy
    have hy0 : 0 < y := zero_lt_one.trans hy.1
    have himg : (fun s : ℝ ↦ y * s) '' Ioo (1 / y) 1 = Ioo (1 : ℝ) y := by
      ext w; constructor
      · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
        exact ⟨by simpa [mul_inv_cancel₀ hy0.ne'] using mul_lt_mul_of_pos_left h1 hy0,
          by simpa using mul_lt_mul_of_pos_left h2 hy0⟩
      · rintro ⟨h1, h2⟩
        refine ⟨w / y, ⟨(div_lt_div_iff_of_pos_right hy0).mpr h1, (div_lt_one hy0).mpr h2⟩,
          mul_div_cancel₀ w hy0.ne'⟩
    have hderiv : ∀ s ∈ Ioo (1 / y) 1, HasDerivWithinAt (fun x : ℝ ↦ y * x) y (Ioo (1 / y) 1) s :=
      fun s _ ↦ by simpa [mul_one] using ((hasDerivAt_id s).const_mul y).hasDerivWithinAt
    have hinj : InjOn (fun x : ℝ ↦ y * x) (Ioo (1 / y) 1) :=
      fun _ _ _ _ h ↦ mul_left_cancel₀ hy0.ne' h
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 < s := (one_div_pos.mpr hy0).trans hs.1
    dsimp only [F]
    rw [abs_of_pos hy0, smul_eq_mul, Real.mul_rpow hy0.le hs0.le, Real.mul_rpow hy0.le hs0.le,
      show y ^ p - y ^ p * s ^ p = y ^ p * (1 - s ^ p) by ring, mul_pow,
      show (γ : ℝ) - 1 = ((γ - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hγ, Nat.cast_one], Real.rpow_natCast]
    have hypow : y * (y ^ (-1 - α) * (y ^ (p - 1) * (y ^ p) ^ (γ - 1))) =
      y ^ (p * (γ : ℝ) - α - 1) := by
      rw [← Real.rpow_natCast (y ^ p) (γ - 1), ← Real.rpow_mul hy0.le]
      conv_lhs => lhs; rw [← Real.rpow_one y]
      rw [← Real.rpow_add hy0, ← Real.rpow_add hy0, ← Real.rpow_add hy0, Nat.cast_sub hγ,
        Nat.cast_one]
      congr 1; ring
    have hmul : y * (y ^ (-1 - α) * s ^ (-1 - α) * (y ^ (p - 1) * Real.exp (-(v ^ p * y ^ p)) *
          ((y ^ p) ^ (γ - 1) * (1 - s ^ p) ^ (γ - 1)))) =
        (y * (y ^ (-1 - α) * (y ^ (p - 1) * (y ^ p) ^ (γ - 1)))) *
          Real.exp (-(v ^ p * y ^ p)) * ((1 - s ^ p) ^ (γ - 1) * s ^ (-1 - α)) := by ring
    rw [hmul, hypow]
  rw [hstep1, hswap, setIntegral_congr_fun measurableSet_Ioo hinner_y,
    ibgmPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγpos, hp, hη, hβ, hv⟩).elim]
  field_simp [hCpos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (γ - 1)))]

theorem radial_outs_decomp {lam α p t v : ℝ} (hlam : 0 < lam) (hp : 0 < p) (ht : 0 < t)
    (hv : 0 < v) :
    let γ := outsGamma α p
    let η := Real.exp (lam * t)
    v⁻¹ * ∫ u in Ioo v (v * η), u ^ (-1 - α) * Real.exp (-(u ^ p)) =
      Real.exp (-α * lam * t) * expQuot (lam * t) α *
          (v ^ (-1 - α) * Real.exp (-(v ^ p * η ^ p))) +
        (∑ n ∈ Finset.Icc 1 (γ - 1),
          Real.exp (lam * t * ((n : ℝ) * p - α)) * outsKappa lam α p t n *
            (v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p)))) +
        p * ibgmConstC α (γ : ℝ) p η / (Nat.factorial (γ - 1) : ℝ) *
          ibgmPDF α (γ : ℝ) p η v := by
  intro γ η
  have hγ1 : 1 ≤ γ := one_le_outsGamma α p
  have hη1 : 1 < η := Real.one_lt_exp_iff.mpr (mul_pos hlam ht)
  have hβ : α < p * (γ : ℝ) := alpha_lt_mul_outsGamma hp
  have himg : (fun w : ℝ ↦ v * w) '' Ioo (1 : ℝ) η = Ioo v (v * η) := by
    ext u; constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using mul_lt_mul_of_pos_left h1 hv, mul_lt_mul_of_pos_left h2 hv⟩
    · rintro ⟨h1, h2⟩
      refine ⟨u / v, ⟨(one_lt_div hv).mpr h1, (div_lt_iff₀' hv).mpr h2⟩, mul_div_cancel₀ u hv.ne'⟩
  have hderiv : ∀ w ∈ Ioo (1 : ℝ) η, HasDerivWithinAt (fun x : ℝ ↦ v * x) v (Ioo 1 η) w :=
    fun w _ ↦ by simpa [mul_one] using ((hasDerivAt_id w).const_mul v).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ v * x) (Ioo (1 : ℝ) η) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hv.ne' h
  have hstep1 : v⁻¹ * ∫ u in Ioo v (v * η), u ^ (-1 - α) * Real.exp (-(u ^ p)) =
      ∫ w in Ioo (1 : ℝ) η, (v * w) ^ (-1 - α) * Real.exp (-((v * w) ^ p)) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
    rw [abs_of_pos hv, smul_eq_mul, inv_mul_cancel_left₀ hv.ne']
  have hηp : η ^ p = Real.exp (lam * t * p) := by dsimp [η]; rw [← Real.exp_mul]
  have hpt : ∀ w ∈ Ioo (1 : ℝ) η,
      (v * w) ^ (-1 - α) * Real.exp (-((v * w) ^ p)) =
        (v ^ (-1 - α) * Real.exp (-(v ^ p * η ^ p))) * w ^ (-1 - α) +
        (∑ n ∈ Finset.Icc 1 (γ - 1),
          (v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p))) *
            (((Real.exp (lam * t * p) - w ^ p) ^ n / (Nat.factorial n : ℝ)) * w ^ (-1 - α))) +
        (Nat.factorial (γ - 1) : ℝ)⁻¹ *
          ((v * w) ^ (-1 - α) *
            ∫ x in Ioo (0 : ℝ) (v ^ p * (η ^ p - w ^ p)),
              x ^ (γ - 1) * Real.exp (-(x + (v * w) ^ p))) := by
    intro w hw
    have hw0 : 0 < w := zero_lt_one.trans hw.1
    have hd : 0 ≤ v ^ p * (η ^ p - w ^ p) :=
      mul_nonneg (Real.rpow_nonneg hv.le p)
        (sub_nonneg.mpr (Real.rpow_le_rpow hw0.le hw.2.le hp.le))
    have hexp := exp_sub_exp_add_eq_sum (a := (v * w) ^ p) hd hγ1
    have hexp_sum : (v * w) ^ p + v ^ p * (η ^ p - w ^ p) = v ^ p * η ^ p := by
      rw [Real.mul_rpow hv.le hw0.le]; ring
    rw [hexp_sum] at hexp
    rw [hexp, Real.mul_rpow hv.le hw0.le, mul_add, mul_add]
    congr 1
    · congr 1
      · ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_pow, ← hηp]
        have hvp : v ^ (-1 - α) * (v ^ p) ^ n = v ^ ((n : ℝ) * p - 1 - α) := by
          rw [← Real.rpow_natCast (v ^ p) n, ← Real.rpow_mul hv.le, ← Real.rpow_add hv]
          congr 1; ring
        have hmul : v ^ (-1 - α) * w ^ (-1 - α) *
              ((v ^ p) ^ n * (η ^ p - w ^ p) ^ n / (Nat.factorial n : ℝ) *
                Real.exp (-(v ^ p * η ^ p))) =
            ((v ^ (-1 - α) * (v ^ p) ^ n) * Real.exp (-(v ^ p * η ^ p))) *
              (((η ^ p - w ^ p) ^ n / (Nat.factorial n : ℝ)) * w ^ (-1 - α)) := by ring
        rw [hmul, hvp]
    · rw [Real.mul_rpow hv.le hw0.le]; ring
  have hint0 : IntegrableOn (fun w : ℝ ↦ (v ^ (-1 - α) * Real.exp (-(v ^ p * η ^ p))) *
      w ^ (-1 - α)) (Ioo 1 η) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hη1.le).mp
      ((ContinuousOn.rpow_const continuousOn_id fun w (hw : w ∈ uIcc 1 η) ↦ by
        rw [uIcc_of_le hη1.le] at hw
        exact Or.inl (zero_lt_one.trans_le hw.1).ne').intervalIntegrable)).const_mul _
  have hintn : ∀ n ∈ Finset.Icc 1 (γ - 1), IntegrableOn (fun w : ℝ ↦
      (v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p))) *
        (((Real.exp (lam * t * p) - w ^ p) ^ n / (Nat.factorial n : ℝ)) * w ^ (-1 - α)))
      (Ioo 1 η) := fun n _ ↦ by
    have hpos : ∀ w ∈ Icc (1 : ℝ) η, w ≠ 0 := fun _ hw ↦ (zero_lt_one.trans_le hw.1).ne'
    have hcont : ContinuousOn (fun w : ℝ ↦
        ((Real.exp (lam * t * p) - w ^ p) ^ n / (Nat.factorial n : ℝ)) * w ^ (-1 - α))
        (uIcc 1 η) := by
      rw [uIcc_of_le hη1.le]
      exact (((continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id
        fun w hw ↦ Or.inl (hpos w hw))).pow n).div_const _).mul
        (ContinuousOn.rpow_const continuousOn_id fun w hw ↦ Or.inl (hpos w hw))
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hη1.le).mp
      hcont.intervalIntegrable).const_mul _
  have hint_lhs : IntegrableOn (fun w : ℝ ↦ (v * w) ^ (-1 - α) *
      Real.exp (-((v * w) ^ p))) (Ioo 1 η) := by
    have hpos : ∀ w ∈ Icc (1 : ℝ) η, v * w ≠ 0 :=
      fun _ hw ↦ (mul_pos hv (zero_lt_one.trans_le hw.1)).ne'
    have hcont : ContinuousOn (fun w : ℝ ↦ (v * w) ^ (-1 - α) * Real.exp (-((v * w) ^ p)))
        (uIcc 1 η) := by
      rw [uIcc_of_le hη1.le]
      exact (ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id)
        fun w hw ↦ Or.inl (hpos w hw)).mul
        (Real.continuous_exp.comp_continuousOn
          ((ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id)
            fun w hw ↦ Or.inl (hpos w hw)).neg))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hη1.le).mp hcont.intervalIntegrable
  have hint_rem : IntegrableOn (fun w : ℝ ↦ (Nat.factorial (γ - 1) : ℝ)⁻¹ *
      ((v * w) ^ (-1 - α) * ∫ x in Ioo (0 : ℝ) (v ^ p * (η ^ p - w ^ p)),
          x ^ (γ - 1) * Real.exp (-(x + (v * w) ^ p)))) (Ioo 1 η) := by
    refine (hint_lhs.sub (hint0.add (integrable_finsetSum _ hintn))).congr_fun
      (fun w hw ↦ ?_) measurableSet_Ioo
    dsimp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply]; linarith [hpt w hw]
  rw [hstep1, setIntegral_congr_fun measurableSet_Ioo hpt]
  have hint0n : IntegrableOn (fun w : ℝ ↦
      (v ^ (-1 - α) * Real.exp (-(v ^ p * η ^ p))) * w ^ (-1 - α) +
      ∑ n ∈ Finset.Icc 1 (γ - 1), (v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p))) *
        (((Real.exp (lam * t * p) - w ^ p) ^ n / (Nat.factorial n : ℝ)) * w ^ (-1 - α)))
      (Ioo 1 η) := hint0.add (integrable_finsetSum _ hintn)
  rw [integral_add hint0n hint_rem, integral_add hint0 (integrable_finsetSum _ hintn),
    integral_finsetSum _ hintn, integral_const_mul, integral_const_mul,
    setIntegral_Ioo_one_exp_rpow hlam ht α, ibgmPDF_remainder_eq hp hv hη1 hγ1 hβ]
  congr 1; congr 1
  · ring
  · refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [integral_const_mul, outsKappa_scale n]; ring

/-! ### Section 3: Integrability and Fubini Helpers (L1062–1067) -/

theorem integrableOn_tsPsi_rpow_exp_shift {d : ℕ} {α s p : ℝ} (hα : α < 2) (hp : 0 < p)
    (hs : 0 ≤ s) (z x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun v : ℝ ↦ tsPsi α z (v • x) *
      ((v ^ (s - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) (Ioi 0) := by
  set q : ℝ := if α < 1 then 1 else 2
  have hqα : 0 < q + s - α := by dsimp [q]; split_ifs <;> linarith
  have h2α : 0 < 2 + s - α := by linarith
  have hI_q : IntegrableOn (fun v : ℝ ↦ v ^ ((q + s - α) - 1) * Real.exp (-(v ^ p))) (Ioi 0) := by
    by_contra hni
    exact (mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos hqα hp))).ne'
      (integral_rpow_sub_one_mul_exp_neg_rpow hp hqα ▸ MeasureTheory.integral_undef hni)
  have hI_2 : IntegrableOn (fun v : ℝ ↦ v ^ ((2 + s - α) - 1) * Real.exp (-(v ^ p))) (Ioi 0) := by
    by_contra hni
    exact (mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos h2α hp))).ne'
      (integral_rpow_sub_one_mul_exp_neg_rpow hp h2α ▸ MeasureTheory.integral_undef hni)
  set C : ℝ := 4 * (‖z‖ * ‖x‖ + ‖z‖ ^ 2 * ‖x‖ ^ 2 + 1)
  have haes : AEStronglyMeasurable (fun v : ℝ ↦ tsPsi α z (v • x) *
      ((v ^ (s - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
    ((by simp only [tsPsi_apply]; split_ifs <;> fun_prop :
        Continuous fun v : ℝ ↦ tsPsi α z (v • x)).measurable.mul
      (Complex.measurable_ofReal.comp (by fun_prop))).aestronglyMeasurable
  refine ((hI_q.add hI_2).const_mul C).mono' haes
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v (hv : 0 < v) ↦ ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _))]
  have hθ : |⟪z, v • x⟫_ℝ| ≤ v * (‖z‖ * ‖x‖) := by
    rw [real_inner_smul_right, abs_mul, abs_of_pos hv]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z x) hv.le
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hC_ge1 : 3 * (‖z‖ ^ 2 * ‖x‖ ^ 2) ≤ C := by
    dsimp [C]; nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg x),
      mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖x‖)]
  have hC_ge2 : 2 * (‖z‖ * ‖x‖) ≤ C := by
    dsimp [C]; nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg x),
      mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖x‖)]
  have hpsi_bd : ‖tsPsi α z (v • x)‖ ≤ C * (v ^ q + v ^ (2 : ℝ)) := by
    have h1 : ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
    by_cases h1α : 1 ≤ α
    · dsimp [q]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr h1α h).elim]
      simp only [tsPsi_apply, h1α, ↓reduceIte]
      have hquad : ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1 -
          (⟪z, v • x⟫_ℝ : ℂ) * Complex.I‖ ≤ 3 * (v * (‖z‖ * ‖x‖)) ^ 2 := by
        by_cases hle1 : ‖(⟪z, v • x⟫_ℝ : ℂ) * Complex.I‖ ≤ 1
        · have hb := Complex.norm_exp_sub_one_sub_id_le hle1
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hb
          have hsq : |⟪z, v • x⟫_ℝ| ^ 2 ≤ (v * (‖z‖ * ‖x‖)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hθ 2
          nlinarith [sq_nonneg (v * (‖z‖ * ‖x‖))]
        · push Not at hle1; rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs] at hle1
          have h2 : ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1 -
              (⟪z, v • x⟫_ℝ : ℂ) * Complex.I‖ ≤ 2 + |⟪z, v • x⟫_ℝ| :=
            (norm_sub_le _ _).trans (add_le_add h1 (by simp))
          have hsq1 : 1 ≤ v * (‖z‖ * ‖x‖) := hle1.le.trans hθ
          have hsq2 : v * (‖z‖ * ‖x‖) ≤ (v * (‖z‖ * ‖x‖)) ^ 2 := by nlinarith
          nlinarith
      have hle_c1 : ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1 -
          (⟪z, v • x⟫_ℝ : ℂ) * Complex.I‖ ≤ (3 * (‖z‖ ^ 2 * ‖x‖ ^ 2)) * v ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        linarith [show (v * (‖z‖ * ‖x‖)) ^ 2 = (‖z‖ ^ 2 * ‖x‖ ^ 2) * v ^ 2 by ring]
      have h2' : v ^ (2 : ℝ) ≤ v ^ (2 : ℝ) + v ^ (2 : ℝ) := by linarith [Real.rpow_nonneg hv.le 2]
      exact hle_c1.trans (mul_le_mul hC_ge1 h2' (Real.rpow_nonneg hv.le 2) hC0)
    · push Not at h1α; dsimp [q]; rw [ite_eq_left_iff.mpr fun h ↦ (h h1α).elim]
      simp only [tsPsi_apply, not_le.mpr h1α, ↓reduceIte, sub_zero]
      have hlin : ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1‖ ≤ 2 * (v * (‖z‖ * ‖x‖)) := by
        by_cases hle1 : ‖(⟪z, v • x⟫_ℝ : ℂ) * Complex.I‖ ≤ 1
        · have hb := Complex.norm_exp_sub_one_le hle1
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hb
          exact hb.trans (mul_le_mul_of_nonneg_left hθ (by norm_num))
        · push Not at hle1; rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs] at hle1
          linarith [hle1.trans_le hθ]
      have hle_c2 : ‖Complex.exp ((⟪z, v • x⟫_ℝ : ℂ) * Complex.I) - 1‖ ≤
          (2 * (‖z‖ * ‖x‖)) * v ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      have h2' : v ^ (1 : ℝ) ≤ v ^ (1 : ℝ) + v ^ (2 : ℝ) := by linarith [Real.rpow_nonneg hv.le 2]
      exact hle_c2.trans (mul_le_mul hC_ge2 h2' (Real.rpow_nonneg hv.le 1) hC0)
  have hpq : v ^ q * v ^ (s - 1 - α) = v ^ ((q + s - α) - 1) := by
    rw [← Real.rpow_add hv]; congr 1; ring
  have hp2 : v ^ (2 : ℝ) * v ^ (s - 1 - α) = v ^ ((2 + s - α) - 1) := by
    rw [← Real.rpow_add hv]; congr 1; ring
  have hle3 : ‖tsPsi α z (v • x)‖ * (v ^ (s - 1 - α) * Real.exp (-(v ^ p))) ≤
      (C * (v ^ q + v ^ (2 : ℝ))) * (v ^ (s - 1 - α) * Real.exp (-(v ^ p))) :=
    mul_le_mul_of_nonneg_right hpsi_bd (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _))
  have heq3 : (C * (v ^ q + v ^ (2 : ℝ))) * (v ^ (s - 1 - α) * Real.exp (-(v ^ p))) =
      C * (v ^ ((q + s - α) - 1) * Real.exp (-(v ^ p)) +
        v ^ ((2 + s - α) - 1) * Real.exp (-(v ^ p))) := by rw [← hpq, ← hp2]; ring
  exact hle3.trans_eq heq3

private lemma integrable_tsPsi_exp_smul_prod {d : ℕ} {lam α p t : ℝ} (hlam : 0 < lam)
    (hα : α < 2) (hp : 0 < p) (_ht : 0 < t) {R : Measure (Euc d)} (hR : IsRosinskiMeasure α R)
    (z : Euc d) :
    Integrable (Function.uncurry fun (s : ℝ) (y : Euc d) ↦ tsPsi α (Real.exp (-lam * s) • z) y)
      ((volume.restrict (Ioo 0 t)).prod (tsLevyMeasure α p R)) := by
  have hM := isLevyMeasure_tsLevyMeasure hα hp hR
  have : SigmaFinite (tsLevyMeasure α p R) := hM.sigmaFinite
  have h_min : Integrable (fun y : Euc d ↦ min (1 : ℝ) (‖y‖ ^ 2)) (tsLevyMeasure α p R) := by
    have hfin := (isLevyMeasure_iff.mp hM).2
    refine ⟨(continuous_const.min (continuous_norm.pow 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hcongr : (fun y : Euc d ↦ ENNReal.ofReal ‖min (1 : ℝ) (‖y‖ ^ 2)‖) =
        fun y : Euc d ↦ ENNReal.ofReal (min (‖y‖ ^ 2) 1) := by
      ext y; rw [min_comm, Real.norm_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
    rwa [hcongr]
  have h_diff : Integrable (fun y : Euc d ↦ ‖tsPsi α z y - levyKhintchineKernel z y‖)
      (tsLevyMeasure α p R) :=
    ((integrable_tsPsi_tsLevyMeasure hα hp hR z).sub (integrable_levyKhintchineKernel hM z)).norm
  set K : ℝ := 2 + ‖z‖ + 3 * ‖z‖ ^ 2
  have hdom_y : Integrable (fun y : Euc d ↦
      ‖tsPsi α z y - levyKhintchineKernel z y‖ + K * min (1 : ℝ) (‖y‖ ^ 2))
      (tsLevyMeasure α p R) := h_diff.add (h_min.const_mul K)
  have hdom_prod : Integrable (fun q : ℝ × Euc d ↦
      (1 : ℝ) * (‖tsPsi α z q.2 - levyKhintchineKernel z q.2‖ + K * min (1 : ℝ) (‖q.2‖ ^ 2)))
      ((volume.restrict (Ioo 0 t)).prod (tsLevyMeasure α p R)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo 0 t)) := ⟨by simp [Real.volume_Ioo]⟩
    exact (integrable_const (1 : ℝ)).mul_prod hdom_y
  have hcont : Continuous (fun q : ℝ × Euc d ↦ tsPsi α (Real.exp (-lam * q.1) • z) q.2) := by
    simp only [tsPsi_apply]; split_ifs <;> fun_prop
  refine hdom_prod.mono' hcont.aestronglyMeasurable ?_
  have hae : ∀ᵐ q : ℝ × Euc d ∂((volume.restrict (Ioo 0 t)).prod (tsLevyMeasure α p R)),
      q.1 ∈ Ioo 0 t := by
    have h0 : (volume.restrict (Ioo 0 t)) (Ioo 0 t)ᶜ = 0 := by simp
    rw [ae_iff, show {q : ℝ × Euc d | q.1 ∉ Ioo 0 t} = (Ioo 0 t)ᶜ ×ˢ univ by ext q; simp,
      Measure.prod_prod, h0, zero_mul]
  filter_upwards [hae] with q hq
  change ‖tsPsi α (Real.exp (-lam * q.1) • z) q.2‖ ≤ _
  set c := Real.exp (-lam * q.1)
  have hc0 : 0 ≤ c := Real.exp_nonneg _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hq.1])
  have hlin : tsPsi α (c • z) q.2 - levyKhintchineKernel (c • z) q.2 =
      (c : ℂ) * (tsPsi α z q.2 - levyKhintchineKernel z q.2) := by
    simp only [tsPsi_apply, levyKhintchineKernel_def, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm z q.2]; split_ifs <;> push_cast <;> ring
  have hlk := norm_levyKhintchineKernel_le (c • z) q.2
  have hcz_le : ‖c • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc0]; exact mul_le_of_le_one_left (norm_nonneg z) hc1
  have hK_le : 2 + ‖c • z‖ + 3 * ‖c • z‖ ^ 2 ≤ K := by
    dsimp [K]; nlinarith [norm_nonneg (c • z), norm_nonneg z]
  have hmin_nn : 0 ≤ min (1 : ℝ) (‖q.2‖ ^ 2) := le_min zero_le_one (sq_nonneg _)
  rw [one_mul]
  have h1 : ‖tsPsi α (c • z) q.2‖ ≤ ‖tsPsi α (c • z) q.2 - levyKhintchineKernel (c • z) q.2‖ +
      ‖levyKhintchineKernel (c • z) q.2‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (tsPsi α (c • z) q.2 - levyKhintchineKernel (c • z) q.2) (levyKhintchineKernel (c • z) q.2)
  have h2 : ‖tsPsi α (c • z) q.2 - levyKhintchineKernel (c • z) q.2‖ ≤
      ‖tsPsi α z q.2 - levyKhintchineKernel z q.2‖ := by
    rw [hlin, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
    exact mul_le_of_le_one_left (norm_nonneg _) hc1
  exact h1.trans (add_le_add h2 (hlk.trans (mul_le_mul_of_nonneg_right hK_le hmin_nn)))

private lemma inner_uv_swap_eq {d : ℕ} {lam α p t : ℝ} (hlam : 0 < lam) (hα : α < 2)
    (hp : 0 < p) (ht : 0 < t) (z x : Euc d) :
    ((lam : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ) *
        (∫ s in Ioo (0 : ℝ) t, tsPsi α (Real.exp (-lam * s) • z) (u • x)) =
      ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
        ((v⁻¹ * ∫ u in Ioo v (v * Real.exp (lam * t)),
          u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ) := by
  set η := Real.exp (lam * t)
  have hη1 : 1 < η := Real.one_lt_exp_iff.mpr (mul_pos hlam ht)
  have hη0 : 0 < η := zero_lt_one.trans hη1
  have hs_to_v : ∀ u : ℝ, 0 < u →
      ((lam : ℝ) : ℂ) * (∫ s in Ioo (0 : ℝ) t, tsPsi α (Real.exp (-lam * s) • z) (u • x)) =
        ∫ v in Ioo (u * Real.exp (-lam * t)) u, tsPsi α z (v • x) * ((v⁻¹ : ℝ) : ℂ) := by
    intro u hu
    let φ : ℝ → ℝ := fun s ↦ u * Real.exp (-lam * s)
    have himg : φ '' Ioo (0 : ℝ) t = Ioo (u * Real.exp (-lam * t)) u := by
      ext v; constructor
      · rintro ⟨s, ⟨hs0, hst⟩, rfl⟩
        have hexp0 : Real.exp (-lam * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        exact ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hu,
          (mul_lt_mul_of_pos_left hexp0 hu).trans_eq (mul_one u)⟩
      · rintro ⟨hv1, hv2⟩
        have hv0 : 0 < v := (mul_pos hu (Real.exp_pos _)).trans hv1
        have hlt1 : v / u < 1 := (div_lt_one hu).mpr hv2
        have hgt : Real.exp (-lam * t) < v / u := (lt_div_iff₀' hu).mpr hv1
        refine ⟨-Real.log (v / u) / lam, ⟨?_, ?_⟩, ?_⟩
        · exact div_pos (neg_pos.mpr (Real.log_neg (div_pos hv0 hu) hlt1)) hlam
        · rw [div_lt_iff₀ hlam]
          have hlog := Real.log_lt_log (Real.exp_pos _) hgt
          rw [Real.log_exp] at hlog; linarith
        · dsimp only [φ]
          rw [show -lam * (-Real.log (v / u) / lam) = Real.log (v / u) by field_simp [hlam.ne'],
            Real.exp_log (div_pos hv0 hu), mul_div_cancel₀ _ hu.ne']
    have hderiv : ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivWithinAt φ (-(lam * (u * Real.exp (-lam * s)))) (Ioo 0 t) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun r : ℝ ↦ -lam * r) (-lam) s := by
        simpa [mul_one] using (hasDerivAt_id s).const_mul (-lam)
      exact ((hd1.exp.const_mul u).congr_deriv (by ring)).hasDerivWithinAt
    have hinj : InjOn φ (Ioo (0 : ℝ) t) := fun s₁ _ s₂ _ h ↦ by
      dsimp only [φ] at h
      have := Real.exp_injective (mul_left_cancel₀ hu.ne' h)
      exact mul_left_cancel₀ (neg_ne_zero.mpr hlam.ne') this
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have hpos : 0 < lam * (u * Real.exp (-lam * s)) := mul_pos hlam (mul_pos hu (Real.exp_pos _))
    rw [abs_neg, abs_of_pos hpos, Complex.real_smul, tsPsi_smul, smul_smul,
      show Real.exp (-lam * s) * u = u * Real.exp (-lam * s) by ring]
    dsimp only [φ]
    have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have he_c : ((Real.exp (-lam * s) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    push_cast
    rw [show Complex.exp (-(lam : ℂ) * (s : ℂ)) = ((Real.exp (-lam * s) : ℝ) : ℂ) by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]]
    field_simp [hu_c, he_c]
  rw [← integral_const_mul]
  have hcongr1 : ∀ u ∈ Ioi (0 : ℝ),
      ((lam : ℝ) : ℂ) * (((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ) *
        (∫ s in Ioo (0 : ℝ) t, tsPsi α (Real.exp (-lam * s) • z) (u • x))) =
      ∫ v in Ioo (u * Real.exp (-lam * t)) u,
        tsPsi α z (v • x) * ((v⁻¹ * (u ^ (-1 - α) * Real.exp (-(u ^ p))) : ℝ) : ℂ) := by
    intro u hu; rw [mul_left_comm, hs_to_v u hu, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr1]
  let S : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 * Real.exp (-lam * t) < q.2 ∧ q.2 < q.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt (measurable_fst.mul measurable_const) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))
  let G : ℝ × ℝ → ℂ := fun q ↦
    tsPsi α z (q.2 • x) * ((q.2⁻¹ * (q.1 ^ (-1 - α) * Real.exp (-(q.1 ^ p))) : ℝ) : ℂ)
  have hG_meas : Measurable (S.indicator G) :=
    (((by simp only [tsPsi_apply]; split_ifs <;> fun_prop :
        Continuous fun q : ℝ × ℝ ↦ tsPsi α z (q.2 • x)).measurable.mul
      (Complex.measurable_ofReal.comp (by fun_prop))).indicator hS)
  have hS_iff : ∀ u v : ℝ, (u, v) ∈ S ↔ 0 < v ∧ v < u ∧ u < v * η := by
    intro u v; simp only [S, mem_ofPred_eq]; constructor
    · rintro ⟨hu, h1, h2⟩
      refine ⟨(mul_pos hu (Real.exp_pos _)).trans h1, h2, ?_⟩
      have hmul := mul_lt_mul_of_pos_right h1 hη0
      rwa [mul_assoc, show Real.exp (-lam * t) * η = 1 by dsimp [η]; rw [← Real.exp_add]; simp,
        mul_one] at hmul
    · rintro ⟨hv, h1, h2⟩
      refine ⟨hv.trans h1, ?_, h1⟩
      have hmul := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-lam * t))
      rwa [mul_assoc, show η * Real.exp (-lam * t) = 1 by dsimp [η]; rw [← Real.exp_add]; simp,
        mul_one] at hmul
  have hSG_int : Integrable (Function.uncurry fun u v : ℝ ↦ S.indicator G (u, v))
      (volume.prod volume) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_iff_norm]
    have hswap_lint : (∫⁻ a : ℝ × ℝ,
          ENNReal.ofReal ‖Function.uncurry (fun u v : ℝ ↦ S.indicator G (u, v)) a‖
          ∂(volume.prod volume)) =
        ∫⁻ v : ℝ, ∫⁻ u : ℝ, ENNReal.ofReal ‖S.indicator G (u, v)‖ :=
      lintegral_prod_symm (fun a : ℝ × ℝ ↦ ENNReal.ofReal ‖S.indicator G a‖)
        hG_meas.norm.ennreal_ofReal.aemeasurable
    rw [hswap_lint]
    set C : ℝ := (η - 1) * max 1 (η ^ (-1 - α))
    have hC0 : 0 ≤ C := mul_nonneg (sub_nonneg.mpr hη1.le) (le_max_left 1 _ |> le_trans zero_le_one)
    have hbase := integrableOn_tsPsi_rpow_exp_shift (s := 0) hα hp le_rfl z x
    have hbase_fin : HasFiniteIntegral (fun v : ℝ ↦ (C : ℂ) *
        (tsPsi α z (v • x) * ((v ^ (0 - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ)))
        (volume.restrict (Ioi 0)) := (hbase.const_mul (C : ℂ)).2
    rw [hasFiniteIntegral_iff_norm] at hbase_fin
    have hle : (∫⁻ v, ∫⁻ u, ENNReal.ofReal ‖S.indicator G (u, v)‖) ≤
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal
          ‖(C : ℂ) * (tsPsi α z (v • x) * ((v ^ (0 - 1 - α) * Real.exp (-(v ^ p)) : ℝ) : ℂ))‖ := by
      rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_mono fun v ↦ ?_
      by_cases hv : 0 < v
      · rw [indicator_of_mem hv]
        have hslice : (fun u : ℝ ↦ ENNReal.ofReal ‖S.indicator G (u, v)‖) =
            (Ioo v (v * η)).indicator fun u ↦ ENNReal.ofReal ‖G (u, v)‖ := by
          ext u; by_cases hu : u ∈ Ioo v (v * η)
          · rw [indicator_of_mem hu, indicator_of_mem ((hS_iff u v).mpr ⟨hv, hu.1, hu.2⟩)]
          · rw [indicator_of_notMem hu,
              indicator_of_notMem (fun h ↦ hu ⟨((hS_iff u v).mp h).2.1, ((hS_iff u v).mp h).2.2⟩),
              norm_zero, ENNReal.ofReal_zero]
        rw [hslice, lintegral_indicator measurableSet_Ioo]
        have hbound_u : ∀ u ∈ Ioo v (v * η), ENNReal.ofReal ‖G (u, v)‖ ≤
            ENNReal.ofReal (v⁻¹ * max 1 (η ^ (-1 - α)) *
              (‖tsPsi α z (v • x)‖ * (v ^ (-1 - α) * Real.exp (-(v ^ p))))) := by
          intro u hu
          have hu0 : 0 < u := hv.trans hu.1
          refine ENNReal.ofReal_le_ofReal ?_; dsimp only [G]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hv.le)
            (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_nonneg _)))]
          have hu_rpow : u ^ (-1 - α) ≤ max 1 (η ^ (-1 - α)) * v ^ (-1 - α) := by
            rcases le_or_gt (-1 - α) 0 with hexp | hexp
            · calc u ^ (-1 - α) ≤ v ^ (-1 - α) := Real.rpow_le_rpow_of_nonpos hv hu.1.le hexp
                _ = 1 * v ^ (-1 - α) := (one_mul _).symm
                _ ≤ max 1 (η ^ (-1 - α)) * v ^ (-1 - α) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hv.le _)
            · calc u ^ (-1 - α) ≤ (v * η) ^ (-1 - α) := Real.rpow_le_rpow hu0.le hu.2.le hexp.le
                _ = η ^ (-1 - α) * v ^ (-1 - α) := by rw [Real.mul_rpow hv.le hη0.le, mul_comm]
                _ ≤ max 1 (η ^ (-1 - α)) * v ^ (-1 - α) :=
                    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hv.le _)
          have hu_exp : Real.exp (-(u ^ p)) ≤ Real.exp (-(v ^ p)) :=
            Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow hv.le hu.1.le hp.le))
          have h1 := mul_le_mul hu_rpow hu_exp (Real.exp_nonneg _)
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hv.le _))
          have hle_u : ‖tsPsi α z (v • x)‖ * (v⁻¹ * (u ^ (-1 - α) * Real.exp (-(u ^ p)))) ≤
              ‖tsPsi α z (v • x)‖ *
                (v⁻¹ * (max 1 (η ^ (-1 - α)) * v ^ (-1 - α) * Real.exp (-(v ^ p)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hv.le)) (norm_nonneg _)
          exact hle_u.trans_eq (by ring)
        refine (setLIntegral_mono' measurableSet_Ioo hbound_u).trans ?_
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC0, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _)), zero_sub]
        dsimp only [C]
        have hvv : v⁻¹ * (v * η - v) = η - 1 := by field_simp [hv.ne']
        have heq_v : v⁻¹ * max 1 (η ^ (-1 - α)) *
              (‖tsPsi α z (v • x)‖ * (v ^ (-1 - α) * Real.exp (-(v ^ p)))) * (v * η - v) =
            (v⁻¹ * (v * η - v)) * max 1 (η ^ (-1 - α)) *
              (‖tsPsi α z (v • x)‖ * (v ^ (-1 - α) * Real.exp (-(v ^ p)))) := by ring
        exact (heq_v.trans (by rw [hvv])).le
      · rw [indicator_of_notMem hv]
        refine le_of_eq ((lintegral_eq_zero_iff (hG_meas.norm.ennreal_ofReal.comp
          (measurable_id.prodMk measurable_const))).mpr (Eventually.of_forall fun u ↦ ?_))
        have hnot : (u, v) ∉ S := fun h ↦ hv ((hS_iff u v).mp h).1
        simp only [Function.comp_def, id_eq, indicator_of_notMem hnot, norm_zero,
          ENNReal.ofReal_zero, Pi.zero_apply]
    exact lt_of_le_of_lt hle hbase_fin
  have hlhs : (∫ u in Ioi (0 : ℝ), ∫ v in Ioo (u * Real.exp (-lam * t)) u, G (u, v)) =
      ∫ u, ∫ v, S.indicator G (u, v) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : 0 < u
    · rw [indicator_of_mem hu, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ Ioo (u * Real.exp (-lam * t)) u
      · rw [indicator_of_mem hv]; exact (indicator_of_mem (⟨hu, hv.1, hv.2⟩ : (u, v) ∈ S) G).symm
      · rw [indicator_of_notMem hv]
        exact (indicator_of_notMem (fun (h : (u, v) ∈ S) ↦ hv ⟨h.2.1, h.2.2⟩) G).symm
    · rw [indicator_of_notMem hu]; symm
      exact integral_eq_zero_of_ae (Eventually.of_forall fun v ↦
        indicator_of_notMem (fun (h : (u, v) ∈ S) ↦ hu h.1) G)
  have hrhs : (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
        ((v⁻¹ * ∫ u in Ioo v (v * η), u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) =
      ∫ v, ∫ u, S.indicator G (u, v) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    by_cases hv : 0 < v
    · rw [indicator_of_mem hv]
      have hrew : tsPsi α z (v • x) *
          ((v⁻¹ * ∫ u in Ioo v (v * η), u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ) =
          ∫ u in Ioo v (v * η), G (u, v) := by
        rw [← integral_const_mul, ← integral_complex_ofReal, ← integral_const_mul]
      rw [hrew, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Ioo v (v * η)
      · rw [indicator_of_mem hu]; exact (indicator_of_mem ((hS_iff u v).mpr ⟨hv, hu.1,
        hu.2⟩) G).symm
      · rw [indicator_of_notMem hu]
        exact (indicator_of_notMem (fun h ↦ hu ⟨((hS_iff u v).mp h).2.1, ((hS_iff u v).mp h).2.2⟩)
          G).symm
    · rw [indicator_of_notMem hv]; symm
      exact integral_eq_zero_of_ae (Eventually.of_forall fun u ↦
        indicator_of_notMem (fun h ↦ hv ((hS_iff u v).mp h).1) G)
  rw [hlhs, hrhs, integral_integral_swap hSG_int]

theorem integral_tsLevy_exp_smul_eq {d : ℕ} {lam α p t : ℝ} (hlam : 0 < lam)
    (hα : α < 2) (hp : 0 < p) (ht : 0 < t) {R : Measure (EuclideanSpace ℝ (Fin d))}
    (hR : IsRosinskiMeasure α R) (z : EuclideanSpace ℝ (Fin d)) :
    ((lam : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t,
        (∫ y, tsPsi α (Real.exp (-lam * s) • z) y ∂(tsLevyMeasure α p R)) =
      ∫ x, (∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
        ((v⁻¹ * ∫ u in Ioo v (v * Real.exp (lam * t)),
          u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ)) ∂R := by
  have := hR.isFiniteMeasure
  have : SigmaFinite (tsLevyMeasure α p R) := (isLevyMeasure_tsLevyMeasure hα hp hR).sigmaFinite
  have hprod := integrable_tsPsi_exp_smul_prod hlam hα hp ht hR z
  have hswap := integral_integral_swap hprod
  have hts_eq := integral_tsLevyMeasure α p R hprod.integral_prod_right
  dsimp only [Function.uncurry] at hts_eq
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  change ((lam : ℝ) : ℂ) * ∫ s, ∫ y, tsPsi α (Real.exp (-lam * s) • z) y
      ∂(tsLevyMeasure α p R) ∂(volume.restrict (Ioo 0 t)) = _
  rw [hswap, hts_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  have hrew : (∫ u in Ioi (0 : ℝ), (u ^ (-1 - α) * Real.exp (-(u ^ p))) •
      ∫ s in Ioo (0 : ℝ) t, tsPsi α (Real.exp (-lam * s) • z) (u • x)) =
      ∫ u in Ioi (0 : ℝ), ((u ^ (-1 - α) * Real.exp (-(u ^ p)) : ℝ) : ℂ) *
        ∫ s in Ioo (0 : ℝ) t, tsPsi α (Real.exp (-lam * s) • z) (u • x) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [Complex.real_smul]
  rw [hrew]; exact inner_uv_swap_eq hlam hα hp ht z x

/-! ### Section 4: Term-by-Term Integral Identities for Lemma 6.1 -/

theorem outs_term0_eq {d : ℕ} {lam α p t : ℝ} (hlam : 0 < lam) (hα : α < 2) (hp : 0 < p)
    (ht : 0 < t) {R : Measure (EuclideanSpace ℝ (Fin d))} (hR : IsRosinskiMeasure α R)
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((Real.exp (-α * lam * t) * expQuot (lam * t) α : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((v ^ (-1 - α) * Real.exp (-(v ^ p * Real.exp (lam * t) ^ p)) : ℝ) : ℂ)) R ∧
    (∫ x, (((Real.exp (-α * lam * t) * expQuot (lam * t) α : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((v ^ (-1 - α) * Real.exp (-(v ^ p * Real.exp (lam * t) ^ p)) : ℝ) : ℂ)) ∂R =
      ∫ x, (∫ w in Ioi (0 : ℝ), tsPsi α (Real.exp (-lam * t) • z) (w • x) *
        ((w ^ (-1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) ∂(outsRosinski0 lam α t R)) := by
  have := hR.isFiniteMeasure
  set η := Real.exp (lam * t)
  have hmeas : Measurable (fun q : Euc d × ℝ ↦ q.2 • q.1) :=
    (continuous_snd.smul continuous_fst).measurable
  have hi_base := integrable_tsPsi_tsLevyMeasure hα hp hR (Real.exp (-lam * t) • z)
  rw [tsLevyMeasure_def, integrable_map_measure hi_base.aestronglyMeasurable
    hmeas.aemeasurable] at hi_base
  have h1_int : Integrable (fun x : Euc d ↦
      ∫ w in Ioi (0 : ℝ), tsPsi α (Real.exp (-lam * t) • z) (w • x) *
        ((w ^ (-1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) R := by
    refine hi_base.integral_prod_left.congr (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [tsRadialMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (by fun_prop : Measurable fun r : ℝ ↦ r ^ (-1 - α) * Real.exp (-(r ^ p))).aemeasurable]
    · exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
        rw [Function.comp_apply, Complex.real_smul, mul_comm]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using
        mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_nonneg _)
  have hpt : ∀ x : Euc d,
      ((expQuot (lam * t) α : ℝ) : ℂ) *
        (∫ w in Ioi (0 : ℝ), tsPsi α (Real.exp (-lam * t) • z) (w • x) *
          ((w ^ (-1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) =
      ((Real.exp (-α * lam * t) * expQuot (lam * t) α : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((v ^ (-1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ) := by
    intro x
    have hsub := integral_comp_mul_left_Ioi' (fun v : ℝ ↦ tsPsi α z (v • x) *
      ((v ^ (-1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ)) 0 (Real.exp_pos (-lam * t))
    rw [mul_zero, Complex.real_smul] at hsub
    have hcongr : (∫ w in Ioi (0 : ℝ), tsPsi α (Real.exp (-lam * t) • z) (w • x) *
          ((w ^ (-1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) =
        ((Real.exp (-α * lam * t) : ℝ) : ℂ) * ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
            ((v ^ (-1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ) := by
      have hrew_lhs : (∫ w in Ioi (0 : ℝ), tsPsi α (Real.exp (-lam * t) • z) (w • x) *
            ((w ^ (-1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) =
          ∫ w in Ioi (0 : ℝ), tsPsi α z ((Real.exp (-lam * t) * w) • x) *
            ((w ^ (-1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by rw [tsPsi_smul, smul_smul]
      have hconst : ((Real.exp (-α * lam * t) : ℝ) : ℂ) * (((Real.exp (-lam * t) : ℝ) : ℂ) *
            ∫ v in Ioi (0 : ℝ), tsPsi α z ((Real.exp (-lam * t) * v) • x) *
              (((Real.exp (-lam * t) * v) ^ (-1 - α) *
                Real.exp (-((Real.exp (-lam * t) * v) ^ p * η ^ p)) : ℝ) : ℂ)) =
          ∫ w in Ioi (0 : ℝ), ((Real.exp (-α * lam * t) : ℝ) : ℂ) *
            (((Real.exp (-lam * t) : ℝ) : ℂ) * (tsPsi α z ((Real.exp (-lam * t) * w) • x) *
              (((Real.exp (-lam * t) * w) ^ (-1 - α) *
                Real.exp (-((Real.exp (-lam * t) * w) ^ p * η ^ p)) : ℝ) : ℂ))) := by
        rw [← integral_const_mul, ← integral_const_mul]
      rw [hrew_lhs, ← hsub, hconst]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hpow_r : Real.exp (-α * lam * t) * (Real.exp (-lam * t) *
          ((Real.exp (-lam * t) * w) ^ (-1 - α) *
            Real.exp (-((Real.exp (-lam * t) * w) ^ p * η ^ p)))) =
          w ^ (-1 - α) * Real.exp (-(w ^ p)) := by
        rw [Real.mul_rpow (Real.exp_nonneg _) hw.le, Real.mul_rpow (Real.exp_nonneg _) hw.le,
          ← Real.exp_mul, ← Real.exp_mul]
        have he1 : Real.exp (-α * lam * t) *
            (Real.exp (-lam * t) * Real.exp (-lam * t * (-1 - α))) = 1 := by
          rw [← Real.exp_add, ← Real.exp_add,
            show -α * lam * t + (-lam * t + -lam * t * (-1 - α)) = 0 by ring, Real.exp_zero]
        have he2 : Real.exp (-lam * t * p) * η ^ p = 1 := by
          dsimp [η]; rw [← Real.exp_mul, ← Real.exp_add,
            show -lam * t * p + lam * t * p = 0 by ring, Real.exp_zero]
        have h1' : Real.exp (-α * lam * t) * (Real.exp (-lam * t) *
              (Real.exp (-lam * t * (-1 - α)) * w ^ (-1 - α) *
                Real.exp (-(Real.exp (-lam * t * p) * w ^ p * η ^ p)))) =
            (Real.exp (-α * lam * t) * (Real.exp (-lam * t) * Real.exp (-lam * t * (-1 - α)))) *
                (w ^ (-1 - α) * Real.exp (-((Real.exp (-lam * t * p) * η ^ p) * w ^ p))) := by ring
        rw [h1', he1, he2, one_mul, one_mul]
      have hpow : tsPsi α z ((Real.exp (-lam * t) * w) • x) *
            ((w ^ (-1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ) =
          ((Real.exp (-α * lam * t) : ℝ) : ℂ) * (((Real.exp (-lam * t) : ℝ) : ℂ) *
            (tsPsi α z ((Real.exp (-lam * t) * w) • x) *
              (((Real.exp (-lam * t) * w) ^ (-1 - α) *
                Real.exp (-((Real.exp (-lam * t) * w) ^ p * η ^ p)) : ℝ) : ℂ))) := by
        rw [← hpow_r]; push_cast; ring
      exact hpow
    rw [hcongr, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (expQuot _ _)]
  refine ⟨(h1_int.const_mul ((expQuot (lam * t) α : ℝ) : ℂ)).congr (Eventually.of_forall hpt), ?_⟩
  rw [outsRosinski0_def, integral_smul_measure,
    ENNReal.toReal_ofReal (expQuot_pos (mul_pos hlam ht) α).le, Complex.real_smul,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (hpt x).symm)

theorem outs_termN_eq {d : ℕ} {lam α p t : ℝ} (_hlam : 0 < lam) (hα : α < 2) (hp : 0 < p)
    (_ht : 0 < t) {R : Measure (EuclideanSpace ℝ (Fin d))} (hR : IsRosinskiMeasure α R)
    (z : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : n ∈ Finset.Icc 1 (outsGamma α p - 1)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((Real.exp (lam * t * ((n : ℝ) * p - α)) * outsKappa lam α p t n : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * Real.exp (lam * t) ^ p)) : ℝ) : ℂ))
      R ∧
    ((∫ x, (∫ w in Ioi (0 : ℝ),
        tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
          ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ))
            ∂(outsRosinskiN lam α p t R n)) -
      (⟪outsDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I =
      ∫ x, (((Real.exp (lam * t * ((n : ℝ) * p - α)) * outsKappa lam α p t n : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * Real.exp (lam * t) ^ p)) : ℝ) : ℂ))
        ∂R) := by
  have := hR.isFiniteMeasure
  set η := Real.exp (lam * t)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hnp : 0 < (n : ℝ) * p := mul_pos (by linarith) hp
  have hαn_lt : α - (n : ℝ) * p < 2 := by linarith
  have hmeas : Measurable (fun q : Euc d × ℝ ↦ q.2 • q.1) :=
    (continuous_snd.smul continuous_fst).measurable
  have hpt : ∀ x : Euc d,
      ((outsKappa lam α p t n : ℝ) : ℂ) *
        ((∫ w in Ioi (0 : ℝ), tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
          ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) -
        (if 1 ≤ α ∧ α < 1 + (n : ℝ) * p then
          ((Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p) : ℝ) : ℂ) *
            ((⟪z, x⟫_ℝ : ℂ) * Complex.I)
        else 0)) =
      ((Real.exp (lam * t * ((n : ℝ) * p - α)) * outsKappa lam α p t n : ℝ) : ℂ) *
        ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
          ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ) := by
    intro x
    have hsub_w : (∫ w in Ioi (0 : ℝ), tsPsi α z ((Real.exp (-lam * t) * w) • x) *
          ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) =
        ((Real.exp (lam * t * ((n : ℝ) * p - α)) : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), tsPsi α z (v • x) *
            ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ) := by
      have hsub := integral_comp_mul_left_Ioi' (fun v : ℝ ↦ tsPsi α z (v • x) *
        ((v ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(v ^ p * η ^ p)) : ℝ) : ℂ))
        0 (Real.exp_pos (-lam * t))
      rw [mul_zero, Complex.real_smul] at hsub
      have hconst : ((Real.exp (lam * t * ((n : ℝ) * p - α)) : ℝ) : ℂ) *
          (((Real.exp (-lam * t) : ℝ) : ℂ) *
            ∫ v in Ioi (0 : ℝ), tsPsi α z ((Real.exp (-lam * t) * v) • x) *
              (((Real.exp (-lam * t) * v) ^ ((n : ℝ) * p - 1 - α) *
                Real.exp (-((Real.exp (-lam * t) * v) ^ p * η ^ p)) : ℝ) : ℂ)) =
          ∫ w in Ioi (0 : ℝ), ((Real.exp (lam * t * ((n : ℝ) * p - α)) : ℝ) : ℂ) *
            (((Real.exp (-lam * t) : ℝ) : ℂ) * (tsPsi α z ((Real.exp (-lam * t) * w) • x) *
              (((Real.exp (-lam * t) * w) ^ ((n : ℝ) * p - 1 - α) *
                Real.exp (-((Real.exp (-lam * t) * w) ^ p * η ^ p)) : ℝ) : ℂ))) := by
        rw [← integral_const_mul, ← integral_const_mul]
      rw [← hsub, hconst]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hpow_r : Real.exp (lam * t * ((n : ℝ) * p - α)) * (Real.exp (-lam * t) *
          ((Real.exp (-lam * t) * w) ^ ((n : ℝ) * p - 1 - α) *
            Real.exp (-((Real.exp (-lam * t) * w) ^ p * η ^ p)))) =
          w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) := by
        rw [Real.mul_rpow (Real.exp_nonneg _) hw.le, Real.mul_rpow (Real.exp_nonneg _) hw.le,
          ← Real.exp_mul, ← Real.exp_mul]
        have he1 : Real.exp (lam * t * ((n : ℝ) * p - α)) *
            (Real.exp (-lam * t) * Real.exp (-lam * t * ((n : ℝ) * p - 1 - α))) = 1 := by
          rw [← Real.exp_add, ← Real.exp_add,
            show lam * t * ((n : ℝ) * p - α) + (-lam * t + -lam * t * ((n : ℝ) * p - 1 - α)) = 0
              by ring, Real.exp_zero]
        have he2 : Real.exp (-lam * t * p) * η ^ p = 1 := by
          dsimp [η]; rw [← Real.exp_mul, ← Real.exp_add,
            show -lam * t * p + lam * t * p = 0 by ring, Real.exp_zero]
        have h1' : Real.exp (lam * t * ((n : ℝ) * p - α)) * (Real.exp (-lam * t) *
              (Real.exp (-lam * t * ((n : ℝ) * p - 1 - α)) * w ^ ((n : ℝ) * p - 1 - α) *
                Real.exp (-(Real.exp (-lam * t * p) * w ^ p * η ^ p)))) =
            (Real.exp (lam * t * ((n : ℝ) * p - α)) * (Real.exp (-lam * t) *
                Real.exp (-lam * t * ((n : ℝ) * p - 1 - α)))) *
                (w ^ ((n : ℝ) * p - 1 - α) *
                  Real.exp (-((Real.exp (-lam * t * p) * η ^ p) * w ^ p))) := by ring
        rw [h1', he1, he2, one_mul, one_mul]
      have hpow : tsPsi α z ((Real.exp (-lam * t) * w) • x) *
            ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ) =
          ((Real.exp (lam * t * ((n : ℝ) * p - α)) : ℝ) : ℂ) * (((Real.exp (-lam * t) : ℝ) : ℂ) *
            (tsPsi α z ((Real.exp (-lam * t) * w) • x) *
              (((Real.exp (-lam * t) * w) ^ ((n : ℝ) * p - 1 - α) *
                Real.exp (-((Real.exp (-lam * t) * w) ^ p * η ^ p)) : ℝ) : ℂ))) := by
        rw [← hpow_r]; push_cast; ring
      exact hpow
    have hψ_diff : ∀ w : ℝ, 0 < w →
        tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
          ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ) -
        (if 1 ≤ α ∧ α < 1 + (n : ℝ) * p then
          ((⟪Real.exp (-lam * t) • z, w • x⟫_ℝ : ℂ) * Complex.I) *
            ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)
        else 0) =
        tsPsi α z ((Real.exp (-lam * t) * w) • x) *
          ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ) := by
      intro w _; rw [← tsPsi_smul, smul_smul]
      simp only [tsPsi_apply, real_inner_smul_left, real_inner_smul_right]
      by_cases h1 : 1 ≤ α
      · by_cases hlt : α < 1 + (n : ℝ) * p
        · simp only [h1, hlt, and_self, ↓reduceIte, show ¬ 1 ≤ α - (n : ℝ) * p by linarith,
            sub_zero]; push_cast; ring
        · push Not at hlt
          simp only [h1, not_lt.mpr hlt, and_false, ↓reduceIte,
            show 1 ≤ α - (n : ℝ) * p by linarith, sub_zero]; push_cast; ring
      · simp only [h1, false_and, ↓reduceIte, show ¬ 1 ≤ α - (n : ℝ) * p by linarith, sub_zero]
        push_cast; congr 1; ring
    by_cases h1 : 1 ≤ α ∧ α < 1 + (n : ℝ) * p
    · have hspos : 0 < 1 - α + (n : ℝ) * p := by linarith [h1.2]
      have hgam := integral_rpow_sub_one_mul_exp_neg_rpow hp hspos
      have hp1 : ∀ w : ℝ, 0 < w →
          w * w ^ ((n : ℝ) * p - 1 - α) = w ^ ((1 - α + (n : ℝ) * p) - 1) := fun w hw ↦ by
        conv_lhs => lhs; rw [← Real.rpow_one w]
        rw [← Real.rpow_add hw]; congr 1; ring
      have h2_eq : ((Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p) : ℝ) : ℂ) *
          ((⟪z, x⟫_ℝ : ℂ) * Complex.I) =
          ∫ w in Ioi (0 : ℝ), ((⟪Real.exp (-lam * t) • z, w • x⟫_ℝ : ℂ) * Complex.I) *
            ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ) := by
        have hrew : ∫ w in Ioi (0 : ℝ), ((⟪Real.exp (-lam * t) • z, w • x⟫_ℝ : ℂ) * Complex.I) *
              ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ) =
            ∫ w in Ioi (0 : ℝ), ((w ^ ((1 - α + (n : ℝ) * p) - 1) * Real.exp (-(w ^ p)) : ℝ) : ℂ) *
              (((Real.exp (-lam * t) : ℝ) : ℂ) * ((⟪z, x⟫_ℝ : ℂ) * Complex.I)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
          rw [real_inner_smul_left, real_inner_smul_right, ← hp1 w hw]; push_cast; ring
        rw [hrew, integral_mul_const, integral_complex_ofReal, hgam]; push_cast; ring
      have hint_w1 : IntegrableOn (fun w : ℝ ↦
          tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
            ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) (Ioi 0) :=
        (integrableOn_tsPsi_rpow_exp_shift hαn_lt hp le_rfl (Real.exp (-lam * t) • z) x).congr_fun
          (fun w _ ↦ by rw [show (0 : ℝ) - 1 - (α - (n : ℝ) * p) = (n : ℝ) * p - 1 - α by ring])
          measurableSet_Ioi
      have hint_w2 : IntegrableOn (fun w : ℝ ↦
          ((⟪Real.exp (-lam * t) • z, w • x⟫_ℝ : ℂ) * Complex.I) *
            ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) (Ioi 0) := by
        have hi : IntegrableOn (fun w : ℝ ↦ w ^ ((1 - α + (n : ℝ) * p) - 1) *
            Real.exp (-(w ^ p))) (Ioi 0) := by
          by_contra hni
          exact (mul_pos (inv_pos.mpr hp) (Real.Gamma_pos_of_pos (div_pos hspos hp))).ne'
            (hgam ▸ MeasureTheory.integral_undef hni)
        refine (hi.const_mul (‖Real.exp (-lam * t) • z‖ * ‖x‖)).mono'
          (by fun_prop : Measurable _).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w (hw : 0 < w) ↦ ?_))
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hw.le _) (Real.exp_nonneg _)),
          Real.norm_eq_abs, real_inner_smul_right, abs_mul, abs_of_pos hw]
        have hle1 : w * |⟪Real.exp (-lam * t) • z, x⟫_ℝ| *
              (w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p))) ≤
            w * (‖Real.exp (-lam * t) • z‖ * ‖x‖) *
              (w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hw.le)
            (mul_nonneg (Real.rpow_nonneg hw.le _) (Real.exp_nonneg _))
        have heq1 : w * (‖Real.exp (-lam * t) • z‖ * ‖x‖) *
              (w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p))) = ‖Real.exp (-lam * t) • z‖ *
              ‖x‖ * (w ^ ((1 - α + (n : ℝ) * p) - 1) * Real.exp (-(w ^ p))) := by
          rw [← hp1 w hw]; ring
        exact hle1.trans_eq heq1
      simp only [h1, and_self, ↓reduceIte]
      rw [h2_eq, ← integral_sub hint_w1 hint_w2, setIntegral_congr_fun measurableSet_Ioi fun w hw ↦
        by have h := hψ_diff w hw; simp only [h1, and_self, ↓reduceIte] at h; exact h,
        hsub_w, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (outsKappa _ _ _ _ _)]
    · simp only [h1, ↓reduceIte, sub_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
        have h := hψ_diff w hw; simp only [h1, ↓reduceIte, sub_zero] at h; exact h,
        hsub_w, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (outsKappa _ _ _ _ _)]
  have hcoeff_nn : 0 ≤ outsKappa lam α p t n := outsKappa_nonneg hp n
  have hi_base := integrable_tsPsi_tsLevyMeasure hαn_lt hp (hR.mono (by linarith))
    (Real.exp (-lam * t) • z)
  rw [tsLevyMeasure_def, integrable_map_measure hi_base.aestronglyMeasurable
    hmeas.aemeasurable] at hi_base
  have h1_int : Integrable (fun x : Euc d ↦
      ∫ w in Ioi (0 : ℝ), tsPsi (α - (n : ℝ) * p) (Real.exp (-lam * t) • z) (w • x) *
        ((w ^ ((n : ℝ) * p - 1 - α) * Real.exp (-(w ^ p)) : ℝ) : ℂ)) R := by
    refine hi_base.integral_prod_left.congr (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [tsRadialMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (by fun_prop : Measurable fun r : ℝ ↦
        r ^ (-1 - (α - (n : ℝ) * p)) * Real.exp (-(r ^ p))).aemeasurable]
    · refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      rw [Function.comp_apply, Complex.real_smul, mul_comm,
        show -1 - (α - (n : ℝ) * p) = (n : ℝ) * p - 1 - α by ring]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using
        mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_nonneg _)
  have h2_int : Integrable (fun x : Euc d ↦
      if 1 ≤ α ∧ α < 1 + (n : ℝ) * p then
        ((Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p) : ℝ) : ℂ) *
          ((⟪z, x⟫_ℝ : ℂ) * Complex.I)
      else 0) R := by
    by_cases h1 : 1 ≤ α ∧ α < 1 + (n : ℝ) * p
    · simp only [h1, and_self, ↓reduceIte]
      exact ((((innerSL ℝ z).integrable_comp (hR.integrable_id h1.1)).ofReal).mul_const
        Complex.I).const_mul _
    · simp [h1]
  have hdrift_eq : (⟪outsDriftShiftN lam α p t R n, z⟫_ℝ : ℂ) * Complex.I =
      ((outsKappa lam α p t n : ℝ) : ℂ) *
        ∫ x, (if 1 ≤ α ∧ α < 1 + (n : ℝ) * p then
          ((Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p) : ℝ) : ℂ) *
            ((⟪z, x⟫_ℝ : ℂ) * Complex.I)
        else 0) ∂R := by
    by_cases h1 : 1 ≤ α ∧ α < 1 + (n : ℝ) * p
    · simp only [outsDriftShiftN_def, h1, and_self, ↓reduceIte, real_inner_smul_left,
        outsRosinskiN_def, integral_smul_measure, ENNReal.toReal_ofReal hcoeff_nn]
      have hcomm : ⟪∫ x, x ∂R, z⟫_ℝ = ∫ x, ⟪z, x⟫_ℝ ∂R := by
        rw [real_inner_comm]; exact ((innerSL ℝ z).integral_comp_comm (hR.integrable_id h1.1)).symm
      rw [hcomm]
      have hrw : (fun x : Euc d ↦
          ((Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p) : ℝ) : ℂ) *
            ((⟪z, x⟫_ℝ : ℂ) * Complex.I)) = fun x : Euc d ↦
          (((Real.exp (-lam * t) * p⁻¹ * Real.Gamma ((1 - α + (n : ℝ) * p) / p) : ℝ) : ℂ) *
            Complex.I) * ((⟪z, x⟫_ℝ : ℝ) : ℂ) := by ext x; ring
      have hic : ∫ x, ((⟪z, x⟫_ℝ : ℝ) : ℂ) ∂R = ((∫ x, ⟪z, x⟫_ℝ ∂R : ℝ) : ℂ) :=
        integral_complex_ofReal
      rw [hrw, integral_const_mul, hic]; push_cast; ring
    · simp [outsDriftShiftN_def, h1]
  refine ⟨(((h1_int.sub h2_int).const_mul ((outsKappa lam α p t n : ℝ) : ℂ))).congr
    (Eventually.of_forall hpt), ?_⟩
  rw [outsRosinskiN_def, integral_smul_measure, ENNReal.toReal_ofReal hcoeff_nn, Complex.real_smul,
    hdrift_eq, ← mul_sub, ← integral_sub h1_int h2_int, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall hpt)

end Papers.arxiv_2203_00635
