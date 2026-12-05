module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cardone, Alex Dytso, Cynthia Rush,
   "Entropic CLT for Order Statistics", arXiv:2205.04621 (v1), https://arxiv.org/abs/2205.04621.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.Probability.Distributions.DirichletEntropy
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile

/-!
# Shared Definitions for "Entropic CLT for Order Statistics"

This module defines the paper-specific quantities for `arXiv:2205.04621v1`
(*Entropic CLT for Order Statistics* by Martina Cardone, Alex Dytso, and Cynthia Rush) on top of
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.«arxiv-2205-04621».gaussianApproxMean`: limiting Gaussian mean `μ_p = F⁻¹(p)`
  (`eq:Var`, `ISIT_2021_Extended_v4.tex:181`).
- `Papers.«arxiv-2205-04621».gaussianApproxVar`: limiting Gaussian variance
  `V_{n,p} = p (1 - p) / (n * (f (F⁻¹(p)))^2)` (`eq:Var`, `ISIT_2021_Extended_v4.tex:181`).
- `Papers.«arxiv-2205-04621».gaussianApprox`: approximating Gaussian distribution
  `G_{n,p} = N(μ_p, V_{n,p})` (`eq:Var`, `ISIT_2021_Extended_v4.tex:179`).
- `Papers.«arxiv-2205-04621».entropyAuxT`: auxiliary sequence `T_r = log (r!) - r H_r`
  (`eq:harmonic`, `ISIT_2021_Extended_v4.tex:356`).
- `Papers.«arxiv-2205-04621».klGapK1`, `Papers.«arxiv-2205-04621».klGapK2`,
  `Papers.«arxiv-2205-04621».klGapK3`: the three decomposition terms `K₁`, `K₂`, `K₃` in
  `D(X_{(k)} || G_{n,p}) = K₁ + K₂ + K₃` (`eq:IntStep`, `ISIT_2021_Extended_v4.tex:283-296`).
- `Papers.«arxiv-2205-04621».momentRatioCoeff`,
  `Papers.«arxiv-2205-04621».momentRatioBound`: moment ratio constant `C_{n,k,q,r}`
  (`lem:BOund_On_Moments`, `ISIT_2021_Extended_v4.tex:429-433`).
- `Papers.«arxiv-2205-04621».logTermUnivConst`: universal constant `C_q` in `lem:Log_Term_bound`
  (`ISIT_2021_Extended_v4.tex:479`).
- `Papers.«arxiv-2205-04621».quantileSecondDerivSup`,
  `Papers.«arxiv-2205-04621».logDensityDerivSup`: local supremum constants `C_{p,ε}` and
  `C_ε^(2)` (`ISIT_2021_Extended_v4.tex:390,481`).

## Source correspondence

Corresponds to `ISIT_2021_Extended_v4.tex` (`arXiv:2205.04621v1`),
Sections 1.3, 2, and 3 (`eq:Var`, `eq:IntStep`, `eq:harmonic`, `lem:term_T2`,
`lem:BOund_On_Moments`, `lem:Log_Term_bound`).

## Source formalization notes

None in the shared definitions; discrepancies in `eq:Mean_and_variance_Uk`, `lem:uniform_entropy`,
`lem:term_T2`, `eq:limit_of_C`, and `eq:ConstIntermStep` / `lem:Log_Term_bound` are formalized
and resolved in their respective downstream modules and documented under `## Formalization Notes`
in `Papers/arxiv-2205.04621/README.md`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace Papers.arxiv_2205_04621

/-- Limiting Gaussian mean `μ_p = F⁻¹(p)` from `eq:Var` (`ISIT_2021_Extended_v4.tex:181`). -/
noncomputable def gaussianApproxMean (μ : Measure ℝ) (p : ℝ) : ℝ :=
  μ.quantile p

/-- Definitional unfolding of `gaussianApproxMean`. -/
theorem gaussianApproxMean_def (μ : Measure ℝ) (p : ℝ) :
    gaussianApproxMean μ p = μ.quantile p := by
  unfold gaussianApproxMean; rfl

/-- Limiting Gaussian variance `V_{n,p} = p (1 - p) / (n * (f (F⁻¹(p)))^2)` from `eq:Var`
(`ISIT_2021_Extended_v4.tex:181`). -/
noncomputable def gaussianApproxVar (f : ℝ → ℝ) (μ : Measure ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  p * (1 - p) / ((n : ℝ) * (f (μ.quantile p)) ^ 2)

/-- Definitional unfolding of `gaussianApproxVar`. -/
theorem gaussianApproxVar_def (f : ℝ → ℝ) (μ : Measure ℝ) (n : ℕ) (p : ℝ) :
    gaussianApproxVar f μ n p = p * (1 - p) / ((n : ℝ) * (f (μ.quantile p)) ^ 2) := by
  unfold gaussianApproxVar; rfl

/-- Positivity of `gaussianApproxVar` when `p ∈ (0, 1)`, `0 < n`, and `f (μ.quantile p) ≠ 0`. -/
theorem gaussianApproxVar_pos {f : ℝ → ℝ} {μ : Measure ℝ} {n : ℕ} {p : ℝ}
    (hn : 0 < n) (hp0 : 0 < p) (hp1 : p < 1) (hf : f (μ.quantile p) ≠ 0) :
    0 < gaussianApproxVar f μ n p := by
  rw [gaussianApproxVar_def]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  positivity

/-- Approximating Gaussian distribution `G_{n,p} = N(μ_p, V_{n,p})` from `eq:Var`
(`ISIT_2021_Extended_v4.tex:179`). -/
noncomputable def gaussianApprox (f : ℝ → ℝ) (μ : Measure ℝ) (n : ℕ) (p : ℝ) : Measure ℝ :=
  gaussianReal (gaussianApproxMean μ p) (Real.toNNReal (gaussianApproxVar f μ n p))

/-- Definitional unfolding of `gaussianApprox`. -/
theorem gaussianApprox_def (f : ℝ → ℝ) (μ : Measure ℝ) (n : ℕ) (p : ℝ) :
    gaussianApprox f μ n p =
      gaussianReal (gaussianApproxMean μ p) (Real.toNNReal (gaussianApproxVar f μ n p)) := by
  unfold gaussianApprox; rfl

/-- Auxiliary sequence `T_r = log(r!) - r H_r` from `eq:harmonic`
(`ISIT_2021_Extended_v4.tex:356`). -/
noncomputable def entropyAuxT (r : ℕ) : ℝ :=
  Real.log (r.factorial : ℝ) - (r : ℝ) * (harmonic r : ℝ)

/-- Definitional unfolding of `entropyAuxT`. -/
theorem entropyAuxT_def (r : ℕ) :
    entropyAuxT r = Real.log (r.factorial : ℝ) - (r : ℝ) * (harmonic r : ℝ) := by
  unfold entropyAuxT; rfl

/-- Value of `entropyAuxT` at `0`. -/
@[simp]
theorem entropyAuxT_zero : entropyAuxT 0 = 0 := by
  simp [entropyAuxT_def]

/-- First KL decomposition term `K₁` from `eq:K1` (`ISIT_2021_Extended_v4.tex:290`):
`1 / 2 * log (2 * π * e * p * (1 - p) / n) - h(Beta(k, n + 1 - k))`. -/
noncomputable def klGapK1 (n k : ℕ) (p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ)) -
    betaDiffEntropy (k : ℝ) ((n + 1 - k : ℕ) : ℝ)

/-- Definitional unfolding of `klGapK1`. -/
theorem klGapK1_def (n k : ℕ) (p : ℝ) :
    klGapK1 n k p =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * p * (1 - p) / (n : ℝ)) -
        betaDiffEntropy (k : ℝ) ((n + 1 - k : ℕ) : ℝ) := by
  unfold klGapK1; rfl

/-- Second KL decomposition term `K₂` from `eq:K2` (`ISIT_2021_Extended_v4.tex:291`):
`1 / (2 * V_{n,p}) * E[(F⁻¹(U_{(k)}) - F⁻¹(p))^2] - 1 / 2`. -/
noncomputable def klGapK2 (μ : Measure ℝ) (f : ℝ → ℝ) (n k : ℕ) (p : ℝ) : ℝ :=
  (1 / (2 * gaussianApproxVar f μ n p)) *
      (∫ u, (μ.quantile u - μ.quantile p) ^ 2 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) -
    1 / 2

/-- Definitional unfolding of `klGapK2`. -/
theorem klGapK2_def (μ : Measure ℝ) (f : ℝ → ℝ) (n k : ℕ) (p : ℝ) :
    klGapK2 μ f n k p =
      (1 / (2 * gaussianApproxVar f μ n p)) *
          (∫ u, (μ.quantile u - μ.quantile p) ^ 2 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) -
        1 / 2 := by
  unfold klGapK2; rfl

/-- Third KL decomposition term `K₃` from `eq:K3` (`ISIT_2021_Extended_v4.tex:292`):
`E[log (f (F⁻¹(U_{(k)})) / f (F⁻¹(p)))]`. -/
noncomputable def klGapK3 (μ : Measure ℝ) (f : ℝ → ℝ) (n k : ℕ) (p : ℝ) : ℝ :=
  ∫ u, Real.log (f (μ.quantile u) / f (μ.quantile p)) ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)

/-- Definitional unfolding of `klGapK3`. -/
theorem klGapK3_def (μ : Measure ℝ) (f : ℝ → ℝ) (n k : ℕ) (p : ℝ) :
    klGapK3 μ f n k p =
      ∫ u, Real.log (f (μ.quantile u) / f (μ.quantile p))
        ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) := by
  unfold klGapK3; rfl

/-- Finite Gamma-ratio formula for the moment constant `C_{n,k,q,r}` in `lem:BOund_On_Moments`
(`ISIT_2021_Extended_v4.tex:430`) when `k > q / r` and `n - k > q / r - 1`. -/
noncomputable def momentRatioCoeff (n k : ℕ) (q r : ℝ) : ℝ :=
  (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((k : ℝ) - q / r) *
      Real.Gamma ((n : ℝ) - (k : ℝ) - q / r + 1)) /
    (Real.Gamma ((n : ℝ) - 2 * q / r + 1) * Real.Gamma (k : ℝ) *
      Real.Gamma ((n : ℝ) - (k : ℝ) + 1))

/-- Definitional unfolding of `momentRatioCoeff`. -/
theorem momentRatioCoeff_def (n k : ℕ) (q r : ℝ) :
    momentRatioCoeff n k q r =
      (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((k : ℝ) - q / r) *
          Real.Gamma ((n : ℝ) - (k : ℝ) - q / r + 1)) /
        (Real.Gamma ((n : ℝ) - 2 * q / r + 1) * Real.Gamma (k : ℝ) *
          Real.Gamma ((n : ℝ) - (k : ℝ) + 1)) := by
  unfold momentRatioCoeff; rfl

/-- Extended-real moment bound constant `C_{n,k,q,r} ∈ EReal` from `lem:BOund_On_Moments`
(`ISIT_2021_Extended_v4.tex:429-433`). -/
noncomputable def momentRatioBound (n k : ℕ) (q r : ℝ) : EReal :=
  if (q / r < (k : ℝ) ∧ q / r - 1 < (n : ℝ) - (k : ℝ)) then
    (momentRatioCoeff n k q r : EReal)
  else
    ⊤

/-- Definitional unfolding of `momentRatioBound`. -/
theorem momentRatioBound_def (n k : ℕ) (q r : ℝ) :
    momentRatioBound n k q r =
      if (q / r < (k : ℝ) ∧ q / r - 1 < (n : ℝ) - (k : ℝ)) then
        (momentRatioCoeff n k q r : EReal)
      else
        ⊤ := by
  unfold momentRatioBound; rfl

/-- Simplification of `momentRatioBound` in the finite regime `q / r < k` and
`q / r - 1 < n - k`. -/
@[simp]
theorem momentRatioBound_of_lt {n k : ℕ} {q r : ℝ}
    (hk : q / r < (k : ℝ)) (hnk : q / r - 1 < (n : ℝ) - (k : ℝ)) :
    momentRatioBound n k q r = (momentRatioCoeff n k q r : EReal) := by
  rw [momentRatioBound_def, ite_eq_left ⟨hk, hnk⟩]

/-- Universal constant `C_q = exp (1 + 2 / q) * (sqrt (2 * π)) ^ (1 / q - 1) * q ^ (-1 / (2 * q))`
from `lem:Log_Term_bound` (`ISIT_2021_Extended_v4.tex:479`). -/
noncomputable def logTermUnivConst (q : ℝ) : ℝ :=
  Real.exp (1 + 2 / q) * (Real.sqrt (2 * Real.pi)) ^ (1 / q - 1) * q ^ (-(1 / (2 * q)))

/-- Definitional unfolding of `logTermUnivConst`. -/
theorem logTermUnivConst_def (q : ℝ) :
    logTermUnivConst q =
      Real.exp (1 + 2 / q) * (Real.sqrt (2 * Real.pi)) ^ (1 / q - 1) * q ^ (-(1 / (2 * q))) := by
  unfold logTermUnivConst; rfl

/-- Positivity of `logTermUnivConst q` for `0 < q`. -/
theorem logTermUnivConst_pos {q : ℝ} (hq : 0 < q) : 0 < logTermUnivConst q := by
  rw [logTermUnivConst_def]
  positivity

/-- Local second-derivative supremum constant
`C_{p,ε} = sup_{t ∈ [p - ε, p + ε]} |f'(F⁻¹(t)) / (f(F⁻¹(t)))^3|` from `lem:term_T2`
(`ISIT_2021_Extended_v4.tex:390`). -/
noncomputable def quantileSecondDerivSup (μ : Measure ℝ) (f : ℝ → ℝ) (p ε : ℝ) : ℝ :=
  sSup
    ((fun t ↦ |deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3|) '' Icc (p - ε) (p + ε))

/-- Definitional unfolding of `quantileSecondDerivSup`. -/
theorem quantileSecondDerivSup_def (μ : Measure ℝ) (f : ℝ → ℝ) (p ε : ℝ) :
    quantileSecondDerivSup μ f p ε =
      sSup
        ((fun t ↦ |deriv f (μ.quantile t) / (f (μ.quantile t)) ^ 3|) '' Icc (p - ε) (p + ε)) := by
  unfold quantileSecondDerivSup; rfl

/-- Local log-density derivative supremum constant
`C_ε^(2) = sup_{u ∈ [p - ε, p + ε]} |f'(F⁻¹(u)) / (f(F⁻¹(u)))^2|` from `lem:Log_Term_bound`
(`ISIT_2021_Extended_v4.tex:481`). -/
noncomputable def logDensityDerivSup (μ : Measure ℝ) (f : ℝ → ℝ) (p ε : ℝ) : ℝ :=
  sSup
    ((fun u ↦ |deriv f (μ.quantile u) / (f (μ.quantile u)) ^ 2|) '' Icc (p - ε) (p + ε))

/-- Definitional unfolding of `logDensityDerivSup`. -/
theorem logDensityDerivSup_def (μ : Measure ℝ) (f : ℝ → ℝ) (p ε : ℝ) :
    logDensityDerivSup μ f p ε =
      sSup
        ((fun u ↦ |deriv f (μ.quantile u) / (f (μ.quantile u)) ^ 2|) '' Icc (p - ε) (p + ε)) := by
  unfold logDensityDerivSup; rfl

/-- Nonnegativity of `quantileSecondDerivSup`. -/
theorem quantileSecondDerivSup_nonneg (μ : Measure ℝ) (f : ℝ → ℝ) (p ε : ℝ) :
    0 ≤ quantileSecondDerivSup μ f p ε := by
  rw [quantileSecondDerivSup_def]
  apply Real.sSup_nonneg
  rintro y ⟨t, _, rfl⟩
  exact abs_nonneg _

/-- Nonnegativity of `logDensityDerivSup`. -/
theorem logDensityDerivSup_nonneg (μ : Measure ℝ) (f : ℝ → ℝ) (p ε : ℝ) :
    0 ≤ logDensityDerivSup μ f p ε := by
  rw [logDensityDerivSup_def]
  apply Real.sSup_nonneg
  rintro y ⟨u, _, rfl⟩
  exact abs_nonneg _

/-- Local quantile density regularity hypotheses matching condition (2) of Theorem 1
(`ISIT_2021_Extended_v4.tex:209`): `μ` has density `f ≥ 0` w.r.t. Lebesgue measure,
`f (μ.quantile p) ≠ 0`, `f` is differentiable in a neighborhood of `μ.quantile p`, and
`t ↦ f' (μ.quantile t)` is continuous at `t = p`. -/
structure HasRegularQuantileDensity (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  density_nonneg : ∀ x, 0 ≤ f x
  withDensity_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  density_quantile_ne_zero : f (μ.quantile p) ≠ 0
  differentiable_near_quantile : ∃ s ∈ nhds (μ.quantile p), ∀ x ∈ s, DifferentiableAt ℝ f x
  continuousAt_deriv_quantile : ContinuousAt (fun t ↦ deriv f (μ.quantile t)) p

/-- Definitional iff characterization of `HasRegularQuantileDensity`. -/
theorem hasRegularQuantileDensity_iff (μ : Measure ℝ) (f : ℝ → ℝ) (p : ℝ) :
    HasRegularQuantileDensity μ f p ↔
      IsProbabilityMeasure μ ∧ (∀ x, 0 ≤ f x) ∧
        μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧ f (μ.quantile p) ≠ 0 ∧
        (∃ s ∈ nhds (μ.quantile p), ∀ x ∈ s, DifferentiableAt ℝ f x) ∧
        ContinuousAt (fun t ↦ deriv f (μ.quantile t)) p :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2⟩⟩

end Papers.arxiv_2205_04621
