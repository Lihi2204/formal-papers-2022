/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VariableLebesgue.Defs
public import PaperLib.Analysis.VariableExponent.LogHolder
public import PaperLib.Analysis.VariableExponent.Lebesgue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian Measure, Gaussian Riesz Potentials, and Variable Exponent Classes

Core definitions and Section 1 structural equivalences for Navas, Pineda, and Urbina,
*Boundedness of the Gaussian Riesz potentials on Gaussian variable Lebesgue spaces*
(`arXiv:2208.11864`):

- **Standard Gaussian measure $\gamma_d$**: `gaussianDensity` and `gaussianMeasure` on
  `EuclideanSpace ℝ (Fin d)` with total mass $1$.
- **Gaussian Riesz potential $I_\beta$** (Definition 1.1, `\label{i1}`, `\label{RieszPotAct}`,
  `\label{RieszExplntRep}`, `\label{kernelRiesz}`): kernel $N_{\beta/2}(x, y)$
  (`gaussianRieszKernel`), integral operator $I_\beta f(x)$ (`gaussianRieszPotential`),
  spectral action on Hermite polynomials (`hermiteRieszEigenvalue`), and hyperbolic-ball
  local/global decomposition $I_{\beta,L} + I_{\beta,G}$ (`hyperbolicRadius`, `hyperbolicBall`,
  `gaussianRieszLocal`, `gaussianRieszGlobal`).
- **Variable exponent classes** (Definitions 1.2–1.7, `\label{deflogholder}`, `\label{defPdlog}`,
  `\label{defipgamma}`): Berezhnoĭ's $N$-finite ball-family condition $\mathcal{G}$
  (`IsNFiniteBallFamily`, `MemBerezhnoiG`), Observation 1.1 (`obs_pgammaInf_isLogHolderAtInf` and
  `obs_pgammaInf_isLogHolderAtInf_counterexample`, `\label{obs4.1}`), and Dalmasso–Scotto's
  exponential weight characterization Lemma 1.1
  (`lemma_memPGammaInf_iff_exp_bounds`, `\label{lemaequiPgamma}`).

## Main declarations

- `Papers.«arxiv-2208.11864».gaussianDensity`,
  `Papers.«arxiv-2208.11864».gaussianMeasure`,
  `Papers.«arxiv-2208.11864».isProbabilityMeasure_gaussianMeasure`.
- `Papers.«arxiv-2208.11864».gaussianRieszKernel`,
  `Papers.«arxiv-2208.11864».gaussianRieszPotential`,
  `Papers.«arxiv-2208.11864».hermiteRieszEigenvalue`,
  `Papers.«arxiv-2208.11864».hyperbolicRadius`,
  `Papers.«arxiv-2208.11864».hyperbolicBall`,
  `Papers.«arxiv-2208.11864».gaussianRieszLocal`,
  `Papers.«arxiv-2208.11864».gaussianRieszGlobal`.
- `Papers.«arxiv-2208.11864».IsNFiniteBallFamily`,
  `Papers.«arxiv-2208.11864».MemBerezhnoiG`,
  `Papers.«arxiv-2208.11864».obs_pgammaInf_isLogHolderAtInf`,
  `Papers.«arxiv-2208.11864».obs_pgammaInf_isLogHolderAtInf_counterexample`,
  `Papers.«arxiv-2208.11864».lemma_memPGammaInf_iff_exp_bounds`.

## Source correspondence

- `main.tex`:
  - `\label{i1,RieszPotAct}`, `\label{RieszExplntRep}`, `\label{kernelRiesz}`:
    `gaussianRieszKernel`, `gaussianRieszPotential`, `hermiteRieszEigenvalue`.
  - `\label{deflogholder}`, `\label{defPdlog}`: `MeasureTheory.VariableLebesgue.IsLocalLogHolder`,
    `MeasureTheory.VariableLebesgue.IsLogHolderAtInf`,
    `MeasureTheory.VariableLebesgue.IsLogHolder`, `MeasureTheory.VariableLebesgue.MemPdLog`.
  - Section 1 Berezhnoĭ class $\mathcal{G}$: `IsNFiniteBallFamily`, `MemBerezhnoiG`.
  - `\label{defipgamma}`: `MeasureTheory.VariableLebesgue.MemPGammaInf`.
  - `\label{obs4.1}` (lines 192–194): `obs_pgammaInf_isLogHolderAtInf` (boundedness repair) and
    `obs_pgammaInf_isLogHolderAtInf_counterexample` (literal unbounded counterexample).
  - `\label{lemaequiPgamma}`: `lemma_memPGammaInf_iff_exp_bounds`.

## Formalization notes

- Observation 1.1 (`main.tex:192-194`, `\label{obs4.1}`) states
  $p \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d) \implies p \in LH_\infty(\mathbb{R}^d)$
  without assuming boundedness near $0$. As verified by
  `obs_pgammaInf_isLogHolderAtInf_counterexample`, $p(x) = 2 + \|x\|^{-2}$ ($p(0) = 2$) is
  measurable with $p \ge 2$ and lies in $\mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$ while
  failing $LH_\infty(\mathbb{R}^d)$. Adding boundedness `p x ∈ Set.Icc pMin pMax` yields the
  repaired statement `obs_pgammaInf_isLogHolderAtInf`.
-/

@[expose] public section

namespace Papers.arxiv_2208_11864

open MeasureTheory MeasureTheory.VariableLebesgue Set

/-! ### Standard Gaussian measure $\gamma_d$ on $\mathbb{R}^d$ -/

section GaussianMeasure

/-- Gaussian density $\gamma_d(x) = \pi^{-d/2} e^{-\|x\|^2}$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianDensity (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2)

/-- Definitional unfolding of `gaussianDensity`. -/
lemma gaussianDensity_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianDensity d x = Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2) := rfl

/-- Positivity of `gaussianDensity`. -/
lemma gaussianDensity_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianDensity d x :=
  mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.exp_pos _)

/-- Measurability of `gaussianDensity`. -/
lemma measurable_gaussianDensity (d : ℕ) : Measurable (gaussianDensity d) :=
  measurable_const.mul (Real.measurable_exp.comp (continuous_norm.measurable.pow_const 2).neg)

/-- Standard Gaussian measure $\gamma_d(dx) = \pi^{-d/2} e^{-\|x\|^2}\,dx$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (gaussianDensity d x)

/-- Definitional unfolding of `gaussianMeasure`. -/
lemma gaussianMeasure_def (d : ℕ) :
    gaussianMeasure d = volume.withDensity fun x ↦ ENNReal.ofReal (gaussianDensity d x) := rfl

/-- Total Lebesgue integral of `gaussianDensity d` equals `1`. -/
theorem integral_gaussianDensity_eq_one (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), gaussianDensity d x = 1 := by
  have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hprod : ∀ x : Fin d → ℝ,
      Real.exp (-∑ i : Fin d, (x i) ^ 2) = ∏ i : Fin d, Real.exp (-(x i) ^ 2) := by
    intro x
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
  have hpull : ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-‖x‖ ^ 2) =
      ∫ x : Fin d → ℝ, Real.exp (-∑ i : Fin d, (x i) ^ 2) := by
    have hmp := (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖ ^ 2))
    rw [← hmp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hx : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
      simpa using hnorm_sq (WithLp.toLp 2 x)
    rw [hx]
  have hfub : ∫ x : Fin d → ℝ, ∏ i : Fin d, Real.exp (-(x i) ^ 2) =
      ∏ _i : Fin d, ∫ t : ℝ, Real.exp (-t ^ 2) :=
    integral_fintype_prod_volume_eq_prod (fun (_ : Fin d) (t : ℝ) ↦ Real.exp (-t ^ 2))
  have h1d : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  calc ∫ x : EuclideanSpace ℝ (Fin d), gaussianDensity d x
      = Real.pi ^ (-(d : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-‖x‖ ^ 2) := by
          simp_rw [gaussianDensity_def]; exact integral_const_mul _ _
    _ = Real.pi ^ (-(d : ℝ) / 2) * (Real.sqrt Real.pi) ^ d := by
          rw [hpull]
          simp_rw [hprod]
          rw [hfub, h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = Real.pi ^ (-(d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
          ring_nf
    _ = 1 := by
          rw [← Real.rpow_add Real.pi_pos, neg_div, neg_add_cancel, Real.rpow_zero]

/-- `gaussianMeasure d` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
instance isProbabilityMeasure_gaussianMeasure (d : ℕ) :
    IsProbabilityMeasure (gaussianMeasure d) where
  measure_univ := by
    rw [gaussianMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (gaussianDensity d) volume := by
      refine integrable_of_integral_eq_one (integral_gaussianDensity_eq_one d)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ (gaussianDensity_pos d x).le),
      integral_gaussianDensity_eq_one d, ENNReal.ofReal_one]

end GaussianMeasure

/-! ### Gaussian Riesz potential $I_\beta$ and hyperbolic-ball decomposition -/

section GaussianRieszPotential

/-- Spectral eigenvalue $|\nu|^{-\beta/2}$ (with $0$ for $\nu = 0$) of the Gaussian Riesz
potential $I_\beta$ on the multi-index Hermite polynomial $\vec{H}_\nu$
(Definition 1.1, `\label{RieszPotAct}`). -/
noncomputable def hermiteRieszEigenvalue {d : ℕ} (β : ℝ) (ν : Fin d → ℕ) : ℝ :=
  if ∑ i, ν i = 0 then 0 else ((∑ i, ν i : ℕ) : ℝ) ^ (-β / 2)

/-- Definitional unfolding of `hermiteRieszEigenvalue`. -/
lemma hermiteRieszEigenvalue_def {d : ℕ} (β : ℝ) (ν : Fin d → ℕ) :
    hermiteRieszEigenvalue β ν =
      if ∑ i, ν i = 0 then 0 else ((∑ i, ν i : ℕ) : ℝ) ^ (-β / 2) := rfl

@[simp]
lemma hermiteRieszEigenvalue_zero {d : ℕ} (β : ℝ) :
    hermiteRieszEigenvalue β (0 : Fin d → ℕ) = 0 := by
  simp [hermiteRieszEigenvalue]

/-- Integral kernel $N_{\beta/2}(x, y)$ of the Gaussian Riesz potential of order $\beta > 0$
(Equation `\label{kernelRiesz}`):
$N_{\beta/2}(x, y) = \frac{1}{\pi^{d/2}\Gamma(\beta/2)} \int_0^\infty t^{\beta/2 - 1}
(e^{-\|y - e^{-t} x\|^2 / (1 - e^{-2t})} (1 - e^{-2t})^{-d/2} - e^{-\|y\|^2})\,dt$. -/
noncomputable def gaussianRieszKernel (d : ℕ) (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2))⁻¹ *
    ∫ t in Set.Ioi (0 : ℝ),
      t ^ (β / 2 - 1) *
        (Real.exp (-‖y - Real.exp (-t) • x‖ ^ 2 / (1 - Real.exp (-2 * t))) /
            (1 - Real.exp (-2 * t)) ^ ((d : ℝ) / 2) -
          Real.exp (-‖y‖ ^ 2))

/-- Definitional unfolding of `gaussianRieszKernel`. -/
lemma gaussianRieszKernel_def (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianRieszKernel d β x y =
      (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (β / 2 - 1) *
            (Real.exp (-‖y - Real.exp (-t) • x‖ ^ 2 / (1 - Real.exp (-2 * t))) /
                (1 - Real.exp (-2 * t)) ^ ((d : ℝ) / 2) -
              Real.exp (-‖y‖ ^ 2)) := rfl

/-- Gaussian Riesz potential $I_\beta f(x) = \int_{\mathbb{R}^d} N_{\beta/2}(x, y) f(y)\,dy$
(Equation `\label{RieszExplntRep}`). -/
noncomputable def gaussianRieszPotential (d : ℕ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin d), gaussianRieszKernel d β x y * f y

/-- Definitional unfolding of `gaussianRieszPotential`. -/
lemma gaussianRieszPotential_def (d : ℕ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianRieszPotential d β f x =
      ∫ y : EuclideanSpace ℝ (Fin d), gaussianRieszKernel d β x y * f y := rfl

/-- Admissible/hyperbolic radius function $m(x) = \min(1, 1 / \|x\|)$ on $\mathbb{R}^d$
(with $m(0) = 1$, Section 2, line 308). -/
noncomputable def hyperbolicRadius {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x = 0 then 1 else min 1 (1 / ‖x‖)

/-- Definitional unfolding of `hyperbolicRadius`. -/
lemma hyperbolicRadius_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    hyperbolicRadius x = if x = 0 then 1 else min 1 (1 / ‖x‖) := rfl

@[simp]
lemma hyperbolicRadius_zero {d : ℕ} :
    hyperbolicRadius (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [hyperbolicRadius]

lemma hyperbolicRadius_of_ne_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    hyperbolicRadius x = min 1 (1 / ‖x‖) := by
  rw [hyperbolicRadius_def, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]

lemma hyperbolicRadius_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    0 < hyperbolicRadius x := by
  rw [hyperbolicRadius_def]
  split_ifs with hx
  · exact zero_lt_one
  · exact lt_min zero_lt_one (one_div_pos.mpr (norm_pos_iff.mpr hx))

lemma hyperbolicRadius_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    hyperbolicRadius x ≤ 1 := by
  rw [hyperbolicRadius_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma measurable_hyperbolicRadius (d : ℕ) :
    Measurable (hyperbolicRadius (d := d)) := by
  have hfn : (hyperbolicRadius (d := d)) =
      Set.piecewise ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d)))
        (fun _ ↦ (1 : ℝ)) (fun x ↦ min 1 (1 / ‖x‖)) := by
    ext x
    by_cases hx : x = 0
    · simp [hyperbolicRadius_def, hx]
    · simp [hyperbolicRadius_def, hx]
  rw [hfn]
  exact Measurable.piecewise isClosed_singleton.measurableSet measurable_const
    (measurable_const.min (measurable_const.div continuous_norm.measurable))

/-- Admissible (hyperbolic) ball $B_h(x) = \{y \in \mathbb{R}^d : \|x - y\| < d \, m(x)\}$
(Section 2, line 310). -/
noncomputable def hyperbolicBall (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball x ((d : ℝ) * hyperbolicRadius x)

/-- Definitional unfolding of `hyperbolicBall`. -/
lemma hyperbolicBall_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    hyperbolicBall d x = Metric.ball x ((d : ℝ) * hyperbolicRadius x) := rfl

/-- Local part $I_{\beta, L} f(x) = I_\beta(f \chi_{B_h(x)})(x)$ of the Gaussian Riesz potential. -/
noncomputable def gaussianRieszLocal (d : ℕ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianRieszPotential d β ((hyperbolicBall d x).indicator f) x

/-- Definitional unfolding of `gaussianRieszLocal`. -/
lemma gaussianRieszLocal_def (d : ℕ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianRieszLocal d β f x =
      gaussianRieszPotential d β ((hyperbolicBall d x).indicator f) x := rfl

/-- Global part $I_{\beta, G} f(x) = I_\beta(f \chi_{B_h(x)^c})(x)$ of the Gaussian Riesz
potential. -/
noncomputable def gaussianRieszGlobal (d : ℕ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianRieszPotential d β ((hyperbolicBall d x)ᶜ.indicator f) x

/-- Definitional unfolding of `gaussianRieszGlobal`. -/
lemma gaussianRieszGlobal_def (d : ℕ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianRieszGlobal d β f x =
      gaussianRieszPotential d β ((hyperbolicBall d x)ᶜ.indicator f) x := rfl

end GaussianRieszPotential

/-! ### Berezhnoĭ condition $\mathcal{G}$, Observation 1.1, and Lemma 1.1 -/

section BerezhnoiAndEquivalences

variable {d : ℕ}

/-- A countable family of Euclidean balls $\{B(c_k, r_k)\}_{k \in \mathbb{N}}$ in $\mathbb{R}^d$
is *$N$-finite* if every $x \in \mathbb{R}^d$ belongs to at most $N$ balls of the family
(Section 1, line 165). -/
def IsNFiniteBallFamily (N : ℕ) (B : ℕ → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  (∀ k, 0 < (B k).2) ∧
    ∀ x : EuclideanSpace ℝ (Fin d),
      Set.encard {k : ℕ | x ∈ Metric.ball (B k).1 (B k).2} ≤ (N : ℕ∞)

/-- Definitional unfolding of `IsNFiniteBallFamily`. -/
lemma isNFiniteBallFamily_def (N : ℕ) (B : ℕ → EuclideanSpace ℝ (Fin d) × ℝ) :
    IsNFiniteBallFamily N B =
      ((∀ k, 0 < (B k).2) ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          Set.encard {k : ℕ | x ∈ Metric.ball (B k).1 (B k).2} ≤ (N : ℕ∞)) := rfl

/-- Berezhnoĭ's bounded-overlap norm-product class $\mathcal{G}$ on $\mathbb{R}^d$
(Section 1, lines 170–176): for every $N \in \mathbb{N}$ there exists $C_N > 0$ such that
$\sum_{k=0}^\infty \|f \chi_{B_k}\|_{L^{p(\cdot)}(\mathbb{R}^d)}
\|g \chi_{B_k}\|_{L^{p'(\cdot)}(\mathbb{R}^d)} \le
C_N \|f\|_{L^{p(\cdot)}(\mathbb{R}^d)} \|g\|_{L^{p'(\cdot)}(\mathbb{R}^d)}$
for every $N$-finite family $\{B_k\}$ of Euclidean balls and all $f \in L^{p(\cdot)}(\mathbb{R}^d)$,
$g \in L^{p'(\cdot)}(\mathbb{R}^d)$. -/
def MemBerezhnoiG (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ N : ℕ, ∃ C_N : ℝ, 0 < C_N ∧
    ∀ B : ℕ → EuclideanSpace ℝ (Fin d) × ℝ, IsNFiniteBallFamily N B →
      ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ,
        MemVarLp p Set.univ f → MemVarLp (conjExponent p) Set.univ g →
        (∑' k : ℕ,
          varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f) *
            varLpNorm (conjExponent p) Set.univ ((Metric.ball (B k).1 (B k).2).indicator g)) ≤
          ENNReal.ofReal C_N * varLpNorm p Set.univ f *
            varLpNorm (conjExponent p) Set.univ g

/-- Definitional unfolding of `MemBerezhnoiG`. -/
lemma memBerezhnoiG_def (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    MemBerezhnoiG p =
      (∀ N : ℕ, ∃ C_N : ℝ, 0 < C_N ∧
        ∀ B : ℕ → EuclideanSpace ℝ (Fin d) × ℝ, IsNFiniteBallFamily N B →
          ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ,
            MemVarLp p Set.univ f → MemVarLp (conjExponent p) Set.univ g →
            (∑' k : ℕ,
              varLpNorm p Set.univ ((Metric.ball (B k).1 (B k).2).indicator f) *
                varLpNorm (conjExponent p) Set.univ ((Metric.ball (B k).1 (B k).2).indicator g)) ≤
              ENNReal.ofReal C_N * varLpNorm p Set.univ f *
                varLpNorm (conjExponent p) Set.univ g) := rfl

/-- **Observation 1.1** (`\label{obs4.1}`): every bounded exponent in
$\mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$ is log-Hölder continuous at infinity
($LH_\infty(\mathbb{R}^d)$). -/
theorem obs_pgammaInf_isLogHolderAtInf {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : MemPGammaInf p) {pMin pMax : ℝ} (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    IsLogHolderAtInf Set.univ p :=
  hp.isLogHolderAtInf (M := max |pMin| |pMax|) fun x ↦ by
    rcases abs_cases (p x) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
      exact (hbd x).2.trans ((le_abs_self pMax).trans (le_max_right _ _))
    · rw [h1]
      have hlo : -p x ≤ -pMin := neg_le_neg (hbd x).1
      exact hlo.trans ((neg_le_abs pMin).trans (le_max_left _ _))

/-- **Counterexample to unguarded Observation 1.1** (`main.tex:192-194`, `\label{obs4.1}`):
in every positive dimension $d \ge 1$, $p(x) = 2 + \|x\|^{-2}$ (with $p(0) = 2$) is measurable,
satisfies $2 \le p(x)$ everywhere, and belongs to $\mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$
with $p_\infty = 2$ and $C_{\gamma_d} = 1$, yet fails $LH_\infty(\mathbb{R}^d)$ because it blows
up as $x \to 0$. -/
theorem obs_pgammaInf_isLogHolderAtInf_counterexample (d : ℕ) [NeZero d] :
    ∃ p : EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable p ∧ (∀ x, 2 ≤ p x) ∧ MemPGammaInf p ∧ ¬ IsLogHolderAtInf Set.univ p := by
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if x = 0 then 2 else 2 + 1 / ‖x‖ ^ 2
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · have hp_eq : p = Set.piecewise
        ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d)))
        (fun _ ↦ (2 : ℝ)) (fun x ↦ 2 + 1 / ‖x‖ ^ 2) := by
      ext x
      by_cases hx : x = 0 <;> simp [p, hx]
    rw [hp_eq]
    exact Measurable.piecewise isClosed_singleton.measurableSet measurable_const
      (measurable_const.add (measurable_const.div (continuous_norm.measurable.pow_const 2)))
  · intro x
    dsimp [p]
    split_ifs
    · exact le_rfl
    · have : 0 ≤ 1 / ‖x‖ ^ 2 := by positivity
      linarith
  · refine memPGammaInf_iff.mpr ⟨2, by norm_num, 1, zero_lt_one, fun x hx ↦ ?_⟩
    have hpx : p x = 2 + 1 / ‖x‖ ^ 2 := by dsimp [p]; split_ifs <;> [contradiction; rfl]
    rw [hpx, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  · intro hLH
    obtain ⟨pInf, C₂, hC₂, hdecay⟩ := isLogHolderAtInf_iff.mp hLH
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    obtain ⟨k, hk⟩ := exists_nat_gt (|pInf| + C₂ + 2)
    let k1 : ℝ := (k : ℝ) + 1
    have hk1_pos : 0 < k1 := by dsimp [k1]; positivity
    let x : EuclideanSpace ℝ (Fin d) := (k1⁻¹) • e₀
    have hx_norm : ‖x‖ = k1⁻¹ := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hk1_pos.le)]
    have hx_ne : x ≠ 0 := by
      rw [← norm_pos_iff, hx_norm]
      exact inv_pos.mpr hk1_pos
    have hpx : p x = 2 + k1 ^ 2 := by
      have h1 : p x = 2 + 1 / ‖x‖ ^ 2 := by dsimp [p]; split_ifs <;> [contradiction; rfl]
      rw [h1, hx_norm, inv_pow, one_div, inv_inv]
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + ‖x‖) := by
      have harg : Real.exp 1 ≤ Real.exp 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 + ‖x‖) := Real.log_le_log (Real.exp_pos 1) harg
    have hbd_x : |p x - pInf| ≤ C₂ / Real.log (Real.exp 1 + ‖x‖) := hdecay x (Set.mem_univ x)
    have hdiv_le : C₂ / Real.log (Real.exp 1 + ‖x‖) ≤ C₂ :=
      div_le_self hC₂.le hlog_ge1
    have hk1_sq : k1 ≤ k1 ^ 2 := by
      have hk1_ge1 : 1 ≤ k1 := by dsimp [k1]; linarith
      nlinarith
    have hlo : |p x - pInf| ≥ 2 + k1 ^ 2 - |pInf| := by
      have htri : |p x| - |pInf| ≤ |p x - pInf| := abs_sub_abs_le_abs_sub (p x) pInf
      have hp_abs : |p x| = 2 + k1 ^ 2 := by
        rw [hpx, abs_of_nonneg (by positivity)]
      linarith
    linarith [show (k : ℝ) < k1 from by dsimp [k1]; linarith]

/-- **Lemma 1.1** (`\label{lemaequiPgamma}`, Dalmasso & Scotto 2017, Lemma 2.5):
in positive dimension $d \ge 1$, for an exponent $p$ with $1 < p_{\min} \le p(x) \le p_{\max} <
\infty$, $p \in \mathcal{P}_{\gamma_d}^\infty(\mathbb{R}^d)$ is equivalent to the existence of
$p_\infty > 1$ and constants $C_1, C_2 \ge 1$ such that
$C_1^{-1} \le e^{-\|x\|^2 (p(x)/p_\infty - 1)} \le C_1$ and
$C_2^{-1} \le e^{-\|x\|^2 (p'(x)/p'_\infty - 1)} \le C_2$ for all $x \in \mathbb{R}^d$. -/
theorem lemma_memPGammaInf_iff_exp_bounds [NeZero d] {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {pMin pMax : ℝ} (hpMin : 1 < pMin) (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    MemPGammaInf p ↔
      ∃ pInf : ℝ, 1 < pInf ∧ ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          C₁⁻¹ ≤ Real.exp (-‖x‖ ^ 2 * (p x / pInf - 1)) ∧
          Real.exp (-‖x‖ ^ 2 * (p x / pInf - 1)) ≤ C₁ ∧
          C₂⁻¹ ≤ Real.exp (-‖x‖ ^ 2 * (conjExponent p x / (pInf / (pInf - 1)) - 1)) ∧
          Real.exp (-‖x‖ ^ 2 * (conjExponent p x / (pInf / (pInf - 1)) - 1)) ≤ C₂ :=
  memPGammaInf_iff_exp_bounds hpMin hbd

end BerezhnoiAndEquivalences

end Papers.arxiv_2208_11864
