module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Tarek, Yijiang Huang, "Simplifying
   deflation for non-convex optimization with applications in Bayesian inference and topology
   optimization", arXiv:2201.11926 (arXiv:2201.11926v1), https://arxiv.org/abs/2201.11926. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2201_11926.DeflationWeights
public import Papers.arxiv_2201_11926.GeneralDeflation

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Deflated Variational Inference with Gaussian Kullback–Leibler Divergence

Formalization of Section 4.6 Item 5 and Section 5.1 (,
, , `arxiv_version.tex`,
lines 356 and 377–412) of Mohamed Tarek and Yijiang Huang, *"Simplifying deflation for
non-convex optimization with applications in Bayesian inference and topology optimization"*
(`arXiv:2201.11926v1`):

1. **Parameterized Gaussian variational family & analytic KL divergence**:
   univariate Gaussian map `gaussianParam θ = gaussianReal (θ 0) ⟨(exp (θ 1)) ^ 2, _⟩` on
   `EuclideanSpace ℝ (Fin 2)`, finiteness, closed-form KL divergence, injectivity, identity of
   indiscernibles, and global smoothness.
2. **KL-divergence deflation weights**:
   real and extended-real radius-offset weights `klGaussianDeflation`, `klGaussianDeflationExt`,
   `sumKlGaussianDeflation`, and `sumKlGaussianDeflationExt`, finite-bound characterizations,
   `.toReal` and local `=ᶠ[𝓝 θ]` coercions on the exterior, minimum-KL separation equivalence,
   distinct-Gaussian guarantee, and exterior smoothness.
3. **Nonlinear program encoding & KKT transfer**:
   unconstrained variational loss program `undeflatedVINLP` and slack-deflated program
   `deflatedVINLP` via `deflateVarNLP`, LICQ preservation, and first-order KKT transfer proving
   that any KKT point `(θ, y)` with finite extended-real deflation weight has vanishing deflation
   multiplier, stationary variational loss `fderiv ℝ L θ = 0` (`∇ L θ = 0`), and strictly
   distinct Gaussian approximations from all previously found solutions.
4. **Unconstrained log-barrier reformulation**:
   `viLogBarrierObj`, joint smoothness, boundary blow-up as `y` approaches the deflation sum from
   above, partial `y`-derivative `-rbar / (y - sumKlGaussianDeflation r p θs θ)` (strictly
   negative whenever `0 < rbar`, explaining mathematically why the barrier weight `rbar` must
   decay toward `0` to approach KKT points with vanishing slack multiplier), and a concrete 2D
   bimodal non-vacuity and KKT witness with `r = 1, p = 3`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_11926.gaussianParam`,
  `Papers.arxiv_2201_11926.klDiv_gaussianParam_ne_top`,
  `Papers.arxiv_2201_11926.toReal_klDiv_gaussianParam`,
  `Papers.arxiv_2201_11926.gaussianParam_injective`,
  `Papers.arxiv_2201_11926.klDiv_gaussianParam_eq_zero_iff`,
  `Papers.arxiv_2201_11926.toReal_klDiv_gaussianParam_eq_zero_iff`,
  `Papers.arxiv_2201_11926.contDiff_toReal_klDiv_gaussianParam`.
- `Papers.arxiv_2201_11926.klGaussianDeflation`,
  `Papers.arxiv_2201_11926.klGaussianDeflationExt`,
  `Papers.arxiv_2201_11926.sumKlGaussianDeflation`,
  `Papers.arxiv_2201_11926.sumKlGaussianDeflationExt`,
  `Papers.arxiv_2201_11926.klGaussianDeflationExt_le_iff_kl_ge`,
  `Papers.arxiv_2201_11926.sumKlGaussianDeflationExt_le_coe_iff`,
  `Papers.arxiv_2201_11926.toReal_sumKlGaussianDeflationExt_of_gt`,
  `Papers.arxiv_2201_11926.eventuallyEq_toReal_sumKlGaussianDeflationExt`,
  `Papers.arxiv_2201_11926.kl_ge_of_sumKlGaussianDeflationExt_le`,
  `Papers.arxiv_2201_11926.gaussianParam_ne_of_sumKlGaussianDeflationExt_le`,
  `Papers.arxiv_2201_11926.contDiffOn_klGaussianDeflation`,
  `Papers.arxiv_2201_11926.contDiffOn_sumKlGaussianDeflation`.
- `Papers.arxiv_2201_11926.undeflatedVINLP`,
  `Papers.arxiv_2201_11926.deflatedVINLP`,
  `Papers.arxiv_2201_11926.isFeasible_deflatedVINLP_iff`,
  `Papers.arxiv_2201_11926.hasLICQ_deflatedVINLP`,
  `Papers.arxiv_2201_11926.kkt_deflatedVINLP_implies_stationary_and_distinct`.
- `Papers.arxiv_2201_11926.viLogBarrierObj`,
  `Papers.arxiv_2201_11926.contDiffAt_viLogBarrierObj`,
  `Papers.arxiv_2201_11926.hasDerivAt_viLogBarrierObj_snd`,
  `Papers.arxiv_2201_11926.hasFDerivAt_viLogBarrierObj_snd`,
  `Papers.arxiv_2201_11926.deriv_viLogBarrierObj_snd`,
  `Papers.arxiv_2201_11926.deriv_viLogBarrierObj_snd_neg`,
  `Papers.arxiv_2201_11926.deriv_viLogBarrierObj_snd_ne_zero`,
  `Papers.arxiv_2201_11926.tendsto_viLogBarrierObj_atTop`,
  `Papers.arxiv_2201_11926.witness_klGaussianDeflation_fin2`.

## Source correspondence

Anchored to `arxiv_version.tex` (`arXiv:2201.11926v1`):

- Section 4.6 Item 5 (line 356) and Section 5.1 (, lines 401–406):
  `gaussianParam`, `toReal_klDiv_gaussianParam`, `gaussianParam_injective`,
  `klDiv_gaussianParam_eq_zero_iff`, `contDiff_toReal_klDiv_gaussianParam`,
  `klGaussianDeflation`, `klGaussianDeflationExt`, `sumKlGaussianDeflation`,
  `sumKlGaussianDeflationExt`, `klGaussianDeflationExt_le_iff_kl_ge`,
  `sumKlGaussianDeflationExt_le_coe_iff`, `gaussianParam_ne_of_sumKlGaussianDeflationExt_le`,
  `contDiffOn_klGaussianDeflation`, `contDiffOn_sumKlGaussianDeflation`.
- Constrained deflated variational inference formulation (, lines 387–393):
  `undeflatedVINLP`, `deflatedVINLP`, `isFeasible_deflatedVINLP_iff`, `hasLICQ_deflatedVINLP`,
  `kkt_deflatedVINLP_implies_stationary_and_distinct`, `witness_klGaussianDeflation_fin2`.
- Unconstrained log-barrier reformulation (, lines 395–405):
  `viLogBarrierObj`, `contDiffAt_viLogBarrierObj`, `hasDerivAt_viLogBarrierObj_snd`,
  `hasFDerivAt_viLogBarrierObj_snd`, `deriv_viLogBarrierObj_snd`,
  `deriv_viLogBarrierObj_snd_neg`, `tendsto_viLogBarrierObj_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set Topology Optimization
open scoped Matrix NNReal ENNReal BigOperators Gradient

namespace Papers.arxiv_2201_11926

/-! ### 1. Univariate Gaussian Variational Family and Analytic KL Divergence -/

private lemma exp_sq_ne_zero (t : ℝ) :
    (⟨(Real.exp t) ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
  intro h
  have hcoe : (Real.exp t) ^ 2 = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
  exact (pow_pos (Real.exp_pos t) 2).ne' hcoe

private def gaussianVar (t : ℝ) : ℝ≥0 :=
  ⟨(Real.exp t) ^ 2, sq_nonneg _⟩

private lemma gaussianVar_coe (t : ℝ) :
    ((gaussianVar t : ℝ≥0) : ℝ) = Real.exp (2 * t) := by
  change (Real.exp t) ^ 2 = Real.exp (2 * t)
  rw [sq, ← Real.exp_add, two_mul]

private lemma gaussianVar_ne_zero (t : ℝ) : gaussianVar t ≠ 0 :=
  exp_sq_ne_zero t

/-- Univariate Gaussian probability measure $\mathcal{N}(\mu = \theta_0, \sigma = \exp(\theta_1))$
parameterized by $\theta \in \mathbb{R}^2$. -/
def gaussianParam (θ : EuclideanSpace ℝ (Fin 2)) : Measure ℝ :=
  gaussianReal (θ 0) ⟨(Real.exp (θ 1)) ^ 2, sq_nonneg _⟩

/-- Definitional unfolding of `gaussianParam`. -/
theorem gaussianParam_def :
    gaussianParam = fun θ : EuclideanSpace ℝ (Fin 2) ↦
      gaussianReal (θ 0) ⟨(Real.exp (θ 1)) ^ 2, sq_nonneg _⟩ := by rfl

/-- Evaluation formula for `gaussianParam`. -/
@[simp, grind =] theorem gaussianParam_apply (θ : EuclideanSpace ℝ (Fin 2)) :
    gaussianParam θ = gaussianReal (θ 0) ⟨(Real.exp (θ 1)) ^ 2, sq_nonneg _⟩ := by rfl

private lemma gaussianParam_eq_var (θ : EuclideanSpace ℝ (Fin 2)) :
    gaussianParam θ = gaussianReal (θ 0) (gaussianVar (θ 1)) := rfl

/-- The Kullback–Leibler divergence between any two Gaussians in the `gaussianParam` family is
finite. -/
theorem klDiv_gaussianParam_ne_top (θ θk : EuclideanSpace ℝ (Fin 2)) :
    klDiv (gaussianParam θ) (gaussianParam θk) ≠ ⊤ := by
  rw [gaussianParam_eq_var, gaussianParam_eq_var]
  exact klDiv_gaussianReal_ne_top (gaussianVar_ne_zero (θ 1)) (gaussianVar_ne_zero (θk 1))

/-- Analytic closed-form Kullback–Leibler divergence between two Gaussians parameterized by
`θ, θk : EuclideanSpace ℝ (Fin 2)`. -/
theorem toReal_klDiv_gaussianParam (θ θk : EuclideanSpace ℝ (Fin 2)) :
    (klDiv (gaussianParam θ) (gaussianParam θk)).toReal =
      (θk 1 - θ 1) +
        (Real.exp (2 * θ 1) + (θ 0 - θk 0) ^ 2) / (2 * Real.exp (2 * θk 1)) - 1 / 2 := by
  rw [gaussianParam_eq_var, gaussianParam_eq_var,
    toReal_klDiv_gaussianReal (θ 0) (θk 0) (gaussianVar_ne_zero (θ 1))
      (gaussianVar_ne_zero (θk 1)),
    gaussianVar_coe, gaussianVar_coe,
    Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  have hexp : Real.exp (2 * θk 1) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp]

/-- The parameterization `θ ↦ gaussianParam θ` is injective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem gaussianParam_injective : Function.Injective gaussianParam := by
  intro θ₁ θ₂ h
  rw [gaussianParam_eq_var, gaussianParam_eq_var] at h
  have h01 := gaussianReal_ext_iff.mp h
  rcases h01 with ⟨h0, hvar⟩
  have hcoe : (Real.exp (θ₁ 1)) ^ 2 = (Real.exp (θ₂ 1)) ^ 2 :=
    congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hvar
  have hsq : Real.exp (θ₁ 1) = Real.exp (θ₂ 1) := by
    have hnonneg1 : 0 ≤ Real.exp (θ₁ 1) := (Real.exp_pos _).le
    have hnonneg2 : 0 ≤ Real.exp (θ₂ 1) := (Real.exp_pos _).le
    nlinarith [sq_nonneg (Real.exp (θ₁ 1) - Real.exp (θ₂ 1))]
  have h1 : θ₁ 1 = θ₂ 1 := Real.exp_injective hsq
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The Kullback–Leibler divergence between `gaussianParam θ` and `gaussianParam θk` vanishes if
and only if `θ = θk`. -/
theorem klDiv_gaussianParam_eq_zero_iff (θ θk : EuclideanSpace ℝ (Fin 2)) :
    klDiv (gaussianParam θ) (gaussianParam θk) = 0 ↔ θ = θk := by
  rw [gaussianParam_eq_var, gaussianParam_eq_var, klDiv_eq_zero_iff]
  change gaussianParam θ = gaussianParam θk ↔ θ = θk
  exact gaussianParam_injective.eq_iff

/-- The real-valued Kullback–Leibler divergence
`(klDiv (gaussianParam θ) (gaussianParam θk)).toReal` vanishes if and only if `θ = θk`. -/
theorem toReal_klDiv_gaussianParam_eq_zero_iff (θ θk : EuclideanSpace ℝ (Fin 2)) :
    (klDiv (gaussianParam θ) (gaussianParam θk)).toReal = 0 ↔ θ = θk := by
  rw [ENNReal.toReal_eq_zero_iff, klDiv_gaussianParam_eq_zero_iff]
  exact or_iff_left (klDiv_gaussianParam_ne_top θ θk)

/-- The real-valued Kullback–Leibler divergence
`θ ↦ (klDiv (gaussianParam θ) (gaussianParam θk)).toReal` is smooth everywhere on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_toReal_klDiv_gaussianParam (θk : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ⊤ (fun θ ↦ (klDiv (gaussianParam θ) (gaussianParam θk)).toReal) := by
  have hfun : (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      (klDiv (gaussianParam θ) (gaussianParam θk)).toReal) =
      fun θ ↦ (θk 1 - θ 1) +
        (Real.exp (2 * θ 1) + (θ 0 - θk 0) ^ 2) / (2 * Real.exp (2 * θk 1)) - 1 / 2 := by
    ext θ
    exact toReal_klDiv_gaussianParam θ θk
  rw [hfun]
  have hp0 : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) :=
    contDiff_piLp_apply (p := 2)
  have hp1 : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) :=
    contDiff_piLp_apply (p := 2)
  have hlin : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θk 1 - θ 1) :=
    contDiff_const.sub hp1
  have hnum : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (2 * θ 1) + (θ 0 - θk 0) ^ 2) :=
    (contDiff_const.mul hp1).exp.add ((hp0.sub contDiff_const).pow 2)
  exact (hlin.add (hnum.div_const (2 * Real.exp (2 * θk 1)))).sub contDiff_const

/-! ### 2. Gaussian KL-Divergence Deflation Weights -/

/-- Real-valued Gaussian KL-divergence deflation weight
`m(θ; θk) = (max ((klDiv (gaussianParam θ) (gaussianParam θk)).toReal - r) 0) ^ (-p)`. -/
def klGaussianDeflation (r p : ℝ) (θk θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (max ((klDiv (gaussianParam θ) (gaussianParam θk)).toReal - r) 0) ^ (-p)

/-- Definitional unfolding of `klGaussianDeflation`. -/
theorem klGaussianDeflation_def :
    klGaussianDeflation = fun (r p : ℝ) (θk θ : EuclideanSpace ℝ (Fin 2)) ↦
      (max ((klDiv (gaussianParam θ) (gaussianParam θk)).toReal - r) 0) ^ (-p) := by rfl

/-- Evaluation formula for `klGaussianDeflation`. -/
@[simp, grind =] theorem klGaussianDeflation_apply (r p : ℝ) (θk θ : EuclideanSpace ℝ (Fin 2)) :
    klGaussianDeflation r p θk θ =
      (max ((klDiv (gaussianParam θ) (gaussianParam θk)).toReal - r) 0) ^ (-p) := by rfl

/-- Extended-real Gaussian KL-divergence deflation weight, taking the value `⊤` on the closed
KL-divergence neighborhood `{θ | (klDiv (gaussianParam θ) (gaussianParam θk)).toReal ≤ r}` and
coercing `klGaussianDeflation r p θk θ` strictly outside it. -/
def klGaussianDeflationExt (r p : ℝ) (θk θ : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if (klDiv (gaussianParam θ) (gaussianParam θk)).toReal ≤ r then ⊤
  else (klGaussianDeflation r p θk θ : EReal)

/-- Definitional unfolding of `klGaussianDeflationExt`. -/
theorem klGaussianDeflationExt_def :
    klGaussianDeflationExt = fun (r p : ℝ) (θk θ : EuclideanSpace ℝ (Fin 2)) ↦
      if (klDiv (gaussianParam θ) (gaussianParam θk)).toReal ≤ r then ⊤
      else (klGaussianDeflation r p θk θ : EReal) := by rfl

/-- Within the KL-divergence threshold `≤ r`, `klGaussianDeflationExt r p θk θ` equals `⊤`. -/
theorem klGaussianDeflationExt_apply_of_le (r p : ℝ) {θk θ : EuclideanSpace ℝ (Fin 2)}
    (h : (klDiv (gaussianParam θ) (gaussianParam θk)).toReal ≤ r) :
    klGaussianDeflationExt r p θk θ = ⊤ := by
  rw [klGaussianDeflationExt_def]
  exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

/-- Strictly outside the KL-divergence threshold (`r < klDiv.toReal`),
`klGaussianDeflationExt r p θk θ` equals the coerced real weight `klGaussianDeflation r p θk θ`. -/
theorem klGaussianDeflationExt_apply_of_gt (r p : ℝ) {θk θ : EuclideanSpace ℝ (Fin 2)}
    (h : r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal) :
    klGaussianDeflationExt r p θk θ = (klGaussianDeflation r p θk θ : EReal) := by
  rw [klGaussianDeflationExt_def]
  exact ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr h) hle)

/-- `klGaussianDeflationExt r p θk θ` equals `⊤` if and only if the KL divergence is at most `r`. -/
@[simp, grind =] theorem klGaussianDeflationExt_eq_top_iff (r p : ℝ)
    (θk θ : EuclideanSpace ℝ (Fin 2)) :
    klGaussianDeflationExt r p θk θ = ⊤ ↔
      (klDiv (gaussianParam θ) (gaussianParam θk)).toReal ≤ r := by
  by_cases h : (klDiv (gaussianParam θ) (gaussianParam θk)).toReal ≤ r
  · rw [klGaussianDeflationExt_apply_of_le r p h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [klGaussianDeflationExt_apply_of_gt r p (lt_of_not_ge h)]
    exact ⟨fun ht ↦ False.elim (EReal.coe_ne_top _ ht), fun hle ↦ False.elim (h hle)⟩

/-- Characterization of a finite upper bound on `klGaussianDeflationExt`. -/
@[simp, grind =] theorem klGaussianDeflationExt_le_coe_iff (r p y : ℝ)
    (θk θ : EuclideanSpace ℝ (Fin 2)) :
    klGaussianDeflationExt r p θk θ ≤ (y : EReal) ↔
      r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal ∧
        klGaussianDeflation r p θk θ ≤ y := by
  by_cases h : (klDiv (gaussianParam θ) (gaussianParam θk)).toReal ≤ r
  · rw [klGaussianDeflationExt_apply_of_le r p h]
    exact ⟨fun ht ↦ False.elim (EReal.coe_ne_top y (top_unique ht)),
      fun hp ↦ False.elim ((not_lt.mpr h) hp.1)⟩
  · have hgt : r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal := lt_of_not_ge h
    rw [klGaussianDeflationExt_apply_of_gt r p hgt, EReal.coe_le_coe_iff]
    exact ⟨fun hle ↦ ⟨hgt, hle⟩, fun hp ↦ hp.2⟩

/-- Characterization of a strict finite upper bound on `klGaussianDeflationExt`. -/
@[simp, grind =] theorem klGaussianDeflationExt_lt_coe_iff (r p y : ℝ)
    (θk θ : EuclideanSpace ℝ (Fin 2)) :
    klGaussianDeflationExt r p θk θ < (y : EReal) ↔
      r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal ∧
        klGaussianDeflation r p θk θ < y := by
  by_cases h : (klDiv (gaussianParam θ) (gaussianParam θk)).toReal ≤ r
  · rw [klGaussianDeflationExt_apply_of_le r p h]
    exact ⟨fun ht ↦ False.elim (not_top_lt ht),
      fun hp ↦ False.elim ((not_lt.mpr h) hp.1)⟩
  · have hgt : r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal := lt_of_not_ge h
    rw [klGaussianDeflationExt_apply_of_gt r p hgt, EReal.coe_lt_coe_iff]
    exact ⟨fun hlt ↦ ⟨hgt, hlt⟩, fun hp ↦ hp.2⟩

/-- Strictly outside the KL-divergence ball, `.toReal` of `klGaussianDeflationExt` recovers
`klGaussianDeflation`. -/
theorem toReal_klGaussianDeflationExt_of_gt (r p : ℝ) {θk θ : EuclideanSpace ℝ (Fin 2)}
    (h : r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal) :
    (klGaussianDeflationExt r p θk θ).toReal = klGaussianDeflation r p θk θ := by
  rw [klGaussianDeflationExt_apply_of_gt r p h, EReal.toReal_coe]

/-- Around any exterior parameter `θ` with
`r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal`, the real coercion
`z ↦ (klGaussianDeflationExt r p θk z).toReal` agrees locally with `klGaussianDeflation r p θk`. -/
theorem eventuallyEq_toReal_klGaussianDeflationExt (r p : ℝ) {θk θ : EuclideanSpace ℝ (Fin 2)}
    (h : r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal) :
    (fun z ↦ (klGaussianDeflationExt r p θk z).toReal) =ᶠ[𝓝 θ]
      klGaussianDeflation r p θk := by
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) |
      r < (klDiv (gaussianParam z) (gaussianParam θk)).toReal} :=
    isOpen_lt continuous_const (contDiff_toReal_klDiv_gaussianParam θk).continuous
  filter_upwards [hopen.mem_nhds h] with z hz
  exact toReal_klGaussianDeflationExt_of_gt r p hz

/-- The real-valued Gaussian KL deflation weight is nonnegative everywhere. -/
theorem zero_le_klGaussianDeflation (r p : ℝ) (θk θ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ klGaussianDeflation r p θk θ :=
  Real.rpow_nonneg (le_max_right _ _) (-p)

/-- The extended-real Gaussian KL deflation weight is nonnegative everywhere. -/
theorem zero_le_klGaussianDeflationExt (r p : ℝ) (θk θ : EuclideanSpace ℝ (Fin 2)) :
    (0 : EReal) ≤ klGaussianDeflationExt r p θk θ := by
  by_cases h : (klDiv (gaussianParam θ) (gaussianParam θk)).toReal ≤ r
  · rw [klGaussianDeflationExt_apply_of_le r p h]; exact le_top
  · rw [klGaussianDeflationExt_apply_of_gt r p (lt_of_not_ge h)]
    exact EReal.coe_nonneg.mpr (zero_le_klGaussianDeflation r p θk θ)

/-- Real-valued sum of Gaussian KL-divergence deflation weights over `k` previous solutions. -/
def sumKlGaussianDeflation {k : ℕ} (r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j, klGaussianDeflation r p (θs j) θ

/-- Definitional unfolding of `sumKlGaussianDeflation`. -/
theorem sumKlGaussianDeflation_def {k : ℕ} :
    sumKlGaussianDeflation (k := k) = fun (r p : ℝ)
      (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) ↦
      ∑ j, klGaussianDeflation r p (θs j) θ := by rfl

/-- Evaluation formula for `sumKlGaussianDeflation`. -/
@[simp, grind =] theorem sumKlGaussianDeflation_apply {k : ℕ} (r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) :
    sumKlGaussianDeflation r p θs θ = ∑ j, klGaussianDeflation r p (θs j) θ := by rfl

/-- Extended-real sum of Gaussian KL-divergence deflation weights over `k` previous solutions. -/
def sumKlGaussianDeflationExt {k : ℕ} (r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ∑ j, klGaussianDeflationExt r p (θs j) θ

/-- Definitional unfolding of `sumKlGaussianDeflationExt`. -/
theorem sumKlGaussianDeflationExt_def {k : ℕ} :
    sumKlGaussianDeflationExt (k := k) = fun (r p : ℝ)
      (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) ↦
      ∑ j, klGaussianDeflationExt r p (θs j) θ := by rfl

/-- Evaluation formula for `sumKlGaussianDeflationExt`. -/
@[simp, grind =] theorem sumKlGaussianDeflationExt_apply {k : ℕ} (r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) :
    sumKlGaussianDeflationExt r p θs θ = ∑ j, klGaussianDeflationExt r p (θs j) θ := by rfl

/-- The real-valued summed Gaussian KL deflation weight is nonnegative everywhere. -/
theorem zero_le_sumKlGaussianDeflation {k : ℕ} (r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ sumKlGaussianDeflation r p θs θ :=
  Finset.sum_nonneg fun j _ ↦ zero_le_klGaussianDeflation r p (θs j) θ

/-- The extended-real summed Gaussian KL deflation weight is nonnegative everywhere. -/
theorem zero_le_sumKlGaussianDeflationExt {k : ℕ} (r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) :
    (0 : EReal) ≤ sumKlGaussianDeflationExt r p θs θ :=
  Finset.sum_nonneg fun j _ ↦ zero_le_klGaussianDeflationExt r p (θs j) θ

/-- For `p > 0` and `y > 0`, the KL-divergence deflation bound
`klGaussianDeflationExt r p θk θ ≤ y` is equivalent to the minimum KL-divergence separation
`r + y ^ (-p⁻¹) ≤ (klDiv (gaussianParam θ) (gaussianParam θk)).toReal`. -/
theorem klGaussianDeflationExt_le_iff_kl_ge {r p y : ℝ} (hp : 0 < p) (hy : 0 < y)
    (θk θ : EuclideanSpace ℝ (Fin 2)) :
    klGaussianDeflationExt r p θk θ ≤ (y : EReal) ↔
      r + y ^ (-p⁻¹) ≤ (klDiv (gaussianParam θ) (gaussianParam θk)).toReal := by
  rw [klGaussianDeflationExt_le_coe_iff]
  have hy_pow_pos : 0 < y ^ (-p⁻¹) := Real.rpow_pos_of_pos hy (-p⁻¹)
  have hrhs : y ^ (-p⁻¹) = (y⁻¹) ^ p⁻¹ := by rw [Real.rpow_neg hy.le, Real.inv_rpow hy.le]
  constructor
  · rintro ⟨hgt, hle⟩
    rw [klGaussianDeflation_apply] at hle
    have hd_pos : 0 < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal - r := sub_pos.mpr hgt
    rw [max_eq_left hd_pos.le, Real.rpow_neg hd_pos.le] at hle
    have hinv : y⁻¹ ≤ ((klDiv (gaussianParam θ) (gaussianParam θk)).toReal - r) ^ p :=
      (inv_le_comm₀ hy (Real.rpow_pos_of_pos hd_pos p)).mpr hle
    have hge : y ^ (-p⁻¹) ≤ (klDiv (gaussianParam θ) (gaussianParam θk)).toReal - r := by
      rw [hrhs]
      exact (Real.rpow_inv_le_iff_of_pos (inv_nonneg.mpr hy.le) hd_pos.le hp).mpr hinv
    linarith
  · intro hge
    have hgt : r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal :=
      lt_of_lt_of_le (lt_add_of_pos_right r hy_pow_pos) hge
    refine ⟨hgt, ?_⟩
    rw [klGaussianDeflation_apply]
    have hd_pos : 0 < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal - r := sub_pos.mpr hgt
    rw [max_eq_left hd_pos.le, Real.rpow_neg hd_pos.le]
    have hsub_ge : (y⁻¹) ^ p⁻¹ ≤ (klDiv (gaussianParam θ) (gaussianParam θk)).toReal - r := by
      rw [← hrhs]; linarith
    have hpow_ge : y⁻¹ ≤ ((klDiv (gaussianParam θ) (gaussianParam θk)).toReal - r) ^ p :=
      (Real.rpow_inv_le_iff_of_pos (inv_nonneg.mpr hy.le) hd_pos.le hp).mp hsub_ge
    exact (inv_le_comm₀ hy (Real.rpow_pos_of_pos hd_pos p)).mp hpow_ge

private lemma finset_sum_eq_top_of_mem_eq_top {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, (0 : EReal) ≤ f i) {j : ι} (hj : j ∈ s) (hjt : f j = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hj, hjt]
  have hnonneg : (0 : EReal) ≤ ∑ i ∈ s.erase j, f i :=
    Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  refine EReal.top_add_of_ne_bot fun hbot ↦ ?_
  rw [hbot] at hnonneg
  exact not_le_of_gt EReal.bot_lt_zero hnonneg

/-- Characterization of a finite upper bound on the summed extended-real Gaussian KL deflation
weight: `sumKlGaussianDeflationExt r p θs θ ≤ y` holds if and only if every KL divergence
strictly exceeds `r` and `sumKlGaussianDeflation r p θs θ ≤ y`. -/
theorem sumKlGaussianDeflationExt_le_coe_iff {k : ℕ} (r p y : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) :
    sumKlGaussianDeflationExt r p θs θ ≤ (y : EReal) ↔
      (∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal) ∧
        sumKlGaussianDeflation r p θs θ ≤ y := by
  constructor
  · intro hle
    have hall : ∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal := fun j ↦ by
      by_contra hnot
      have htop : sumKlGaussianDeflationExt r p θs θ = ⊤ := by
        rw [sumKlGaussianDeflationExt_apply]
        exact finset_sum_eq_top_of_mem_eq_top Finset.univ
          (fun i _ ↦ zero_le_klGaussianDeflationExt r p (θs i) θ)
          (Finset.mem_univ j) (klGaussianDeflationExt_apply_of_le r p (not_lt.mp hnot))
      rw [htop] at hle
      exact EReal.coe_ne_top y (top_unique hle)
    refine ⟨hall, ?_⟩
    have hsum_eq : sumKlGaussianDeflationExt r p θs θ =
        (sumKlGaussianDeflation r p θs θ : EReal) := by
      rw [sumKlGaussianDeflationExt_apply, sumKlGaussianDeflation_apply, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ klGaussianDeflationExt_apply_of_gt r p (hall j)
    rwa [hsum_eq, EReal.coe_le_coe_iff] at hle
  · rintro ⟨hall, hle⟩
    have hsum_eq : sumKlGaussianDeflationExt r p θs θ =
        (sumKlGaussianDeflation r p θs θ : EReal) := by
      rw [sumKlGaussianDeflationExt_apply, sumKlGaussianDeflation_apply, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ klGaussianDeflationExt_apply_of_gt r p (hall j)
    rw [hsum_eq]
    exact EReal.coe_le_coe_iff.mpr hle

/-- In the common exterior `∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal`,
converting `sumKlGaussianDeflationExt r p θs θ` to `ℝ` recovers
`sumKlGaussianDeflation r p θs θ`. -/
theorem toReal_sumKlGaussianDeflationExt_of_gt {k : ℕ} (r p : ℝ)
    {θs : Fin k → EuclideanSpace ℝ (Fin 2)} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal) :
    (sumKlGaussianDeflationExt r p θs θ).toReal = sumKlGaussianDeflation r p θs θ := by
  have hsum_eq : sumKlGaussianDeflationExt r p θs θ =
      (sumKlGaussianDeflation r p θs θ : EReal) := by
    rw [sumKlGaussianDeflationExt_apply, sumKlGaussianDeflation_apply, EReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ klGaussianDeflationExt_apply_of_gt r p (hθ j)
  rw [hsum_eq, EReal.toReal_coe]

/-- Around any parameter `θ` in the common exterior
`∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal`, the real coercion
`z ↦ (sumKlGaussianDeflationExt r p θs z).toReal` agrees locally with
`sumKlGaussianDeflation r p θs`. -/
theorem eventuallyEq_toReal_sumKlGaussianDeflationExt {k : ℕ} (r p : ℝ)
    {θs : Fin k → EuclideanSpace ℝ (Fin 2)} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : ∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal) :
    (fun z ↦ (sumKlGaussianDeflationExt r p θs z).toReal) =ᶠ[𝓝 θ]
      sumKlGaussianDeflation r p θs := by
  have hmem : ∀ᶠ z in 𝓝 θ,
      ∀ j, r < (klDiv (gaussianParam z) (gaussianParam (θs j))).toReal :=
    Filter.eventually_all.mpr fun j ↦
      (isOpen_lt continuous_const
        (contDiff_toReal_klDiv_gaussianParam (θs j)).continuous).mem_nhds (hθ j)
  filter_upwards [hmem] with z hz
  exact toReal_sumKlGaussianDeflationExt_of_gt r p hz

/-- For `p > 0` and `y > 0`, a finite bound `sumKlGaussianDeflationExt r p θs θ ≤ y` enforces the
explicit minimum KL-divergence bound
`r + y ^ (-p⁻¹) ≤ (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal` for all `j`. -/
theorem kl_ge_of_sumKlGaussianDeflationExt_le {k : ℕ} {r p y : ℝ} (hp : 0 < p) (hy : 0 < y)
    {θs : Fin k → EuclideanSpace ℝ (Fin 2)} {θ : EuclideanSpace ℝ (Fin 2)}
    (h : sumKlGaussianDeflationExt r p θs θ ≤ (y : EReal)) :
    ∀ j, r + y ^ (-p⁻¹) ≤ (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal := by
  intro j
  have hj : klGaussianDeflationExt r p (θs j) θ ≤ (y : EReal) := by
    have hle : klGaussianDeflationExt r p (θs j) θ ≤ sumKlGaussianDeflationExt r p θs θ := by
      rw [sumKlGaussianDeflationExt_apply]
      exact Finset.single_le_sum (fun i _ ↦ zero_le_klGaussianDeflationExt r p (θs i) θ)
        (Finset.mem_univ j)
    exact hle.trans h
  exact (klGaussianDeflationExt_le_iff_kl_ge hp hy (θs j) θ).mp hj

/-- With `0 ≤ r`, any finite bound on `sumKlGaussianDeflationExt r p θs θ` forces `θ ≠ θs j` and
`gaussianParam θ ≠ gaussianParam (θs j)` for all `j`. -/
theorem gaussianParam_ne_of_sumKlGaussianDeflationExt_le {k : ℕ} {r p y : ℝ} (hr : 0 ≤ r)
    {θs : Fin k → EuclideanSpace ℝ (Fin 2)} {θ : EuclideanSpace ℝ (Fin 2)}
    (h : sumKlGaussianDeflationExt r p θs θ ≤ (y : EReal)) :
    ∀ j, θ ≠ θs j ∧ gaussianParam θ ≠ gaussianParam (θs j) := by
  intro j
  have hgt : r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal :=
    ((sumKlGaussianDeflationExt_le_coe_iff r p y θs θ).mp h).1 j
  have hpos : 0 < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal := lt_of_le_of_lt hr hgt
  have hne : θ ≠ θs j := (toReal_klDiv_gaussianParam_eq_zero_iff θ (θs j)).not.mp hpos.ne'
  exact ⟨hne, fun heq ↦ hne (gaussianParam_injective heq)⟩

/-- On `{θ | r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal}`, `klGaussianDeflation r p θk`
is smooth. -/
theorem contDiffOn_klGaussianDeflation (r p : ℝ) (θk : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ⊤ (klGaussianDeflation r p θk)
      {θ | r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal} := by
  have hrpow : ContDiffOn ℝ ⊤
      (fun θ ↦ ((klDiv (gaussianParam θ) (gaussianParam θk)).toReal - r) ^ (-p))
      {θ | r < (klDiv (gaussianParam θ) (gaussianParam θk)).toReal} :=
    ((contDiff_toReal_klDiv_gaussianParam θk).contDiffOn.sub contDiffOn_const).rpow_const_of_ne
      fun _ hx ↦ (sub_pos.mpr hx).ne'
  exact hrpow.congr fun _ hx ↦ by
    rw [klGaussianDeflation_apply, max_eq_left (sub_pos.mpr hx).le]

/-- On the common exterior `{θ | ∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal}`,
`sumKlGaussianDeflation r p θs` is smooth. -/
theorem contDiffOn_sumKlGaussianDeflation {k : ℕ} (r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ⊤ (sumKlGaussianDeflation r p θs)
      {θ | ∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal} := by
  have hfun : sumKlGaussianDeflation r p θs = fun θ ↦ ∑ j, klGaussianDeflation r p (θs j) θ := rfl
  rw [hfun]
  exact ContDiffOn.sum fun j _ ↦
    (contDiffOn_klGaussianDeflation r p (θs j)).mono fun _ hx ↦ hx j

private lemma isOpen_exterior_klGaussian {k : ℕ} (r : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) :
    IsOpen {x : EuclideanSpace ℝ (Fin 2) |
      ∀ j, r < (klDiv (gaussianParam x) (gaussianParam (θs j))).toReal} := by
  have heq : {x : EuclideanSpace ℝ (Fin 2) |
      ∀ j, r < (klDiv (gaussianParam x) (gaussianParam (θs j))).toReal} =
      ⋂ j, {x : EuclideanSpace ℝ (Fin 2) |
        r < (klDiv (gaussianParam x) (gaussianParam (θs j))).toReal} := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (contDiff_toReal_klDiv_gaussianParam (θs j)).continuous

/-! ### 3. Nonlinear Program Encoding of Deflated Variational Inference -/

/-- Unconstrained variational inference nonlinear program minimizing the loss `L θ` over
`θ : EuclideanSpace ℝ (Fin 2)`. -/
def undeflatedVINLP (L : EuclideanSpace ℝ (Fin 2) → ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty Empty where
  obj := L
  eqCon := isEmptyElim
  ineqCon := isEmptyElim

/-- Definitional unfolding of `undeflatedVINLP`. -/
theorem undeflatedVINLP_def (L : EuclideanSpace ℝ (Fin 2) → ℝ) :
    undeflatedVINLP L =
      { obj := L
        eqCon := isEmptyElim
        ineqCon := isEmptyElim } := by rfl

@[simp, grind =] theorem undeflatedVINLP_obj (L : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (undeflatedVINLP L).obj = L := by rfl

@[simp, grind =] theorem undeflatedVINLP_eqCon (L : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Empty) :
    (undeflatedVINLP L).eqCon i = isEmptyElim i := by rfl

@[simp, grind =] theorem undeflatedVINLP_ineqCon (L : EuclideanSpace ℝ (Fin 2) → ℝ) (j : Empty) :
    (undeflatedVINLP L).ineqCon j = isEmptyElim j := by rfl

/-- Every parameter vector `θ` is feasible for the unconstrained program `undeflatedVINLP L`. -/
theorem isFeasible_undeflatedVINLP (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    (undeflatedVINLP L).IsFeasible θ :=
  ⟨fun i ↦ i.elim, fun j ↦ j.elim⟩

/-- LICQ holds everywhere for the unconstrained program `undeflatedVINLP L`. -/
theorem hasLICQ_undeflatedVINLP (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    (undeflatedVINLP L).HasLICQ θ := by
  rw [(undeflatedVINLP L).hasLICQ_iff]
  exact linearIndependent_empty_type

/-- A point `θ` is a KKT point of `undeflatedVINLP L` if and only if `fderiv ℝ L θ = 0`. -/
@[grind =] theorem isKKTPoint_undeflatedVINLP_iff (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (μ lam : Empty → ℝ) :
    (undeflatedVINLP L).IsKKTPoint θ μ lam ↔ fderiv ℝ L θ = 0 := by
  rw [(undeflatedVINLP L).isKKTPoint_iff]
  simp

/-- Slack-deflated variational inference nonlinear program adjoining `y : ℝ` and the KL-divergence
deflation inequality `sumKlGaussianDeflation r p θs θ ≤ y` to `undeflatedVINLP L`. -/
def deflatedVINLP {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ) (r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2) × ℝ) Empty (Empty ⊕ Unit) :=
  deflateVarNLP (undeflatedVINLP L) (sumKlGaussianDeflation r p θs)

/-- Definitional unfolding of `deflatedVINLP`. -/
theorem deflatedVINLP_def {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ) (r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) :
    deflatedVINLP L r p θs =
      deflateVarNLP (undeflatedVINLP L) (sumKlGaussianDeflation r p θs) := by rfl

@[simp, grind =] theorem deflatedVINLP_obj {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ) (r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (deflatedVINLP L r p θs).obj q = L q.1 := by
  rw [deflatedVINLP_def, deflateVarNLP_obj, undeflatedVINLP_obj]

@[simp, grind =] theorem deflatedVINLP_ineqCon_inr {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r p : ℝ) (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (deflatedVINLP L r p θs).ineqCon (Sum.inr ()) q =
      q.2 - sumKlGaussianDeflation r p θs q.1 := by
  rw [deflatedVINLP_def, deflateVarNLP_ineqCon_inr]

/-- Feasibility for `deflatedVINLP L r p θs` at `(θ, y)` is equivalent to
`sumKlGaussianDeflation r p θs θ ≤ y`. -/
@[grind =] theorem isFeasible_deflatedVINLP_iff {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r p : ℝ) (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (deflatedVINLP L r p θs).IsFeasible q ↔ sumKlGaussianDeflation r p θs q.1 ≤ q.2 := by
  rw [deflatedVINLP_def, isFeasible_deflateVarNLP_iff]
  exact and_iff_right (isFeasible_undeflatedVINLP L q.1)

/-- On the common exterior `∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal`,
LICQ holds unconditionally at `(θ, y)` for `deflatedVINLP L r p θs`. -/
theorem hasLICQ_deflatedVINLP {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ) (r p : ℝ)
    {θs : Fin k → EuclideanSpace ℝ (Fin 2)} {θ : EuclideanSpace ℝ (Fin 2)} (y : ℝ)
    (hkl : ∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal) :
    (deflatedVINLP L r p θs).HasLICQ (θ, y) := by
  have hm_diff : DifferentiableAt ℝ (sumKlGaussianDeflation r p θs) θ :=
    ((contDiffOn_sumKlGaussianDeflation r p θs).contDiffAt
      ((isOpen_exterior_klGaussian r θs).mem_nhds hkl)).differentiableAt (by simp)
  rw [deflatedVINLP_def,
    hasLICQ_deflateVarNLP_iff (fun i ↦ i.elim) (fun j ↦ j.elim) hm_diff]
  exact hasLICQ_undeflatedVINLP L θ

/-- **KKT transfer and distinct-Gaussian guarantee for deflated variational inference**: if
`(θ, y)` is a KKT point of `deflatedVINLP L r p θs` (`0 ≤ r`), `L` is differentiable at `θ`, and
`sumKlGaussianDeflationExt r p θs θ ≤ (y : EReal)`, then the deflation multiplier vanishes,
`fderiv ℝ L θ = 0` (`∇ L θ = 0`), LICQ holds at `(θ, y)`, and `θ` defines a Gaussian distribution
strictly separated from every previously found `θs j`. -/
theorem kkt_deflatedVINLP_implies_stationary_and_distinct {k : ℕ}
    {L : EuclideanSpace ℝ (Fin 2) → ℝ} {r p : ℝ} (hr : 0 ≤ r)
    {θs : Fin k → EuclideanSpace ℝ (Fin 2)} {θ : EuclideanSpace ℝ (Fin 2)} {y : ℝ}
    {μ : Empty → ℝ} {lam : Empty ⊕ Unit → ℝ}
    (hkkt : (deflatedVINLP L r p θs).IsKKTPoint (θ, y) μ lam)
    (hL : DifferentiableAt ℝ L θ)
    (hext : sumKlGaussianDeflationExt r p θs θ ≤ (y : EReal)) :
    lam (Sum.inr ()) = 0 ∧
      fderiv ℝ L θ = 0 ∧
      ∇ L θ = 0 ∧
      (deflatedVINLP L r p θs).HasLICQ (θ, y) ∧
      ∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal ∧
        θ ≠ θs j ∧ gaussianParam θ ≠ gaussianParam (θs j) := by
  have hkl : ∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal :=
    ((sumKlGaussianDeflationExt_le_coe_iff r p y θs θ).mp hext).1
  have hm_diff : DifferentiableAt ℝ (sumKlGaussianDeflation r p θs) θ :=
    ((contDiffOn_sumKlGaussianDeflation r p θs).contDiffAt
      ((isOpen_exterior_klGaussian r θs).mem_nhds hkl)).differentiableAt (by simp)
  rw [deflatedVINLP_def] at hkkt
  rcases isKKTPoint_of_isKKTPoint_deflateVarNLP hkkt hL (fun i ↦ i.elim) (fun j ↦ j.elim) hm_diff
    with ⟨hη, hkkt_undefl⟩
  have hfderiv : fderiv ℝ L θ = 0 := (isKKTPoint_undeflatedVINLP_iff L θ μ _).mp hkkt_undefl
  have hgrad : ∇ L θ = 0 := by
    rw [gradient, hfderiv, map_zero]
  have hne := gaussianParam_ne_of_sumKlGaussianDeflationExt_le hr hext
  exact ⟨hη, hfderiv, hgrad, hasLICQ_deflatedVINLP L r p y hkl,
    fun j ↦ ⟨hkl j, (hne j).1, (hne j).2⟩⟩

/-! ### 4. Log-Barrier Reformulation and Bimodal Non-Vacuity Witness -/

/-- Unconstrained log-barrier reformulation objective
`L θ - rbar * Real.log (y - sumKlGaussianDeflation r p θs θ)`. -/
def viLogBarrierObj {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ) (rbar r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) : ℝ :=
  L θ - rbar * Real.log (y - sumKlGaussianDeflation r p θs θ)

/-- Definitional unfolding of `viLogBarrierObj`. -/
theorem viLogBarrierObj_def {k : ℕ} :
    viLogBarrierObj (k := k) = fun (L : EuclideanSpace ℝ (Fin 2) → ℝ) (rbar r p : ℝ)
      (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) ↦
      L θ - rbar * Real.log (y - sumKlGaussianDeflation r p θs θ) := by rfl

/-- Evaluation formula for `viLogBarrierObj`. -/
@[simp, grind =] theorem viLogBarrierObj_apply {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (rbar r p : ℝ) (θs : Fin k → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    viLogBarrierObj L rbar r p θs θ y =
      L θ - rbar * Real.log (y - sumKlGaussianDeflation r p θs θ) := by rfl

/-- Joint smoothness (`ContDiffAt ℝ n`) of the log-barrier reformulation objective
`(θ, y) ↦ viLogBarrierObj L rbar r p θs θ y` at any strictly feasible `(θ, y)`. -/
theorem contDiffAt_viLogBarrierObj {k : ℕ} {n : WithTop ℕ∞}
    {L : EuclideanSpace ℝ (Fin 2) → ℝ} (rbar r p : ℝ)
    {θs : Fin k → EuclideanSpace ℝ (Fin 2)} {θ : EuclideanSpace ℝ (Fin 2)} {y : ℝ}
    (hL : ContDiffAt ℝ n L θ)
    (hkl : ∀ j, r < (klDiv (gaussianParam θ) (gaussianParam (θs j))).toReal)
    (hy : sumKlGaussianDeflation r p θs θ < y) :
    ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      viLogBarrierObj L rbar r p θs q.1 q.2) (θ, y) := by
  have hfun : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      viLogBarrierObj L rbar r p θs q.1 q.2) =
      fun q ↦ L q.1 - rbar * Real.log (q.2 - sumKlGaussianDeflation r p θs q.1) := rfl
  rw [hfun]
  have hsum_cd : ContDiffAt ℝ n (sumKlGaussianDeflation r p θs) θ :=
    ((contDiffOn_sumKlGaussianDeflation r p θs).of_le le_top).contDiffAt
      ((isOpen_exterior_klGaussian r θs).mem_nhds hkl)
  have hL_prod : ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ L q.1) (θ, y) :=
    hL.comp (θ, y) contDiffAt_fst
  have hsum_prod : ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      sumKlGaussianDeflation r p θs q.1) (θ, y) :=
    ContDiffAt.comp (g := sumKlGaussianDeflation r p θs) (f := Prod.fst) (x := (θ, y))
      hsum_cd contDiffAt_fst
  have hlog : ContDiffAt ℝ n (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.log (q.2 - sumKlGaussianDeflation r p θs q.1)) (θ, y) :=
    (contDiffAt_snd.sub hsum_prod).log (sub_pos.mpr hy).ne'
  exact hL_prod.sub (contDiffAt_const.mul hlog)

/-- Exact scalar derivative of `viLogBarrierObj` with respect to the slack variable `y` in the
strictly feasible region `sumKlGaussianDeflation r p θs θ < y`. -/
theorem hasDerivAt_viLogBarrierObj_snd {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (rbar r p : ℝ) (θs : Fin k → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 2)) {y : ℝ}
    (hy : sumKlGaussianDeflation r p θs θ < y) :
    HasDerivAt (fun y' ↦ viLogBarrierObj L rbar r p θs θ y')
      (-rbar / (y - sumKlGaussianDeflation r p θs θ)) y := by
  let s := sumKlGaussianDeflation r p θs θ
  have hpos : y - s ≠ 0 := (sub_pos.mpr hy).ne'
  have hlog : HasDerivAt (fun y' : ℝ ↦ Real.log (y' - s)) (1 / (y - s)) y := by
    simpa using ((hasDerivAt_id y).sub_const s).log hpos
  have hbar : HasDerivAt (fun y' : ℝ ↦ L θ - rbar * Real.log (y' - s))
      (0 - rbar * (1 / (y - s))) y :=
    (hasDerivAt_const y (L θ)).sub (hlog.const_mul rbar)
  have hfun : (fun y' ↦ viLogBarrierObj L rbar r p θs θ y') =
      fun y' ↦ L θ - rbar * Real.log (y' - s) := by
    ext y'; rw [viLogBarrierObj_apply]
  rw [hfun]
  convert hbar using 1
  change -rbar / (y - s) = 0 - rbar * (1 / (y - s))
  ring

/-- Fréchet derivative of `viLogBarrierObj` with respect to the slack variable `y` in the strictly
feasible region `sumKlGaussianDeflation r p θs θ < y`. -/
theorem hasFDerivAt_viLogBarrierObj_snd {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (rbar r p : ℝ) (θs : Fin k → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 2)) {y : ℝ}
    (hy : sumKlGaussianDeflation r p θs θ < y) :
    HasFDerivAt (fun y' ↦ viLogBarrierObj L rbar r p θs θ y')
      ((-rbar / (y - sumKlGaussianDeflation r p θs θ)) • ContinuousLinearMap.id ℝ ℝ) y := by
  convert (hasDerivAt_viLogBarrierObj_snd L rbar r p θs θ hy).hasFDerivAt using 1
  ext
  simp [mul_comm]

/-- Partial `y`-derivative formula for `viLogBarrierObj` at any strictly feasible `y`. -/
theorem deriv_viLogBarrierObj_snd {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    (rbar r p : ℝ) (θs : Fin k → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 2)) {y : ℝ}
    (hy : sumKlGaussianDeflation r p θs θ < y) :
    deriv (fun y' ↦ viLogBarrierObj L rbar r p θs θ y') y =
      -rbar / (y - sumKlGaussianDeflation r p θs θ) :=
  (hasDerivAt_viLogBarrierObj_snd L rbar r p θs θ hy).deriv

/-- For any positive barrier coefficient `0 < rbar` and strictly feasible `y`, the partial
`y`-derivative of `viLogBarrierObj` is strictly negative (so exact KKT stationarity in `y` is
approached only in the limit `rbar → 0`). -/
theorem deriv_viLogBarrierObj_snd_neg {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    {rbar : ℝ} (hrbar : 0 < rbar) (r p : ℝ) (θs : Fin k → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 2)) {y : ℝ}
    (hy : sumKlGaussianDeflation r p θs θ < y) :
    deriv (fun y' ↦ viLogBarrierObj L rbar r p θs θ y') y < 0 := by
  rw [deriv_viLogBarrierObj_snd L rbar r p θs θ hy]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hrbar) (sub_pos.mpr hy)

/-- For `0 < rbar` and strictly feasible `y`, `deriv (fun y' ↦ viLogBarrierObj ...) y ≠ 0`. -/
theorem deriv_viLogBarrierObj_snd_ne_zero {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    {rbar : ℝ} (hrbar : 0 < rbar) (r p : ℝ) (θs : Fin k → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 2)) {y : ℝ}
    (hy : sumKlGaussianDeflation r p θs θ < y) :
    deriv (fun y' ↦ viLogBarrierObj L rbar r p θs θ y') y ≠ 0 :=
  (deriv_viLogBarrierObj_snd_neg L hrbar r p θs θ hy).ne

/-- Boundary blow-up of the log-barrier reformulation: for fixed `θ` and positive barrier weight
`0 < rbar`, as `y` approaches `sumKlGaussianDeflation r p θs θ` from above,
`viLogBarrierObj L rbar r p θs θ y → +∞`. -/
theorem tendsto_viLogBarrierObj_atTop {k : ℕ} (L : EuclideanSpace ℝ (Fin 2) → ℝ)
    {rbar : ℝ} (hrbar : 0 < rbar) (r p : ℝ)
    (θs : Fin k → EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun y ↦ viLogBarrierObj L rbar r p θs θ y)
      (𝓝[>] (sumKlGaussianDeflation r p θs θ)) atTop := by
  let s := sumKlGaussianDeflation r p θs θ
  have hsub : Tendsto (fun y : ℝ ↦ y - s) (𝓝[>] s) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun y : ℝ ↦ y - s) := continuous_id.sub continuous_const
      simpa [s] using (hcont.tendsto s).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.mpr hy
  have hlog : Tendsto (fun y : ℝ ↦ Real.log (y - s)) (𝓝[>] s) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hsub
  have hmul : Tendsto (fun y : ℝ ↦ -(rbar * Real.log (y - s))) (𝓝[>] s) atTop := by
    have hneg : Tendsto (fun y : ℝ ↦ (-rbar) * Real.log (y - s)) (𝓝[>] s) atTop :=
      (tendsto_const_mul_atTop_of_neg (neg_lt_zero.mpr hrbar)).mpr hlog
    exact hneg.congr fun y ↦ by ring
  have hobj : (fun y ↦ viLogBarrierObj L rbar r p θs θ y) =
      fun y ↦ -(rbar * Real.log (y - s)) + L θ := by
    ext y
    rw [viLogBarrierObj_apply]
    ring
  rw [hobj]
  exact Filter.Tendsto.atTop_add hmul tendsto_const_nhds

/-- Concrete 2D bimodal witness with parameters `r = 1, p = 3`:
for the double-well loss `L θ = (θ 0) ^ 2 * (θ 0 - 2) ^ 2 + (θ 1) ^ 2` with prior minimizer
`θ₀ = (0, 0)`, the nearby point `θNear = (1, 0)` has KL divergence `1 / 2 ≤ 1`
(`klGaussianDeflationExt = ⊤`), while the second mode `θFar = (2, 0)` has KL divergence `2 > 1`,
`sumKlGaussianDeflationExt 1 3 ![θ₀] θFar = 1 ≤ 2`, and `(θFar, 2)` is a regular KKT point of
`deflatedVINLP L 1 3 ![θ₀]` yielding a distinct Gaussian `gaussianParam θFar ≠ gaussianParam θ₀`. -/
theorem witness_klGaussianDeflation_fin2 :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let θNear : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let θFar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (θ 0) ^ 2 * (θ 0 - 2) ^ 2 + (θ 1) ^ 2
    (klDiv (gaussianParam θNear) (gaussianParam θ₀)).toReal = 1 / 2 ∧
      klGaussianDeflationExt 1 3 θ₀ θNear = ⊤ ∧
      (klDiv (gaussianParam θFar) (gaussianParam θ₀)).toReal = 2 ∧
      sumKlGaussianDeflationExt 1 3 ![θ₀] θFar = (1 : EReal) ∧
      sumKlGaussianDeflationExt 1 3 ![θ₀] θFar ≤ (2 : EReal) ∧
      fderiv ℝ L θ₀ = 0 ∧
      (deflatedVINLP L 1 3 ![θ₀]).HasLICQ (θFar, 2) ∧
      (deflatedVINLP L 1 3 ![θ₀]).IsKKTPoint (θFar, 2) isEmptyElim (fun _ ↦ 0) ∧
      gaussianParam θFar ≠ gaussianParam θ₀ := by
  intro θ₀ θNear θFar L
  have hklNear : (klDiv (gaussianParam θNear) (gaussianParam θ₀)).toReal = 1 / 2 := by
    rw [toReal_klDiv_gaussianParam]
    change ((0 : ℝ) - 0) + (Real.exp (2 * 0) + (1 - 0) ^ 2) / (2 * Real.exp (2 * 0)) - 1 / 2 =
      1 / 2
    norm_num
  have hklFar : (klDiv (gaussianParam θFar) (gaussianParam θ₀)).toReal = 2 := by
    rw [toReal_klDiv_gaussianParam]
    change ((0 : ℝ) - 0) + (Real.exp (2 * 0) + (2 - 0) ^ 2) / (2 * Real.exp (2 * 0)) - 1 / 2 = 2
    norm_num
  have hNear_le : (klDiv (gaussianParam θNear) (gaussianParam θ₀)).toReal ≤ 1 := by
    rw [hklNear]; norm_num
  have hFar_gt : (1 : ℝ) < (klDiv (gaussianParam θFar) (gaussianParam θ₀)).toReal := by
    rw [hklFar]; norm_num
  have hvalFar : klGaussianDeflation 1 3 θ₀ θFar = 1 := by
    rw [klGaussianDeflation_apply, hklFar]; norm_num
  have hsumExt : sumKlGaussianDeflationExt 1 3 ![θ₀] θFar = (1 : EReal) := by
    rw [sumKlGaussianDeflationExt_apply, Fin.sum_univ_one, Matrix.cons_val_zero,
      klGaussianDeflationExt_apply_of_gt 1 3 hFar_gt, hvalFar, EReal.coe_one]
  have hsumLe : sumKlGaussianDeflationExt 1 3 ![θ₀] θFar ≤ (2 : EReal) := by
    rw [hsumExt, ← EReal.coe_one]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
  have hsumReal : sumKlGaussianDeflation 1 3 ![θ₀] θFar = 1 := by
    rw [sumKlGaussianDeflation_apply, Fin.sum_univ_one, Matrix.cons_val_zero, hvalFar]
  have hL_nonneg : ∀ θ, 0 ≤ L θ := fun θ ↦
    add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hL_θ₀ : L θ₀ = 0 := by
    change (0 : ℝ) ^ 2 * (0 - 2) ^ 2 + (0 : ℝ) ^ 2 = 0; norm_num
  have hL_θFar : L θFar = 0 := by
    change (2 : ℝ) ^ 2 * (2 - 2) ^ 2 + (0 : ℝ) ^ 2 = 0; norm_num
  have hfderiv₀ : fderiv ℝ L θ₀ = 0 := by
    have hmin : IsLocalMin L θ₀ := Filter.Eventually.of_forall fun θ ↦ by
      rw [hL_θ₀]; exact hL_nonneg θ
    exact hmin.fderiv_eq_zero
  have hfderivFar : fderiv ℝ L θFar = 0 := by
    have hmin : IsLocalMin L θFar := Filter.Eventually.of_forall fun θ ↦ by
      rw [hL_θFar]; exact hL_nonneg θ
    exact hmin.fderiv_eq_zero
  have hL_diff : DifferentiableAt ℝ L θFar := by
    have hp0 : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) :=
      contDiff_piLp_apply (p := 2)
    have hp1 : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) :=
      contDiff_piLp_apply (p := 2)
    exact (((hp0.pow 2).mul ((hp0.sub contDiff_const).pow 2)).add
      (hp1.pow 2)).contDiffAt.differentiableAt (by simp)
  have hkl_all : ∀ j : Fin 1,
      (1 : ℝ) < (klDiv (gaussianParam θFar) (gaussianParam (![θ₀] j))).toReal := fun j ↦ by
    fin_cases j; simpa using hFar_gt
  have hlicq : (deflatedVINLP L 1 3 ![θ₀]).HasLICQ (θFar, 2) :=
    hasLICQ_deflatedVINLP L 1 3 2 hkl_all
  have hkkt : (deflatedVINLP L 1 3 ![θ₀]).IsKKTPoint (θFar, 2) isEmptyElim (fun _ ↦ 0) := by
    rw [(deflatedVINLP L 1 3 ![θ₀]).isKKTPoint_iff]
    refine ⟨?_, fun _ ↦ le_refl 0, fun _ ↦ zero_mul _, ?_⟩
    · rw [isFeasible_deflatedVINLP_iff, hsumReal]; norm_num
    · have hobj_eq : (deflatedVINLP L 1 3 ![θ₀]).obj =
          L ∘ ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ := by
        ext q; exact deflatedVINLP_obj L 1 3 ![θ₀] q
      have hobj : fderiv ℝ (deflatedVINLP L 1 3 ![θ₀]).obj (θFar, 2) = 0 := by
        rw [hobj_eq, (hL_diff.hasFDerivAt.comp (θFar, 2)
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt).fderiv,
          hfderivFar, ContinuousLinearMap.zero_comp]
      simp [hobj]
  have hdistinct :=
    (kkt_deflatedVINLP_implies_stationary_and_distinct (by norm_num) hkkt hL_diff hsumLe).2.2.2.2 0
  exact ⟨hklNear, klGaussianDeflationExt_apply_of_le 1 3 hNear_le, hklFar, hsumExt, hsumLe,
    hfderiv₀, hlicq, hkkt, hdistinct.2.2⟩

end Papers.arxiv_2201_11926
