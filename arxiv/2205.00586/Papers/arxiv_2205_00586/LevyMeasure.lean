module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, V. T. Montshiwa, "Fitting
   Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach",
   arXiv:2205.00586 (v1), https://arxiv.org/abs/2205.00586. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.TemperedStable
public import PaperLib.Probability.LevyProcess.ParametricSubordinator
public import PaperLib.Probability.LevyProcess.LevyKhintchine

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Generalized Tempered Stable (GTS) Lévy Measure, Activity Dichotomy, and Finite Variation

Formalization of the 7-parameter Generalized Tempered Stable (GTS) Lévy measure, its tempering
factorization, positive/reflected one-sided decomposition, total mass (finite vs. infinite jump
activity) dichotomy, finite-variation and polynomial/exponential moment integrability, and sharp
upper stability-index boundary under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_00586.GTSParams`, `Papers.arxiv_2205_00586.GTSParams.symmetricHalf`,
  `Papers.arxiv_2205_00586.GTSParams.sp500Fit`, `Papers.arxiv_2205_00586.GTSParams.spyFit`,
  `Papers.arxiv_2205_00586.GTSParams.btcFit`, `Papers.arxiv_2205_00586.GTSParams.toFin7`,
  `Papers.arxiv_2205_00586.GTSParams.ofFin7`, `Papers.arxiv_2205_00586.gtsInteriorDomain`:
  7-parameter GTS parameter structure, empirical maximum-likelihood fits from Table 2, and
  coordinate embeddings in `Fin 7 → ℝ`.
- `Papers.arxiv_2205_00586.gtsTemperingFn`, `Papers.arxiv_2205_00586.stableLevyDensity`,
  `Papers.arxiv_2205_00586.stableLevyMeasure`, `Papers.arxiv_2205_00586.oneSidedGTSDensity`,
  `Papers.arxiv_2205_00586.oneSidedGTSMeasure`, `Papers.arxiv_2205_00586.gtsLevyDensity`,
  `Papers.arxiv_2205_00586.gtsLevyMeasure`:
  GTS tempering function, untempered $\alpha$-stable Lévy measure, one-sided GTS Lévy measure, and
  two-sided GTS Lévy measure.
- `Papers.arxiv_2205_00586.gtsLevyMeasure_eq_withDensity_tempering`,
  `Papers.arxiv_2205_00586.gtsLevyMeasure_eq_add_neg`:
  exponential tempering product factorization $V(dx) = q(x)\,V_{\mathrm{stable}}(dx)$ and
  positive/reflected decomposition $V = V_+ + (V_-) \circ (-\mathrm{id})^{-1}$.
- `Papers.arxiv_2205_00586.oneSidedGTSMeasure_univ`,
  `Papers.arxiv_2205_00586.gtsLevyMeasure_univ`,
  `Papers.arxiv_2205_00586.integral_one_gtsLevyMeasure`,
  `Papers.arxiv_2205_00586.gtsLevyMeasure_univ_eq_top`,
  `Papers.arxiv_2205_00586.gtsLevyMeasure_univ_eq_top_iff`:
  total mass dichotomy separating the finite-activity compound Poisson regime ($\beta_\pm < 0$)
  from the infinite-activity regime ($\beta_+ \ge 0$ or $\beta_- \ge 0$).
- `Papers.arxiv_2205_00586.isFiniteVariationLevyMeasure_gtsLevyMeasure`,
  `Papers.arxiv_2205_00586.integrable_min_one_abs_gtsLevyMeasure`,
  `Papers.arxiv_2205_00586.hasLevyTailMoment_gtsLevyMeasure`,
  `Papers.arxiv_2205_00586.integrable_id_gtsLevyMeasure`,
  `Papers.arxiv_2205_00586.integrable_pow_gtsLevyMeasure`,
  `Papers.arxiv_2205_00586.integral_pow_gtsLevyMeasure`,
  `Papers.arxiv_2205_00586.integrable_exp_restrict_one_le_abs_gtsLevyMeasure`:
  finite-variation Lévy measure theorem for $\beta_\pm < 1$, raw jump moments, and exponential
  tail integrability.
- `Papers.arxiv_2205_00586.isLevyMeasure_gtsLevyMeasure_of_lt_two`,
  `Papers.arxiv_2205_00586.not_isFiniteVariationLevyMeasure_gtsLevyMeasure_of_one_le`,
  `Papers.arxiv_2205_00586.witness_gtsLevyMeasure_boundary_one`,
  `Papers.arxiv_2205_00586.witness_gtsParams_empirical_fits`:
  sharpness at the $\beta_+ = 1$ boundary and concrete non-degenerate witnesses.

## Source correspondence

- `arXiv:2205.00586v1`, Section 1 & Section 2:
  - Eq. 1.1 (`\label{eq:l1}`): `gtsLevyDensity`, `gtsLevyMeasure`, `GTSParams`.
  - Eq. 2.1 (`\label{eq:l21}`): `gtsTemperingFn`.
  - Eq. 2.2 (`\label{eq:l22}`): `stableLevyDensity`, `stableLevyMeasure`.
  - Eq. 2.3 (`\label{eq:l23}`): `gtsLevyDensity_eq_mul_tempering`,
    `gtsLevyMeasure_eq_withDensity_tempering`, `gtsLevyMeasure_eq_add_neg`.
  - Eq. 2.4 (`\label{eq:l24}`): `oneSidedGTSMeasure_univ`, `gtsLevyMeasure_univ`,
    `integral_one_gtsLevyMeasure`, `gtsLevyMeasure_univ_eq_top`,
    `gtsLevyMeasure_univ_eq_top_iff`.
  - Eq. 2.5 (`\label{eq:l25}`): `isFiniteVariationLevyMeasure_gtsLevyMeasure`,
    `integrable_min_one_abs_gtsLevyMeasure`, `hasLevyTailMoment_gtsLevyMeasure`,
    `integrable_id_gtsLevyMeasure`, `integrable_pow_gtsLevyMeasure`,
    `integral_pow_gtsLevyMeasure`, `integrable_exp_restrict_one_le_abs_gtsLevyMeasure`.
- `arXiv:2205.00586v1`, Section 3.2 & Section 4, Table 2 (`\label{tab:2}`):
  - `GTSParams.toFin7`, `GTSParams.ofFin7`, `gtsInteriorDomain`, `GTSParams.sp500Fit`,
    `GTSParams.spyFit`, `GTSParams.btcFit`.

## Formalization notes

- **Upper stability-index boundary $\beta_\pm = 1$ in Eq. 1.1 and Eq. 2.5 (`\label{eq:l1}`,
  `\label{eq:l25}`)**: `arXiv:2205.00586v1` states the parameter range
  $0 \le \beta_+ \le 1$, $0 \le \beta_- \le 1$, $\alpha_\pm \ge 0$, $\lambda_\pm \ge 0$ in Eq. 1.1
  and asserts $\int_{-\infty}^{+\infty} \min(1, |x|)\,V(dx) < +\infty$ in Eq. 2.5. At the upper
  endpoint $\beta_+ = 1$ (or $\beta_- = 1$) with $\alpha_+ > 0$ (respectively $\alpha_- > 0$),
  $V(dx)$ remains a valid infinite-variation Lévy measure
  (`isLevyMeasure_gtsLevyMeasure_of_lt_two`), but
  $\int_0^1 x \cdot \alpha_+ e^{-\lambda_+ x} x^{-2}\,dx = +\infty$, so Eq. 2.5 fails
  (`not_isFiniteVariationLevyMeasure_gtsLevyMeasure_of_one_le`, witnessed by
  `witness_gtsLevyMeasure_boundary_one`). The sharp finite-variation condition is $\beta_+ < 1$
  and $\beta_- < 1$ (which also encompasses the negative indices $\beta_\pm < 0$ estimated in
  Table 2 and analyzed in Eq. 2.4, where $\lambda_\pm > 0$ ensures tail integrability).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2205_00586

/-! ### GTS Parameter Vector, Empirical Fits, and Coordinate Maps -/

section Parameters

/-- Parameter vector `V = (μ, βPos, βNeg, αPos, αNeg, lamPos, lamNeg)` of a 7-parameter
Generalized Tempered Stable (GTS) distribution in the finite-variation regime `βPos < 1`,
`βNeg < 1` with nonnegative scale intensities `αPos, αNeg ≥ 0` and strictly positive tempering
decay rates `lamPos, lamNeg > 0`. -/
@[ext]
structure GTSParams where
  /-- Location parameter `μ`. -/
  μ : ℝ
  /-- Positive-side stability index `β₊ < 1`. -/
  βPos : ℝ
  /-- Negative-side stability index `β₋ < 1`. -/
  βNeg : ℝ
  /-- Positive-side scale (intensity) parameter `α₊ ≥ 0`. -/
  αPos : ℝ
  /-- Negative-side scale (intensity) parameter `α₋ ≥ 0`. -/
  αNeg : ℝ
  /-- Positive-side tempering decay rate `λ₊ > 0`. -/
  lamPos : ℝ
  /-- Negative-side tempering decay rate `λ₋ > 0`. -/
  lamNeg : ℝ
  /-- Finite-variation upper bound `β₊ < 1`. -/
  βPos_lt_one : βPos < 1
  /-- Finite-variation upper bound `β₋ < 1`. -/
  βNeg_lt_one : βNeg < 1
  /-- Nonnegativity of `α₊`. -/
  αPos_nonneg : 0 ≤ αPos
  /-- Nonnegativity of `α₋`. -/
  αNeg_nonneg : 0 ≤ αNeg
  /-- Strict positivity of `λ₊`. -/
  lamPos_pos : 0 < lamPos
  /-- Strict positivity of `λ₋`. -/
  lamNeg_pos : 0 < lamNeg

/-- Canonical symmetric GTS parameter benchmark with `μ = 0`, `β₊ = β₋ = 1 / 2`,
`α₊ = α₋ = 1`, and `λ₊ = λ₋ = 1`. -/
def GTSParams.symmetricHalf : GTSParams where
  μ := 0
  βPos := 1 / 2
  βNeg := 1 / 2
  αPos := 1
  αNeg := 1
  lamPos := 1
  lamNeg := 1
  βPos_lt_one := by norm_num
  βNeg_lt_one := by norm_num
  αPos_nonneg := zero_le_one
  αNeg_nonneg := zero_le_one
  lamPos_pos := zero_lt_one
  lamNeg_pos := zero_lt_one

instance : Inhabited GTSParams := ⟨.symmetricHalf⟩

/-- Maximum-likelihood GTS parameter fit for S&P 500 daily returns (`β₊ > 0`, `β₋ < 0`). -/
def GTSParams.sp500Fit : GTSParams where
  μ := -0.5274011
  βPos := 0.5174702
  βNeg := -0.0888191
  αPos := 0.6735391
  αNeg := 0.6083026
  lamPos := 1.2665066
  lamNeg := 1.0807322
  βPos_lt_one := by norm_num
  βNeg_lt_one := by norm_num
  αPos_nonneg := by norm_num
  αNeg_nonneg := by norm_num
  lamPos_pos := by norm_num
  lamNeg_pos := by norm_num

/-- Maximum-likelihood GTS parameter fit for SPY ETF daily returns (`β₊ > 0`, `β₋ > 0`). -/
def GTSParams.spyFit : GTSParams where
  μ := -0.4145983
  βPos := 0.5235145
  βNeg := 0.1531474
  αPos := 0.6365290
  αNeg := 0.5118005
  lamPos := 1.2407793
  lamNeg := 0.9354772
  βPos_lt_one := by norm_num
  βNeg_lt_one := by norm_num
  αPos_nonneg := by norm_num
  αNeg_nonneg := by norm_num
  lamPos_pos := by norm_num
  lamNeg_pos := by norm_num

/-- Maximum-likelihood GTS parameter fit for Bitcoin (BTC) daily returns (`β₊ < 0`, `β₋ > 0`). -/
def GTSParams.btcFit : GTSParams where
  μ := 0.0284876
  βPos := -0.2560435
  βNeg := 0.3863913
  αPos := 1.2868131
  αNeg := 0.2771887
  lamPos := 3.7929526
  lamNeg := 1.9676313
  βPos_lt_one := by norm_num
  βNeg_lt_one := by norm_num
  αPos_nonneg := by norm_num
  αNeg_nonneg := by norm_num
  lamPos_pos := by norm_num
  lamNeg_pos := by norm_num

@[simp, grind =] theorem GTSParams.symmetricHalf_μ : GTSParams.symmetricHalf.μ = 0 := rfl
@[simp, grind =] theorem GTSParams.symmetricHalf_βPos : GTSParams.symmetricHalf.βPos = 1 / 2 := rfl
@[simp, grind =] theorem GTSParams.symmetricHalf_βNeg : GTSParams.symmetricHalf.βNeg = 1 / 2 := rfl
@[simp, grind =] theorem GTSParams.symmetricHalf_αPos : GTSParams.symmetricHalf.αPos = 1 := rfl
@[simp, grind =] theorem GTSParams.symmetricHalf_αNeg : GTSParams.symmetricHalf.αNeg = 1 := rfl
@[simp, grind =] theorem GTSParams.symmetricHalf_lamPos : GTSParams.symmetricHalf.lamPos = 1 := rfl
@[simp, grind =] theorem GTSParams.symmetricHalf_lamNeg : GTSParams.symmetricHalf.lamNeg = 1 := rfl

/-- Embeds `GTSParams` into `Fin 7 → ℝ` as `V = (μ, β₊, β₋, α₊, α₋, λ₊, λ₋)`. -/
def GTSParams.toFin7 (p : GTSParams) : Fin 7 → ℝ :=
  ![p.μ, p.βPos, p.βNeg, p.αPos, p.αNeg, p.lamPos, p.lamNeg]

/-- Constructs a `GTSParams` from a 7-dimensional coordinate vector `v : Fin 7 → ℝ` satisfying the
GTS parameter domain constraints. -/
def GTSParams.ofFin7 (v : Fin 7 → ℝ) (hβPos : v 1 < 1) (hβNeg : v 2 < 1)
    (hαPos : 0 ≤ v 3) (hαNeg : 0 ≤ v 4) (hlamPos : 0 < v 5) (hlamNeg : 0 < v 6) : GTSParams where
  μ := v 0
  βPos := v 1
  βNeg := v 2
  αPos := v 3
  αNeg := v 4
  lamPos := v 5
  lamNeg := v 6
  βPos_lt_one := hβPos
  βNeg_lt_one := hβNeg
  αPos_nonneg := hαPos
  αNeg_nonneg := hαNeg
  lamPos_pos := hlamPos
  lamNeg_pos := hlamNeg

@[simp, grind =] theorem GTSParams.toFin7_zero (p : GTSParams) : p.toFin7 0 = p.μ := rfl
@[simp, grind =] theorem GTSParams.toFin7_one (p : GTSParams) : p.toFin7 1 = p.βPos := rfl
@[simp, grind =] theorem GTSParams.toFin7_two (p : GTSParams) : p.toFin7 2 = p.βNeg := rfl
@[simp, grind =] theorem GTSParams.toFin7_three (p : GTSParams) : p.toFin7 3 = p.αPos := rfl
@[simp, grind =] theorem GTSParams.toFin7_four (p : GTSParams) : p.toFin7 4 = p.αNeg := rfl
@[simp, grind =] theorem GTSParams.toFin7_five (p : GTSParams) : p.toFin7 5 = p.lamPos := rfl
@[simp, grind =] theorem GTSParams.toFin7_six (p : GTSParams) : p.toFin7 6 = p.lamNeg := rfl

section OfFin7Simp
variable (v : Fin 7 → ℝ) (hβPos : v 1 < 1) (hβNeg : v 2 < 1)
  (hαPos : 0 ≤ v 3) (hαNeg : 0 ≤ v 4) (hlamPos : 0 < v 5) (hlamNeg : 0 < v 6)

@[simp, grind =] theorem GTSParams.ofFin7_μ :
    (GTSParams.ofFin7 v hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).μ = v 0 := rfl
@[simp, grind =] theorem GTSParams.ofFin7_βPos :
    (GTSParams.ofFin7 v hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).βPos = v 1 := rfl
@[simp, grind =] theorem GTSParams.ofFin7_βNeg :
    (GTSParams.ofFin7 v hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).βNeg = v 2 := rfl
@[simp, grind =] theorem GTSParams.ofFin7_αPos :
    (GTSParams.ofFin7 v hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).αPos = v 3 := rfl
@[simp, grind =] theorem GTSParams.ofFin7_αNeg :
    (GTSParams.ofFin7 v hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).αNeg = v 4 := rfl
@[simp, grind =] theorem GTSParams.ofFin7_lamPos :
    (GTSParams.ofFin7 v hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).lamPos = v 5 := rfl
@[simp, grind =] theorem GTSParams.ofFin7_lamNeg :
    (GTSParams.ofFin7 v hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).lamNeg = v 6 := rfl

@[simp, grind =] theorem GTSParams.toFin7_ofFin7 :
    (GTSParams.ofFin7 v hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).toFin7 = v := by
  ext i; fin_cases i <;> rfl

end OfFin7Simp

@[simp, grind =] theorem GTSParams.ofFin7_toFin7 (p : GTSParams) :
    GTSParams.ofFin7 p.toFin7 p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
      p.lamPos_pos p.lamNeg_pos = p := by
  ext <;> rfl

/-- The coordinate embedding `GTSParams.toFin7 : GTSParams → (Fin 7 → ℝ)` is injective. -/
theorem GTSParams.toFin7_injective : Function.Injective GTSParams.toFin7 := by
  intro p q hpq
  ext
  · exact congrFun hpq 0
  · exact congrFun hpq 1
  · exact congrFun hpq 2
  · exact congrFun hpq 3
  · exact congrFun hpq 4
  · exact congrFun hpq 5
  · exact congrFun hpq 6

/-- Open interior parameter domain `{v : Fin 7 → ℝ | v 1 < 1 ∧ v 2 < 1 ∧ 0 < v 3 ∧ 0 < v 4 ∧
0 < v 5 ∧ 0 < v 6}` in `ℝ^7` for interior maximum-likelihood optimization. -/
def gtsInteriorDomain : Set (Fin 7 → ℝ) :=
  {v | v 1 < 1 ∧ v 2 < 1 ∧ 0 < v 3 ∧ 0 < v 4 ∧ 0 < v 5 ∧ 0 < v 6}

/-- The interior GTS parameter domain `gtsInteriorDomain` is an open subset of `Fin 7 → ℝ`. -/
theorem isOpen_gtsInteriorDomain : IsOpen gtsInteriorDomain := by
  have heq : gtsInteriorDomain =
      (fun v : Fin 7 → ℝ ↦ v 1) ⁻¹' Iio 1 ∩
        ((fun v : Fin 7 → ℝ ↦ v 2) ⁻¹' Iio 1 ∩
          ((fun v : Fin 7 → ℝ ↦ v 3) ⁻¹' Ioi 0 ∩
            ((fun v : Fin 7 → ℝ ↦ v 4) ⁻¹' Ioi 0 ∩
              ((fun v : Fin 7 → ℝ ↦ v 5) ⁻¹' Ioi 0 ∩
                (fun v : Fin 7 → ℝ ↦ v 6) ⁻¹' Ioi 0)))) := by
    ext v; simp [gtsInteriorDomain]
  rw [heq]
  exact (((continuous_apply 1).isOpen_preimage _ isOpen_Iio).inter
    (((continuous_apply 2).isOpen_preimage _ isOpen_Iio).inter
      (((continuous_apply 3).isOpen_preimage _ isOpen_Ioi).inter
        (((continuous_apply 4).isOpen_preimage _ isOpen_Ioi).inter
          (((continuous_apply 5).isOpen_preimage _ isOpen_Ioi).inter
            ((continuous_apply 6).isOpen_preimage _ isOpen_Ioi))))))

/-- Any `GTSParams` with strictly positive scale intensities `α₊ > 0` and `α₋ > 0` maps into
`gtsInteriorDomain`. -/
theorem GTSParams.toFin7_mem_gtsInteriorDomain {p : GTSParams} (hαPos : 0 < p.αPos)
    (hαNeg : 0 < p.αNeg) : p.toFin7 ∈ gtsInteriorDomain :=
  ⟨p.βPos_lt_one, p.βNeg_lt_one, hαPos, hαNeg, p.lamPos_pos, p.lamNeg_pos⟩

/-- Constructs a `GTSParams` from any point `v ∈ gtsInteriorDomain`. -/
def GTSParams.ofFin7Mem (v : Fin 7 → ℝ) (hv : v ∈ gtsInteriorDomain) : GTSParams :=
  GTSParams.ofFin7 v hv.1 hv.2.1 hv.2.2.1.le hv.2.2.2.1.le hv.2.2.2.2.1 hv.2.2.2.2.2

end Parameters

/-! ### Tempering Function, Stable Density, and GTS Lévy Measures -/

section DensitiesAndMeasures

/-- Exponential tempering function
`q(x) = exp (-lamPos * x) 1_{x > 0} + exp (-lamNeg * |x|) 1_{x < 0}` (with `q(0) = 0`) multiplying
the untempered `α`-stable Lévy measure. -/
def gtsTemperingFn (lamPos lamNeg x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-(lamPos * x))
  else if x < 0 then Real.exp (-(lamNeg * |x|))
  else 0

theorem gtsTemperingFn_def (lamPos lamNeg x : ℝ) :
    gtsTemperingFn lamPos lamNeg x =
      if 0 < x then Real.exp (-(lamPos * x))
      else if x < 0 then Real.exp (-(lamNeg * |x|))
      else 0 := rfl

@[simp, grind =] theorem gtsTemperingFn_of_pos {lamPos lamNeg x : ℝ} (hx : 0 < x) :
    gtsTemperingFn lamPos lamNeg x = Real.exp (-(lamPos * x)) :=
  ite_eq_left hx

@[simp, grind =] theorem gtsTemperingFn_of_neg {lamPos lamNeg x : ℝ} (hx : x < 0) :
    gtsTemperingFn lamPos lamNeg x = Real.exp (-(lamNeg * |x|)) := by
  rw [gtsTemperingFn_def, ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]

@[simp, grind =] theorem gtsTemperingFn_zero (lamPos lamNeg : ℝ) :
    gtsTemperingFn lamPos lamNeg 0 = 0 := by
  simp [gtsTemperingFn_def]

/-- Nonnegativity of `gtsTemperingFn` for all parameters and points. -/
theorem gtsTemperingFn_nonneg (lamPos lamNeg x : ℝ) : 0 ≤ gtsTemperingFn lamPos lamNeg x := by
  rw [gtsTemperingFn_def]; split_ifs <;> positivity

/-- For nonnegative tempering rates `lamPos, lamNeg ≥ 0`, `gtsTemperingFn lamPos lamNeg x ≤ 1`
everywhere. -/
theorem gtsTemperingFn_le_one {lamPos lamNeg x : ℝ} (hlamPos : 0 ≤ lamPos) (hlamNeg : 0 ≤ lamNeg) :
    gtsTemperingFn lamPos lamNeg x ≤ 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [gtsTemperingFn_of_neg hx]; exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])
  · simp
  · rw [gtsTemperingFn_of_pos hx]; exact Real.exp_le_one_iff.mpr (by nlinarith [hx.le])

/-- Measurability of `gtsTemperingFn lamPos lamNeg`. -/
@[fun_prop] theorem measurable_gtsTemperingFn (lamPos lamNeg : ℝ) :
    Measurable (gtsTemperingFn lamPos lamNeg) :=
  Measurable.ite measurableSet_Ioi (by fun_prop)
    (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)

/-- Untempered two-sided power-law Lévy density
`αPos / x ^ (1 + βPos)` on `x > 0` and `αNeg / |x| ^ (1 + βNeg)` on `x < 0`
(when `αPos, αNeg ≥ 0`). -/
def stableLevyDensity (βPos βNeg αPos αNeg x : ℝ) : ℝ :=
  if 0 < x then (if 0 ≤ αPos then αPos / x ^ (1 + βPos) else 0)
  else if x < 0 then (if 0 ≤ αNeg then αNeg / |x| ^ (1 + βNeg) else 0)
  else 0

theorem stableLevyDensity_def (βPos βNeg αPos αNeg x : ℝ) :
    stableLevyDensity βPos βNeg αPos αNeg x =
      if 0 < x then (if 0 ≤ αPos then αPos / x ^ (1 + βPos) else 0)
      else if x < 0 then (if 0 ≤ αNeg then αNeg / |x| ^ (1 + βNeg) else 0)
      else 0 := rfl

@[simp, grind =] theorem stableLevyDensity_of_pos {βPos βNeg αPos αNeg x : ℝ} (hαPos : 0 ≤ αPos)
    (hx : 0 < x) : stableLevyDensity βPos βNeg αPos αNeg x = αPos / x ^ (1 + βPos) := by
  rw [stableLevyDensity_def, ite_eq_left hx, ite_eq_left hαPos]

@[simp, grind =] theorem stableLevyDensity_of_neg {βPos βNeg αPos αNeg x : ℝ} (hαNeg : 0 ≤ αNeg)
    (hx : x < 0) : stableLevyDensity βPos βNeg αPos αNeg x = αNeg / |x| ^ (1 + βNeg) := by
  rw [stableLevyDensity_def, ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx, ite_eq_left hαNeg]

@[simp, grind =] theorem stableLevyDensity_zero (βPos βNeg αPos αNeg : ℝ) :
    stableLevyDensity βPos βNeg αPos αNeg 0 = 0 := by
  simp [stableLevyDensity_def]

/-- Nonnegativity of `stableLevyDensity` for all parameters and points. -/
theorem stableLevyDensity_nonneg (βPos βNeg αPos αNeg x : ℝ) :
    0 ≤ stableLevyDensity βPos βNeg αPos αNeg x := by
  rw [stableLevyDensity_def]; split_ifs with h1 h2 h3 h4 <;> positivity

private lemma measurable_if_prop (p : Prop) [Decidable p] (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable fun x ↦ if p then f x else 0 := by
  by_cases hp : p <;> simp [hp, hf]

/-- Measurability of `stableLevyDensity βPos βNeg αPos αNeg`. -/
@[fun_prop] theorem measurable_stableLevyDensity (βPos βNeg αPos αNeg : ℝ) :
    Measurable (stableLevyDensity βPos βNeg αPos αNeg) :=
  Measurable.ite measurableSet_Ioi
    (measurable_if_prop (0 ≤ αPos) (fun x ↦ αPos / x ^ (1 + βPos)) (by fun_prop))
    (Measurable.ite measurableSet_Iio
      (measurable_if_prop (0 ≤ αNeg) (fun x ↦ αNeg / |x| ^ (1 + βNeg)) (by fun_prop))
      measurable_const)

/-- Untempered two-sided power-law Lévy measure
`volume.withDensity (ENNReal.ofReal ∘ stableLevyDensity βPos βNeg αPos αNeg)`. -/
def stableLevyMeasure (βPos βNeg αPos αNeg : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (stableLevyDensity βPos βNeg αPos αNeg x)

theorem stableLevyMeasure_def (βPos βNeg αPos αNeg : ℝ) :
    stableLevyMeasure βPos βNeg αPos αNeg =
      volume.withDensity fun x ↦ ENNReal.ofReal (stableLevyDensity βPos βNeg αPos αNeg x) := rfl

/-- `stableLevyMeasure` is σ-finite for all parameter values. -/
instance instSigmaFiniteStableLevyMeasure (βPos βNeg αPos αNeg : ℝ) :
    SigmaFinite (stableLevyMeasure βPos βNeg αPos αNeg) := by
  rw [stableLevyMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- When `βPos = βNeg = α ∈ (0, 2)` and `cPos, cNeg > 0`, `stableLevyMeasure` agrees with
`twoSidedStableLevyMeasure α cPos cNeg`. -/
theorem stableLevyMeasure_eq_twoSidedStableLevyMeasure {α cPos cNeg : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (hcPos : 0 < cPos) (hcNeg : 0 < cNeg) :
    stableLevyMeasure α α cPos cNeg = twoSidedStableLevyMeasure α cPos cNeg := by
  rw [stableLevyMeasure_def, twoSidedStableLevyMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal ?_)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [stableLevyDensity_of_neg hcNeg.le hx,
      twoSidedStableLevyDensity_of_neg hα0 hα2 hcNeg.le hx, add_comm 1 α]
  · simp
  · rw [stableLevyDensity_of_pos hcPos.le hx,
      twoSidedStableLevyDensity_of_pos hα0 hα2 hcPos.le hx, add_comm 1 α]

/-- One-sided Generalized Tempered Stable Lévy density
`α * exp (-(lam * x)) / x ^ (1 + β)` for `0 ≤ α` and `0 < x` (and `0` otherwise). -/
def oneSidedGTSDensity (β α lam x : ℝ) : ℝ :=
  if 0 ≤ α ∧ 0 < x then α * Real.exp (-(lam * x)) / x ^ (1 + β) else 0

theorem oneSidedGTSDensity_def (β α lam x : ℝ) :
    oneSidedGTSDensity β α lam x =
      if 0 ≤ α ∧ 0 < x then α * Real.exp (-(lam * x)) / x ^ (1 + β) else 0 := rfl

@[simp, grind =] theorem oneSidedGTSDensity_of_pos {β α lam x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    oneSidedGTSDensity β α lam x = α * Real.exp (-(lam * x)) / x ^ (1 + β) :=
  ite_eq_left ⟨hα, hx⟩

@[simp, grind =] theorem oneSidedGTSDensity_of_nonpos {β α lam x : ℝ} (hx : x ≤ 0) :
    oneSidedGTSDensity β α lam x = 0 :=
  ite_eq_right fun h ↦ not_lt_of_ge hx h.2

/-- Vanishing of `oneSidedGTSDensity` at `0`. -/
@[grind =] theorem oneSidedGTSDensity_zero (β α lam : ℝ) :
    oneSidedGTSDensity β α lam 0 = 0 :=
  oneSidedGTSDensity_of_nonpos le_rfl

/-- Nonnegativity of `oneSidedGTSDensity` for all parameters and points. -/
theorem oneSidedGTSDensity_nonneg (β α lam x : ℝ) : 0 ≤ oneSidedGTSDensity β α lam x := by
  rw [oneSidedGTSDensity_def]; split_ifs with h
  · exact div_nonneg (mul_nonneg h.1 (Real.exp_nonneg _)) (Real.rpow_nonneg h.2.le _)
  · exact le_rfl

/-- Measurability of `oneSidedGTSDensity β α lam`. -/
@[fun_prop] theorem measurable_oneSidedGTSDensity (β α lam : ℝ) :
    Measurable (oneSidedGTSDensity β α lam) := by
  have heq : oneSidedGTSDensity β α lam =
      fun x ↦ if 0 < x then (if 0 ≤ α then α * Real.exp (-(lam * x)) / x ^ (1 + β) else 0)
        else 0 := by
    ext x; by_cases hx : 0 < x <;> by_cases hα : 0 ≤ α <;> simp [oneSidedGTSDensity_def, hx, hα]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi
    (measurable_if_prop (0 ≤ α) (fun x ↦ α * Real.exp (-(lam * x)) / x ^ (1 + β)) (by fun_prop))
    measurable_const

/-- One-sided Generalized Tempered Stable Lévy measure on `(0, ∞)`. -/
def oneSidedGTSMeasure (β α lam : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (oneSidedGTSDensity β α lam x)

theorem oneSidedGTSMeasure_def (β α lam : ℝ) :
    oneSidedGTSMeasure β α lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (oneSidedGTSDensity β α lam x) := rfl

/-- `oneSidedGTSMeasure` is σ-finite for all parameter values. -/
instance instSigmaFiniteOneSidedGTSMeasure (β α lam : ℝ) :
    SigmaFinite (oneSidedGTSMeasure β α lam) := by
  rw [oneSidedGTSMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

@[simp, grind =] theorem oneSidedGTSMeasure_zero_intensity (β lam : ℝ) :
    oneSidedGTSMeasure β 0 lam = 0 := by
  rw [oneSidedGTSMeasure_def]
  exact (withDensity_congr_ae (ae_of_all _ fun x ↦ by
    by_cases hx : 0 < x <;> simp [oneSidedGTSDensity_def, hx])).trans withDensity_zero

/-- For `0 < β < 2`, `α > 0`, and `lam > 0`, `oneSidedGTSMeasure β α lam` coincides with
`temperedStableLevyMeasure β α lam`. -/
theorem oneSidedGTSMeasure_eq_temperedStableLevyMeasure {β α lam : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hα : 0 < α) (hlam : 0 < lam) :
    oneSidedGTSMeasure β α lam = temperedStableLevyMeasure β α lam := by
  rw [oneSidedGTSMeasure_def, temperedStableLevyMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal ?_)
  by_cases hx : 0 < x
  · rw [oneSidedGTSDensity_of_pos hα.le hx,
      temperedStableLevyDensity_of_pos hβ0 hβ2 hα hlam hx, add_comm]
  · rw [oneSidedGTSDensity_of_nonpos (not_lt.mp hx),
      temperedStableLevyDensity_of_nonpos (not_lt.mp hx)]

/-- Two-sided Generalized Tempered Stable Lévy density
`αPos exp (-(lamPos x)) / x^(1 + βPos)` on `x > 0` and
`αNeg exp (-(lamNeg |x|)) / |x|^(1 + βNeg)` on `x < 0` (for `0 ≤ αPos, αNeg`). -/
def gtsLevyDensity (βPos βNeg αPos αNeg lamPos lamNeg x : ℝ) : ℝ :=
  oneSidedGTSDensity βPos αPos lamPos x + oneSidedGTSDensity βNeg αNeg lamNeg (-x)

theorem gtsLevyDensity_def (βPos βNeg αPos αNeg lamPos lamNeg x : ℝ) :
    gtsLevyDensity βPos βNeg αPos αNeg lamPos lamNeg x =
      oneSidedGTSDensity βPos αPos lamPos x + oneSidedGTSDensity βNeg αNeg lamNeg (-x) := rfl

@[simp, grind =] theorem gtsLevyDensity_of_pos {βPos βNeg αPos αNeg lamPos lamNeg x : ℝ}
    (hαPos : 0 ≤ αPos) (hx : 0 < x) :
    gtsLevyDensity βPos βNeg αPos αNeg lamPos lamNeg x =
      αPos * Real.exp (-(lamPos * x)) / x ^ (1 + βPos) := by
  rw [gtsLevyDensity_def, oneSidedGTSDensity_of_pos hαPos hx,
    oneSidedGTSDensity_of_nonpos (by linarith : -x ≤ 0), add_zero]

@[simp, grind =] theorem gtsLevyDensity_of_neg {βPos βNeg αPos αNeg lamPos lamNeg x : ℝ}
    (hαNeg : 0 ≤ αNeg) (hx : x < 0) :
    gtsLevyDensity βPos βNeg αPos αNeg lamPos lamNeg x =
      αNeg * Real.exp (-(lamNeg * |x|)) / |x| ^ (1 + βNeg) := by
  rw [gtsLevyDensity_def, oneSidedGTSDensity_of_nonpos hx.le, zero_add,
    oneSidedGTSDensity_of_pos hαNeg (neg_pos.mpr hx), abs_of_neg hx]

@[simp, grind =] theorem gtsLevyDensity_zero (βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsLevyDensity βPos βNeg αPos αNeg lamPos lamNeg 0 = 0 := by
  simp [gtsLevyDensity_def]

/-- Nonnegativity of `gtsLevyDensity` for all parameters and points. -/
theorem gtsLevyDensity_nonneg (βPos βNeg αPos αNeg lamPos lamNeg x : ℝ) :
    0 ≤ gtsLevyDensity βPos βNeg αPos αNeg lamPos lamNeg x :=
  add_nonneg (oneSidedGTSDensity_nonneg βPos αPos lamPos x)
    (oneSidedGTSDensity_nonneg βNeg αNeg lamNeg (-x))

/-- Measurability of `gtsLevyDensity βPos βNeg αPos αNeg lamPos lamNeg`. -/
@[fun_prop] theorem measurable_gtsLevyDensity (βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    Measurable (gtsLevyDensity βPos βNeg αPos αNeg lamPos lamNeg) :=
  (measurable_oneSidedGTSDensity βPos αPos lamPos).add
    ((measurable_oneSidedGTSDensity βNeg αNeg lamNeg).comp measurable_neg)

/-- Two-sided Generalized Tempered Stable Lévy measure `V(dx)` on `ℝ`. -/
def gtsLevyMeasure (βPos βNeg αPos αNeg lamPos lamNeg : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (gtsLevyDensity βPos βNeg αPos αNeg lamPos lamNeg x)

theorem gtsLevyMeasure_def (βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg =
      volume.withDensity fun x ↦
        ENNReal.ofReal (gtsLevyDensity βPos βNeg αPos αNeg lamPos lamNeg x) := rfl

/-- `gtsLevyMeasure` is σ-finite for all parameter values. -/
instance instSigmaFiniteGtsLevyMeasure (βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    SigmaFinite (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  rw [gtsLevyMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- The GTS Lévy measure associated with a parameter vector `p : GTSParams`. -/
def GTSParams.levyMeasure (p : GTSParams) : Measure ℝ :=
  gtsLevyMeasure p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg

theorem GTSParams.levyMeasure_def (p : GTSParams) :
    p.levyMeasure = gtsLevyMeasure p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg := rfl

/-- Symmetric-index GTS (`βPos = βNeg = Y`, `αPos = αNeg = C`, `lamPos = M`, `lamNeg = G`)
specializes to `cgmyLevyMeasure C G M Y` when `C, G, M > 0` and `Y < 2`. -/
theorem gtsLevyMeasure_eq_cgmyLevyMeasure {C G M Y : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M)
    (hY2 : Y < 2) : gtsLevyMeasure Y Y C C M G = cgmyLevyMeasure C G M Y := by
  rw [gtsLevyMeasure_def, cgmyLevyMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal ?_)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [gtsLevyDensity_of_neg hC.le hx, cgmyLevyDensity_of_neg hC hG hM hY2 hx]
  · simp
  · rw [gtsLevyDensity_of_pos hC.le hx, cgmyLevyDensity_of_pos hC hG hM hY2 hx]

/-- At `βPos = βNeg = 0` with `αPos = αNeg = C > 0`, `lamPos = M > 0`, `lamNeg = G > 0`,
`gtsLevyMeasure` specializes to the Variance Gamma Lévy measure `vgLevyMeasure C G M`. -/
theorem gtsLevyMeasure_zero_eq_vgLevyMeasure {C G M : ℝ} (hC : 0 < C) (hG : 0 < G) (hM : 0 < M) :
    gtsLevyMeasure 0 0 C C M G = vgLevyMeasure C G M := by
  rw [vgLevyMeasure_def, gtsLevyMeasure_eq_cgmyLevyMeasure hC hG hM zero_lt_two]

end DensitiesAndMeasures

/-! ### Tempering Product Factorization and Positive/Reflected Decomposition -/

section Factorizations

private lemma withDensity_map_neg {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map Neg.neg = volume.withDensity fun x ↦ f (-x) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  nth_rw 1 [← Measure.map_neg_eq_self (μ := volume)]
  rw [lintegral_map (hf.indicator (measurable_neg hs)) measurable_neg]
  exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- Pointwise product identity `gtsLevyDensity = gtsTemperingFn * stableLevyDensity`. -/
theorem gtsLevyDensity_eq_mul_tempering (βPos βNeg αPos αNeg lamPos lamNeg x : ℝ) :
    gtsLevyDensity βPos βNeg αPos αNeg lamPos lamNeg x =
      gtsTemperingFn lamPos lamNeg x * stableLevyDensity βPos βNeg αPos αNeg x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [gtsTemperingFn_of_neg hx]
    by_cases hαNeg : 0 ≤ αNeg
    · rw [gtsLevyDensity_of_neg hαNeg hx, stableLevyDensity_of_neg hαNeg hx]; ring
    · simp [gtsLevyDensity_def, oneSidedGTSDensity_def, stableLevyDensity_def,
        not_lt.mpr hx.le, hx, hαNeg]
  · simp
  · rw [gtsTemperingFn_of_pos hx]
    by_cases hαPos : 0 ≤ αPos
    · rw [gtsLevyDensity_of_pos hαPos hx, stableLevyDensity_of_pos hαPos hx]; ring
    · simp [gtsLevyDensity_def, oneSidedGTSDensity_def, stableLevyDensity_def,
        not_lt.mpr hx.le, hx, hαPos]

/-- Tempering product factorization `V(dx) = q(x) V_stable(dx)` of the GTS Lévy measure. -/
theorem gtsLevyMeasure_eq_withDensity_tempering (βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg =
      (stableLevyMeasure βPos βNeg αPos αNeg).withDensity
        (fun x ↦ ENNReal.ofReal (gtsTemperingFn lamPos lamNeg x)) := by
  rw [gtsLevyMeasure_def, stableLevyMeasure_def,
    ← withDensity_mul volume
      (measurable_stableLevyDensity βPos βNeg αPos αNeg).ennreal_ofReal
      (measurable_gtsTemperingFn lamPos lamNeg).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (stableLevyDensity_nonneg βPos βNeg αPos αNeg x),
    gtsLevyDensity_eq_mul_tempering, mul_comm]

/-- Decomposition of the two-sided GTS Lévy measure into its positive half-line measure and the
reflection of its negative half-line measure. -/
theorem gtsLevyMeasure_eq_add_neg (βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg =
      oneSidedGTSMeasure βPos αPos lamPos + (oneSidedGTSMeasure βNeg αNeg lamNeg).map Neg.neg := by
  rw [gtsLevyMeasure_def, oneSidedGTSMeasure_def, oneSidedGTSMeasure_def,
    withDensity_map_neg (measurable_oneSidedGTSDensity βNeg αNeg lamNeg).ennreal_ofReal,
    ← withDensity_add_left (measurable_oneSidedGTSDensity βPos αPos lamPos).ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ by
    simp only [gtsLevyDensity_def, Pi.add_apply,
      ENNReal.ofReal_add (oneSidedGTSDensity_nonneg βPos αPos lamPos x)
        (oneSidedGTSDensity_nonneg βNeg αNeg lamNeg (-x))])

end Factorizations

/-! ### Gamma-Integral Helpers and Total Mass Dichotomy -/

section TotalMass

private lemma integrableOn_rpow_mul_exp_neg_Ioi {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * Real.exp (-(r * x))) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := s) (b := r)
    hs one_pos hr).congr_fun (fun _ _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi

private lemma integral_rpow_mul_exp_neg_Ioi {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : -1 < s) :
    ∫ x in Ioi (0 : ℝ), x ^ s * Real.exp (-(r * x)) =
      r ^ (-(s + 1)) * Real.Gamma (s + 1) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := s) (b := r)
    one_pos hs hr
  simpa only [Real.rpow_one, neg_mul, div_one, one_div, inv_one, mul_one] using h

private lemma integrableOn_rpow_mul_exp_neg_Ici {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * Real.exp (-(r * x))) (Ici 1) := by
  have hmax : IntegrableOn (fun x : ℝ ↦ x ^ (max s 0) * Real.exp (-(r * x))) (Ici 1) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((integrableOn_rpow_mul_exp_neg_Ioi hr (by linarith [le_max_right s 0])).mono_set
        (Ioi_subset_Ioi zero_le_one))
  refine hmax.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx (le_max_left s 0))
    (Real.exp_nonneg _)

private lemma integrable_oneSidedGTSMeasure_iff {β α lam : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ} :
    Integrable f (oneSidedGTSMeasure β α lam) ↔
      IntegrableOn (fun x : ℝ ↦ (α * Real.exp (-(lam * x)) / x ^ (1 + β)) * f x) (Ioi 0) := by
  rw [oneSidedGTSMeasure_def,
    integrable_withDensity_iff_integrable_smul'
      (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integrableOn_univ (μ := volume), ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  simp only [ENNReal.toReal_ofReal (oneSidedGTSDensity_nonneg β α lam _), smul_eq_mul]
  have hneg : IntegrableOn (fun x : ℝ ↦ oneSidedGTSDensity β α lam x * f x) (Iic 0) := by
    refine integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    dsimp only
    rw [oneSidedGTSDensity_of_nonpos hx, zero_mul]
  have hpos : EqOn (fun x : ℝ ↦ oneSidedGTSDensity β α lam x * f x)
      (fun x : ℝ ↦ (α * Real.exp (-(lam * x)) / x ^ (1 + β)) * f x) (Ioi 0) := fun x hx ↦ by
    dsimp only
    rw [oneSidedGTSDensity_of_pos hα hx]
  exact ⟨fun h ↦ h.2.congr_fun hpos measurableSet_Ioi,
    fun h ↦ ⟨hneg, h.congr_fun hpos.symm measurableSet_Ioi⟩⟩

private lemma integral_oneSidedGTSMeasure {β α lam : ℝ} (hα : 0 ≤ α) (f : ℝ → ℝ) :
    ∫ x, f x ∂(oneSidedGTSMeasure β α lam) =
      ∫ x in Ioi (0 : ℝ), (α * Real.exp (-(lam * x)) / x ^ (1 + β)) * f x := by
  rw [oneSidedGTSMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
      rw [oneSidedGTSDensity_of_nonpos (not_lt.mp hx), ENNReal.ofReal_zero,
        ENNReal.toReal_zero, zero_smul]]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (oneSidedGTSDensity_nonneg β α lam x),
    oneSidedGTSDensity_of_pos hα hx, smul_eq_mul]

/-- Total mass of the one-sided GTS measure in the finite-activity regime `β < 0`:
`oneSidedGTSMeasure β α lam Set.univ = ENNReal.ofReal (α * lam ^ β * Real.Gamma (-β))`. -/
theorem oneSidedGTSMeasure_univ {β α lam : ℝ} (hβ : β < 0) (hα : 0 ≤ α) (hlam : 0 < lam) :
    oneSidedGTSMeasure β α lam Set.univ =
      ENNReal.ofReal (α * lam ^ β * Real.Gamma (-β)) := by
  have hint_pos : IntegrableOn (fun x : ℝ ↦ α * (x ^ (-(1 + β)) * Real.exp (-(lam * x))))
      (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_Ioi hlam (by linarith)).const_mul α
  have hint : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (oneSidedGTSMeasure β α lam) := by
    rw [integrable_oneSidedGTSMeasure_iff hα]
    refine hint_pos.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [mul_one, div_eq_mul_inv, ← Real.rpow_neg hx.le]
    ring
  let _ : IsFiniteMeasure (oneSidedGTSMeasure β α lam) :=
    (integrable_const_iff.mp hint).resolve_left one_ne_zero
  have hval : ∫ _ : ℝ, (1 : ℝ) ∂(oneSidedGTSMeasure β α lam) =
      α * lam ^ β * Real.Gamma (-β) := by
    rw [integral_oneSidedGTSMeasure hα,
      setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ show
        (α * Real.exp (-(lam * x)) / x ^ (1 + β)) * 1 =
          α * (x ^ (-(1 + β)) * Real.exp (-(lam * x))) by
        rw [mul_one, div_eq_mul_inv, ← Real.rpow_neg hx.le]; ring),
      integral_const_mul, integral_rpow_mul_exp_neg_Ioi hlam (by linarith)]
    have h1 : -(-(1 + β) + 1) = β := by ring
    have h2 : -(1 + β) + 1 = -β := by ring
    rw [h1, h2]; ring
  have hconst : ∫ _ : ℝ, (1 : ℝ) ∂(oneSidedGTSMeasure β α lam) =
      (oneSidedGTSMeasure β α lam Set.univ).toReal := by
    simp [measureReal_def]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← hconst, hval]

/-- When `β < 0`, `0 ≤ α`, and `0 < lam`, `oneSidedGTSMeasure β α lam` is a finite measure. -/
theorem isFiniteMeasure_oneSidedGTSMeasure {β α lam : ℝ} (hβ : β < 0) (hα : 0 ≤ α)
    (hlam : 0 < lam) : IsFiniteMeasure (oneSidedGTSMeasure β α lam) :=
  ⟨by rw [oneSidedGTSMeasure_univ hβ hα hlam]; exact ENNReal.ofReal_lt_top⟩

/-- Bochner integral of the constant `1` against `oneSidedGTSMeasure β α lam` for `β < 0`. -/
theorem integral_one_oneSidedGTSMeasure {β α lam : ℝ} (hβ : β < 0) (hα : 0 ≤ α) (hlam : 0 < lam) :
    ∫ _ : ℝ, (1 : ℝ) ∂(oneSidedGTSMeasure β α lam) = α * lam ^ β * Real.Gamma (-β) := by
  let _ : IsFiniteMeasure (oneSidedGTSMeasure β α lam) :=
    isFiniteMeasure_oneSidedGTSMeasure hβ hα hlam
  rw [integral_const, measureReal_def, oneSidedGTSMeasure_univ hβ hα hlam,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hα (Real.rpow_nonneg hlam.le β))
      (Real.Gamma_pos_of_pos (by linarith)).le), smul_eq_mul, mul_one]

private lemma lintegral_Ioo_rpow_neg_one_eq_top :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-(1 : ℝ))) = ⊤ := by
  by_contra hne
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 : ℝ))) (Ioo 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    exact (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)).trans_lt (lt_top_iff_ne_top.mpr hne)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hint
  linarith

/-- When `0 ≤ β`, `0 < α`, and `0 < lam`, the one-sided GTS measure has infinite total mass. -/
theorem oneSidedGTSMeasure_univ_eq_top {β α lam : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) (hlam : 0 < lam) :
    oneSidedGTSMeasure β α lam Set.univ = ⊤ := by
  have hle : ENNReal.ofReal (α * Real.exp (-lam)) *
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-(1 : ℝ))) ≤
      oneSidedGTSMeasure β α lam Set.univ := by
    rw [oneSidedGTSMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_const_mul _ (by fun_prop)]
    refine (setLIntegral_mono_ae (by fun_prop) <| (ae_restrict_iff' measurableSet_Ioo).mp ?_).trans
      (setLIntegral_le_lintegral _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [oneSidedGTSDensity_of_pos hα.le hx.1,
      ← ENNReal.ofReal_mul (mul_nonneg hα.le (Real.exp_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-lam) ≤ Real.exp (-(lam * x)) :=
      Real.exp_le_exp.mpr (by nlinarith [hx.2])
    have hpow : x ^ (1 + β) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith : (1 : ℝ) ≤ 1 + β)
    have hinv : x ^ (-(1 : ℝ)) ≤ (x ^ (1 + β))⁻¹ := by
      rw [Real.rpow_neg hx.1.le, Real.rpow_one]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx.1 _) hpow
    calc α * Real.exp (-lam) * x ^ (-(1 : ℝ))
        ≤ (α * Real.exp (-(lam * x))) * (x ^ (1 + β))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hα.le) hinv
            (Real.rpow_nonneg hx.1.le _) (mul_nonneg hα.le (Real.exp_nonneg _))
      _ = α * Real.exp (-(lam * x)) / x ^ (1 + β) := (div_eq_mul_inv _ _).symm
  rw [lintegral_Ioo_rpow_neg_one_eq_top,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hle
  exact top_unique hle

/-- Total mass of the two-sided GTS Lévy measure in the finite-activity regime
`βPos < 0, βNeg < 0`. -/
theorem gtsLevyMeasure_univ {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 0) (hβNeg : βNeg < 0) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg Set.univ =
      ENNReal.ofReal (αPos * lamPos ^ βPos * Real.Gamma (-βPos) +
        αNeg * lamNeg ^ βNeg * Real.Gamma (-βNeg)) := by
  rw [gtsLevyMeasure_eq_add_neg, add_apply,
    Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ,
    oneSidedGTSMeasure_univ hβPos hαPos hlamPos, oneSidedGTSMeasure_univ hβNeg hαNeg hlamNeg,
    ← ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg hαPos (Real.rpow_nonneg hlamPos.le βPos))
        (Real.Gamma_pos_of_pos (by linarith)).le)
      (mul_nonneg (mul_nonneg hαNeg (Real.rpow_nonneg hlamNeg.le βNeg))
        (Real.Gamma_pos_of_pos (by linarith)).le)]

/-- When `βPos < 0`, `βNeg < 0`, `0 ≤ αPos`, `0 ≤ αNeg`, `0 < lamPos`, and `0 < lamNeg`,
`gtsLevyMeasure` is a finite measure. -/
theorem isFiniteMeasure_gtsLevyMeasure {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 0) (hβNeg : βNeg < 0) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    IsFiniteMeasure (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) :=
  ⟨by rw [gtsLevyMeasure_univ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg]; exact ENNReal.ofReal_lt_top⟩

/-- Bochner integral of the constant `1` against `gtsLevyMeasure` in the finite-activity regime
`βPos < 0, βNeg < 0`. -/
theorem integral_one_gtsLevyMeasure {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 0) (hβNeg : βNeg < 0) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    ∫ _ : ℝ, (1 : ℝ) ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) =
      αPos * lamPos ^ βPos * Real.Gamma (-βPos) + αNeg * lamNeg ^ βNeg * Real.Gamma (-βNeg) := by
  let _ : IsFiniteMeasure (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) :=
    isFiniteMeasure_gtsLevyMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have hnn : 0 ≤ αPos * lamPos ^ βPos * Real.Gamma (-βPos) +
      αNeg * lamNeg ^ βNeg * Real.Gamma (-βNeg) :=
    add_nonneg
      (mul_nonneg (mul_nonneg hαPos (Real.rpow_nonneg hlamPos.le βPos))
        (Real.Gamma_pos_of_pos (by linarith)).le)
      (mul_nonneg (mul_nonneg hαNeg (Real.rpow_nonneg hlamNeg.le βNeg))
        (Real.Gamma_pos_of_pos (by linarith)).le)
  rw [integral_const, measureReal_def, gtsLevyMeasure_univ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg,
    ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_one]

/-- When either `0 ≤ βPos ∧ 0 < αPos` or `0 ≤ βNeg ∧ 0 < αNeg` with `0 < lamPos` and
`0 < lamNeg`, the two-sided GTS Lévy measure has infinite total mass. -/
theorem gtsLevyMeasure_univ_eq_top {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (h : (0 ≤ βPos ∧ 0 < αPos) ∨ (0 ≤ βNeg ∧ 0 < αNeg)) :
    gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg Set.univ = ⊤ := by
  rw [gtsLevyMeasure_eq_add_neg, add_apply,
    Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ]
  rcases h with ⟨hβPos, hαPos_pos⟩ | ⟨hβNeg, hαNeg_pos⟩
  · rw [oneSidedGTSMeasure_univ_eq_top hβPos hαPos_pos hlamPos, top_add]
  · rw [oneSidedGTSMeasure_univ_eq_top hβNeg hαNeg_pos hlamNeg, add_top]

/-- Exact total-mass dichotomy when `αPos > 0`, `αNeg > 0`, `lamPos > 0`, `lamNeg > 0`:
`gtsLevyMeasure ... Set.univ = ⊤ ↔ 0 ≤ βPos ∨ 0 ≤ βNeg`. -/
theorem gtsLevyMeasure_univ_eq_top_iff {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hαPos : 0 < αPos) (hαNeg : 0 < αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg Set.univ = ⊤ ↔ 0 ≤ βPos ∨ 0 ≤ βNeg := by
  refine ⟨fun htop ↦ ?_, fun h ↦ gtsLevyMeasure_univ_eq_top hlamPos hlamNeg
    (h.imp (fun h1 ↦ ⟨h1, hαPos⟩) (fun h2 ↦ ⟨h2, hαNeg⟩))⟩
  by_contra hlt
  push Not at hlt
  have hfin := isFiniteMeasure_gtsLevyMeasure hlt.1 hlt.2 hαPos.le hαNeg.le hlamPos hlamNeg
  exact (measure_lt_top (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) Set.univ).ne htop

/-- Exact finite-activity characterization when `αPos > 0`, `αNeg > 0`, `lamPos > 0`, `lamNeg > 0`:
`IsFiniteMeasure (gtsLevyMeasure ...)` holds iff `βPos < 0 ∧ βNeg < 0`. -/
theorem isFiniteMeasure_gtsLevyMeasure_iff {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hαPos : 0 < αPos) (hαNeg : 0 < αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    IsFiniteMeasure (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) ↔
      βPos < 0 ∧ βNeg < 0 := by
  refine ⟨fun hfin ↦ ?_, fun ⟨h1, h2⟩ ↦
    isFiniteMeasure_gtsLevyMeasure h1 h2 hαPos.le hαNeg.le hlamPos hlamNeg⟩
  by_contra hge
  have hor : 0 ≤ βPos ∨ 0 ≤ βNeg := by
    by_cases h1 : 0 ≤ βPos
    · exact Or.inl h1
    · exact Or.inr (le_of_not_gt fun h2 ↦ hge ⟨not_le.mp h1, h2⟩)
  exact (measure_lt_top (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) Set.univ).ne
    ((gtsLevyMeasure_univ_eq_top_iff hαPos hαNeg hlamPos hlamNeg).mpr hor)

end TotalMass

/-! ### Finite-Variation Lévy Measure and Moment Integrability -/

section FiniteVariationAndMoments

private lemma isLevyMeasure_map_neg {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
    IsLevyMeasure (ν.map Neg.neg) :=
  ⟨by rw [Measure.map_apply measurable_neg (measurableSet_singleton 0)]; simpa using hν.1,
    by rw [lintegral_map (by fun_prop) measurable_neg]; simpa using hν.2⟩

private lemma integrableOn_pow_mul_oneSidedGTS_Ioo {β α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    {k : ℕ} (hβk : β < (k : ℝ)) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * oneSidedGTSDensity β α lam x) (Ioo 0 1) := by
  have hpow : IntegrableOn (fun x : ℝ ↦ α * x ^ ((k : ℝ) - 1 - β)) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul α
  refine hpow.mono' (((by fun_prop : Measurable fun x : ℝ ↦ x ^ k).mul
    (measurable_oneSidedGTSDensity β α lam)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  rw [oneSidedGTSDensity_of_pos hα hx0, Real.norm_of_nonneg (by positivity),
    show x ^ k * (α * Real.exp (-(lam * x)) / x ^ (1 + β)) =
        (α * x ^ ((k : ℝ) - 1 - β)) * Real.exp (-(lam * x)) by
      have hxk : x ^ k * x ^ (-(1 + β)) = x ^ ((k : ℝ) - 1 - β) := by
        rw [← Real.rpow_natCast x k, ← Real.rpow_add hx0]; congr 1; ring
      rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le, ← hxk]; ring]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [hx0.le]))

private lemma integrableOn_oneSidedGTS_Ici {β α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) :
    IntegrableOn (oneSidedGTSDensity β α lam) (Ici 1) := by
  have h1 : IntegrableOn (fun x : ℝ ↦ α * (x ^ (-(1 + β)) * Real.exp (-(lam * x)))) (Ici 1) :=
    (integrableOn_rpow_mul_exp_neg_Ici hlam (-(1 + β))).const_mul α
  refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ici
  have hp : 0 < x := zero_lt_one.trans_le hx
  dsimp only
  rw [oneSidedGTSDensity_of_pos hα hp, div_eq_mul_inv, ← Real.rpow_neg hp.le]
  ring

/-- For `β < 1`, `0 ≤ α`, and `0 < lam`, `oneSidedGTSMeasure β α lam` is a subordinator
Lévy measure. -/
theorem isSubordinatorLevyMeasure_oneSidedGTSMeasure {β α lam : ℝ} (hβ : β < 1) (hα : 0 ≤ α)
    (hlam : 0 < lam) : IsSubordinatorLevyMeasure (oneSidedGTSMeasure β α lam) :=
  PaperLib.ProbabilityTheory.isSubordinatorLevyMeasure_withDensity
    (measurable_oneSidedGTSDensity β α lam)
    (oneSidedGTSDensity_nonneg β α lam) (fun _ hx ↦ oneSidedGTSDensity_of_nonpos hx)
    (by simpa only [pow_one] using
      integrableOn_pow_mul_oneSidedGTS_Ioo hα hlam (k := 1) (by simpa using hβ))
    (integrableOn_oneSidedGTS_Ici hα hlam)

/-- For `β < 1`, `0 ≤ α`, and `0 < lam`, `oneSidedGTSMeasure β α lam` is a finite-variation
Lévy measure. -/
theorem isFiniteVariationLevyMeasure_oneSidedGTSMeasure {β α lam : ℝ} (hβ : β < 1) (hα : 0 ≤ α)
    (hlam : 0 < lam) : IsFiniteVariationLevyMeasure (oneSidedGTSMeasure β α lam) :=
  (isSubordinatorLevyMeasure_iff_finiteVariation.mp
    (isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ hα hlam)).2

/-- For `βPos < 1`, `βNeg < 1`, `0 ≤ αPos`, `0 ≤ αNeg`, `0 < lamPos`, and `0 < lamNeg`, the
two-sided GTS Lévy measure `gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg` has finite variation.
-/
theorem isFiniteVariationLevyMeasure_gtsLevyMeasure {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    IsFiniteVariationLevyMeasure (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) :=
  gtsLevyMeasure_eq_add_neg βPos βNeg αPos αNeg lamPos lamNeg ▸
    isFiniteVariationLevyMeasure_add
      (isFiniteVariationLevyMeasure_oneSidedGTSMeasure hβPos hαPos hlamPos)
      (isFiniteVariationLevyMeasure_map_neg
        (isFiniteVariationLevyMeasure_oneSidedGTSMeasure hβNeg hαNeg hlamNeg))

/-- Every `GTSParams` parameter vector defines a finite-variation Lévy measure. -/
theorem GTSParams.isFiniteVariationLevyMeasure (p : GTSParams) :
    IsFiniteVariationLevyMeasure p.levyMeasure :=
  isFiniteVariationLevyMeasure_gtsLevyMeasure p.βPos_lt_one p.βNeg_lt_one
    p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos

/-- Every `GTSParams` parameter vector defines a Lévy measure. -/
theorem GTSParams.isLevyMeasure (p : GTSParams) : IsLevyMeasure p.levyMeasure :=
  p.isFiniteVariationLevyMeasure.1

/-- A Lévy measure `ν` on `ℝ` has finite variation iff `x ↦ min 1 |x|` is `ν`-integrable. -/
theorem isFiniteVariationLevyMeasure_iff_integrable_min_one_abs {ν : Measure ℝ}
    (hν : IsLevyMeasure ν) :
    IsFiniteVariationLevyMeasure ν ↔ Integrable (fun x : ℝ ↦ min (1 : ℝ) |x|) ν := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ min (1 : ℝ) |x|) ν :=
    (continuous_const.min continuous_abs).aestronglyMeasurable
  have heq : ∫⁻ x, ‖min (1 : ℝ) |x|‖ₑ ∂ν = ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂ν := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal (le_min zero_le_one (abs_nonneg x)), min_comm, Real.norm_eq_abs]
  refine ⟨fun hfv ↦ ⟨hmeas, heq.trans_lt hfv.2⟩, fun hint ↦ ⟨hν, heq ▸ hint.2⟩⟩

/-- In the finite-variation regime `βPos < 1, βNeg < 1`, `x ↦ min 1 |x|` is integrable against
`gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg`. -/
theorem integrable_min_one_abs_gtsLevyMeasure {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    Integrable (fun x : ℝ ↦ min (1 : ℝ) |x|) (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) :=
  have hfv := isFiniteVariationLevyMeasure_gtsLevyMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  (isFiniteVariationLevyMeasure_iff_integrable_min_one_abs hfv.1).mp hfv

private lemma integrableOn_rpow_mul_exp_oneSidedGTS_Ici {β α lam k θ : ℝ}
    (hα : 0 ≤ α) (hθ : θ < lam) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (θ * x)) (Ici 1)
      (oneSidedGTSMeasure β α lam) := by
  rw [← integrable_indicator_iff measurableSet_Ici, integrable_oneSidedGTSMeasure_iff hα]
  have hbase : IntegrableOn
      (fun x : ℝ ↦ α * (x ^ (k - 1 - β) * Real.exp (-((lam - θ) * x)))) (Ici 1) :=
    (integrableOn_rpow_mul_exp_neg_Ici (sub_pos.mpr hθ) (k - 1 - β)).const_mul α
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun hx ↦ if h1 : x < 1 then Or.inl ⟨hx, h1⟩ else Or.inr (not_lt.mp h1),
      fun h ↦ h.elim And.left (zero_lt_one.trans_le)⟩
  rw [hsplit, integrableOn_union]
  refine ⟨integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo,
    hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ici⟩
  · simp [not_le.mpr hx.2]
  · have hp : 0 < x := zero_lt_one.trans_le hx
    dsimp only
    rw [indicator_of_mem hx, abs_of_pos hp, div_eq_mul_inv, ← Real.rpow_neg hp.le]
    calc α * (x ^ (k - 1 - β) * Real.exp (-((lam - θ) * x)))
        = α * ((x ^ k * x ^ (-(1 + β))) * (Real.exp (-(lam * x)) * Real.exp (θ * x))) := by
          rw [← Real.rpow_add hp, ← Real.exp_add]
          congr 2
          · congr 1; ring
          · congr 1; ring
      _ = α * Real.exp (-(lam * x)) * x ^ (-(1 + β)) * (x ^ k * Real.exp (θ * x)) := by ring

/-- For `0 ≤ α` and `0 < lam`, `oneSidedGTSMeasure β α lam` has finite polynomial tail moments
of all orders `q : ℝ`. -/
theorem hasLevyTailMoment_oneSidedGTSMeasure {β α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (q : ℝ) : HasLevyTailMoment (oneSidedGTSMeasure β α lam) q := by
  have hint : IntegrableOn (fun x : ℝ ↦ |x| ^ q * Real.exp (0 * x)) (Ici 1)
      (oneSidedGTSMeasure β α lam) :=
    integrableOn_rpow_mul_exp_oneSidedGTS_Ici hα hlam
  simp only [zero_mul, Real.exp_zero, mul_one] at hint
  rw [hasLevyTailMoment_iff]
  have hzero : (oneSidedGTSMeasure β α lam).restrict (Iic (-1 : ℝ)) = 0 := by
    rw [oneSidedGTSMeasure_def, restrict_withDensity measurableSet_Iic,
      withDensity_eq_zero_iff (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal.aemeasurable]
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp [oneSidedGTSDensity_of_nonpos (hx.trans (by norm_num))]
  have hset : {x : ℝ | 1 ≤ |x|} = Ici (1 : ℝ) ∪ Iic (-1 : ℝ) := by
    ext x; simp only [mem_ofPred_eq, mem_union, mem_Ici, mem_Iic, le_abs]
    exact ⟨fun h ↦ h.imp id (fun h' ↦ by linarith), fun h ↦ h.imp id (fun h' ↦ by linarith)⟩
  rw [hset, Measure.restrict_union
    (disjoint_left.mpr fun x (h1 : 1 ≤ x) (h2 : x ≤ -1) ↦ by linarith) measurableSet_Iic,
    hzero, add_zero]
  exact (setLIntegral_congr_fun measurableSet_Ici fun x _ ↦
    (Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg x) q)).symm).trans_lt hint.2

/-- For `0 ≤ αPos`, `0 ≤ αNeg`, `0 < lamPos`, and `0 < lamNeg`,
`gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg` has finite polynomial tail moments of all
orders `q : ℝ`. -/
theorem hasLevyTailMoment_gtsLevyMeasure {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (q : ℝ) :
    HasLevyTailMoment (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) q := by
  rw [gtsLevyMeasure_eq_add_neg, hasLevyTailMoment_add_iff, hasLevyTailMoment_map_neg_iff]
  exact ⟨hasLevyTailMoment_oneSidedGTSMeasure hαPos hlamPos q,
    hasLevyTailMoment_oneSidedGTSMeasure hαNeg hlamNeg q⟩

/-- Every `GTSParams` Lévy measure has finite polynomial tail moments of all orders `q : ℝ`. -/
theorem GTSParams.hasLevyTailMoment (p : GTSParams) (q : ℝ) :
    HasLevyTailMoment p.levyMeasure q :=
  hasLevyTailMoment_gtsLevyMeasure p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos q

/-- In the finite-variation regime `βPos < 1, βNeg < 1`, the identity function `id : ℝ → ℝ` is
integrable against `gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg`. -/
theorem integrable_id_gtsLevyMeasure {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    Integrable id (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) :=
  (integrable_id_iff_hasLevyTailMoment_one
    (isFiniteVariationLevyMeasure_gtsLevyMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg)).mpr
    (hasLevyTailMoment_gtsLevyMeasure hαPos hαNeg hlamPos hlamNeg 1)

/-- The identity function `id : ℝ → ℝ` is integrable against `p.levyMeasure` for any `GTSParams`. -/
theorem GTSParams.integrable_id (p : GTSParams) : Integrable id p.levyMeasure :=
  integrable_id_gtsLevyMeasure p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos

private lemma ae_pos_oneSidedGTSMeasure (β α lam : ℝ) :
    ∀ᵐ x ∂(oneSidedGTSMeasure β α lam), 0 < x := by
  rw [oneSidedGTSMeasure_def,
    ae_withDensity_iff (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal]
  filter_upwards with x hx
  by_contra hle
  exact hx (by rw [oneSidedGTSDensity_of_nonpos (not_lt.mp hle), ENNReal.ofReal_zero])

private lemma integrable_rpow_mul_exp_oneSidedGTS {β α lam k θ : ℝ}
    (hα : 0 ≤ α) (hβk : β < k) (hθ : θ < lam) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (θ * x)) (oneSidedGTSMeasure β α lam) := by
  rw [integrable_oneSidedGTSMeasure_iff hα]
  refine IntegrableOn.congr_fun
    ((integrableOn_rpow_mul_exp_neg_Ioi (sub_pos.mpr hθ)
      (by linarith : -1 < k - 1 - β)).const_mul α)
    (fun x hx ↦ ?_) measurableSet_Ioi
  have hp : 0 < x := hx
  rw [abs_of_pos hp, div_eq_mul_inv, ← Real.rpow_neg hp.le]
  calc α * ((x ^ (k - 1 - β)) * Real.exp (-((lam - θ) * x)))
      = α * ((x ^ k * x ^ (-(1 + β))) * (Real.exp (-(lam * x)) * Real.exp (θ * x))) := by
        rw [← Real.rpow_add hp, ← Real.exp_add]
        congr 2
        · congr 1; ring
        · congr 1; ring
    _ = α * Real.exp (-(lam * x)) * x ^ (-(1 + β)) * (x ^ k * Real.exp (θ * x)) := by ring

/-- Weighted exponential-power integrability `|x|^k exp(θ |x|)` for `βPos < 1, βNeg < 1`,
`k ≥ 1`, and `θ < min lamPos lamNeg`. -/
theorem integrable_abs_rpow_mul_exp_abs_gtsLevyMeasure
    {βPos βNeg αPos αNeg lamPos lamNeg k θ : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hk : 1 ≤ k) (hθ : θ < min lamPos lamNeg) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (θ * |x|))
      (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  rw [gtsLevyMeasure_eq_add_neg, integrable_add_measure,
    integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
  have h1 : Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (θ * x))
      (oneSidedGTSMeasure βPos αPos lamPos) :=
    integrable_rpow_mul_exp_oneSidedGTS hαPos (by linarith) (hθ.trans_le (min_le_left _ _))
  have h2 : Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (θ * x))
      (oneSidedGTSMeasure βNeg αNeg lamNeg) :=
    integrable_rpow_mul_exp_oneSidedGTS hαNeg (by linarith) (hθ.trans_le (min_le_right _ _))
  refine ⟨h1.mono' (by fun_prop) ?_, h2.mono' (by fun_prop) ?_⟩
  · filter_upwards [ae_pos_oneSidedGTSMeasure βPos αPos lamPos] with x hp
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos hp]
  · filter_upwards [ae_pos_oneSidedGTSMeasure βNeg αNeg lamNeg] with x hp
    dsimp only [Function.comp_def]
    rw [abs_neg, Real.norm_of_nonneg (by positivity), abs_of_pos hp]

/-- Weighted exponential-power integrability `|x|^k exp(θ x)` for `βPos < 1, βNeg < 1`,
`k ≥ 1`, and `|θ| < min lamPos lamNeg`. -/
theorem integrable_abs_rpow_mul_exp_gtsLevyMeasure
    {βPos βNeg αPos αNeg lamPos lamNeg k θ : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hk : 1 ≤ k) (hθ : |θ| < min lamPos lamNeg) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (θ * x))
      (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  refine (integrable_abs_rpow_mul_exp_abs_gtsLevyMeasure hβPos hβNeg hαPos hαNeg hk
    (θ := |θ|) hθ).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (abs_nonneg x) k)
  calc θ * x ≤ |θ * x| := le_abs_self _
    _ = |θ| * |x| := abs_mul θ x

/-- Polynomial moment integrability `|x|^k` for all real exponents `k ≥ 1` under `gtsLevyMeasure`
when `βPos < 1` and `βNeg < 1`. -/
theorem integrable_abs_rpow_gtsLevyMeasure {βPos βNeg αPos αNeg lamPos lamNeg k : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hk : 1 ≤ k) :
    Integrable (fun x : ℝ ↦ |x| ^ k) (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  have h := integrable_abs_rpow_mul_exp_abs_gtsLevyMeasure
    hβPos hβNeg hαPos hαNeg hk (θ := 0) (lt_min hlamPos hlamNeg)
  simpa only [zero_mul, Real.exp_zero, mul_one] using h

/-- Natural-power integrability `x^n` for all `n ≥ 1` under `gtsLevyMeasure` when `βPos < 1` and
`βNeg < 1`. -/
theorem integrable_pow_gtsLevyMeasure {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ x ^ n) (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  refine (integrable_abs_rpow_gtsLevyMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
    (by exact_mod_cast hn : (1 : ℝ) ≤ n)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, Real.rpow_natCast]

/-- Natural-power integrability `x^n` (`n ≥ 1`) under `p.levyMeasure` for any `GTSParams`. -/
theorem GTSParams.integrable_pow (p : GTSParams) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ x ^ n) p.levyMeasure :=
  integrable_pow_gtsLevyMeasure p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hn

/-- Closed-form `n`-th raw jump moment (`n ≥ 1`) of `gtsLevyMeasure` for `βPos < 1, βNeg < 1`:
`∫ x, x^n dV = αPos Γ(n - βPos) / lamPos^(n - βPos) + (-1)^n αNeg Γ(n - βNeg) / lamNeg^(n - βNeg)`.
-/
theorem integral_pow_gtsLevyMeasure {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x : ℝ, x ^ n ∂(gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) =
      αPos * Real.Gamma ((n : ℝ) - βPos) / lamPos ^ ((n : ℝ) - βPos) +
        (-1 : ℝ) ^ n * (αNeg * Real.Gamma ((n : ℝ) - βNeg) / lamNeg ^ ((n : ℝ) - βNeg)) := by
  have hone_side (β α lam : ℝ) (hβ : β < 1) (hα : 0 ≤ α) (hlam : 0 < lam) :
      ∫ x : ℝ, x ^ n ∂(oneSidedGTSMeasure β α lam) =
        α * Real.Gamma ((n : ℝ) - β) / lam ^ ((n : ℝ) - β) := by
    have hn_gt : β < (n : ℝ) := hβ.trans_le (by exact_mod_cast hn)
    rw [integral_oneSidedGTSMeasure hα,
      setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ show
        (α * Real.exp (-(lam * x)) / x ^ (1 + β)) * x ^ n =
          α * (x ^ ((n : ℝ) - 1 - β) * Real.exp (-(lam * x))) by
        have hpow : x ^ n * x ^ (-(1 + β)) = x ^ ((n : ℝ) - 1 - β) := by
          rw [← Real.rpow_natCast x n, ← Real.rpow_add hx]; congr 1; ring
        rw [div_eq_mul_inv, ← Real.rpow_neg hx.le]
        calc α * Real.exp (-(lam * x)) * x ^ (-(1 + β)) * x ^ n
            = α * ((x ^ n * x ^ (-(1 + β))) * Real.exp (-(lam * x))) := by ring
          _ = α * (x ^ ((n : ℝ) - 1 - β) * Real.exp (-(lam * x))) := by rw [hpow]),
      integral_const_mul, integral_rpow_mul_exp_neg_Ioi hlam (by linarith)]
    have h1 : -((n : ℝ) - 1 - β + 1) = -((n : ℝ) - β) := by ring
    have h2 : (n : ℝ) - 1 - β + 1 = (n : ℝ) - β := by ring
    rw [h1, h2, Real.rpow_neg hlam.le, div_eq_mul_inv]
    ring
  have hint_pos : Integrable (fun x : ℝ ↦ x ^ n) (oneSidedGTSMeasure βPos αPos lamPos) := by
    refine (integrable_rpow_mul_exp_oneSidedGTS hαPos (k := n) (θ := 0)
      (hβPos.trans_le (by exact_mod_cast hn)) hlamPos).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, Real.rpow_natCast, zero_mul, Real.exp_zero, mul_one]
  have hint_neg : Integrable (fun x : ℝ ↦ x ^ n)
      ((oneSidedGTSMeasure βNeg αNeg lamNeg).map Neg.neg) := by
    rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
    refine (integrable_rpow_mul_exp_oneSidedGTS hαNeg (k := n) (θ := 0)
      (hβNeg.trans_le (by exact_mod_cast hn)) hlamNeg).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, abs_pow, abs_neg, Real.rpow_natCast, zero_mul, Real.exp_zero, mul_one]
  rw [gtsLevyMeasure_eq_add_neg, integral_add_measure hint_pos hint_neg,
    integral_map measurable_neg.aemeasurable (by fun_prop),
    show (fun x : ℝ ↦ (-x) ^ n) = fun x : ℝ ↦ (-1 : ℝ) ^ n * x ^ n from
      funext fun x ↦ neg_pow x n,
    integral_const_mul, hone_side βPos αPos lamPos hβPos hαPos hlamPos,
    hone_side βNeg αNeg lamNeg hβNeg hαNeg hlamNeg]

/-- Closed-form `n`-th raw jump moment (`n ≥ 1`) under `p.levyMeasure` for any `GTSParams`. -/
theorem GTSParams.integral_pow (p : GTSParams) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x : ℝ, x ^ n ∂p.levyMeasure =
      p.αPos * Real.Gamma ((n : ℝ) - p.βPos) / p.lamPos ^ ((n : ℝ) - p.βPos) +
        (-1 : ℝ) ^ n * (p.αNeg * Real.Gamma ((n : ℝ) - p.βNeg) / p.lamNeg ^ ((n : ℝ) - p.βNeg)) :=
  integral_pow_gtsLevyMeasure p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hn

/-- Tail exponential integrability of `x ↦ exp (θ * x)` on `{x | 1 ≤ |x|}` under
`gtsLevyMeasure` for any `-lamNeg < θ < lamPos` (and arbitrary stability indices `βPos, βNeg`). -/
theorem integrable_exp_restrict_one_le_abs_gtsLevyMeasure
    {βPos βNeg αPos αNeg lamPos lamNeg θ : ℝ}
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hθ_lo : -lamNeg < θ) (hθ_hi : θ < lamPos) :
    Integrable (fun x : ℝ ↦ Real.exp (θ * x))
      ((gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg).restrict {x : ℝ | 1 ≤ |x|}) := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (θ * x)) (Ici 1)
      (oneSidedGTSMeasure βPos αPos lamPos) := by
    have h := integrableOn_rpow_mul_exp_oneSidedGTS_Ici (β := βPos) (k := 0) hαPos hθ_hi
    simpa only [Real.rpow_zero, one_mul] using h
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp ((-θ) * x)) (Ici 1)
      (oneSidedGTSMeasure βNeg αNeg lamNeg) := by
    have h := integrableOn_rpow_mul_exp_oneSidedGTS_Ici (β := βNeg) (k := 0) hαNeg
      (by linarith : -θ < lamNeg)
    simpa only [Real.rpow_zero, one_mul] using h
  have hset : {x : ℝ | 1 ≤ |x|} = Ici (1 : ℝ) ∪ Iic (-1 : ℝ) := by
    ext x; simp only [mem_ofPred_eq, mem_union, mem_Ici, mem_Iic, le_abs]
    exact ⟨fun h ↦ h.imp id (fun h' ↦ by linarith), fun h ↦ h.imp id (fun h' ↦ by linarith)⟩
  have hneg_zero (β α lam : ℝ) : (oneSidedGTSMeasure β α lam).restrict (Iic (-1 : ℝ)) = 0 := by
    rw [oneSidedGTSMeasure_def, restrict_withDensity measurableSet_Iic,
      withDensity_eq_zero_iff (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal.aemeasurable]
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp [oneSidedGTSDensity_of_nonpos (hx.trans (by norm_num))]
  rw [gtsLevyMeasure_eq_add_neg, Measure.restrict_add, integrable_add_measure]
  refine ⟨?_, ?_⟩
  · change IntegrableOn (fun x : ℝ ↦ Real.exp (θ * x)) {x : ℝ | 1 ≤ |x|}
      (oneSidedGTSMeasure βPos αPos lamPos)
    rw [hset, integrableOn_union]
    exact ⟨h1, by rw [IntegrableOn, hneg_zero]; exact integrable_zero_measure⟩
  · have hmap_res : ((oneSidedGTSMeasure βNeg αNeg lamNeg).map Neg.neg).restrict
        {x : ℝ | 1 ≤ |x|} =
        ((oneSidedGTSMeasure βNeg αNeg lamNeg).restrict {x : ℝ | 1 ≤ |x|}).map Neg.neg := by
      rw [Measure.restrict_map measurable_neg
        (measurableSet_le measurable_const continuous_abs.measurable),
        show Neg.neg ⁻¹' {x : ℝ | 1 ≤ |x|} = {x : ℝ | 1 ≤ |x|} by ext x; simp]
    rw [hmap_res, integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
    change IntegrableOn (fun x : ℝ ↦ Real.exp (θ * -x)) {x : ℝ | 1 ≤ |x|}
      (oneSidedGTSMeasure βNeg αNeg lamNeg)
    rw [hset, integrableOn_union]
    refine ⟨h2.congr_fun (fun x _ ↦ by ring_nf) measurableSet_Ici, ?_⟩
    rw [IntegrableOn, hneg_zero]; exact integrable_zero_measure

/-- Tail exponential integrability of `x ↦ exp (θ * x)` on `{x | 1 ≤ |x|}` under
`gtsLevyMeasure` for `|θ| < min lamPos lamNeg`. -/
theorem integrable_exp_restrict_one_le_abs_gtsLevyMeasure_of_abs_lt_min
    {βPos βNeg αPos αNeg lamPos lamNeg θ : ℝ}
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hθ : |θ| < min lamPos lamNeg) :
    Integrable (fun x : ℝ ↦ Real.exp (θ * x))
      ((gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg).restrict {x : ℝ | 1 ≤ |x|}) :=
  integrable_exp_restrict_one_le_abs_gtsLevyMeasure hαPos hαNeg
    (by linarith [(abs_lt.mp hθ).1, min_le_right lamPos lamNeg])
    ((abs_lt.mp hθ).2.trans_le (min_le_left lamPos lamNeg))

/-- Tail exponential integrability on `{x | 1 ≤ |x|}` under `p.levyMeasure` for any `GTSParams`
and `-p.lamNeg < θ < p.lamPos`. -/
theorem GTSParams.integrable_exp_restrict_one_le_abs (p : GTSParams) {θ : ℝ}
    (hθ_lo : -p.lamNeg < θ) (hθ_hi : θ < p.lamPos) :
    Integrable (fun x : ℝ ↦ Real.exp (θ * x)) (p.levyMeasure.restrict {x : ℝ | 1 ≤ |x|}) :=
  integrable_exp_restrict_one_le_abs_gtsLevyMeasure p.αPos_nonneg p.αNeg_nonneg hθ_lo hθ_hi

end FiniteVariationAndMoments

/-! ### Sharpness at the `β = 1` Boundary and Concrete Non-Degenerate Witnesses -/

section BoundarySharpnessAndWitnesses

/-- For `β < 2`, `0 ≤ α`, and `0 < lam`, `oneSidedGTSMeasure β α lam` is a spectrally positive
Lévy measure. -/
theorem isSpectrallyPositiveLevyMeasure_oneSidedGTSMeasure {β α lam : ℝ} (hβ : β < 2) (hα : 0 ≤ α)
    (hlam : 0 < lam) : IsSpectrallyPositiveLevyMeasure (oneSidedGTSMeasure β α lam) :=
  PaperLib.ProbabilityTheory.isSpectrallyPositiveLevyMeasure_withDensity
    (measurable_oneSidedGTSDensity β α lam)
    (fun _ hx ↦ oneSidedGTSDensity_of_nonpos hx)
    (integrableOn_pow_mul_oneSidedGTS_Ioo hα hlam (k := 2) (by exact_mod_cast hβ))
    (integrableOn_oneSidedGTS_Ici hα hlam)

/-- For `βPos < 2`, `βNeg < 2`, `0 ≤ αPos`, `0 ≤ αNeg`, `0 < lamPos`, and `0 < lamNeg`,
`gtsLevyMeasure` is a Lévy measure on `ℝ`. -/
theorem isLevyMeasure_gtsLevyMeasure_of_lt_two {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 2) (hβNeg : βNeg < 2) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    IsLevyMeasure (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) :=
  gtsLevyMeasure_eq_add_neg βPos βNeg αPos αNeg lamPos lamNeg ▸
    (isSpectrallyPositiveLevyMeasure_oneSidedGTSMeasure hβPos hαPos hlamPos).1.add
      (isLevyMeasure_map_neg
        (isSpectrallyPositiveLevyMeasure_oneSidedGTSMeasure hβNeg hαNeg hlamNeg).1)

/-- At or above `β = 1` with `α > 0` and `lam > 0`, the small-jump first moment of
`oneSidedGTSMeasure β α lam` on `(0, 1)` diverges to `∞`. -/
theorem lintegral_Ioo_oneSidedGTSMeasure_eq_top {β α lam : ℝ} (hβ : 1 ≤ β) (hα : 0 < α)
    (hlam : 0 < lam) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂(oneSidedGTSMeasure β α lam) = ∞ := by
  rw [oneSidedGTSMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal ENNReal.measurable_ofReal
    measurableSet_Ioo]
  have hle : ENNReal.ofReal (α * Real.exp (-lam)) *
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-(1 : ℝ))) ≤
      ∫⁻ x in Ioo (0 : ℝ) 1,
        ((fun x ↦ ENNReal.ofReal (oneSidedGTSDensity β α lam x)) * ENNReal.ofReal) x := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono_ae (by fun_prop) <| (ae_restrict_iff' measurableSet_Ioo).mp ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
    have hx0 : 0 < x := hx.1
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by positivity), oneSidedGTSDensity_of_pos hα.le hx0,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-lam) ≤ Real.exp (-(lam * x)) :=
      Real.exp_le_exp.mpr (by nlinarith [hx.2])
    have hpow : x ^ (1 + β) ≤ x ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx.2.le (by linarith)
    have hinv : (x ^ (2 : ℝ))⁻¹ ≤ (x ^ (1 + β))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hx0 _) hpow
    have hx_eq : x ^ (-(1 : ℝ)) = (x ^ (2 : ℝ))⁻¹ * x := by
      rw [← Real.rpow_neg hx0.le, ← Real.rpow_add_one hx0.ne']
      congr 1; norm_num
    calc α * Real.exp (-lam) * x ^ (-(1 : ℝ))
        = (α * Real.exp (-lam)) * ((x ^ (2 : ℝ))⁻¹ * x) := by rw [hx_eq]
      _ ≤ (α * Real.exp (-(lam * x))) * ((x ^ (1 + β))⁻¹ * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hα.le)
            (mul_le_mul_of_nonneg_right hinv hx0.le)
            (by positivity) (by positivity)
      _ = α * Real.exp (-(lam * x)) / x ^ (1 + β) * x := by
          rw [div_eq_mul_inv]; ring
  rw [lintegral_Ioo_rpow_neg_one_eq_top,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hle
  exact top_unique hle

/-- For `1 ≤ β`, `0 < α`, and `0 < lam`, `oneSidedGTSMeasure β α lam` does not have finite
variation. -/
theorem not_isFiniteVariationLevyMeasure_oneSidedGTSMeasure_of_one_le {β α lam : ℝ}
    (hβ : 1 ≤ β) (hα : 0 < α) (hlam : 0 < lam) :
    ¬ IsFiniteVariationLevyMeasure (oneSidedGTSMeasure β α lam) :=
  PaperLib.ProbabilityTheory.not_isFiniteVariationLevyMeasure_of_lintegral_Ioo_eq_top
    (lintegral_Ioo_oneSidedGTSMeasure_eq_top hβ hα hlam)

private lemma oneSidedGTSMeasure_singleton_zero (β α lam : ℝ) :
    oneSidedGTSMeasure β α lam ({0} : Set ℝ) = 0 := by
  rw [oneSidedGTSMeasure_def, withDensity_apply _ (measurableSet_singleton 0)]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

/-- For `1 ≤ βPos`, `0 < αPos`, and `0 < lamPos`, the two-sided GTS Lévy measure does not have
finite variation. -/
theorem not_isFiniteVariationLevyMeasure_gtsLevyMeasure_of_one_le
    {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : 1 ≤ βPos) (hαPos : 0 < αPos) (hlamPos : 0 < lamPos) :
    ¬ IsFiniteVariationLevyMeasure (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  intro hfv
  have hle : oneSidedGTSMeasure βPos αPos lamPos ≤
      gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg := by
    rw [gtsLevyMeasure_eq_add_neg]; exact Measure.le_add_right le_rfl
  exact not_isFiniteVariationLevyMeasure_oneSidedGTSMeasure_of_one_le hβPos hαPos hlamPos
    ⟨⟨oneSidedGTSMeasure_singleton_zero βPos αPos lamPos,
      (lintegral_mono' hle le_rfl).trans_lt hfv.1.2⟩,
      (lintegral_mono' hle le_rfl).trans_lt hfv.2⟩

/-- Symmetric negative-side boundary failure: for `1 ≤ βNeg`, `0 < αNeg`, and `0 < lamNeg`,
`gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg` does not have finite variation. -/
theorem not_isFiniteVariationLevyMeasure_gtsLevyMeasure_of_one_le_neg
    {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβNeg : 1 ≤ βNeg) (hαNeg : 0 < αNeg) (hlamNeg : 0 < lamNeg) :
    ¬ IsFiniteVariationLevyMeasure (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  intro hfv
  have hle : (oneSidedGTSMeasure βNeg αNeg lamNeg).map Neg.neg ≤
      gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg := by
    rw [gtsLevyMeasure_eq_add_neg]; exact Measure.le_add_left le_rfl
  have hpre0 : Neg.neg ⁻¹' ({0} : Set ℝ) = {0} := by ext x; simp
  have hmap_fv : IsFiniteVariationLevyMeasure ((oneSidedGTSMeasure βNeg αNeg lamNeg).map Neg.neg) :=
    ⟨⟨by rw [Measure.map_apply measurable_neg (measurableSet_singleton 0), hpre0,
        oneSidedGTSMeasure_singleton_zero],
      (lintegral_mono' hle le_rfl).trans_lt hfv.1.2⟩,
      (lintegral_mono' hle le_rfl).trans_lt hfv.2⟩
  have hback : IsFiniteVariationLevyMeasure (oneSidedGTSMeasure βNeg αNeg lamNeg) := by
    have h2 := isFiniteVariationLevyMeasure_map_neg hmap_fv
    rw [Measure.map_map measurable_neg measurable_neg, Function.comp_def,
      show (fun x : ℝ ↦ - -x) = id from funext neg_neg, Measure.map_id] at h2
    exact h2
  exact not_isFiniteVariationLevyMeasure_oneSidedGTSMeasure_of_one_le hβNeg hαNeg hlamNeg hback

/-- Concrete boundary counterexample at `β₊ = 1`: `gtsLevyMeasure 1 (1 / 2) 1 1 1 1` satisfies
`0 ≤ β± ≤ 1`, `0 ≤ α±`, and `0 ≤ λ±`, and is a valid `IsLevyMeasure`, yet fails both
`IsFiniteVariationLevyMeasure` and `Integrable (fun x : ℝ ↦ min (1 : ℝ) |x|)`. -/
theorem witness_gtsLevyMeasure_boundary_one :
    IsLevyMeasure (gtsLevyMeasure 1 (1 / 2) 1 1 1 1) ∧
      ¬ IsFiniteVariationLevyMeasure (gtsLevyMeasure 1 (1 / 2) 1 1 1 1) ∧
      ¬ Integrable (fun x : ℝ ↦ min (1 : ℝ) |x|) (gtsLevyMeasure 1 (1 / 2) 1 1 1 1) :=
  let hlevy := isLevyMeasure_gtsLevyMeasure_of_lt_two (by norm_num) (by norm_num)
    zero_le_one zero_le_one zero_lt_one zero_lt_one
  let hnotfv := not_isFiniteVariationLevyMeasure_gtsLevyMeasure_of_one_le le_rfl
    zero_lt_one zero_lt_one
  ⟨hlevy, hnotfv,
    fun hint ↦ hnotfv ((isFiniteVariationLevyMeasure_iff_integrable_min_one_abs hlevy).mpr hint)⟩

/-- Concrete verification of finite variation and jump-activity regimes across the symmetric
benchmark and the three empirical maximum-likelihood GTS parameter vectors (`sp500Fit`, `spyFit`,
and `btcFit`). -/
theorem witness_gtsParams_empirical_fits :
    IsFiniteVariationLevyMeasure GTSParams.symmetricHalf.levyMeasure ∧
      GTSParams.symmetricHalf.levyMeasure Set.univ = ⊤ ∧
      IsFiniteVariationLevyMeasure GTSParams.sp500Fit.levyMeasure ∧
      IsFiniteMeasure (oneSidedGTSMeasure GTSParams.sp500Fit.βNeg GTSParams.sp500Fit.αNeg
        GTSParams.sp500Fit.lamNeg) ∧
      GTSParams.sp500Fit.levyMeasure Set.univ = ⊤ ∧
      IsFiniteVariationLevyMeasure GTSParams.spyFit.levyMeasure ∧
      GTSParams.spyFit.levyMeasure Set.univ = ⊤ ∧
      IsFiniteVariationLevyMeasure GTSParams.btcFit.levyMeasure ∧
      IsFiniteMeasure (oneSidedGTSMeasure GTSParams.btcFit.βPos GTSParams.btcFit.αPos
        GTSParams.btcFit.lamPos) ∧
      GTSParams.btcFit.levyMeasure Set.univ = ⊤ :=
  ⟨GTSParams.symmetricHalf.isFiniteVariationLevyMeasure,
    gtsLevyMeasure_univ_eq_top GTSParams.symmetricHalf.lamPos_pos
      GTSParams.symmetricHalf.lamNeg_pos (Or.inl ⟨by norm_num, by norm_num⟩),
    GTSParams.sp500Fit.isFiniteVariationLevyMeasure,
    isFiniteMeasure_oneSidedGTSMeasure (by norm_num [GTSParams.sp500Fit])
      GTSParams.sp500Fit.αNeg_nonneg GTSParams.sp500Fit.lamNeg_pos,
    gtsLevyMeasure_univ_eq_top GTSParams.sp500Fit.lamPos_pos GTSParams.sp500Fit.lamNeg_pos
      (Or.inl ⟨by norm_num [GTSParams.sp500Fit], by norm_num [GTSParams.sp500Fit]⟩),
    GTSParams.spyFit.isFiniteVariationLevyMeasure,
    gtsLevyMeasure_univ_eq_top GTSParams.spyFit.lamPos_pos GTSParams.spyFit.lamNeg_pos
      (Or.inl ⟨by norm_num [GTSParams.spyFit], by norm_num [GTSParams.spyFit]⟩),
    GTSParams.btcFit.isFiniteVariationLevyMeasure,
    isFiniteMeasure_oneSidedGTSMeasure (by norm_num [GTSParams.btcFit])
      GTSParams.btcFit.αPos_nonneg GTSParams.btcFit.lamPos_pos,
    gtsLevyMeasure_univ_eq_top GTSParams.btcFit.lamPos_pos GTSParams.btcFit.lamNeg_pos
      (Or.inr ⟨by norm_num [GTSParams.btcFit], by norm_num [GTSParams.btcFit]⟩)⟩

/-- Concrete finite-activity compound Poisson witness (`β₊ = β₋ = -1 / 2`, `α₊ = α₋ = 1`,
`λ₊ = λ₋ = 1`) with closed-form total intensity `2 √π`. -/
theorem witness_gtsLevyMeasure_compoundPoisson :
    IsFiniteMeasure (gtsLevyMeasure (-(1 / 2)) (-(1 / 2)) 1 1 1 1) ∧
      gtsLevyMeasure (-(1 / 2)) (-(1 / 2)) 1 1 1 1 Set.univ =
        ENNReal.ofReal (2 * Real.sqrt Real.pi) :=
  ⟨isFiniteMeasure_gtsLevyMeasure (by norm_num) (by norm_num)
      zero_le_one zero_le_one zero_lt_one zero_lt_one,
    (gtsLevyMeasure_univ (by norm_num) (by norm_num)
      zero_le_one zero_le_one zero_lt_one zero_lt_one).trans <| by
      rw [neg_neg, Real.one_rpow, Real.Gamma_one_half_eq]
      ring_nf⟩

end BoundarySharpnessAndWitnesses

end Papers.arxiv_2205_00586
