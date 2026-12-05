module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuguang Gao, Khaled Alshehri, John R.
   Birge, "Quantification of Market Power Mitigation via Efficient Aggregation of Distributed
   Energy Resources", arXiv:2209.07020, https://arxiv.org/abs/2209.07020. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Market Primitives and Equilibrium Quantities (`arxiv-2209.07020`)

Shared definitions, Assumption 1 (`PowerMarket.IsAdmissible`), closed-form equilibrium formulas,
and elementary quadratic/algebraic API lemmas for the formalization of `arXiv:2209.07020`.

## Main declarations

- `PowerMarket`: single-node electricity market with `n` prosumers and `N` identical generators.
- `PowerMarket.prosumerUtility`, `PowerMarket.generatorCost`, `PowerMarket.socialWelfare`:
  quadratic consumption utility $u_i(x) = a_i x^2 + b_i x$, linear generation cost
  $c_j(y_j) = \alpha y_j$, and total social welfare.
- `PowerMarket.zTruthfulFull`, `PowerMarket.yTruthfulFull`, `PowerMarket.priceTruthful`,
  `PowerMarket.welfareTruthfulFull`: full-participation truthful-bidding closed forms.
- `PowerMarket.priceStrategicFull`, `PowerMarket.zStrategicFull`, `PowerMarket.yStrategicFull`,
  `PowerMarket.welfareStrategicFull`: full-participation strategic-bidding closed forms.
- `PowerMarket.zTruthfulNoPart`, `PowerMarket.yTruthfulNoPart`,
  `PowerMarket.welfareTruthfulNoPart`: no-participation truthful-bidding closed forms.
- `PowerMarket.supplyThreshold`, `PowerMarket.activeProsumers`,
  `PowerMarket.priceCurveNoPart`, `PowerMarket.priceStrategicNoPart`,
  `PowerMarket.IsNoPartFixedPoint`, `PowerMarket.zStrategicNoPart`,
  `PowerMarket.yStrategicNoPart`, `PowerMarket.welfareStrategicNoPart`:
  no-participation threshold quantities, inverse demand curve, fixed-point equation, and welfare.
- `PowerMarket.welfareZero`, `PowerMarket.priceGapFull`, `PowerMarket.priceGapNoPart`:
  no-market reference welfare $\mathcal{W}_0$ and strategic price gaps $\delta, \delta^N$.
- `PowerMarket.IsAdmissible`: formalization of Assumption 1 (`\label{assum:power}`), together
  with concrete non-vacuity witness `PowerMarket.exists_isAdmissible_nondegenerate`.

## Source correspondence

- `\label{sec:pre}` (`CDC22-arXiv.tex:132-137`), `\label{assum:power}`: `PowerMarket`,
  `PowerMarket.IsAdmissible`, `PowerMarket.prosumerUtility`, `PowerMarket.generatorCost`.
- `\label{prop:power1}` (`CDC22-arXiv.tex:187-214`): `zTruthfulFull`, `yTruthfulFull`,
  `priceTruthful`, `welfareTruthfulFull`.
- `\label{prop:power2}` (`CDC22-arXiv.tex:305-336`): `priceStrategicFull`, `zStrategicFull`,
  `yStrategicFull`, `welfareStrategicFull`.
- `\label{prop:power1n}` (`CDC22-arXiv.tex:371-394`): `zTruthfulNoPart`, `yTruthfulNoPart`,
  `welfareTruthfulNoPart`.
- `\label{lem:yi}`, `\label{prop:power2n}` (`CDC22-arXiv.tex:449-530`): `supplyThreshold`,
  `activeProsumers`, `priceCurveNoPart`, `priceStrategicNoPart`, `IsNoPartFixedPoint`,
  `zStrategicNoPart`, `yStrategicNoPart`, `welfareStrategicNoPart`.
- `\label{sec:dis}` (`CDC22-arXiv.tex:568-572`): `welfareZero`, `priceGapFull`,
  `priceGapNoPart`.
-/

namespace Papers.arxiv_2209_07020

public section

noncomputable section

open scoped BigOperators

/-- A single-node electricity market with `n` prosumers and `N` identical conventional
generators. Prosumer `i` has quadratic consumption utility `u_i(x) = a i * x^2 + b i * x`
and generation capacity `C i`, while each generator has linear production cost `c(y) = α * y`. -/
@[ext]
structure PowerMarket (n N : ℕ) where
  /-- Quadratic utility coefficient `a_i` for prosumer `i` (negative in admissible markets). -/
  a : Fin n → ℝ
  /-- Linear utility coefficient `b_i` for prosumer `i`. -/
  b : Fin n → ℝ
  /-- Generation capacity `C_i` of prosumer `i`. -/
  C : Fin n → ℝ
  /-- Constant marginal generation cost `α` of each generator. -/
  α : ℝ

namespace PowerMarket

variable {n N : ℕ} (M : PowerMarket n N)

/-! ### 1. Primitives: Utilities, Costs, and Social Welfare -/

/-- Quadratic consumption utility `u_i(x) = a_i x^2 + b_i x` of prosumer `i`. -/
def prosumerUtility (i : Fin n) (x : ℝ) : ℝ :=
  M.a i * x ^ 2 + M.b i * x

theorem prosumerUtility_def :
    M.prosumerUtility = fun i x ↦ M.a i * x ^ 2 + M.b i * x := by rfl

@[simp]
theorem prosumerUtility_apply (i : Fin n) (x : ℝ) :
    M.prosumerUtility i x = M.a i * x ^ 2 + M.b i * x := by rfl

/-- True linear production cost `c_j(y_j) = α y_j` of a generator. -/
def generatorCost (yj : ℝ) : ℝ := M.α * yj

theorem generatorCost_def : M.generatorCost = fun yj ↦ M.α * yj := by rfl

@[simp]
theorem generatorCost_apply (yj : ℝ) : M.generatorCost yj = M.α * yj := by rfl

/-- Total consumption utility `∑_i u_i(C_i + z_i)` across all prosumers. -/
def totalProsumerUtility (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, M.prosumerUtility i (M.C i + z i)

theorem totalProsumerUtility_def :
    M.totalProsumerUtility = fun z ↦ ∑ i : Fin n, M.prosumerUtility i (M.C i + z i) := by rfl

@[simp]
theorem totalProsumerUtility_apply (z : Fin n → ℝ) :
    M.totalProsumerUtility z = ∑ i : Fin n, M.prosumerUtility i (M.C i + z i) := by rfl

/-- Total true generation cost `∑_j c_j(y_j)` across all `N` generators. -/
def totalGeneratorCost (y : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, M.generatorCost (y j)

theorem totalGeneratorCost_def :
    M.totalGeneratorCost = fun y ↦ ∑ j : Fin N, M.generatorCost (y j) := by rfl

@[simp]
theorem totalGeneratorCost_apply (y : Fin N → ℝ) :
    M.totalGeneratorCost y = ∑ j : Fin N, M.generatorCost (y j) := by rfl

/-- True social welfare `∑_i u_i(C_i + z_i) - ∑_j c_j(y_j)` for allocations `(z, y)`. -/
def socialWelfare (z : Fin n → ℝ) (y : Fin N → ℝ) : ℝ :=
  M.totalProsumerUtility z - M.totalGeneratorCost y

theorem socialWelfare_def :
    M.socialWelfare = fun z y ↦ M.totalProsumerUtility z - M.totalGeneratorCost y := by rfl

@[simp]
theorem socialWelfare_apply (z : Fin n → ℝ) (y : Fin N → ℝ) :
    M.socialWelfare z y = M.totalProsumerUtility z - M.totalGeneratorCost y := by rfl

/-- Aggregate prosumer generation capacity `C = ∑_i C_i`. -/
def totalCapacity : ℝ := ∑ i : Fin n, M.C i

theorem totalCapacity_def : M.totalCapacity = ∑ i : Fin n, M.C i := by rfl

/-- Marginal utility `u_i'(C_i) = 2 a_i C_i + b_i` of prosumer `i` at zero net purchase. -/
def marginalAtCapacity (i : Fin n) : ℝ := 2 * M.a i * M.C i + M.b i

theorem marginalAtCapacity_def :
    M.marginalAtCapacity = fun i ↦ 2 * M.a i * M.C i + M.b i := by rfl

@[simp]
theorem marginalAtCapacity_apply (i : Fin n) :
    M.marginalAtCapacity i = 2 * M.a i * M.C i + M.b i := by rfl

/-- Demand slope magnitude `s_i = -1 / (2 a_i)` (strictly positive when `a_i < 0`). -/
def sensitivity (i : Fin n) : ℝ := -(1 / (2 * M.a i))

theorem sensitivity_def : M.sensitivity = fun i ↦ -(1 / (2 * M.a i)) := by rfl

@[simp]
theorem sensitivity_apply (i : Fin n) : M.sensitivity i = -(1 / (2 * M.a i)) := by rfl

theorem sensitivity_pos {i : Fin n} (ha : M.a i < 0) : 0 < M.sensitivity i := by
  rw [sensitivity_apply, neg_pos]
  exact div_neg_of_pos_of_neg one_pos (by linarith)

theorem inv_two_mul_a_eq_neg_sensitivity (i : Fin n) :
    1 / (2 * M.a i) = -M.sensitivity i := by
  rw [sensitivity_apply, neg_neg]

/-! ### 2. Full Prosumer Participation Closed Forms -/

/-- Truthful full-participation net purchase `z_i^T = -C_i + (α - b_i) / (2 a_i)`. -/
def zTruthfulFull (i : Fin n) : ℝ := -M.C i + (M.α - M.b i) / (2 * M.a i)

theorem zTruthfulFull_def :
    M.zTruthfulFull = fun i ↦ -M.C i + (M.α - M.b i) / (2 * M.a i) := by rfl

@[simp]
theorem zTruthfulFull_apply (i : Fin n) :
    M.zTruthfulFull i = -M.C i + (M.α - M.b i) / (2 * M.a i) := by rfl

/-- Truthful full-participation total supply `y^T = -C + ∑_i (α - b_i) / (2 a_i)`. -/
def totalSupplyTruthfulFull : ℝ :=
  -M.totalCapacity + ∑ i : Fin n, (M.α - M.b i) / (2 * M.a i)

theorem totalSupplyTruthfulFull_def :
    M.totalSupplyTruthfulFull =
      -M.totalCapacity + ∑ i : Fin n, (M.α - M.b i) / (2 * M.a i) := by rfl

theorem sum_zTruthfulFull : ∑ i : Fin n, M.zTruthfulFull i = M.totalSupplyTruthfulFull := by
  simp only [zTruthfulFull_apply, totalSupplyTruthfulFull_def, totalCapacity_def,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]

theorem zTruthfulFull_eq_sensitivity_mul {i : Fin n} (ha : M.a i ≠ 0) :
    M.zTruthfulFull i = (M.marginalAtCapacity i - M.α) * M.sensitivity i := by
  rw [zTruthfulFull_apply, marginalAtCapacity_apply, sensitivity_apply]
  field_simp [ha]
  ring

theorem zTruthfulFull_pos_iff {i : Fin n} (ha : M.a i < 0) :
    0 < M.zTruthfulFull i ↔ M.α < M.marginalAtCapacity i := by
  rw [M.zTruthfulFull_eq_sensitivity_mul (ne_of_lt ha)]
  have hs : 0 < M.sensitivity i := M.sensitivity_pos ha
  constructor
  · intro h
    have hpos : 0 < M.marginalAtCapacity i - M.α := (mul_pos_iff_of_pos_right hs).mp h
    linarith
  · intro h
    exact mul_pos (sub_pos.mpr h) hs

/-- Truthful full-participation generator production `y_j^T = y^T / N`. -/
def yTruthfulFull (_j : Fin N) : ℝ := M.totalSupplyTruthfulFull / (N : ℝ)

theorem yTruthfulFull_def :
    M.yTruthfulFull = fun _ ↦ M.totalSupplyTruthfulFull / (N : ℝ) := by rfl

@[simp]
theorem yTruthfulFull_apply (j : Fin N) :
    M.yTruthfulFull j = M.totalSupplyTruthfulFull / (N : ℝ) := by rfl

theorem sum_yTruthfulFull (hN : 0 < N) :
    ∑ j : Fin N, M.yTruthfulFull j = M.totalSupplyTruthfulFull := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [yTruthfulFull_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hN0]

/-- Truthful equilibrium market price `λ^T = λ^{TN} = α`. -/
def priceTruthful : ℝ := M.α

theorem priceTruthful_def : M.priceTruthful = M.α := by rfl

/-- Truthful full-participation optimal social welfare `𝒲^T`. -/
def welfareTruthfulFull : ℝ := M.socialWelfare M.zTruthfulFull M.yTruthfulFull

theorem welfareTruthfulFull_def :
    M.welfareTruthfulFull = M.socialWelfare M.zTruthfulFull M.yTruthfulFull := by rfl

/-- Strategic full-participation equilibrium market price `λ^S`. -/
def priceStrategicFull : ℝ :=
  (N : ℝ) * M.α / ((N : ℝ) + 1) +
    (M.totalCapacity + ∑ i : Fin n, M.b i / (2 * M.a i)) /
      (((N : ℝ) + 1) * ∑ i : Fin n, 1 / (2 * M.a i))

theorem priceStrategicFull_def :
    M.priceStrategicFull =
      (N : ℝ) * M.α / ((N : ℝ) + 1) +
        (M.totalCapacity + ∑ i : Fin n, M.b i / (2 * M.a i)) /
          (((N : ℝ) + 1) * ∑ i : Fin n, 1 / (2 * M.a i)) := by rfl

/-- Strategic full-participation net purchase `z_i^S = -C_i + (λ^S - b_i) / (2 a_i)`. -/
def zStrategicFull (i : Fin n) : ℝ := -M.C i + (M.priceStrategicFull - M.b i) / (2 * M.a i)

theorem zStrategicFull_def :
    M.zStrategicFull = fun i ↦ -M.C i + (M.priceStrategicFull - M.b i) / (2 * M.a i) := by rfl

@[simp]
theorem zStrategicFull_apply (i : Fin n) :
    M.zStrategicFull i = -M.C i + (M.priceStrategicFull - M.b i) / (2 * M.a i) := by rfl

/-- Strategic full-participation generator production `y_j^S = y^T / (N + 1)`. -/
def yStrategicFull (_j : Fin N) : ℝ := M.totalSupplyTruthfulFull / ((N : ℝ) + 1)

theorem yStrategicFull_def :
    M.yStrategicFull = fun _ ↦ M.totalSupplyTruthfulFull / ((N : ℝ) + 1) := by rfl

@[simp]
theorem yStrategicFull_apply (j : Fin N) :
    M.yStrategicFull j = M.totalSupplyTruthfulFull / ((N : ℝ) + 1) := by rfl

/-- Strategic full-participation total supply `y^S = N y^T / (N + 1)`. -/
def totalSupplyStrategicFull : ℝ := (N : ℝ) * M.totalSupplyTruthfulFull / ((N : ℝ) + 1)

theorem totalSupplyStrategicFull_def :
    M.totalSupplyStrategicFull = (N : ℝ) * M.totalSupplyTruthfulFull / ((N : ℝ) + 1) := by rfl

theorem sum_yStrategicFull :
    ∑ j : Fin N, M.yStrategicFull j = M.totalSupplyStrategicFull := by
  simp only [yStrategicFull_apply, totalSupplyStrategicFull_def, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Strategic full-participation true social welfare `𝒲^S`. -/
def welfareStrategicFull : ℝ := M.socialWelfare M.zStrategicFull M.yStrategicFull

theorem welfareStrategicFull_def :
    M.welfareStrategicFull = M.socialWelfare M.zStrategicFull M.yStrategicFull := by rfl

/-! ### 3. No Prosumer Participation Closed Forms -/

/-- Truthful no-participation purchase `z_i^{TN} = [-C_i + (α - b_i) / (2 a_i)]^+`. -/
def zTruthfulNoPart (i : Fin n) : ℝ := max (M.zTruthfulFull i) 0

theorem zTruthfulNoPart_def :
    M.zTruthfulNoPart = fun i ↦ max (M.zTruthfulFull i) 0 := by rfl

@[simp]
theorem zTruthfulNoPart_apply (i : Fin n) :
    M.zTruthfulNoPart i = max (M.zTruthfulFull i) 0 := by rfl

theorem zTruthfulNoPart_nonneg (i : Fin n) : 0 ≤ M.zTruthfulNoPart i := by
  rw [zTruthfulNoPart_apply]
  exact le_max_right _ _

/-- Truthful no-participation total supply `y^{TN} = ∑_i z_i^{TN}`. -/
def totalSupplyTruthfulNoPart : ℝ := ∑ i : Fin n, M.zTruthfulNoPart i

theorem totalSupplyTruthfulNoPart_def :
    M.totalSupplyTruthfulNoPart = ∑ i : Fin n, M.zTruthfulNoPart i := by rfl

/-- Truthful no-participation generator production `y_j^{TN} = y^{TN} / N`. -/
def yTruthfulNoPart (_j : Fin N) : ℝ := M.totalSupplyTruthfulNoPart / (N : ℝ)

theorem yTruthfulNoPart_def :
    M.yTruthfulNoPart = fun _ ↦ M.totalSupplyTruthfulNoPart / (N : ℝ) := by rfl

@[simp]
theorem yTruthfulNoPart_apply (j : Fin N) :
    M.yTruthfulNoPart j = M.totalSupplyTruthfulNoPart / (N : ℝ) := by rfl

theorem sum_yTruthfulNoPart (hN : 0 < N) :
    ∑ j : Fin N, M.yTruthfulNoPart j = M.totalSupplyTruthfulNoPart := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [yTruthfulNoPart_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hN0]

/-- Truthful no-participation optimal social welfare `𝒲^{TN}`. -/
def welfareTruthfulNoPart : ℝ := M.socialWelfare M.zTruthfulNoPart M.yTruthfulNoPart

theorem welfareTruthfulNoPart_def :
    M.welfareTruthfulNoPart = M.socialWelfare M.zTruthfulNoPart M.yTruthfulNoPart := by rfl

/-- Order-invariant entry threshold `y^i = ∑_{i'} [(v_{i'} - v_i) / (-2 a_{i'})]^+` where
`v_i = 2 a_i C_i + b_i`. Matches the prefix sum formula whenever prosumers are sorted in
decreasing order of `v_i`. -/
def supplyThreshold (i : Fin n) : ℝ :=
  ∑ i' : Fin n, max ((M.marginalAtCapacity i' - M.marginalAtCapacity i) / (-(2 * M.a i'))) 0

theorem supplyThreshold_def :
    M.supplyThreshold = fun i ↦
      ∑ i' : Fin n,
        max ((M.marginalAtCapacity i' - M.marginalAtCapacity i) / (-(2 * M.a i'))) 0 := by rfl

theorem supplyThreshold_apply (i : Fin n) :
    M.supplyThreshold i =
      ∑ i' : Fin n,
        max ((M.marginalAtCapacity i' - M.marginalAtCapacity i) / (-(2 * M.a i'))) 0 := by rfl

theorem supplyThreshold_nonneg (i : Fin n) : 0 ≤ M.supplyThreshold i := by
  rw [supplyThreshold_apply]
  exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Under decreasing ordering `i' ≤ i → v_i ≤ v_{i'}`, `supplyThreshold` equals the prefix
formula `(2 a_i C_i + b_i) ∑_{i' < i} 1/(2 a_{i'}) - ∑_{i' < i} (C_{i'} + b_{i'}/(2 a_{i'}))`. -/
theorem supplyThreshold_eq_prefix_of_antitone
    (hanti : Antitone M.marginalAtCapacity) (ha : ∀ i, M.a i < 0) (i : Fin n) :
    M.supplyThreshold i =
      M.marginalAtCapacity i * (∑ i' ∈ Finset.Iio i, 1 / (2 * M.a i')) -
        ∑ i' ∈ Finset.Iio i, (M.C i' + M.b i' / (2 * M.a i')) := by
  rw [supplyThreshold_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i' : Fin n ↦ i' < i)]
  have hge : ∑ i' ∈ Finset.univ.filter (fun i' : Fin n ↦ ¬ i' < i),
      max ((M.marginalAtCapacity i' - M.marginalAtCapacity i) / (-(2 * M.a i'))) 0 = 0 := by
    refine Finset.sum_eq_zero fun i' hi' ↦ ?_
    have hle : i ≤ i' := not_lt.mp (Finset.mem_filter.mp hi').2
    have hmar : M.marginalAtCapacity i' ≤ M.marginalAtCapacity i := hanti hle
    have ha' : 0 < -(2 * M.a i') := by linarith [ha i']
    exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmar) (le_of_lt ha'))
  rw [hge, add_zero]
  have hlt : Finset.univ.filter (fun i' : Fin n ↦ i' < i) = Finset.Iio i := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  rw [hlt, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i' hi' ↦ ?_
  have hle : i' ≤ i := le_of_lt (Finset.mem_Iio.mp hi')
  have hmar : M.marginalAtCapacity i ≤ M.marginalAtCapacity i' := hanti hle
  have ha' : 0 < -(2 * M.a i') := by linarith [ha i']
  rw [max_eq_left (div_nonneg (sub_nonneg.mpr hmar) (le_of_lt ha'))]
  have ha0 : M.a i' ≠ 0 := ne_of_lt (ha i')
  rw [marginalAtCapacity_apply]
  field_simp [ha0]
  ring

/-- Set of active prosumers `{i | y^i < y}` making strictly positive purchases at total
supply `y`. -/
def activeProsumers (y : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i ↦ M.supplyThreshold i < y)

theorem activeProsumers_def (y : ℝ) :
    M.activeProsumers y =
      @Finset.filter (Fin n) (fun i ↦ M.supplyThreshold i < y) (Classical.decPred _)
        Finset.univ := by rfl

@[simp]
theorem mem_activeProsumers_iff (y : ℝ) (i : Fin n) :
    i ∈ M.activeProsumers y ↔ M.supplyThreshold i < y := by
  classical
  simp [activeProsumers_def]

/-- Inverse demand curve `λ^{SN}(y)` in the no-participation strategic model. -/
def priceCurveNoPart (y : ℝ) : ℝ :=
  (y + ∑ i ∈ M.activeProsumers y, (M.C i + M.b i / (2 * M.a i))) /
    (∑ i ∈ M.activeProsumers y, 1 / (2 * M.a i))

theorem priceCurveNoPart_def (y : ℝ) :
    M.priceCurveNoPart y =
      (y + ∑ i ∈ M.activeProsumers y, (M.C i + M.b i / (2 * M.a i))) /
        (∑ i ∈ M.activeProsumers y, 1 / (2 * M.a i)) := by rfl

/-- Strategic no-participation market price formula `λ^{SN}` evaluated at candidate total
supply `ySN`. -/
def priceStrategicNoPart (ySN : ℝ) : ℝ :=
  (N : ℝ) * M.α / ((N : ℝ) + 1) +
    (∑ i ∈ M.activeProsumers ySN, (M.C i + M.b i / (2 * M.a i))) /
      (((N : ℝ) + 1) * ∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i))

theorem priceStrategicNoPart_def (ySN : ℝ) :
    M.priceStrategicNoPart ySN =
      (N : ℝ) * M.α / ((N : ℝ) + 1) +
        (∑ i ∈ M.activeProsumers ySN, (M.C i + M.b i / (2 * M.a i))) /
          (((N : ℝ) + 1) * ∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i)) := by rfl

/-- Per-generator fixed-point right-hand side
`(∑_{i : y^i < ySN} ((α - b_i)/(2 a_i) - C_i)) / (N + 1)` in the no-participation strategic
model. -/
def noPartFixedPointRHS (ySN : ℝ) : ℝ :=
  (∑ i ∈ M.activeProsumers ySN, ((M.α - M.b i) / (2 * M.a i) - M.C i)) / ((N : ℝ) + 1)

theorem noPartFixedPointRHS_def (ySN : ℝ) :
    M.noPartFixedPointRHS ySN =
      (∑ i ∈ M.activeProsumers ySN, ((M.α - M.b i) / (2 * M.a i) - M.C i)) /
        ((N : ℝ) + 1) := by rfl

/-- Fixed-point characterization of a positive total supply `ySN > 0` satisfying the
no-participation strategic first-order relation `y_j^{SN} = noPartFixedPointRHS M ySN` with
`ySN = N * y_j^{SN}`. -/
def IsNoPartFixedPoint (ySN : ℝ) : Prop :=
  0 < ySN ∧ ySN = (N : ℝ) * M.noPartFixedPointRHS ySN

theorem isNoPartFixedPoint_def (ySN : ℝ) :
    M.IsNoPartFixedPoint ySN =
      (0 < ySN ∧ ySN = (N : ℝ) * M.noPartFixedPointRHS ySN) := by rfl

@[simp]
theorem isNoPartFixedPoint_iff (ySN : ℝ) :
    M.IsNoPartFixedPoint ySN ↔ 0 < ySN ∧ ySN = (N : ℝ) * M.noPartFixedPointRHS ySN :=
  ⟨fun h ↦ by rwa [← isNoPartFixedPoint_def], fun h ↦ by rwa [isNoPartFixedPoint_def]⟩

/-- Strategic no-participation prosumer purchase `z_i^{SN} = [-C_i + (λ^{SN} - b_i)/(2 a_i)]^+`
at fixed-point total supply `ySN`. -/
def zStrategicNoPart (ySN : ℝ) (i : Fin n) : ℝ :=
  max (-M.C i + (M.priceStrategicNoPart ySN - M.b i) / (2 * M.a i)) 0

theorem zStrategicNoPart_def (ySN : ℝ) :
    M.zStrategicNoPart ySN = fun i ↦
      max (-M.C i + (M.priceStrategicNoPart ySN - M.b i) / (2 * M.a i)) 0 := by rfl

@[simp]
theorem zStrategicNoPart_apply (ySN : ℝ) (i : Fin n) :
    M.zStrategicNoPart ySN i =
      max (-M.C i + (M.priceStrategicNoPart ySN - M.b i) / (2 * M.a i)) 0 := by rfl

theorem zStrategicNoPart_nonneg (ySN : ℝ) (i : Fin n) : 0 ≤ M.zStrategicNoPart ySN i := by
  rw [zStrategicNoPart_apply]
  exact le_max_right _ _

/-- Strategic no-participation generator output `y_j^{SN} = y^{SN} / N`. -/
def yStrategicNoPart (M : PowerMarket n N) (ySN : ℝ) (_j : Fin N) : ℝ :=
  let _ := M
  ySN / (N : ℝ)

theorem yStrategicNoPart_def (ySN : ℝ) :
    M.yStrategicNoPart ySN = fun _ ↦ ySN / (N : ℝ) := by rfl

@[simp]
theorem yStrategicNoPart_apply (ySN : ℝ) (j : Fin N) :
    M.yStrategicNoPart ySN j = ySN / (N : ℝ) := by rfl

theorem sum_yStrategicNoPart (ySN : ℝ) (hN : 0 < N) :
    ∑ j : Fin N, M.yStrategicNoPart ySN j = ySN := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [yStrategicNoPart_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hN0]

/-- Strategic no-participation true social welfare `𝒲^{SN}` at total supply `ySN`. -/
def welfareStrategicNoPart (ySN : ℝ) : ℝ :=
  M.socialWelfare (M.zStrategicNoPart ySN) (M.yStrategicNoPart ySN)

theorem welfareStrategicNoPart_def (ySN : ℝ) :
    M.welfareStrategicNoPart ySN =
      M.socialWelfare (M.zStrategicNoPart ySN) (M.yStrategicNoPart ySN) := by rfl

/-! ### 4. Reference Welfare and Price Gaps -/

/-- No-market reference social welfare `𝒲_0 = ∑_i u_i(C_i)`. -/
def welfareZero : ℝ := ∑ i : Fin n, M.prosumerUtility i (M.C i)

theorem welfareZero_def : M.welfareZero = ∑ i : Fin n, M.prosumerUtility i (M.C i) := by rfl

/-- Strategic price rise `δ = λ^S - λ^T` under full prosumer participation. -/
def priceGapFull : ℝ := M.priceStrategicFull - M.priceTruthful

theorem priceGapFull_def : M.priceGapFull = M.priceStrategicFull - M.priceTruthful := by rfl

/-- Strategic price rise `δ^N = λ^{SN} - λ^{TN}` without prosumer participation. -/
def priceGapNoPart (ySN : ℝ) : ℝ :=
  M.priceStrategicNoPart ySN - M.priceTruthful

theorem priceGapNoPart_def (ySN : ℝ) :
    M.priceGapNoPart ySN = M.priceStrategicNoPart ySN - M.priceTruthful := by rfl

/-! ### 5. Admissibility (`IsAdmissible`) and Core Positivity / Price API -/

/-- Admissibility condition for a power market: nonempty prosumer and generator sets, strictly
concave quadratic utilities `a_i < 0`, positive constant marginal cost `α > 0`, positive truthful
optimal full-participation supply `y^T > 0`, at least one prosumer with `2 a_i C_i + b_i > α`,
and all equilibrium market prices strictly below every `b_i`. -/
def IsAdmissible : Prop :=
  0 < n ∧ 0 < N ∧ (∀ i, M.a i < 0) ∧ 0 < M.α ∧
    0 < M.totalSupplyTruthfulFull ∧
    (∃ i, M.α < M.marginalAtCapacity i) ∧
    (∀ i, M.priceStrategicFull < M.b i) ∧
    (∀ ySN, M.IsNoPartFixedPoint ySN → ∀ i, M.priceStrategicNoPart ySN < M.b i)

theorem isAdmissible_def :
    M.IsAdmissible =
      (0 < n ∧ 0 < N ∧ (∀ i, M.a i < 0) ∧ 0 < M.α ∧
        0 < M.totalSupplyTruthfulFull ∧
        (∃ i, M.α < M.marginalAtCapacity i) ∧
        (∀ i, M.priceStrategicFull < M.b i) ∧
        (∀ ySN, M.IsNoPartFixedPoint ySN → ∀ i, M.priceStrategicNoPart ySN < M.b i)) := by rfl

namespace IsAdmissible

variable {M}

theorem n_pos (h : M.IsAdmissible) : 0 < n := by rw [isAdmissible_def] at h; exact h.1
theorem N_pos (h : M.IsAdmissible) : 0 < N := by rw [isAdmissible_def] at h; exact h.2.1
theorem a_neg (h : M.IsAdmissible) (i : Fin n) : M.a i < 0 := by
  rw [isAdmissible_def] at h; exact h.2.2.1 i
theorem a_ne_zero (h : M.IsAdmissible) (i : Fin n) : M.a i ≠ 0 := ne_of_lt (h.a_neg i)
theorem α_pos (h : M.IsAdmissible) : 0 < M.α := by rw [isAdmissible_def] at h; exact h.2.2.2.1
theorem totalSupplyTruthfulFull_pos (h : M.IsAdmissible) :
    0 < M.totalSupplyTruthfulFull := by rw [isAdmissible_def] at h; exact h.2.2.2.2.1
theorem exists_marginalAtCapacity_gt (h : M.IsAdmissible) :
    ∃ i, M.α < M.marginalAtCapacity i := by rw [isAdmissible_def] at h; exact h.2.2.2.2.2.1
theorem priceStrategicFull_lt_b (h : M.IsAdmissible) (i : Fin n) :
    M.priceStrategicFull < M.b i := by rw [isAdmissible_def] at h; exact h.2.2.2.2.2.2.1 i
theorem priceStrategicNoPart_lt_b (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) (i : Fin n) :
    M.priceStrategicNoPart ySN < M.b i := by
  rw [isAdmissible_def] at h; exact h.2.2.2.2.2.2.2 ySN hy i

theorem sum_sensitivity_pos (h : M.IsAdmissible) : 0 < ∑ i : Fin n, M.sensitivity i :=
  Finset.sum_pos (fun i _ ↦ M.sensitivity_pos (h.a_neg i)) ⟨⟨0, h.n_pos⟩, Finset.mem_univ _⟩

theorem sum_inv_two_mul_a_lt_zero (h : M.IsAdmissible) :
    ∑ i : Fin n, 1 / (2 * M.a i) < 0 := by
  have hsum : ∑ i : Fin n, 1 / (2 * M.a i) = -(∑ i : Fin n, M.sensitivity i) := by
    simp_rw [M.inv_two_mul_a_eq_neg_sensitivity, Finset.sum_neg_distrib]
  rw [hsum]
  exact neg_lt_zero.mpr h.sum_sensitivity_pos

theorem sum_inv_two_mul_a_ne_zero (h : M.IsAdmissible) :
    ∑ i : Fin n, 1 / (2 * M.a i) ≠ 0 :=
  ne_of_lt h.sum_inv_two_mul_a_lt_zero

end IsAdmissible

/-! ### 6. Core Algebraic & Price Identities -/

theorem sum_cap_add_b_div (ha : ∀ i, M.a i ≠ 0) :
    M.totalCapacity + ∑ i : Fin n, M.b i / (2 * M.a i) =
      M.α * (∑ i : Fin n, 1 / (2 * M.a i)) - M.totalSupplyTruthfulFull := by
  rw [totalSupplyTruthfulFull_def, totalCapacity_def, Finset.mul_sum]
  have hsum : ∑ i : Fin n, (M.α * (1 / (2 * M.a i)) - (M.α - M.b i) / (2 * M.a i)) =
      ∑ i : Fin n, M.b i / (2 * M.a i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [ha i]
    ring
  rw [← hsum, Finset.sum_sub_distrib]
  ring

theorem priceStrategicFull_eq_α_add (h : M.IsAdmissible) :
    M.priceStrategicFull =
      M.α + M.totalSupplyTruthfulFull / (((N : ℝ) + 1) * ∑ i : Fin n, M.sensitivity i) := by
  have hS0 : (∑ i : Fin n, M.sensitivity i) ≠ 0 := ne_of_gt h.sum_sensitivity_pos
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hinv : ∑ i : Fin n, 1 / (2 * M.a i) = -(∑ i : Fin n, M.sensitivity i) := by
    simp_rw [M.inv_two_mul_a_eq_neg_sensitivity, Finset.sum_neg_distrib]
  rw [priceStrategicFull_def, M.sum_cap_add_b_div h.a_ne_zero, hinv]
  field_simp [hS0, hN1]
  ring

theorem priceGapFull_eq (h : M.IsAdmissible) :
    M.priceGapFull =
      M.totalSupplyTruthfulFull / (((N : ℝ) + 1) * ∑ i : Fin n, M.sensitivity i) := by
  rw [priceGapFull_def, priceTruthful_def, M.priceStrategicFull_eq_α_add h]
  ring

theorem priceGapFull_pos (h : M.IsAdmissible) : 0 < M.priceGapFull := by
  rw [M.priceGapFull_eq h]
  have hS : 0 < ∑ i : Fin n, M.sensitivity i := h.sum_sensitivity_pos
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  exact div_pos h.totalSupplyTruthfulFull_pos (mul_pos hN1 hS)

theorem IsAdmissible.α_lt_priceStrategicFull (h : M.IsAdmissible) :
    M.α < M.priceStrategicFull := by
  have hgap := M.priceGapFull_pos h
  rw [priceGapFull_def, priceTruthful_def] at hgap
  linarith

theorem IsAdmissible.α_lt_b (h : M.IsAdmissible) (i : Fin n) : M.α < M.b i :=
  lt_trans h.α_lt_priceStrategicFull (h.priceStrategicFull_lt_b i)

theorem zStrategicFull_sub_zTruthfulFull (i : Fin n) :
    M.zStrategicFull i - M.zTruthfulFull i = M.priceGapFull / (2 * M.a i) := by
  rw [zStrategicFull_apply, zTruthfulFull_apply, priceGapFull_def, priceTruthful_def]
  ring

theorem sum_zStrategicFull (h : M.IsAdmissible) :
    ∑ i : Fin n, M.zStrategicFull i = M.totalSupplyStrategicFull := by
  have hsub : ∑ i : Fin n, (M.zStrategicFull i - M.zTruthfulFull i) =
      M.priceGapFull * ∑ i : Fin n, (1 / (2 * M.a i)) := by
    simp_rw [M.zStrategicFull_sub_zTruthfulFull, div_eq_mul_inv, one_mul, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, M.sum_zTruthfulFull] at hsub
  have hinv : ∑ i : Fin n, 1 / (2 * M.a i) = -(∑ i : Fin n, M.sensitivity i) := by
    simp_rw [M.inv_two_mul_a_eq_neg_sensitivity, Finset.sum_neg_distrib]
  have hS0 : (∑ i : Fin n, M.sensitivity i) ≠ 0 := ne_of_gt h.sum_sensitivity_pos
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [M.priceGapFull_eq h, hinv] at hsub
  have hgapS :
      M.totalSupplyTruthfulFull / (((N : ℝ) + 1) * ∑ i : Fin n, M.sensitivity i) *
          -(∑ i : Fin n, M.sensitivity i) =
        -(M.totalSupplyTruthfulFull / ((N : ℝ) + 1)) := by
    field_simp [hS0, hN1]
  rw [hgapS] at hsub
  rw [totalSupplyStrategicFull_def]
  linarith [show M.totalSupplyTruthfulFull - M.totalSupplyTruthfulFull / ((N : ℝ) + 1) =
    (N : ℝ) * M.totalSupplyTruthfulFull / ((N : ℝ) + 1) by field_simp [hN1]; ring]

/-! ### 7. Elementary Quadratic Optimization & Active-Set Helpers -/

/-- Exact quadratic excess identity around a stationary point `2 a x₀ + b = 0`. -/
theorem quadratic_sub_peak {a b x₀ x : ℝ} (hstat : 2 * a * x₀ + b = 0) :
    (a * x ^ 2 + b * x) - (a * x₀ ^ 2 + b * x₀) = a * (x - x₀) ^ 2 := by
  have hb : b = -(2 * a * x₀) := by linarith
  subst hb
  ring

/-- Unconstrained global optimality of `x₀` for a strictly concave quadratic `a x^2 + b x`
with `2 a x₀ + b = 0`. -/
theorem quadratic_le_peak {a b x₀ x : ℝ} (ha : a < 0) (hstat : 2 * a * x₀ + b = 0) :
    a * x ^ 2 + b * x ≤ a * x₀ ^ 2 + b * x₀ := by
  have hsub := quadratic_sub_peak (x := x) hstat
  have hsq : a * (x - x₀) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sq_nonneg _)
  linarith

/-- Constrained global optimality on `[0, ∞)` of `max x₀ 0` for `a x^2 + b x` (`a < 0`). -/
theorem quadratic_le_max_nonneg {a b x₀ x : ℝ} (ha : a < 0) (hstat : 2 * a * x₀ + b = 0)
    (hx : 0 ≤ x) :
    a * x ^ 2 + b * x ≤ a * (max x₀ 0) ^ 2 + b * (max x₀ 0) := by
  by_cases hx₀ : 0 ≤ x₀
  · rw [max_eq_left hx₀]
    exact quadratic_le_peak ha hstat
  · rw [not_le] at hx₀
    rw [max_eq_right (le_of_lt hx₀)]
    have hb : b = -(2 * a * x₀) := by linarith
    rw [hb]
    have hfact : a * x ^ 2 + -(2 * a * x₀) * x - (a * 0 ^ 2 + -(2 * a * x₀) * 0) =
        a * x * (x - 2 * x₀) := by ring
    have hnonpos : a * x * (x - 2 * x₀) ≤ 0 := by
      have h1 : a * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hx
      have h2 : 0 ≤ x - 2 * x₀ := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    linarith

/-- A positive supply `y > 0` activates at least one prosumer (`supplyThreshold i₀ = 0`). -/
theorem activeProsumers_nonempty_of_pos (hn : 0 < n) (ha : ∀ i, M.a i < 0)
    {y : ℝ} (hy : 0 < y) :
    (M.activeProsumers y).Nonempty := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ M.marginalAtCapacity hne
  refine ⟨i₀, (M.mem_activeProsumers_iff y i₀).mpr ?_⟩
  have hzero : M.supplyThreshold i₀ = 0 := by
    rw [supplyThreshold_apply]
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    have hle : M.marginalAtCapacity i' ≤ M.marginalAtCapacity i₀ := hi₀ i' (Finset.mem_univ _)
    have ha' : 0 < -(2 * M.a i') := by linarith [ha i']
    exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (le_of_lt ha'))
  linarith

section IsAdmissibleActive

variable {M}

theorem IsAdmissible.activeProsumers_nonempty (h : M.IsAdmissible) {y : ℝ} (hy : 0 < y) :
    (M.activeProsumers y).Nonempty :=
  M.activeProsumers_nonempty_of_pos h.n_pos h.a_neg hy

theorem IsAdmissible.sum_active_sensitivity_pos (h : M.IsAdmissible) {y : ℝ} (hy : 0 < y) :
    0 < ∑ i ∈ M.activeProsumers y, M.sensitivity i :=
  Finset.sum_pos (fun i _ ↦ M.sensitivity_pos (h.a_neg i)) (h.activeProsumers_nonempty hy)

theorem IsAdmissible.sum_active_inv_lt_zero (h : M.IsAdmissible) {y : ℝ} (hy : 0 < y) :
    ∑ i ∈ M.activeProsumers y, 1 / (2 * M.a i) < 0 := by
  have hsum : ∑ i ∈ M.activeProsumers y, 1 / (2 * M.a i) =
      -(∑ i ∈ M.activeProsumers y, M.sensitivity i) := by
    simp_rw [M.inv_two_mul_a_eq_neg_sensitivity, Finset.sum_neg_distrib]
  rw [hsum]
  exact neg_lt_zero.mpr (h.sum_active_sensitivity_pos hy)

theorem IsAdmissible.sum_active_inv_ne_zero (h : M.IsAdmissible) {y : ℝ} (hy : 0 < y) :
    ∑ i ∈ M.activeProsumers y, 1 / (2 * M.a i) ≠ 0 :=
  ne_of_lt (h.sum_active_inv_lt_zero hy)

end IsAdmissibleActive

/-- At any positive fixed point `ySN` satisfying `IsNoPartFixedPoint`, `priceCurveNoPart M ySN`
equals the closed-form strategic equilibrium price `priceStrategicNoPart M ySN`. -/
theorem priceCurveNoPart_eq_priceStrategicNoPart_of_isNoPartFixedPoint
    (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    M.priceCurveNoPart ySN = M.priceStrategicNoPart ySN := by
  have hS0 : (∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i)) ≠ 0 :=
    h.sum_active_inv_ne_zero hy.1
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [priceCurveNoPart_def, priceStrategicNoPart_def]
  have hy_eq : ySN = (N : ℝ) *
      (∑ i ∈ M.activeProsumers ySN, ((M.α - M.b i) / (2 * M.a i) - M.C i)) /
        ((N : ℝ) + 1) := by
    have h2 := hy.2
    rw [noPartFixedPointRHS_def] at h2
    conv_lhs => rw [h2]
    ring
  have hsplit : ∑ i ∈ M.activeProsumers ySN, ((M.α - M.b i) / (2 * M.a i) - M.C i) =
      M.α * (∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i)) -
        ∑ i ∈ M.activeProsumers ySN, (M.C i + M.b i / (2 * M.a i)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha0 := h.a_ne_zero i
    field_simp [ha0]
    ring
  conv_lhs => arg 1; arg 1; rw [hy_eq, hsplit]
  field_simp [hS0, hN1]
  ring

/-- Joint non-vacuity witness for `PowerMarket.IsAdmissible` on a concrete two-prosumer,
one-generator market (`n = 2, N = 1`). -/
theorem exists_isAdmissible_nondegenerate :
    ∃ (n N : ℕ) (M : PowerMarket n N), 1 < n ∧ 0 < N ∧ M.IsAdmissible := by
  let M : PowerMarket 2 1 :=
    { a := fun _ ↦ -(1 / 10 : ℝ)
      b := fun _ ↦ (10 : ℝ)
      C := ![10, 30]
      α := 5 }
  refine ⟨2, 1, M, by decide, by decide, ?_⟩
  rw [isAdmissible_def]
  have hyT : M.totalSupplyTruthfulFull = 10 := by
    rw [totalSupplyTruthfulFull_def, totalCapacity_def, Fin.sum_univ_two]
    norm_num [M]
  have hpS : M.priceStrategicFull = 11 / 2 := by
    rw [priceStrategicFull_def, totalCapacity_def, Fin.sum_univ_two]
    norm_num [M]
  have hth0 : M.supplyThreshold 0 = 0 := by
    rw [supplyThreshold_apply, Fin.sum_univ_two]
    norm_num [M, marginalAtCapacity_apply]
  have hth1 : M.supplyThreshold 1 = 20 := by
    rw [supplyThreshold_apply, Fin.sum_univ_two]
    norm_num [M, marginalAtCapacity_apply]
  refine ⟨by decide, by decide, fun i ↦ by fin_cases i <;> norm_num [M],
    by norm_num [M], by rw [hyT]; norm_num, ⟨0, by norm_num [M, marginalAtCapacity_apply]⟩,
    fun i ↦ by rw [hpS]; fin_cases i <;> norm_num [M], fun ySN hySN i ↦ ?_⟩
  rcases hySN with ⟨hypos, hyfix⟩
  by_cases h20 : 20 < ySN
  · have hact : M.activeProsumers ySN = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      rw [Fin.forall_fin_two]
      exact ⟨(M.mem_activeProsumers_iff ySN 0).mpr (by linarith),
        (M.mem_activeProsumers_iff ySN 1).mpr (by linarith)⟩
    rw [noPartFixedPointRHS_def, hact, Fin.sum_univ_two] at hyfix
    norm_num [M] at hyfix
    linarith
  · have hact : M.activeProsumers ySN = {0} := by
      ext j
      fin_cases j
      · change (0 : Fin 2) ∈ M.activeProsumers ySN ↔ (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
        rw [mem_activeProsumers_iff, hth0, Finset.mem_singleton]
        exact ⟨fun _ ↦ rfl, fun _ ↦ hypos⟩
      · change (1 : Fin 2) ∈ M.activeProsumers ySN ↔ (1 : Fin 2) ∈ ({0} : Finset (Fin 2))
        rw [mem_activeProsumers_iff, hth1, Finset.mem_singleton]
        exact ⟨fun h' ↦ absurd h' h20, fun h' ↦ absurd h' (by decide)⟩
    rw [priceStrategicNoPart_def, hact, Finset.sum_singleton]
    fin_cases i <;> norm_num [M]

end PowerMarket

end
end
end Papers.arxiv_2209_07020
