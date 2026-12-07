module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michal Misiurewicz, Georgios Piliouras, "Unpredictable dynamics in
   congestion games: memory loss can prevent chaos", arXiv:2201.10992 (v2),
   https://arxiv.org/abs/2201.10992. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Experience-Weighted Attraction Congestion Game Model and Discounted MWU Derivation

This module formalizes Section 3.1--3.3 and Section 3.5 of Bielawski, Chotibut, Falniowski,
Misiurewicz, and Piliouras (`arXiv:2201.10992v2`):

1. **Two-strategy linear congestion game and convex potential**: linear resource costs
   $c_1(x) = \alpha N x$ and $c_2(1 - x) = \beta N (1 - x)$, Nash equilibria and the unique
   equilibrium split $x = \beta / (\alpha + \beta)$, and the convex potential $\Phi_{a,b}(x)$.
2. **Experience-Weighted Attraction (EWA) discrete dynamics**: the interval map $f_{a,b,\sigma}$,
   its boundary values, $\sigma \in \{0, 1\}$ specializations, open and closed unit-interval
   invariance, reflection symmetry $f_{a,1-b,\sigma}(1 - x) = 1 - f_{a,b,\sigma}(x)$, and
   continuity on $[0, 1]$.
3. **Derivation from Multiplicative Weights Update (MWU) with exponential discounting**:
   discounted cumulative cost weights $w_i(n + 1) = (1 - \varepsilon)^{\sum_{k=0}^n
   (1 - \sigma)^{n-k} c_i}$, their one-step multiplicative recurrence, and the exact update
   $x_{n+1} = f_{a,b,\sigma}(x_n)$ with $a = (\alpha + \beta) N \log\frac{1}{1 - \varepsilon}$ and
   $b = \beta / (\alpha + \beta)$.
4. **Perturbed equilibria**: fixed points of $f_{a,b,\sigma}$ on $[0, 1]$, interior logarithmic
   and cost-gap characterizations, and reduction to the Nash equilibrium at $\sigma = 0$.

## Main declarations

- `Papers.arxiv_2201_10992.ewaCostFirst`, `Papers.arxiv_2201_10992.ewaCostSecond`: linear
  resource cost functions.
- `Papers.arxiv_2201_10992.IsEwaNashEquilibrium`,
  `Papers.arxiv_2201_10992.isEwaNashEquilibrium_iff_eq`: Nash equilibrium predicate and
  characterization $x = \beta / (\alpha + \beta)$.
- `Papers.arxiv_2201_10992.ewaPotential`, `Papers.arxiv_2201_10992.deriv_ewaPotential`,
  `Papers.arxiv_2201_10992.isMinOn_ewaPotential`: convex potential landscape $\Phi_{a,b}$.
- `Papers.arxiv_2201_10992.ewaMap`, `Papers.arxiv_2201_10992.mapsTo_ewaMap_Ioo`,
  `Papers.arxiv_2201_10992.mapsTo_ewaMap_Icc`,
  `Papers.arxiv_2201_10992.continuousOn_ewaMap_Icc`: the EWA map $f_{a,b,\sigma}$ and its
  basic invariance and continuity properties.
- `Papers.arxiv_2201_10992.ewaWeightFirst`, `Papers.arxiv_2201_10992.ewaWeightSecond`,
  `Papers.arxiv_2201_10992.ewaWeight_ratio_succ_eq_ewaMap`: discounted MWU derivation.
- `Papers.arxiv_2201_10992.IsEwaPerturbedEquilibrium`,
  `Papers.arxiv_2201_10992.isEwaPerturbedEquilibrium_iff_eq_add_log`,
  `Papers.arxiv_2201_10992.isEwaPerturbedEquilibrium_iff_cost_diff`: perturbed equilibrium
  characterizations.

## Source correspondence

- `sigma-jet-arxiv.tex` (`arXiv:2201.10992v2`):
  - Figure 2 caption (`sigma-jet-arxiv.tex:228-231`): `ewaPotential`,
    `ewaPotential_sub_min`, `deriv_ewaPotential`, `isMinOn_ewaPotential`,
    `ewaPotential_eq_load_potential`.
  - Section 3.1 (Eq. (1), Definition 3.1, `sigma-jet-arxiv.tex:252-261, 321-323`):
    `ewaCostFirst`, `ewaCostSecond`, `ewaCostFirst_sub_ewaCostSecond`,
    `IsEwaNashEquilibrium`, `isEwaNashEquilibrium_iff_eq`.
  - Sections 3.2 & 4.1 (Eqs. (2), (5), (9), `sigma-jet-arxiv.tex:269-310, 498-506`):
    `ewaMap`, `ewaMap_zero`, `ewaMap_one`, `ewaMap_sigma_one`, `ewaMap_sigma_zero`,
    `ewaMap_mem_Ioo`, `mapsTo_ewaMap_Icc`, `ewaMap_one_sub`, `continuousOn_ewaMap_Icc`.
  - Section 3.5 (Eqs. (7), (8), `sigma-jet-arxiv.tex:430-494`):
    `ewaDiscountedCostFirst`, `ewaDiscountedCostSecond`, `ewaWeightFirst`,
    `ewaWeightSecond`, `ewaWeightFirst_succ`, `ewaWeightSecond_succ`,
    `ewaWeight_ratio_succ_eq_ewaMap`.
  - Section 3.3 (Definition 3.2, Eq. (6), Remark 4.3, Eq. (14),
    `sigma-jet-arxiv.tex:325-340, 602-604, 621-624`): `IsEwaPerturbedEquilibrium`,
    `isEwaPerturbedEquilibrium_iff_eq_add_log`, `isEwaPerturbedEquilibrium_iff_cost_diff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_10992

open Set

section CongestionGameAndPotential

/-- Linear cost $c_1(x) = \alpha N x$ of the first resource when fraction $x$ of total flow $N$
chooses the first strategy. -/
@[nolint defsWithUnderscore]
def ewaCostFirst (N α x : ℝ) : ℝ := α * N * x

/-- Definitional unfolding of `ewaCostFirst`. -/
theorem ewaCostFirst_def : ewaCostFirst = fun N α x : ℝ ↦ α * N * x := by rfl

/-- Evaluation formula for `ewaCostFirst`. -/
@[simp]
theorem ewaCostFirst_apply (N α x : ℝ) : ewaCostFirst N α x = α * N * x := by rfl

/-- Linear cost $c_2(1 - x) = \beta N (1 - x)$ of the second resource when fraction $x$ of total
flow $N$ chooses the first strategy. -/
@[nolint defsWithUnderscore]
def ewaCostSecond (N β x : ℝ) : ℝ := β * N * (1 - x)

/-- Definitional unfolding of `ewaCostSecond`. -/
theorem ewaCostSecond_def : ewaCostSecond = fun N β x : ℝ ↦ β * N * (1 - x) := by rfl

/-- Evaluation formula for `ewaCostSecond`. -/
@[simp]
theorem ewaCostSecond_apply (N β x : ℝ) : ewaCostSecond N β x = β * N * (1 - x) := by rfl

/-- Resource cost difference $c_1(x) - c_2(1 - x) = (\alpha + \beta) N x - \beta N$. -/
theorem ewaCostFirst_sub_ewaCostSecond (N α β x : ℝ) :
    ewaCostFirst N α x - ewaCostSecond N β x = (α + β) * N * x - β * N := by
  simp only [ewaCostFirst_apply, ewaCostSecond_apply]
  ring

/-- A strategy profile $(x, 1 - x)$ with $x \in [0, 1]$ is a Nash equilibrium of the two-strategy
linear congestion game if no agent can strictly decrease expected cost by deviating to
$y \in [0, 1]$. -/
@[nolint defsWithUnderscore]
def IsEwaNashEquilibrium (N α β x : ℝ) : Prop :=
  x ∈ Icc 0 1 ∧
    ∀ y ∈ Icc 0 1,
      x * ewaCostFirst N α x + (1 - x) * ewaCostSecond N β x ≤
        y * ewaCostFirst N α x + (1 - y) * ewaCostSecond N β x

/-- Definitional unfolding of `IsEwaNashEquilibrium`. -/
theorem isEwaNashEquilibrium_def (N α β x : ℝ) :
    IsEwaNashEquilibrium N α β x =
      (x ∈ Icc 0 1 ∧
        ∀ y ∈ Icc 0 1,
          x * ewaCostFirst N α x + (1 - x) * ewaCostSecond N β x ≤
            y * ewaCostFirst N α x + (1 - y) * ewaCostSecond N β x) := by rfl

/-- Characterization of `IsEwaNashEquilibrium`. -/
theorem isEwaNashEquilibrium_iff {N α β x : ℝ} :
    IsEwaNashEquilibrium N α β x ↔
      x ∈ Icc 0 1 ∧
        ∀ y ∈ Icc 0 1,
          x * ewaCostFirst N α x + (1 - x) * ewaCostSecond N β x ≤
            y * ewaCostFirst N α x + (1 - y) * ewaCostSecond N β x := by
  exact Iff.rfl

/-- For positive population mass $N > 0$ and cost coefficients $\alpha, \beta > 0$, the unique Nash
equilibrium split is $x = \beta / (\alpha + \beta)$. -/
theorem isEwaNashEquilibrium_iff_eq {N α β x : ℝ} (hN : 0 < N) (hα : 0 < α) (hβ : 0 < β) :
    IsEwaNashEquilibrium N α β x ↔ x = β / (α + β) := by
  rw [isEwaNashEquilibrium_iff]
  have hαβ : 0 < α + β := by linarith
  have hb_mem : β / (α + β) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hβ.le hαβ.le, (div_le_one hαβ).mpr (by linarith)⟩
  constructor
  · rintro ⟨_, hmin⟩
    have htest := hmin (β / (α + β)) hb_mem
    have hdiff :
        (β / (α + β) * ewaCostFirst N α x + (1 - β / (α + β)) * ewaCostSecond N β x) -
          (x * ewaCostFirst N α x + (1 - x) * ewaCostSecond N β x) =
          -(α + β) * N * (x - β / (α + β)) ^ 2 := by
      simp only [ewaCostFirst_apply, ewaCostSecond_apply]
      field_simp [hαβ.ne']
      ring
    have hle : 0 ≤ -(α + β) * N * (x - β / (α + β)) ^ 2 := by linarith
    have hpos : 0 < (α + β) * N := mul_pos hαβ hN
    have hsq_nonneg : 0 ≤ (x - β / (α + β)) ^ 2 := sq_nonneg _
    have hsq_zero : (x - β / (α + β)) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  · rintro rfl
    refine ⟨hb_mem, fun y _ ↦ ?_⟩
    have heq : ewaCostFirst N α (β / (α + β)) = ewaCostSecond N β (β / (α + β)) := by
      simp only [ewaCostFirst_apply, ewaCostSecond_apply]
      field_simp [hαβ.ne']
      ring
    rw [heq]
    linarith

/-- Convex potential function $\Phi_{a,b}(x) = \frac{a^2}{2}((1 - b)x^2 + b(1 - x)^2)$ of the
two-strategy linear congestion game. -/
@[nolint defsWithUnderscore]
noncomputable def ewaPotential (a b x : ℝ) : ℝ :=
  (a ^ 2 / 2) * ((1 - b) * x ^ 2 + b * (1 - x) ^ 2)

/-- Definitional unfolding of `ewaPotential`. -/
theorem ewaPotential_def :
    ewaPotential = fun a b x : ℝ ↦ (a ^ 2 / 2) * ((1 - b) * x ^ 2 + b * (1 - x) ^ 2) := by rfl

/-- Evaluation formula for `ewaPotential`. -/
@[simp]
theorem ewaPotential_apply (a b x : ℝ) :
    ewaPotential a b x = (a ^ 2 / 2) * ((1 - b) * x ^ 2 + b * (1 - x) ^ 2) := by rfl

/-- Scaling identity connecting the load potential $\frac{N^2}{2}(\alpha x^2 + \beta (1 - x)^2)$
and $\Phi_{a,b}(x)$ when $b = \beta / (\alpha + \beta)$ and $a = (\alpha + \beta) N \lambda$. -/
theorem ewaPotential_eq_load_potential {N α β : ℝ} (hαβ : α + β ≠ 0) (lam x : ℝ) :
    (α + β) * lam ^ 2 * ((N ^ 2 / 2) * (α * x ^ 2 + β * (1 - x) ^ 2)) =
      ewaPotential ((α + β) * N * lam) (β / (α + β)) x := by
  simp only [ewaPotential_apply]
  field_simp [hαβ]
  ring

/-- The potential $\Phi_{a,b}(x)$ exceeds its value at the Nash equilibrium $b$ by
$\frac{a^2}{2}(x - b)^2$. -/
theorem ewaPotential_sub_min (a b x : ℝ) :
    ewaPotential a b x - ewaPotential a b b = (a ^ 2 / 2) * (x - b) ^ 2 := by
  simp only [ewaPotential_apply]
  ring

/-- The derivative of the potential $\Phi_{a,b}$ at $x$ is $a^2(x - b)$. -/
theorem deriv_ewaPotential (a b x : ℝ) :
    deriv (ewaPotential a b) x = a ^ 2 * (x - b) := by
  have hd :=
    ((((hasDerivAt_id x).sub_const b).pow 2).const_mul (a ^ 2 / 2)).add_const (ewaPotential a b b)
  have hfun :
      ewaPotential a b =
        fun y ↦ a ^ 2 / 2 * ((fun y ↦ id y - b) ^ 2) y + ewaPotential a b b := by
    ext y
    dsimp
    linarith [ewaPotential_sub_min a b y]
  rw [hfun, hd.deriv]
  dsimp only [id]
  ring

/-- The Nash equilibrium $b$ is a global minimum of the potential $\Phi_{a,b}$ on $\mathbb{R}$. -/
theorem isMinOn_ewaPotential (a b : ℝ) :
    IsMinOn (ewaPotential a b) univ b := by
  rw [isMinOn_iff]
  intro x _
  have h := ewaPotential_sub_min a b x
  have hnonneg : 0 ≤ (a ^ 2 / 2) * (x - b) ^ 2 := by positivity
  linarith

end CongestionGameAndPotential

section EwaDynamicalMap

/-- The Experience-Weighted Attraction (EWA) discrete dynamical map
$f_{a,b,\sigma}(x) = \frac{x^{1-\sigma}}{x^{1-\sigma} + (1 - x)^{1-\sigma}\exp(a(x - b))}$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaMap (a b σ x : ℝ) : ℝ :=
  x ^ (1 - σ) / (x ^ (1 - σ) + (1 - x) ^ (1 - σ) * Real.exp (a * (x - b)))

/-- Definitional unfolding of `ewaMap`. -/
theorem ewaMap_def :
    ewaMap = fun a b σ x : ℝ ↦
      x ^ (1 - σ) / (x ^ (1 - σ) + (1 - x) ^ (1 - σ) * Real.exp (a * (x - b))) := by rfl

/-- Evaluation formula for `ewaMap`. -/
theorem ewaMap_apply (a b σ x : ℝ) :
    ewaMap a b σ x =
      x ^ (1 - σ) / (x ^ (1 - σ) + (1 - x) ^ (1 - σ) * Real.exp (a * (x - b))) := by rfl

/-- Boundary fixed point $f_{a,b,\sigma}(0) = 0$ for $\sigma < 1$. -/
@[simp]
theorem ewaMap_zero {a b σ : ℝ} (hσ : σ < 1) : ewaMap a b σ 0 = 0 := by
  rw [ewaMap_apply]
  have h0 : (0 : ℝ) ^ (1 - σ) = 0 := Real.zero_rpow (by linarith)
  simp [h0]

/-- Boundary fixed point $f_{a,b,\sigma}(1) = 1$ for $\sigma < 1$. -/
@[simp]
theorem ewaMap_one {a b σ : ℝ} (hσ : σ < 1) : ewaMap a b σ 1 = 1 := by
  rw [ewaMap_apply]
  have h0 : (0 : ℝ) ^ (1 - σ) = 0 := Real.zero_rpow (by linarith)
  simp [h0]

/-- Memoryless logit best-response specialization $f_{a,b,1}(x) = \frac{1}{1 + \exp(a(x - b))}$. -/
@[simp]
theorem ewaMap_sigma_one (a b x : ℝ) :
    ewaMap a b 1 x = 1 / (1 + Real.exp (a * (x - b))) := by
  rw [ewaMap_apply]
  simp

/-- Perfect-memory MWU specialization $f_{a,b,0}(x) = \frac{x}{x + (1 - x)\exp(a(x - b))}$ on
$[0, 1]$. -/
theorem ewaMap_sigma_zero (a b x : ℝ) :
    ewaMap a b 0 x = x / (x + (1 - x) * Real.exp (a * (x - b))) := by
  rw [ewaMap_apply, sub_zero, Real.rpow_one, Real.rpow_one]

private lemma ewaMap_denom_pos_of_mem_Ioo {a b σ x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < x ^ (1 - σ) + (1 - x) ^ (1 - σ) * Real.exp (a * (x - b)) := by
  have h1 : 0 < x ^ (1 - σ) := Real.rpow_pos_of_pos hx0 (1 - σ)
  have h2 : 0 < (1 - x) ^ (1 - σ) := Real.rpow_pos_of_pos (sub_pos.mpr hx1) (1 - σ)
  have h3 : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
  positivity

/-- For $x \in (0, 1)$, $f_{a,b,\sigma}(x) > 0$. -/
theorem ewaMap_pos {a b σ x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ewaMap a b σ x := by
  rw [ewaMap_apply]
  exact div_pos (Real.rpow_pos_of_pos hx0 (1 - σ)) (ewaMap_denom_pos_of_mem_Ioo hx0 hx1)

/-- For $x \in (0, 1)$, $f_{a,b,\sigma}(x) < 1$. -/
theorem ewaMap_lt_one {a b σ x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ewaMap a b σ x < 1 := by
  rw [ewaMap_apply, div_lt_one (ewaMap_denom_pos_of_mem_Ioo hx0 hx1)]
  have h2 : 0 < (1 - x) ^ (1 - σ) * Real.exp (a * (x - b)) :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx1) (1 - σ)) (Real.exp_pos _)
  linarith

/-- The open unit interval $(0, 1)$ is mapped into itself by $f_{a,b,\sigma}$. -/
theorem ewaMap_mem_Ioo {a b σ x : ℝ} (hx : x ∈ Ioo 0 1) :
    ewaMap a b σ x ∈ Ioo 0 1 :=
  ⟨ewaMap_pos hx.1 hx.2, ewaMap_lt_one hx.1 hx.2⟩

/-- The EWA map $f_{a,b,\sigma}$ maps $(0, 1)$ into $(0, 1)$. -/
theorem mapsTo_ewaMap_Ioo (a b σ : ℝ) :
    MapsTo (ewaMap a b σ) (Ioo 0 1) (Ioo 0 1) :=
  fun _ hx ↦ ewaMap_mem_Ioo hx

/-- For $\sigma \le 1$, the EWA map $f_{a,b,\sigma}$ maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_ewaMap_Icc {a b σ : ℝ} (hσ : σ ≤ 1) :
    MapsTo (ewaMap a b σ) (Icc 0 1) (Icc 0 1) := by
  intro x hx
  rcases hσ.lt_or_eq with hσ_lt | rfl
  · rcases hx.1.eq_or_lt with rfl | hx0
    · rw [ewaMap_zero hσ_lt]
      exact ⟨le_rfl, zero_le_one⟩
    · rcases hx.2.eq_or_lt with rfl | hx1
      · rw [ewaMap_one hσ_lt]
        exact ⟨zero_le_one, le_rfl⟩
      · exact Ioo_subset_Icc_self (ewaMap_mem_Ioo ⟨hx0, hx1⟩)
  · rw [ewaMap_sigma_one]
    have hexp : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    linarith

/-- Reflection symmetry $f_{a,1-b,\sigma}(1 - x) = 1 - f_{a,b,\sigma}(x)$ for $\sigma \le 1$ and
$x \in [0, 1]$. -/
theorem ewaMap_one_sub {a b σ x : ℝ} (hσ : σ ≤ 1) (hx : x ∈ Icc 0 1) :
    ewaMap a (1 - b) σ (1 - x) = 1 - ewaMap a b σ x := by
  rcases hσ.lt_or_eq with hσ_lt | rfl
  · rcases hx.1.eq_or_lt with rfl | hx0
    · simp [ewaMap_zero hσ_lt, ewaMap_one hσ_lt]
    · rcases hx.2.eq_or_lt with rfl | hx1
      · simp [ewaMap_zero hσ_lt, ewaMap_one hσ_lt]
      · rw [ewaMap_apply, ewaMap_apply]
        have hsub : 1 - (1 - x) = x := sub_sub_cancel 1 x
        rw [hsub]
        have hexp_arg : a * (1 - x - (1 - b)) = -(a * (x - b)) := by ring
        rw [hexp_arg, Real.exp_neg]
        have hD1 : (x ^ (1 - σ) + (1 - x) ^ (1 - σ) * Real.exp (a * (x - b))) ≠ 0 :=
          (ewaMap_denom_pos_of_mem_Ioo hx0 hx1).ne'
        have hD2 : ((1 - x) ^ (1 - σ) + x ^ (1 - σ) * (Real.exp (a * (x - b)))⁻¹) ≠ 0 := by
          have hpos1 : 0 < (1 - x) ^ (1 - σ) := Real.rpow_pos_of_pos (sub_pos.mpr hx1) (1 - σ)
          have hpos2 : 0 < x ^ (1 - σ) * (Real.exp (a * (x - b)))⁻¹ :=
            mul_pos (Real.rpow_pos_of_pos hx0 (1 - σ)) (inv_pos.mpr (Real.exp_pos _))
          positivity
        have hexp_ne : Real.exp (a * (x - b)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hD1, hD2, hexp_ne]
        ring
  · simp only [ewaMap_sigma_one]
    have hexp_arg : a * (1 - x - (1 - b)) = -(a * (x - b)) := by ring
    rw [hexp_arg, Real.exp_neg]
    have hexp_pos : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
    have hD1 : (1 : ℝ) + Real.exp (a * (x - b)) ≠ 0 := by positivity
    have hD2 : (1 : ℝ) + (Real.exp (a * (x - b)))⁻¹ ≠ 0 := by positivity
    field_simp [hD1, hD2, hexp_pos.ne']
    ring

/-- Iteration of the reflection symmetry
$(f_{a,1-b,\sigma})^{[n]}(1 - x) = 1 - (f_{a,b,\sigma})^{[n]}(x)$ for $\sigma \le 1$ and
$x \in [0, 1]$. -/
theorem iterate_ewaMap_one_sub {a b σ x : ℝ} (hσ : σ ≤ 1) (hx : x ∈ Icc 0 1) (n : ℕ) :
    ((ewaMap a (1 - b) σ)^[n]) (1 - x) = 1 - ((ewaMap a b σ)^[n]) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact ewaMap_one_sub hσ ((mapsTo_ewaMap_Icc hσ).iterate n hx)

/-- For $\sigma \le 1$, the EWA map $f_{a,b,\sigma}$ is continuous on $[0, 1]$. -/
theorem continuousOn_ewaMap_Icc {a b σ : ℝ} (hσ : σ ≤ 1) :
    ContinuousOn (ewaMap a b σ) (Icc 0 1) := by
  rw [ewaMap_def]
  have h1σ : 0 ≤ 1 - σ := sub_nonneg.mpr hσ
  have hc1 : ContinuousOn (fun x : ℝ ↦ x ^ (1 - σ)) (Icc 0 1) :=
    continuousOn_id.rpow_const (fun _ _ ↦ Or.inr h1σ)
  have hc2 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (1 - σ)) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ ↦ Or.inr h1σ)
  have hc3 : ContinuousOn (fun x : ℝ ↦ Real.exp (a * (x - b))) (Icc 0 1) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  refine hc1.div (hc1.add (hc2.mul hc3)) (fun x hx ↦ ?_)
  rcases hσ.lt_or_eq with hσ_lt | rfl
  · rcases hx.1.eq_or_lt with rfl | hx0
    · have h0 : (0 : ℝ) ^ (1 - σ) = 0 := Real.zero_rpow (by linarith)
      simp [h0, (Real.exp_pos _).ne']
    · have hpos1 : 0 < x ^ (1 - σ) := Real.rpow_pos_of_pos hx0 (1 - σ)
      have hnonneg2 : 0 ≤ (1 - x) ^ (1 - σ) * Real.exp (a * (x - b)) :=
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2) (1 - σ)) (Real.exp_pos _).le
      linarith
  · have hexp : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
    simp only [sub_self, Real.rpow_zero, one_mul]
    linarith

end EwaDynamicalMap

section DiscountedMWUDerivation

/-- Discounted cumulative cost $\sum_{k=0}^n (1 - \sigma)^{n-k} c_1(x_k)$ for the first strategy
up to step $n$. -/
@[nolint defsWithUnderscore]
def ewaDiscountedCostFirst (N α σ : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (1 - σ) ^ (n - k) * ewaCostFirst N α (x k)

/-- Definitional unfolding of `ewaDiscountedCostFirst`. -/
theorem ewaDiscountedCostFirst_def :
    ewaDiscountedCostFirst = fun N α σ : ℝ ↦ fun x : ℕ → ℝ ↦ fun n : ℕ ↦
      ∑ k ∈ Finset.range (n + 1), (1 - σ) ^ (n - k) * ewaCostFirst N α (x k) := by rfl

/-- Evaluation formula for `ewaDiscountedCostFirst`. -/
@[simp]
theorem ewaDiscountedCostFirst_apply (N α σ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ewaDiscountedCostFirst N α σ x n =
      ∑ k ∈ Finset.range (n + 1), (1 - σ) ^ (n - k) * ewaCostFirst N α (x k) := by rfl

/-- Discounted cumulative cost $\sum_{k=0}^n (1 - \sigma)^{n-k} c_2(1 - x_k)$ for the second
strategy up to step $n$. -/
@[nolint defsWithUnderscore]
def ewaDiscountedCostSecond (N β σ : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (1 - σ) ^ (n - k) * ewaCostSecond N β (x k)

/-- Definitional unfolding of `ewaDiscountedCostSecond`. -/
theorem ewaDiscountedCostSecond_def :
    ewaDiscountedCostSecond = fun N β σ : ℝ ↦ fun x : ℕ → ℝ ↦ fun n : ℕ ↦
      ∑ k ∈ Finset.range (n + 1), (1 - σ) ^ (n - k) * ewaCostSecond N β (x k) := by rfl

/-- Evaluation formula for `ewaDiscountedCostSecond`. -/
@[simp]
theorem ewaDiscountedCostSecond_apply (N β σ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ewaDiscountedCostSecond N β σ x n =
      ∑ k ∈ Finset.range (n + 1), (1 - σ) ^ (n - k) * ewaCostSecond N β (x k) := by rfl

private lemma ewaDiscountedCostFirst_succ (N α σ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ewaDiscountedCostFirst N α σ x (n + 1) =
      (1 - σ) * ewaDiscountedCostFirst N α σ x n + ewaCostFirst N α (x (n + 1)) := by
  simp only [ewaDiscountedCostFirst_apply]
  rw [Finset.sum_range_succ (n := n + 1), Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp hk), pow_succ', mul_assoc]

private lemma ewaDiscountedCostSecond_succ (N β σ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ewaDiscountedCostSecond N β σ x (n + 1) =
      (1 - σ) * ewaDiscountedCostSecond N β σ x n + ewaCostSecond N β (x (n + 1)) := by
  simp only [ewaDiscountedCostSecond_apply]
  rw [Finset.sum_range_succ (n := n + 1), Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp hk), pow_succ', mul_assoc]

/-- Discounted MWU weight $w_1(n)$ of strategy $1$, with $w_1(0) = 1$ and
$w_1(n + 1) = (1 - \varepsilon)^{\sum_{k=0}^n (1 - \sigma)^{n-k} c_1(x_k)}$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaWeightFirst (N α ε σ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - ε) ^ ewaDiscountedCostFirst N α σ x n

/-- Evaluation of `ewaWeightFirst` at $0$. -/
@[simp]
theorem ewaWeightFirst_zero (N α ε σ : ℝ) (x : ℕ → ℝ) :
    ewaWeightFirst N α ε σ x 0 = 1 := by rfl

/-- Evaluation of `ewaWeightFirst` at $n + 1$. -/
@[simp]
theorem ewaWeightFirst_succ_eq (N α ε σ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ewaWeightFirst N α ε σ x (n + 1) = (1 - ε) ^ ewaDiscountedCostFirst N α σ x n := by rfl

/-- Discounted MWU weight $w_2(n)$ of strategy $2$, with $w_2(0) = 1$ and
$w_2(n + 1) = (1 - \varepsilon)^{\sum_{k=0}^n (1 - \sigma)^{n-k} c_2(1 - x_k)}$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaWeightSecond (N β ε σ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - ε) ^ ewaDiscountedCostSecond N β σ x n

/-- Evaluation of `ewaWeightSecond` at $0$. -/
@[simp]
theorem ewaWeightSecond_zero (N β ε σ : ℝ) (x : ℕ → ℝ) :
    ewaWeightSecond N β ε σ x 0 = 1 := by rfl

/-- Evaluation of `ewaWeightSecond` at $n + 1$. -/
@[simp]
theorem ewaWeightSecond_succ_eq (N β ε σ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ewaWeightSecond N β ε σ x (n + 1) = (1 - ε) ^ ewaDiscountedCostSecond N β σ x n := by rfl

/-- One-step multiplicative recurrence
$w_1(n + 1) = (w_1(n))^{1 - \sigma} (1 - \varepsilon)^{c_1(x_n)}$ for $\varepsilon < 1$. -/
theorem ewaWeightFirst_succ {N α ε σ : ℝ} (hε : ε < 1) (x : ℕ → ℝ) (n : ℕ) :
    ewaWeightFirst N α ε σ x (n + 1) =
      (ewaWeightFirst N α ε σ x n) ^ (1 - σ) * (1 - ε) ^ ewaCostFirst N α (x n) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  cases n with
  | zero =>
    simp [ewaDiscountedCostFirst_apply]
  | succ m =>
    simp only [ewaWeightFirst_succ_eq, ewaDiscountedCostFirst_succ]
    rw [Real.rpow_add h1ε, ← Real.rpow_mul h1ε.le, mul_comm (ewaDiscountedCostFirst N α σ x m)]

/-- One-step multiplicative recurrence
$w_2(n + 1) = (w_2(n))^{1 - \sigma} (1 - \varepsilon)^{c_2(1 - x_n)}$ for $\varepsilon < 1$. -/
theorem ewaWeightSecond_succ {N β ε σ : ℝ} (hε : ε < 1) (x : ℕ → ℝ) (n : ℕ) :
    ewaWeightSecond N β ε σ x (n + 1) =
      (ewaWeightSecond N β ε σ x n) ^ (1 - σ) * (1 - ε) ^ ewaCostSecond N β (x n) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  cases n with
  | zero =>
    simp [ewaDiscountedCostSecond_apply]
  | succ m =>
    simp only [ewaWeightSecond_succ_eq, ewaDiscountedCostSecond_succ]
    rw [Real.rpow_add h1ε, ← Real.rpow_mul h1ε.le, mul_comm (ewaDiscountedCostSecond N β σ x m)]

/-- The discounted MWU weight $w_1(n)$ is strictly positive for $\varepsilon < 1$. -/
theorem ewaWeightFirst_pos {N α ε σ : ℝ} (hε : ε < 1) (x : ℕ → ℝ) (n : ℕ) :
    0 < ewaWeightFirst N α ε σ x n := by
  cases n with
  | zero => simp
  | succ m => exact Real.rpow_pos_of_pos (sub_pos.mpr hε) _

/-- The discounted MWU weight $w_2(n)$ is strictly positive for $\varepsilon < 1$. -/
theorem ewaWeightSecond_pos {N β ε σ : ℝ} (hε : ε < 1) (x : ℕ → ℝ) (n : ℕ) :
    0 < ewaWeightSecond N β ε σ x n := by
  cases n with
  | zero => simp
  | succ m => exact Real.rpow_pos_of_pos (sub_pos.mpr hε) _

/-- Exact derivation of the EWA dynamics from discounted Multiplicative Weights Update:
$\frac{w_1(n + 1)}{w_1(n + 1) + w_2(n + 1)} = f_{a,b,\sigma}(x_n)$ with
$a = (\alpha + \beta) N \log\left(\frac{1}{1 - \varepsilon}\right)$ and
$b = \beta / (\alpha + \beta)$ whenever $x_n = \frac{w_1(n)}{w_1(n) + w_2(n)}$. -/
theorem ewaWeight_ratio_succ_eq_ewaMap {N α β ε σ : ℝ} (hαβ : α + β ≠ 0) (hε : ε < 1)
    (x : ℕ → ℝ) (n : ℕ)
    (hxn : x n = ewaWeightFirst N α ε σ x n /
      (ewaWeightFirst N α ε σ x n + ewaWeightSecond N β ε σ x n)) :
    ewaWeightFirst N α ε σ x (n + 1) /
      (ewaWeightFirst N α ε σ x (n + 1) + ewaWeightSecond N β ε σ x (n + 1)) =
      ewaMap ((α + β) * N * Real.log (1 / (1 - ε))) (β / (α + β)) σ (x n) := by
  let w₁ := ewaWeightFirst N α ε σ x n
  let w₂ := ewaWeightSecond N β ε σ x n
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  have hw₁ : 0 < w₁ := ewaWeightFirst_pos hε x n
  have hw₂ : 0 < w₂ := ewaWeightSecond_pos hε x n
  have hw_sum : 0 < w₁ + w₂ := add_pos hw₁ hw₂
  have hxn' : x n = w₁ / (w₁ + w₂) := hxn
  have h1xn : 1 - x n = w₂ / (w₁ + w₂) := by
    rw [hxn']
    field_simp [hw_sum.ne']
    ring
  have hxn_rpow : (x n) ^ (1 - σ) = w₁ ^ (1 - σ) / (w₁ + w₂) ^ (1 - σ) := by
    rw [hxn', Real.div_rpow hw₁.le hw_sum.le]
  have h1xn_rpow : (1 - x n) ^ (1 - σ) = w₂ ^ (1 - σ) / (w₁ + w₂) ^ (1 - σ) := by
    rw [h1xn, Real.div_rpow hw₂.le hw_sum.le]
  have hlog : Real.log (1 / (1 - ε)) = -Real.log (1 - ε) := by
    rw [one_div, Real.log_inv]
  have hc1_pow : (1 - ε) ^ ewaCostFirst N α (x n) =
      Real.exp (Real.log (1 - ε) * ewaCostFirst N α (x n)) :=
    Real.rpow_def_of_pos h1ε _
  have hc2_pow : (1 - ε) ^ ewaCostSecond N β (x n) =
      Real.exp (Real.log (1 - ε) * ewaCostSecond N β (x n)) :=
    Real.rpow_def_of_pos h1ε _
  have hexp_diff :
      ((α + β) * N * Real.log (1 / (1 - ε))) * (x n - β / (α + β)) =
        (Real.log (1 - ε) * ewaCostSecond N β (x n)) -
          (Real.log (1 - ε) * ewaCostFirst N α (x n)) := by
    rw [hlog]
    simp only [ewaCostFirst_apply, ewaCostSecond_apply]
    field_simp [hαβ]
    ring
  rw [ewaWeightFirst_succ hε, ewaWeightSecond_succ hε, ewaMap_apply]
  change (w₁ ^ (1 - σ) * (1 - ε) ^ ewaCostFirst N α (x n)) /
      (w₁ ^ (1 - σ) * (1 - ε) ^ ewaCostFirst N α (x n) +
        w₂ ^ (1 - σ) * (1 - ε) ^ ewaCostSecond N β (x n)) = _
  rw [hc1_pow, hc2_pow, hxn_rpow, h1xn_rpow, hexp_diff, Real.exp_sub]
  have hrpow_sum_ne : (w₁ + w₂) ^ (1 - σ) ≠ 0 := (Real.rpow_pos_of_pos hw_sum (1 - σ)).ne'
  have hexp1_ne : Real.exp (Real.log (1 - ε) * ewaCostFirst N α (x n)) ≠ 0 :=
    (Real.exp_pos _).ne'
  field_simp [hrpow_sum_ne, hexp1_ne]

end DiscountedMWUDerivation

section PerturbedEquilibrium

/-- A strategy profile $(x, 1 - x)$ with $x \in [0, 1]$ is a perturbed equilibrium of the EWA
dynamics if $x$ is a fixed point of $f_{a,b,\sigma}$ (Definition 3.2,
`sigma-jet-arxiv.tex:325-327`). -/
@[nolint defsWithUnderscore]
def IsEwaPerturbedEquilibrium (a b σ x : ℝ) : Prop :=
  x ∈ Icc 0 1 ∧ ewaMap a b σ x = x

/-- Definitional unfolding of `IsEwaPerturbedEquilibrium`. -/
theorem isEwaPerturbedEquilibrium_def (a b σ x : ℝ) :
    IsEwaPerturbedEquilibrium a b σ x = (x ∈ Icc 0 1 ∧ ewaMap a b σ x = x) := by rfl

/-- Characterization of `IsEwaPerturbedEquilibrium`. -/
theorem isEwaPerturbedEquilibrium_iff {a b σ x : ℝ} :
    IsEwaPerturbedEquilibrium a b σ x ↔ x ∈ Icc 0 1 ∧ ewaMap a b σ x = x := by
  exact Iff.rfl

/-- For $a > 0$ and $x \in (0, 1)$, $x$ is a fixed point of $f_{a,b,\sigma}$ if and only if
$x = b + \frac{\sigma}{a} \log\left(\frac{1 - x}{x}\right)$. -/
theorem isEwaPerturbedEquilibrium_iff_eq_add_log {a b σ x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo 0 1) :
    ewaMap a b σ x = x ↔ x = b + (σ / a) * Real.log ((1 - x) / x) := by
  rw [ewaMap_apply]
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hD_pos : 0 < x ^ (1 - σ) + (1 - x) ^ (1 - σ) * Real.exp (a * (x - b)) :=
    ewaMap_denom_pos_of_mem_Ioo hx.1 hx.2
  rw [div_eq_iff hD_pos.ne']
  have hmul_iff :
      x ^ (1 - σ) = x * (x ^ (1 - σ) + (1 - x) ^ (1 - σ) * Real.exp (a * (x - b))) ↔
        x ^ (1 - σ) * (1 - x) = x * (1 - x) ^ (1 - σ) * Real.exp (a * (x - b)) := by
    constructor <;> intro h <;> linarith
  rw [hmul_iff]
  have hexp_lhs :
      x ^ (1 - σ) * (1 - x) = Real.exp ((1 - σ) * Real.log x + Real.log (1 - x)) := by
    calc
      x ^ (1 - σ) * (1 - x)
        = Real.exp (Real.log x * (1 - σ)) * Real.exp (Real.log (1 - x)) := by
          rw [Real.rpow_def_of_pos hx0, Real.exp_log hx1]
      _ = Real.exp ((1 - σ) * Real.log x + Real.log (1 - x)) := by
          rw [← Real.exp_add]
          ring_nf
  have hexp_rhs :
      x * (1 - x) ^ (1 - σ) * Real.exp (a * (x - b)) =
        Real.exp (Real.log x + (1 - σ) * Real.log (1 - x) + a * (x - b)) := by
    calc
      x * (1 - x) ^ (1 - σ) * Real.exp (a * (x - b))
        = Real.exp (Real.log x) * Real.exp (Real.log (1 - x) * (1 - σ)) *
            Real.exp (a * (x - b)) := by
          rw [Real.rpow_def_of_pos hx1, Real.exp_log hx0]
      _ = Real.exp (Real.log x + (1 - σ) * Real.log (1 - x) + a * (x - b)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
  rw [hexp_lhs, hexp_rhs, Real.exp_eq_exp, Real.log_div hx1.ne' hx0.ne']
  have ha_ne : a ≠ 0 := ha.ne'
  constructor
  · intro h
    apply mul_left_cancel₀ ha_ne
    calc
      a * x = a * b + σ * (Real.log (1 - x) - Real.log x) := by linarith
      _ = a * (b + σ / a * (Real.log (1 - x) - Real.log x)) := by
        field_simp [ha_ne]
  · intro h
    have hmul : a * x = a * b + σ * (Real.log (1 - x) - Real.log x) := by
      calc
        a * x = a * (b + σ / a * (Real.log (1 - x) - Real.log x)) := congrArg (a * ·) h
        _ = a * b + σ * (Real.log (1 - x) - Real.log x) := by field_simp [ha_ne]
    linarith

/-- Perturbed equilibrium characterization in terms of the resource cost difference: for
$a = (\alpha + \beta) N \lambda$ and $b = \beta / (\alpha + \beta)$, an interior split
$x \in (0, 1)$ is a fixed point of $f_{a,b,\sigma}$ if and only if
$\frac{N \sigma}{a} \log\left(\frac{x}{1 - x}\right) = c_2(1 - x) - c_1(x)$. -/
theorem isEwaPerturbedEquilibrium_iff_cost_diff {N α β lam σ x : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (hx : x ∈ Ioo 0 1) :
    let a := (α + β) * N * lam
    let b := β / (α + β)
    ewaMap a b σ x = x ↔
      ((α + β) * N * σ / a) * Real.log (x / (1 - x)) =
        ewaCostSecond N β x - ewaCostFirst N α x := by
  intro a b
  have hαβ : 0 < α + β := by linarith
  have ha : 0 < a := by positivity
  rw [isEwaPerturbedEquilibrium_iff_eq_add_log ha hx]
  simp only [ewaCostFirst_apply, ewaCostSecond_apply]
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hlog_inv : Real.log ((1 - x) / x) = -Real.log (x / (1 - x)) := by
    rw [Real.log_div hx1.ne' hx0.ne', Real.log_div hx0.ne' hx1.ne']
    ring
  rw [hlog_inv]
  have hαβ_ne : α + β ≠ 0 := hαβ.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hmul_iff :
      ((α + β) * N * σ / a) * Real.log (x / (1 - x)) =
        β * N * (1 - x) - α * N * x ↔
      a * (x - b) = -σ * Real.log (x / (1 - x)) := by
    have hscale :
        (((α + β) * N * σ / a) * Real.log (x / (1 - x))) * lam =
          σ * Real.log (x / (1 - x)) := by
      dsimp only [a]
      field_simp [hαβ_ne, hN_ne, hlam_ne]
    have hscale_rhs :
        (β * N * (1 - x) - α * N * x) * lam = -(a * (x - b)) := by
      dsimp only [a, b]
      field_simp [hαβ_ne]
      ring
    constructor
    · intro h
      have h1 := congrArg (· * lam) h
      rw [hscale, hscale_rhs] at h1
      linarith
    · intro h
      apply mul_right_cancel₀ hlam_ne
      rw [hscale, hscale_rhs]
      linarith
  rw [hmul_iff]
  constructor
  · intro h
    calc
      a * (x - b) = a * (σ / a * -Real.log (x / (1 - x))) := by
        congr 1
        linarith
      _ = -σ * Real.log (x / (1 - x)) := by
        field_simp [ha_ne]
  · intro h
    calc
      x = b + (a * (x - b)) / a := by
        field_simp [ha_ne]
        ring
      _ = b + (-σ * Real.log (x / (1 - x))) / a := by rw [h]
      _ = b + σ / a * -Real.log (x / (1 - x)) := by ring

/-- Normalized ($\alpha + \beta = 1$) perturbed equilibrium cost-gap characterization matching
$\frac{N \sigma}{a} \log\left(\frac{x}{1 - x}\right) = c_2(1 - x) - c_1(x)$. -/
theorem isEwaPerturbedEquilibrium_iff_cost_diff_of_add_eq_one {N α β lam σ x : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1) (hlam : 0 < lam)
    (hx : x ∈ Ioo 0 1) :
    let a := (α + β) * N * lam
    let b := β / (α + β)
    ewaMap a b σ x = x ↔
      (N * σ / a) * Real.log (x / (1 - x)) = ewaCostSecond N β x - ewaCostFirst N α x := by
  have h := isEwaPerturbedEquilibrium_iff_cost_diff (σ := σ) hN hα hβ hlam hx
  simpa [hsum] using h

/-- When $\sigma = 0$ and $a > 0$, $b \in (0, 1)$, an interior point $x \in (0, 1)$ is a perturbed
equilibrium if and only if it equals the Nash equilibrium $b$
(Section 3.3, `sigma-jet-arxiv.tex:330-339`). -/
theorem isEwaPerturbedEquilibrium_sigma_zero_iff {a b x : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) :
    IsEwaPerturbedEquilibrium a b 0 x ↔ x = b := by
  rw [isEwaPerturbedEquilibrium_iff]
  constructor
  · rintro ⟨_, hfix⟩
    rw [isEwaPerturbedEquilibrium_iff_eq_add_log ha hx] at hfix
    simpa using hfix
  · rintro rfl
    refine ⟨Ioo_subset_Icc_self hb, ?_⟩
    rw [isEwaPerturbedEquilibrium_iff_eq_add_log ha hb]
    simp

/-- When $\sigma = 0$, $a > 0$, and $b \in (0, 1)$, the perturbed equilibria in $[0, 1]$ are $0$,
$1$, and the Nash equilibrium $b$ (Section 4.1, `sigma-jet-arxiv.tex:516`). -/
theorem isEwaPerturbedEquilibrium_sigma_zero_iff_eq {a b x : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) :
    IsEwaPerturbedEquilibrium a b 0 x ↔ x = 0 ∨ x = 1 ∨ x = b := by
  rw [isEwaPerturbedEquilibrium_iff]
  constructor
  · rintro ⟨hx, hfix⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr
          ((isEwaPerturbedEquilibrium_sigma_zero_iff ha hb ⟨hx0, hx1⟩).mp ⟨hx, hfix⟩))
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨le_rfl, zero_le_one⟩, ewaMap_zero zero_lt_one⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, ewaMap_one zero_lt_one⟩
    · exact ⟨Ioo_subset_Icc_self hb,
        ((isEwaPerturbedEquilibrium_iff_eq_add_log ha hb).mpr (by simp))⟩

end PerturbedEquilibrium

end Papers.arxiv_2201_10992
