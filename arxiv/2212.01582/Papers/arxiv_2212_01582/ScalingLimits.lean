module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tiskin, "The Chv\'atal-Sankoff
   problem: Understanding random string comparison through stochastic processes",
   arXiv:2212.01582, https://arxiv.org/abs/2212.01582. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01582.ModelCS
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaling Limits, Rarefaction Waves, Network Flux, and Model CS Limit

Formalizes Section 6 of Alexander Tiskin's *The Chvátal–Sankoff problem: Understanding random
string comparison through stochastic processes* (`arXiv:2212.01582`, lines 717–879) under standard
Lean axioms:

- **Scalar conservation laws & rarefaction waves**: strictly concave smooth flux functions on
  `[0, 1]` with `f(0) = f(1) = 0`, peak density $\tilde{y}$ and peak flux $\tilde{f}$, inverse
  derivative $g = (f')^{-1}$, step-initial rarefaction wave $y(t, x)$ satisfying linear scaling,
  bounds in $[0, 1]$, the classical PDE $\partial_t y + \partial_x f(y) = 0$ inside the
  rarefaction fan, the transported mass integral $\int_0^{+\infty} y(1, x)\,dx = f(\tilde{y})$, and
  instantiation on the TASEP / Burgers flux $f(y) = y(1 - y)$.
- **Network model flux Eq. (1) (`eq-flux`) & Erratum #1**: exact probability identities for the
  cell flux $f^X$ and flux complement $\bar{f}^X$ on any probability space, together with the
  correction of the site-probability sum on line 855 ($u + \bar{u} = 1$, average $1 / 2$).
- **Model `CS` main-diagonal scaling limit**: exact expectation
  $\mathbb{E}[\text{particles at } s \ge 0] = n - \mathbb{E}[\mathrm{LCS}(a_{<n}, b_{<n})]$ and
  equivalence of the main-diagonal scaling limit $1 - \lim_{n \to \infty} n^{-1}
  \mathbb{E}[\text{particles at } s \ge 0]$ with the Chvátal–Sankoff constant $\gamma$.

## Formalization Notes

- **`cs-problem_jms.tex:855`**: Line 855 asserts
  $y = u + \bar{u} = \zhv{1:} + \zhv{:1} = \zhv{1:} + \zhv{0:} = \zhv{:0} + \zhv{:1} = \frac{1}{2}$,
  whereas the three sums of a particle probability and a complementary hole probability all equal
  $u + \bar{u} = 1$; the site density average across horizontal and vertical sites is
  $(u + \bar{u}) / 2 = \frac{1}{2}$ (`erratum_line855_sum_eq_one`, `peakDensity_half_avg_eq_half`).
-/

public section

namespace Papers.arxiv_2212_01582

open MeasureTheory

/-! ### Section 6.1: Scalar conservation laws, rarefaction waves, and transported mass -/

/-- Step initial density profile $y(0, x)$: `1` for $x < 0$ and `0` for $x \ge 0$. -/
noncomputable def stepInitDensity (x : ℝ) : ℝ := if x < 0 then 1 else 0

lemma stepInitDensity_def (x : ℝ) :
    stepInitDensity x = if x < 0 then 1 else 0 := by rfl

@[simp, grind =] lemma stepInitDensity_apply (x : ℝ) :
    stepInitDensity x = if x < 0 then 1 else 0 := by rfl

lemma stepInitDensity_of_neg {x : ℝ} (hx : x < 0) : stepInitDensity x = 1 := by
  simp [stepInitDensity, hx]

lemma stepInitDensity_of_nonneg {x : ℝ} (hx : 0 ≤ x) : stepInitDensity x = 0 := by
  simp [stepInitDensity, not_lt.mpr hx]

lemma stepInitDensity_mem_Icc (x : ℝ) : stepInitDensity x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x < 0 <;> simp [stepInitDensity, hx]

/-- Flux complement function $\bar{f}(y) = 1 - f(y)$. -/
def fluxComplement (f : ℝ → ℝ) (y : ℝ) : ℝ := probCompl (f y)

lemma fluxComplement_def (f : ℝ → ℝ) (y : ℝ) :
    fluxComplement f y = probCompl (f y) := by rfl

@[simp, grind =] lemma fluxComplement_apply (f : ℝ → ℝ) (y : ℝ) :
    fluxComplement f y = probCompl (f y) := by rfl

/-- Functional inverse $g = (f')^{-1}$ on $[0, 1]$, defined via `Function.invFunOn`. -/
noncomputable def fluxDerivInv (f' : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFunOn f' (Set.Icc (0 : ℝ) 1)

lemma fluxDerivInv_def (f' : ℝ → ℝ) :
    fluxDerivInv f' = Function.invFunOn f' (Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =] lemma fluxDerivInv_apply (f' : ℝ → ℝ) (s : ℝ) :
    fluxDerivInv f' s = Function.invFunOn f' (Set.Icc (0 : ℝ) 1) s := by rfl

/-- Peak density $\tilde{y} = (f')^{-1}(0)$ maximizing the concave flux on $[0, 1]$. -/
noncomputable def peakDensity (f' : ℝ → ℝ) : ℝ := fluxDerivInv f' 0

lemma peakDensity_def (f' : ℝ → ℝ) : peakDensity f' = fluxDerivInv f' 0 := by rfl

/-- Peak flux $\tilde{f} = f(\tilde{y})$. -/
noncomputable def peakFlux (f f' : ℝ → ℝ) : ℝ := f (peakDensity f')

lemma peakFlux_def (f f' : ℝ → ℝ) : peakFlux f f' = f (peakDensity f') := by rfl

/-- Peak flux complement $\bar{\tilde{f}} = 1 - \tilde{f}$. -/
noncomputable def peakFluxComplement (f f' : ℝ → ℝ) : ℝ := fluxComplement f (peakDensity f')

lemma peakFluxComplement_def (f f' : ℝ → ℝ) :
    peakFluxComplement f f' = fluxComplement f (peakDensity f') := by rfl

/-- Rarefaction wave solution $y(t, x)$ for the Riemann step initial problem with flux derivative
endpoints `d0 = f'(0)`, `d1 = f'(1)`, and inverse derivative `g = (f')⁻¹`. -/
noncomputable def rarefactionWave (g : ℝ → ℝ) (d0 d1 t x : ℝ) : ℝ :=
  if x < d1 * t then 1
  else if x ≤ d0 * t then g (x / t)
  else 0

lemma rarefactionWave_def (g : ℝ → ℝ) (d0 d1 t x : ℝ) :
    rarefactionWave g d0 d1 t x =
      if x < d1 * t then 1
      else if x ≤ d0 * t then g (x / t)
      else 0 := by rfl

@[simp, grind =] lemma rarefactionWave_apply (g : ℝ → ℝ) (d0 d1 t x : ℝ) :
    rarefactionWave g d0 d1 t x =
      if x < d1 * t then 1
      else if x ≤ d0 * t then g (x / t)
      else 0 := by rfl

/-- Linear time scaling of the rarefaction wave: $y(t, t x) = y(1, x)$ for all $t > 0$. -/
theorem rarefactionWave_scale (g : ℝ → ℝ) (d0 d1 : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    rarefactionWave g d0 d1 t (t * x) = rarefactionWave g d0 d1 1 x := by
  have h1 : t * x < d1 * t ↔ x < d1 * 1 := by
    rw [mul_one, mul_comm d1 t]; exact mul_lt_mul_iff_right₀ ht
  have h2 : t * x ≤ d0 * t ↔ x ≤ d0 * 1 := by
    rw [mul_one, mul_comm d0 t]; exact mul_le_mul_iff_right₀ ht
  simp only [rarefactionWave_apply, h1, h2, mul_div_cancel_left₀ x ht.ne', div_one]

/-- Away from the initial shock $x = 0$, the rarefaction wave at $t = 0$ coincides with the step
initial density `stepInitDensity`. -/
theorem rarefactionWave_zero_of_ne (g : ℝ → ℝ) (d0 d1 : ℝ) {x : ℝ} (hx : x ≠ 0) :
    rarefactionWave g d0 d1 0 x = stepInitDensity x := by
  by_cases hlt : x < 0
  · rw [stepInitDensity_of_neg hlt]; simp [rarefactionWave_apply, hlt]
  · have hgt : 0 < x := lt_of_le_of_ne (not_lt.mp hlt) hx.symm
    rw [stepInitDensity_of_nonneg hgt.le]
    simp [rarefactionWave_apply, not_lt.mpr hgt.le, not_le.mpr hgt]

/-- A differentiable flux on $[0, 1]$ is continuous on $[0, 1]$. -/
lemma flux_continuousOn {f f' : ℝ → ℝ}
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y) :
    ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
  fun y hy ↦ (hf' y hy).continuousAt.continuousWithinAt

/-- A twice-differentiable flux has continuous first derivative on $[0, 1]$. -/
lemma fluxDeriv_continuousOn {f' f'' : ℝ → ℝ}
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y) :
    ContinuousOn f' (Set.Icc (0 : ℝ) 1) :=
  fun y hy ↦ (hf'' y hy).continuousAt.continuousWithinAt

/-- Negative second derivative on $[0, 1]$ implies `f'` is strictly antitone on $[0, 1]$. -/
theorem fluxDeriv_strictAntiOn {f' f'' : ℝ → ℝ}
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    StrictAntiOn f' (Set.Icc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (fluxDeriv_continuousOn hf'') ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := interior_subset hy
  rw [(hf'' y hyIcc).deriv]
  exact hf''_neg y hyIcc

/-- Negative second derivative on $[0, 1]$ implies `f` is strictly concave on $[0, 1]$. -/
theorem flux_strictConcaveOn {f f' f'' : ℝ → ℝ}
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) (flux_continuousOn hf') ?_
  have hanti : StrictAntiOn f' (Set.Icc (0 : ℝ) 1) := fluxDeriv_strictAntiOn hf'' hf''_neg
  intro x hx y hy hxy
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := interior_subset hy
  rw [(hf' x hxIcc).deriv, (hf' y hyIcc).deriv]
  exact hanti hxIcc hyIcc hxy

private lemma exists_mem_Ioo_deriv_eq_zero {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y) :
    ∃ y ∈ Set.Ioo (0 : ℝ) 1, f' y = 0 :=
  exists_hasDerivAt_eq_zero (a := (0 : ℝ)) (b := 1) zero_lt_one (flux_continuousOn hf')
    (by rw [hf0, hf1]) (fun y hy ↦ hf' y (Set.Ioo_subset_Icc_self hy))

/-- Existence and uniqueness of a critical point $y \in [0, 1]$ with $f'(y) = 0$. -/
theorem existsUnique_peakDensity {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    ∃! y ∈ Set.Icc (0 : ℝ) 1, f' y = 0 := by
  obtain ⟨y₀, hy₀, hdy₀⟩ := exists_mem_Ioo_deriv_eq_zero hf0 hf1 hf'
  have hanti : StrictAntiOn f' (Set.Icc (0 : ℝ) 1) := fluxDeriv_strictAntiOn hf'' hf''_neg
  refine ⟨y₀, ⟨Set.Ioo_subset_Icc_self hy₀, hdy₀⟩, ?_⟩
  rintro y ⟨hy, hdy⟩
  exact hanti.injOn hy (Set.Ioo_subset_Icc_self hy₀) (hdy.trans hdy₀.symm)

/-- The peak density $\tilde{y} = (f')^{-1}(0)$ lies in $(0, 1)$. -/
theorem peakDensity_mem_Ioo {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    peakDensity f' ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨y₀, hy₀, hdy₀⟩ := exists_mem_Ioo_deriv_eq_zero hf0 hf1 hf'
  have hy₀Icc : y₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy₀
  have hex : ∃ y ∈ Set.Icc (0 : ℝ) 1, f' y = 0 := ⟨y₀, hy₀Icc, hdy₀⟩
  have hmem : peakDensity f' ∈ Set.Icc (0 : ℝ) 1 := Function.invFunOn_mem hex
  have heq : f' (peakDensity f') = 0 := Function.invFunOn_eq hex
  have hanti : StrictAntiOn f' (Set.Icc (0 : ℝ) 1) := fluxDeriv_strictAntiOn hf'' hf''_neg
  have huniq : peakDensity f' = y₀ := hanti.injOn hmem hy₀Icc (heq.trans hdy₀.symm)
  rwa [huniq]

/-- The peak density $\tilde{y} = (f')^{-1}(0)$ lies in $[0, 1]$. -/
theorem peakDensity_mem_Icc {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    peakDensity f' ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (peakDensity_mem_Ioo hf0 hf1 hf' hf'' hf''_neg)

/-- The flux derivative vanishes at the peak density: $f'(\tilde{y}) = 0$. -/
theorem fluxDeriv_peakDensity {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y) :
    f' (peakDensity f') = 0 := by
  obtain ⟨y₀, hy₀, hdy₀⟩ := exists_mem_Ioo_deriv_eq_zero hf0 hf1 hf'
  exact Function.invFunOn_eq ⟨y₀, Set.Ioo_subset_Icc_self hy₀, hdy₀⟩

/-- Any $y \in [0, 1]$ with $f'(y) = 0$ equals `peakDensity f'`. -/
theorem eq_peakDensity_of_deriv_eq_zero {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (hfy : f' y = 0) :
    y = peakDensity f' := by
  have hanti : StrictAntiOn f' (Set.Icc (0 : ℝ) 1) := fluxDeriv_strictAntiOn hf'' hf''_neg
  have hp_mem := peakDensity_mem_Icc hf0 hf1 hf' hf'' hf''_neg
  have hp_zero := fluxDeriv_peakDensity hf0 hf1 hf'
  exact hanti.injOn hy hp_mem (hfy.trans hp_zero.symm)

theorem fluxDeriv_one_lt_zero {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    f' 1 < 0 := by
  have hp := peakDensity_mem_Ioo hf0 hf1 hf' hf'' hf''_neg
  have hanti := fluxDeriv_strictAntiOn hf'' hf''_neg
  calc
    f' 1 < f' (peakDensity f') := hanti (Set.Ioo_subset_Icc_self hp) ⟨zero_le_one, le_rfl⟩ hp.2
    _ = 0 := fluxDeriv_peakDensity hf0 hf1 hf'

theorem zero_lt_fluxDeriv_zero {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    0 < f' 0 := by
  have hp := peakDensity_mem_Ioo hf0 hf1 hf' hf'' hf''_neg
  have hanti := fluxDeriv_strictAntiOn hf'' hf''_neg
  calc
    (0 : ℝ) = f' (peakDensity f') := (fluxDeriv_peakDensity hf0 hf1 hf').symm
    _ < f' 0 := hanti ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hp) hp.1

/-- Strict maximality of `peakFlux` on $[0, 1]$: $f(y) < f(\tilde{y})$ for all $y \in [0, 1]$ with
$y \ne \tilde{y}$. -/
theorem flux_lt_peakFlux_of_ne {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (hne : y ≠ peakDensity f') :
    f y < peakFlux f f' := by
  have hp := peakDensity_mem_Icc hf0 hf1 hf' hf'' hf''_neg
  have hp0 := fluxDeriv_peakDensity hf0 hf1 hf'
  have hanti := fluxDeriv_strictAntiOn hf'' hf''_neg
  have hcont := flux_continuousOn hf'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Set.Icc y (peakDensity f') ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc hy.1 hp.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt (hcont.mono hsub)
      (fun z hz ↦ hf' z (hsub (Set.Ioo_subset_Icc_self hz)))
    have hfc : 0 < f' c := by
      rw [← hp0]; exact hanti (hsub (Set.Ioo_subset_Icc_self hc)) hp hc.2
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
    linarith [mul_pos hfc (sub_pos.mpr hlt), show f (peakDensity f') = peakFlux f f' from rfl]
  · have hsub : Set.Icc (peakDensity f') y ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc hp.1 hy.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt (hcont.mono hsub)
      (fun z hz ↦ hf' z (hsub (Set.Ioo_subset_Icc_self hz)))
    have hfc : f' c < 0 := by
      rw [← hp0]; exact hanti hp (hsub (Set.Ioo_subset_Icc_self hc)) hc.1
    rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hslope
    linarith [mul_neg_of_neg_of_pos hfc (sub_pos.mpr hgt),
      show f (peakDensity f') = peakFlux f f' from rfl]

/-- Peak flux is globally maximal on $[0, 1]$: $f(y) \le \tilde{f}$ for all $y \in [0, 1]$. -/
theorem flux_le_peakFlux {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    f y ≤ peakFlux f f' := by
  by_cases h : y = peakDensity f'
  · rw [h]; rfl
  · exact (flux_lt_peakFlux_of_ne hf0 hf1 hf' hf'' hf''_neg hy h).le

/-- Peak flux is strictly positive: $0 < \tilde{f}$. -/
theorem zero_lt_peakFlux {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    0 < peakFlux f f' := by
  have hp := peakDensity_mem_Ioo hf0 hf1 hf' hf'' hf''_neg
  simpa [hf0] using flux_lt_peakFlux_of_ne hf0 hf1 hf' hf'' hf''_neg
    ⟨le_rfl, zero_le_one⟩ hp.1.ne

lemma fluxDerivInv_mem_Icc {f' f'' : ℝ → ℝ}
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    {s : ℝ} (hs : s ∈ Set.Icc (f' 1) (f' 0)) :
    fluxDerivInv f' s ∈ Set.Icc (0 : ℝ) 1 := by
  have him : s ∈ f' '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc' zero_le_one (fluxDeriv_continuousOn hf'') hs
  exact Function.invFunOn_mem him

lemma fluxDeriv_fluxDerivInv {f' f'' : ℝ → ℝ}
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    {s : ℝ} (hs : s ∈ Set.Icc (f' 1) (f' 0)) :
    f' (fluxDerivInv f' s) = s := by
  have him : s ∈ f' '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc' zero_le_one (fluxDeriv_continuousOn hf'') hs
  exact Function.invFunOn_eq him

lemma fluxDerivInv_fluxDeriv {f' f'' : ℝ → ℝ}
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    fluxDerivInv f' (f' y) = y := by
  have hanti := fluxDeriv_strictAntiOn hf'' hf''_neg
  exact hanti.injOn (Function.invFunOn_apply_mem hy) hy (Function.invFunOn_apply_eq hy)

lemma fluxDerivInv_deriv_zero {f' f'' : ℝ → ℝ}
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    fluxDerivInv f' (f' 0) = 0 :=
  fluxDerivInv_fluxDeriv hf'' hf''_neg ⟨le_rfl, zero_le_one⟩

lemma fluxDerivInv_deriv_one {f' f'' : ℝ → ℝ}
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    fluxDerivInv f' (f' 1) = 1 :=
  fluxDerivInv_fluxDeriv hf'' hf''_neg ⟨zero_le_one, le_rfl⟩

theorem fluxDerivInv_strictAntiOn {f' f'' : ℝ → ℝ}
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    StrictAntiOn (fluxDerivInv f') (Set.Icc (f' 1) (f' 0)) := by
  have hanti := fluxDeriv_strictAntiOn hf'' hf''_neg
  intro s₁ hs₁ s₂ hs₂ hlt
  by_contra hge
  have hle : fluxDerivInv f' s₁ ≤ fluxDerivInv f' s₂ := le_of_not_gt hge
  have hm₁ := fluxDerivInv_mem_Icc hf'' hs₁
  have hm₂ := fluxDerivInv_mem_Icc hf'' hs₂
  have hcmp : f' (fluxDerivInv f' s₂) ≤ f' (fluxDerivInv f' s₁) := hanti.antitoneOn hm₁ hm₂ hle
  rw [fluxDeriv_fluxDerivInv hf'' hs₁, fluxDeriv_fluxDerivInv hf'' hs₂] at hcmp
  linarith

theorem fluxDerivInv_continuousOn {f' f'' : ℝ → ℝ}
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    ContinuousOn (fluxDerivInv f') (Set.Icc (f' 1) (f' 0)) := by
  have hanti := fluxDeriv_strictAntiOn hf'' hf''_neg
  let e : Set.Icc (0 : ℝ) 1 ≃ Set.Icc (f' 1) (f' 0) :=
    { toFun := fun y ↦ ⟨f' y.1,
        hanti.antitoneOn y.2 ⟨zero_le_one, le_rfl⟩ y.2.2,
        hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ y.2 y.2.1⟩
      invFun := fun s ↦ ⟨fluxDerivInv f' s.1, fluxDerivInv_mem_Icc hf'' s.2⟩
      left_inv := fun y ↦ Subtype.ext (fluxDerivInv_fluxDeriv hf'' hf''_neg y.2)
      right_inv := fun s ↦ Subtype.ext (fluxDeriv_fluxDerivInv hf'' s.2) }
  have hcont_e : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.mp (fluxDeriv_continuousOn hf'')).subtype_mk _
  have hcont_symm : Continuous e.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 hcont_e
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hcont_symm)

theorem hasDerivAt_fluxDerivInv {f' f'' : ℝ → ℝ}
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0)
    {s : ℝ} (hs : s ∈ Set.Ioo (f' 1) (f' 0)) :
    HasDerivAt (fluxDerivInv f') (f'' (fluxDerivInv f' s))⁻¹ s := by
  have hsIcc : s ∈ Set.Icc (f' 1) (f' 0) := Set.Ioo_subset_Icc_self hs
  have hcontAt : ContinuousAt (fluxDerivInv f') s :=
    (fluxDerivInv_continuousOn hf'' hf''_neg).continuousAt (Icc_mem_nhds hs.1 hs.2)
  have hmem : fluxDerivInv f' s ∈ Set.Icc (0 : ℝ) 1 := fluxDerivInv_mem_Icc hf'' hsIcc
  have hfg : ∀ᶠ y in nhds s, f' (fluxDerivInv f' y) = y := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    exact fluxDeriv_fluxDerivInv hf'' (Set.Ioo_subset_Icc_self hy)
  exact HasDerivAt.of_local_left_inverse hcontAt (hf'' _ hmem) (hf''_neg _ hmem).ne hfg

/-- For all $t > 0$ and $x \in \mathbb{R}$, the rarefaction wave takes values in $[0, 1]$. -/
theorem rarefactionWave_mem_Icc {f' f'' : ℝ → ℝ}
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    rarefactionWave (fluxDerivInv f') (f' 0) (f' 1) t x ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [rarefactionWave_apply]
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · have hle1 : f' 1 ≤ x / t := by
      have : f' 1 * t ≤ x := le_of_not_gt h1
      exact (le_div_iff₀ ht).mpr this
    have hle0 : x / t ≤ f' 0 := (div_le_iff₀ ht).mpr h2
    exact fluxDerivInv_mem_Icc hf'' ⟨hle1, hle0⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Inside the closed rarefaction fan $d_1 t \le x \le d_0 t$, the rarefaction wave equals
`g (x / t)`. -/
theorem rarefactionWave_eq_of_mem_Icc (g : ℝ → ℝ) {d0 d1 t x : ℝ}
    (hx1 : d1 * t ≤ x) (hx0 : x ≤ d0 * t) :
    rarefactionWave g d0 d1 t x = g (x / t) := by
  simp [rarefactionWave_apply, not_lt.mpr hx1, hx0]

/-- At $x = 0$ and $t > 0$, the rarefaction wave equals the peak density $\tilde{y}$. -/
theorem rarefactionWave_zero_eval {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0)
    {t : ℝ} (ht : 0 < t) :
    rarefactionWave (fluxDerivInv f') (f' 0) (f' 1) t 0 = peakDensity f' := by
  have hd1 : f' 1 < 0 := fluxDeriv_one_lt_zero hf0 hf1 hf' hf'' hf''_neg
  have hd0 : 0 < f' 0 := zero_lt_fluxDeriv_zero hf0 hf1 hf' hf'' hf''_neg
  have h1 : ¬ (0 : ℝ) < f' 1 * t := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hd1.le ht.le)
  have h2 : (0 : ℝ) ≤ f' 0 * t := mul_nonneg hd0.le ht.le
  simp [rarefactionWave_apply, h1, h2, zero_div, peakDensity_def]

/-- Inside the open rarefaction fan $f'(1) t < x < f'(0) t$ ($t > 0$), $y(t, x)$ satisfies the
classical scalar conservation law $\partial_t y + \partial_x f(y) = 0$. -/
theorem rarefactionWave_pde {f f' f'' : ℝ → ℝ}
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0)
    {t x : ℝ} (ht : 0 < t) (hx1 : f' 1 * t < x) (hx0 : x < f' 0 * t) :
    ∃ dt_y dx_fy : ℝ,
      HasDerivAt (fun τ ↦ rarefactionWave (fluxDerivInv f') (f' 0) (f' 1) τ x) dt_y t ∧
      HasDerivAt (fun ξ ↦ f (rarefactionWave (fluxDerivInv f') (f' 0) (f' 1) t ξ)) dx_fy x ∧
      dt_y + dx_fy = 0 := by
  set g := fluxDerivInv f'
  have hsIoo : x / t ∈ Set.Ioo (f' 1) (f' 0) :=
    ⟨(lt_div_iff₀ ht).mpr hx1, (div_lt_iff₀ ht).mpr hx0⟩
  have hsIcc : x / t ∈ Set.Icc (f' 1) (f' 0) := Set.Ioo_subset_Icc_self hsIoo
  have hg_mem : g (x / t) ∈ Set.Icc (0 : ℝ) 1 := fluxDerivInv_mem_Icc hf'' hsIcc
  have hg_deriv : HasDerivAt g (f'' (g (x / t)))⁻¹ (x / t) :=
    hasDerivAt_fluxDerivInv hf'' hf''_neg hsIoo
  have hfg_eq : f' (g (x / t)) = x / t := fluxDeriv_fluxDerivInv hf'' hsIcc
  have ht_ev : (fun τ ↦ rarefactionWave g (f' 0) (f' 1) τ x) =ᶠ[nhds t]
      (fun τ ↦ g (x / τ)) := by
    have hopen : IsOpen {τ : ℝ | 0 < τ ∧ f' 1 * τ < x ∧ x < f' 0 * τ} :=
      (isOpen_lt continuous_const continuous_id).inter
        ((isOpen_lt (continuous_const.mul continuous_id) continuous_const).inter
          (isOpen_lt continuous_const (continuous_const.mul continuous_id)))
    filter_upwards [hopen.mem_nhds ⟨ht, hx1, hx0⟩] with τ hτ
    simp only [rarefactionWave_apply, not_lt.mpr hτ.2.1.le, hτ.2.2.le, ↓reduceIte]
  have hx_ev : (fun ξ ↦ f (rarefactionWave g (f' 0) (f' 1) t ξ)) =ᶠ[nhds x]
      (fun ξ ↦ f (g (ξ / t))) := by
    filter_upwards [Ioo_mem_nhds hx1 hx0] with ξ hξ
    simp only [rarefactionWave_apply, not_lt.mpr hξ.1.le, hξ.2.le, ↓reduceIte]
  have hdiv_t : HasDerivAt (fun τ : ℝ ↦ x / τ) (x * -(t ^ 2)⁻¹) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv ht.ne').const_mul x
  have hdt : HasDerivAt (fun τ ↦ g (x / τ)) ((f'' (g (x / t)))⁻¹ * (x * -(t ^ 2)⁻¹)) t :=
    hg_deriv.comp t hdiv_t
  have hdiv_x : HasDerivAt (fun ξ : ℝ ↦ ξ / t) t⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const t⁻¹
  have hdx_g : HasDerivAt (fun ξ ↦ g (ξ / t)) ((f'' (g (x / t)))⁻¹ * t⁻¹) x :=
    hg_deriv.comp x hdiv_x
  have hdx : HasDerivAt (fun ξ ↦ f (g (ξ / t)))
      (f' (g (x / t)) * ((f'' (g (x / t)))⁻¹ * t⁻¹)) x :=
    (hf' (g (x / t)) hg_mem).comp x hdx_g
  refine ⟨(f'' (g (x / t)))⁻¹ * (x * -(t ^ 2)⁻¹),
    f' (g (x / t)) * ((f'' (g (x / t)))⁻¹ * t⁻¹),
    hdt.congr_of_eventuallyEq ht_ev, hdx.congr_of_eventuallyEq hx_ev, ?_⟩
  rw [hfg_eq]
  have hf''ne : f'' (g (x / t)) ≠ 0 := (hf''_neg (g (x / t)) hg_mem).ne
  have htne : t ≠ 0 := ht.ne'
  field_simp [hf''ne, htne]
  ring

/-- `deriv`-based formulation of the conservation law $\partial_t y + \partial_x f(y) = 0$ inside
the open rarefaction fan. -/
theorem rarefactionWave_deriv_pde {f f' f'' : ℝ → ℝ}
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0)
    {t x : ℝ} (ht : 0 < t) (hx1 : f' 1 * t < x) (hx0 : x < f' 0 * t) :
    deriv (fun τ ↦ rarefactionWave (fluxDerivInv f') (f' 0) (f' 1) τ x) t +
      deriv (fun ξ ↦ f (rarefactionWave (fluxDerivInv f') (f' 0) (f' 1) t ξ)) x = 0 := by
  obtain ⟨dt_y, dx_fy, hdt, hdx, hsum⟩ :=
    rarefactionWave_pde hf' hf'' hf''_neg ht hx1 hx0
  rw [hdt.deriv, hdx.deriv, hsum]

/-- First equality of the transported mass integral (`cs-problem_jms.tex:804–805`):
$\int_0^{+\infty} y(1, x)\,dx = \int_0^{f'(0)} (f')^{-1}(x)\,dx$. -/
theorem setIntegral_Ioi_rarefactionWave_eq_intervalIntegral {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    ∫ x in Set.Ioi (0 : ℝ), rarefactionWave (fluxDerivInv f') (f' 0) (f' 1) 1 x =
      ∫ x in (0 : ℝ)..(f' 0), fluxDerivInv f' x := by
  have hd1 : f' 1 < 0 := fluxDeriv_one_lt_zero hf0 hf1 hf' hf'' hf''_neg
  have hd0 : 0 < f' 0 := zero_lt_fluxDeriv_zero hf0 hf1 hf' hf'' hf''_neg
  have heq : Set.EqOn (rarefactionWave (fluxDerivInv f') (f' 0) (f' 1) 1)
      ((Set.Ioc 0 (f' 0)).indicator (fluxDerivInv f')) (Set.Ioi 0) := by
    intro x hx
    have hxpos : 0 < x := hx
    have hnot1 : ¬ x < f' 1 := not_lt.mpr (by linarith)
    by_cases hx0 : x ≤ f' 0
    · have hmem : x ∈ Set.Ioc 0 (f' 0) := ⟨hxpos, hx0⟩
      rw [rarefactionWave_apply, Set.indicator_of_mem hmem]
      simp [hnot1, hx0]
    · have hxnot : x ∉ Set.Ioc 0 (f' 0) := fun h ↦ hx0 h.2
      rw [rarefactionWave_apply, Set.indicator_of_notMem hxnot]
      simp [hnot1, hx0]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, intervalIntegral.integral_of_le hd0.le]

/-- Transported mass integral identity (`cs-problem_jms.tex:805–807`):
$\int_0^{f'(0)} (f')^{-1}(x)\,dx = f(\tilde{y}) = \tilde{f}$. -/
theorem intervalIntegral_fluxDerivInv_eq_peakFlux {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    ∫ x in (0 : ℝ)..(f' 0), fluxDerivInv f' x = peakFlux f f' := by
  set g := fluxDerivInv f'
  set yPeak := peakDensity f'
  have hpIoo : yPeak ∈ Set.Ioo (0 : ℝ) 1 := peakDensity_mem_Ioo hf0 hf1 hf' hf'' hf''_neg
  have hp0 : f' yPeak = 0 := fluxDeriv_peakDensity hf0 hf1 hf'
  have hd1 : f' 1 < 0 := fluxDeriv_one_lt_zero hf0 hf1 hf' hf'' hf''_neg
  have hd0 : 0 < f' 0 := zero_lt_fluxDeriv_zero hf0 hf1 hf' hf'' hf''_neg
  have hanti : StrictAntiOn f' (Set.Icc (0 : ℝ) 1) := fluxDeriv_strictAntiOn hf'' hf''_neg
  have hg_cont : ContinuousOn g (Set.Icc (f' 1) (f' 0)) :=
    fluxDerivInv_continuousOn hf'' hf''_neg
  have hg_int : IntervalIntegrable g volume 0 (f' 0) :=
    (hg_cont.mono (Set.uIcc_of_le hd0.le ▸ Set.Icc_subset_Icc hd1.le le_rfl)).intervalIntegrable
  let G : ℝ → ℝ := fun y ↦ ∫ x in (0 : ℝ)..(f' y), g x
  let H : ℝ → ℝ := fun y ↦ G y - (y * f' y - f y)
  have hsubIcc : Set.Icc 0 yPeak ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc le_rfl hpIoo.2.le
  have hG_cont : ContinuousOn G (Set.Icc 0 yPeak) := by
    have hprim : ContinuousOn (fun u ↦ ∫ x in (0 : ℝ)..u, g x) (Set.uIcc (0 : ℝ) (f' 0)) :=
      intervalIntegral.continuousOn_primitive_interval' hg_int Set.left_mem_uIcc
    refine hprim.comp ((fluxDeriv_continuousOn hf'').mono hsubIcc) ?_
    intro y hy
    rw [Set.uIcc_of_le hd0.le]
    refine ⟨?_, ?_⟩
    · rw [← hp0]; exact hanti.antitoneOn (hsubIcc hy) (Set.Ioo_subset_Icc_self hpIoo) hy.2
    · exact hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ (hsubIcc hy) hy.1
  have hF_cont : ContinuousOn (fun y ↦ y * f' y - f y) (Set.Icc 0 yPeak) :=
    (continuousOn_id.mul ((fluxDeriv_continuousOn hf'').mono hsubIcc)).sub
      ((flux_continuousOn hf').mono hsubIcc)
  have hH_cont : ContinuousOn H (Set.Icc 0 yPeak) := hG_cont.sub hF_cont
  have hH_deriv : ∀ y ∈ Set.Ioo 0 yPeak, HasDerivAt H 0 y := by
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := hsubIcc (Set.Ioo_subset_Icc_self hy)
    have hfy_gt : 0 < f' y := by
      rw [← hp0]; exact hanti hyIcc (Set.Ioo_subset_Icc_self hpIoo) hy.2
    have hfy_lt : f' y < f' 0 := hanti ⟨le_rfl, zero_le_one⟩ hyIcc hy.1
    have hfy_Ioo : f' y ∈ Set.Ioo (f' 1) (f' 0) := ⟨hd1.trans hfy_gt, hfy_lt⟩
    have hg_contAt : ContinuousAt g (f' y) :=
      hg_cont.continuousAt (Icc_mem_nhds hfy_Ioo.1 hfy_Ioo.2)
    have hint_y : IntervalIntegrable g volume 0 (f' y) :=
      hg_int.mono_set (Set.uIcc_subset_uIcc_left (by
        rw [Set.uIcc_of_le hd0.le]; exact ⟨hfy_gt.le, hfy_lt.le⟩))
    have hmeas_y : StronglyMeasurableAtFilter g (nhds (f' y)) volume :=
      (hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (f' y) hfy_Ioo
    have hprim_deriv : HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, g x) (g (f' y)) (f' y) :=
      intervalIntegral.integral_hasDerivAt_right hint_y hmeas_y hg_contAt
    have hG_deriv : HasDerivAt G (g (f' y) * f'' y) y := hprim_deriv.comp y (hf'' y hyIcc)
    have hgfy : g (f' y) = y := fluxDerivInv_fluxDeriv hf'' hf''_neg hyIcc
    rw [hgfy] at hG_deriv
    have hF_deriv : HasDerivAt (fun z ↦ z * f' z - f z) (y * f'' y) y := by
      have hmul : HasDerivAt (fun z ↦ z * f' z - f z) (1 * f' y + y * f'' y - f' y) y :=
        ((hasDerivAt_id y).mul (hf'' y hyIcc)).sub (hf' y hyIcc)
      convert hmul using 1
      ring
    convert hG_deriv.sub hF_deriv using 1
    ring
  have hint_zero : ∫ y in (0 : ℝ)..yPeak, (0 : ℝ) = H yPeak - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpIoo.1.le hH_cont hH_deriv
      intervalIntegrable_const
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at hint_zero
  have hHy : H yPeak = peakFlux f f' := by
    simp [H, G, hp0, intervalIntegral.integral_same, peakFlux_def, yPeak]
  have hH0 : H 0 = ∫ x in (0 : ℝ)..(f' 0), g x := by
    simp [H, G, hf0]
  linarith

/-- Second equality of the transported mass integral (`cs-problem_jms.tex:806–807`):
$\int_0^{\tilde{y}} f'(y)\,dy = f(\tilde{y}) - f(0) = \tilde{f}$. -/
theorem intervalIntegral_fluxDeriv_eq_peakFlux {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    ∫ y in (0 : ℝ)..(peakDensity f'), f' y = peakFlux f f' := by
  have hp := peakDensity_mem_Icc hf0 hf1 hf' hf'' hf''_neg
  have hsub : Set.uIcc (0 : ℝ) (peakDensity f') ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hp.1]; exact Set.Icc_subset_Icc le_rfl hp.2
  have hint : IntervalIntegrable f' volume 0 (peakDensity f') :=
    ((fluxDeriv_continuousOn hf'').mono hsub).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ hf' y (hsub hy)) hint,
    hf0, sub_zero, peakFlux_def]

/-- Full transported mass integral (`cs-problem_jms.tex:804–807`): the total fluid mass transported
across the origin by time $t = 1$ equals the peak flux $\tilde{f} = f(\tilde{y})$. -/
theorem setIntegral_Ioi_rarefactionWave_eq_peakFlux {f f' f'' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hf'' : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' y) y)
    (hf''_neg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f'' y < 0) :
    ∫ x in Set.Ioi (0 : ℝ), rarefactionWave (fluxDerivInv f') (f' 0) (f' 1) 1 x =
      peakFlux f f' := by
  rw [setIntegral_Ioi_rarefactionWave_eq_intervalIntegral hf0 hf1 hf' hf'' hf''_neg,
    intervalIntegral_fluxDerivInv_eq_peakFlux hf0 hf1 hf' hf'' hf''_neg]

/-! #### TASEP / Inviscid Burgers Instantiation -/

/-- The TASEP / inviscid Burgers flux function $f(y) = y (1 - y)$. -/
def burgersFlux (y : ℝ) : ℝ := y * (1 - y)

lemma burgersFlux_def (y : ℝ) : burgersFlux y = y * (1 - y) := by rfl

@[simp, grind =] lemma burgersFlux_apply (y : ℝ) : burgersFlux y = y * (1 - y) := by rfl

/-- First derivative $f'(y) = 1 - 2 y$ of the Burgers flux. -/
def burgersFluxDeriv (y : ℝ) : ℝ := 1 - 2 * y

lemma burgersFluxDeriv_def (y : ℝ) : burgersFluxDeriv y = 1 - 2 * y := by rfl

@[simp, grind =] lemma burgersFluxDeriv_apply (y : ℝ) : burgersFluxDeriv y = 1 - 2 * y := by rfl

/-- Second derivative $f''(y) = -2$ of the Burgers flux. -/
def burgersFluxSecondDeriv (_ : ℝ) : ℝ := -2

lemma burgersFluxSecondDeriv_def (y : ℝ) : burgersFluxSecondDeriv y = -2 := by rfl

@[simp, grind =] lemma burgersFluxSecondDeriv_apply (y : ℝ) :
    burgersFluxSecondDeriv y = -2 := by rfl

lemma burgersFlux_zero : burgersFlux 0 = 0 := by simp [burgersFlux]

lemma burgersFlux_one : burgersFlux 1 = 0 := by simp [burgersFlux]

lemma hasDerivAt_burgersFlux (y : ℝ) : HasDerivAt burgersFlux (burgersFluxDeriv y) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ z * (1 - z)) (1 * (1 - y) + y * (-1)) y :=
    (hasDerivAt_id y).mul ((hasDerivAt_id y).const_sub 1)
  have hfun : (fun z : ℝ ↦ z * (1 - z)) = burgersFlux :=
    funext fun z ↦ (burgersFlux_apply z).symm
  rw [hfun] at h1
  convert h1 using 1
  rw [burgersFluxDeriv_apply]
  ring

lemma hasDerivAt_burgersFluxDeriv (y : ℝ) :
    HasDerivAt burgersFluxDeriv (burgersFluxSecondDeriv y) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ 1 - 2 * z) (-2) y := by
    have h0 : HasDerivAt (fun z : ℝ ↦ 1 - 2 * z) (-(2 * 1)) y :=
      ((hasDerivAt_id y).const_mul 2).const_sub 1
    convert h0 using 1
    ring
  have hfun : (fun z : ℝ ↦ 1 - 2 * z) = burgersFluxDeriv :=
    funext fun z ↦ (burgersFluxDeriv_apply z).symm
  rw [hfun] at h1
  simpa [burgersFluxSecondDeriv_apply] using h1

lemma burgersFluxSecondDeriv_neg (y : ℝ) : burgersFluxSecondDeriv y < 0 := by
  norm_num [burgersFluxSecondDeriv]

theorem strictConcaveOn_burgersFlux : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) burgersFlux :=
  flux_strictConcaveOn (fun y _ ↦ hasDerivAt_burgersFlux y)
    (fun y _ ↦ hasDerivAt_burgersFluxDeriv y) (fun y _ ↦ burgersFluxSecondDeriv_neg y)

theorem peakDensity_burgersFlux : peakDensity burgersFluxDeriv = 1 / 2 := by
  symm
  refine eq_peakDensity_of_deriv_eq_zero burgersFlux_zero burgersFlux_one
    (fun y _ ↦ hasDerivAt_burgersFlux y) (fun y _ ↦ hasDerivAt_burgersFluxDeriv y)
    (fun y _ ↦ burgersFluxSecondDeriv_neg y) ⟨by norm_num, by norm_num⟩ ?_
  norm_num [burgersFluxDeriv]

theorem peakFlux_burgersFlux : peakFlux burgersFlux burgersFluxDeriv = 1 / 4 := by
  rw [peakFlux_def, peakDensity_burgersFlux, burgersFlux_apply]
  norm_num

theorem peakFluxComplement_burgersFlux :
    peakFluxComplement burgersFlux burgersFluxDeriv = 3 / 4 := by
  rw [peakFluxComplement_def, fluxComplement_apply, peakDensity_burgersFlux,
    burgersFlux_apply, probCompl_def]
  norm_num

theorem fluxDerivInv_burgersFluxDeriv {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    fluxDerivInv burgersFluxDeriv s = (1 - s) / 2 := by
  have hy : (1 - s) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hval : burgersFluxDeriv ((1 - s) / 2) = s := by
    simp [burgersFluxDeriv]; ring
  calc
    fluxDerivInv burgersFluxDeriv s =
        fluxDerivInv burgersFluxDeriv (burgersFluxDeriv ((1 - s) / 2)) := by rw [hval]
    _ = (1 - s) / 2 :=
      fluxDerivInv_fluxDeriv (fun y _ ↦ hasDerivAt_burgersFluxDeriv y)
        (fun y _ ↦ burgersFluxSecondDeriv_neg y) hy

theorem burgersFlux_rarefactionWave_pde {t x : ℝ} (ht : 0 < t) (hx1 : -t < x) (hx0 : x < t) :
    ∃ dt_y dx_fy : ℝ,
      HasDerivAt
        (fun τ ↦ rarefactionWave (fluxDerivInv burgersFluxDeriv) (burgersFluxDeriv 0)
          (burgersFluxDeriv 1) τ x) dt_y t ∧
      HasDerivAt
        (fun ξ ↦ burgersFlux (rarefactionWave (fluxDerivInv burgersFluxDeriv)
          (burgersFluxDeriv 0) (burgersFluxDeriv 1) t ξ)) dx_fy x ∧
      dt_y + dx_fy = 0 :=
  rarefactionWave_pde (fun y _ ↦ hasDerivAt_burgersFlux y)
    (fun y _ ↦ hasDerivAt_burgersFluxDeriv y) (fun y _ ↦ burgersFluxSecondDeriv_neg y)
    ht (by simp [burgersFluxDeriv]; linarith) (by simp [burgersFluxDeriv]; linarith)

theorem burgersFlux_transported_mass :
    ∫ x in Set.Ioi (0 : ℝ),
      rarefactionWave (fluxDerivInv burgersFluxDeriv) (burgersFluxDeriv 0)
        (burgersFluxDeriv 1) 1 x = 1 / 4 := by
  rw [setIntegral_Ioi_rarefactionWave_eq_peakFlux burgersFlux_zero burgersFlux_one
    (fun y _ ↦ hasDerivAt_burgersFlux y) (fun y _ ↦ hasDerivAt_burgersFluxDeriv y)
    (fun y _ ↦ burgersFluxSecondDeriv_neg y), peakFlux_burgersFlux]

/-! ### Section 6.2: Network model flux Eq. (1) (`eq-flux`) and Erratum #1 -/

/-- Unconditional cell flux $f^X$: probability that a particle enters from the left (`L = true`),
a hole enters from the top (`T = false`), and the cell contains a comparator (`C = true`). -/
noncomputable def cellFlux {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L T C : Ω → Bool) : ℝ :=
  μ.real {ω | L ω = true ∧ T ω = false ∧ C ω = true}

lemma cellFlux_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (L T C : Ω → Bool) :
    cellFlux μ L T C = μ.real {ω | L ω = true ∧ T ω = false ∧ C ω = true} := by rfl

/-- Complementary cell flux $\bar{f}^X = 1 - f^X$. -/
noncomputable def cellFluxCompl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L T C : Ω → Bool) : ℝ :=
  probCompl (cellFlux μ L T C)

lemma cellFluxCompl_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (L T C : Ω → Bool) :
    cellFluxCompl μ L T C = probCompl (cellFlux μ L T C) := by rfl

lemma cellFlux_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (L T C : Ω → Bool) :
    0 ≤ cellFlux μ L T C :=
  measureReal_nonneg

lemma cellFlux_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (L T C : Ω → Bool) :
    cellFlux μ L T C ≤ 1 := by
  rw [cellFlux_def]
  calc
    μ.real {ω | L ω = true ∧ T ω = false ∧ C ω = true} ≤ μ.real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp

lemma cellFluxCompl_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (L T C : Ω → Bool) :
    0 ≤ cellFluxCompl μ L T C :=
  probCompl_nonneg (cellFlux_le_one μ L T C)

lemma cellFluxCompl_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (L T C : Ω → Bool) :
    cellFluxCompl μ L T C ≤ 1 :=
  probCompl_le_one (cellFlux_nonneg μ L T C)

private lemma measurable_cellStep_fst {Ω : Type*} [MeasurableSpace Ω] {L T C : Ω → Bool}
    (hL : Measurable L) (hT : Measurable T) (hC : Measurable C) :
    Measurable (fun ω ↦ (cellStep (C ω) (L ω) (T ω)).1) :=
  (measurable_of_finite fun a : Bool × Bool × Bool ↦ (cellStep a.1 a.2.1 a.2.2).1).comp
    (hC.prodMk (hL.prodMk hT))

/-- Eq. (1), identity 1 (`eq-flux`): $\cell[1]{1:0}{O:I} = \cell{1:}{0:}$. -/
theorem cellFlux_eq_left_true_bot_false {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L T C : Ω → Bool) :
    cellFlux μ L T C = μ.real {ω | L ω = true ∧ (cellStep (C ω) (L ω) (T ω)).1 = false} := by
  rw [cellFlux_def]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  cases L ω <;> cases T ω <;> cases C ω <;> simp

/-- Eq. (1), identity 2 (`eq-flux`): $\cell{1:}{0:} = \cell{.:}{0:} - \cell{0:}{O:}$. -/
theorem cellFlux_eq_bot_false_sub_left_false_bot_false {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L T C : Ω → Bool}
    (hL : Measurable L) :
    cellFlux μ L T C =
      μ.real {ω | (cellStep (C ω) (L ω) (T ω)).1 = false} -
        μ.real {ω | L ω = false ∧ (cellStep (C ω) (L ω) (T ω)).1 = false} := by
  rw [cellFlux_eq_left_true_bot_false]
  let S : Set Ω := {ω | (cellStep (C ω) (L ω) (T ω)).1 = false}
  let A : Set Ω := {ω | L ω = true}
  have hA : MeasurableSet A := hL (measurableSet_singleton true)
  have hpart := measureReal_inter_add_sdiff (μ := μ) (s := S) hA
  have h1 : S ∩ A = {ω | L ω = true ∧ (cellStep (C ω) (L ω) (T ω)).1 = false} := by
    ext ω; simp [S, A, and_comm]
  have h2 : S \ A = {ω | L ω = false ∧ (cellStep (C ω) (L ω) (T ω)).1 = false} := by
    ext ω; cases hLω : L ω <;> simp [S, A, hLω]
  rw [h1, h2] at hpart
  linarith

/-- Eq. (1), identity 3 (`eq-flux`): $\cell{.:}{0:} - \cell{0:}{O:} = \cell{:}{0:} - \cell{0:}{:}$.
-/
theorem cellFlux_eq_bot_false_sub_left_false {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L T C : Ω → Bool}
    (hL : Measurable L) :
    cellFlux μ L T C =
      μ.real {ω | (cellStep (C ω) (L ω) (T ω)).1 = false} - μ.real {ω | L ω = false} := by
  rw [cellFlux_eq_bot_false_sub_left_false_bot_false μ hL]
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  cases L ω <;> cases T ω <;> cases C ω <;> simp

/-- Vertical/horizontal counterpart of Eq. (1) (`eq-flux`): $\cell{:}{:1} - \cell{:1}{:} =
P(\text{right exit} = \bullet) - P(\text{top entry} = \bullet)$. -/
theorem cellFlux_eq_right_true_sub_top_true {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L T C : Ω → Bool}
    (hT : Measurable T) :
    cellFlux μ L T C =
      μ.real {ω | (cellStep (C ω) (L ω) (T ω)).2 = true} - μ.real {ω | T ω = true} := by
  rw [cellFlux_def]
  let S : Set Ω := {ω | (cellStep (C ω) (L ω) (T ω)).2 = true}
  let A : Set Ω := {ω | T ω = true}
  have hA : MeasurableSet A := hT (measurableSet_singleton true)
  have hpart := measureReal_inter_add_sdiff (μ := μ) (s := S) hA
  have h1 : S ∩ A = {ω | T ω = true} := by
    ext ω
    simp only [S, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
    cases L ω <;> cases T ω <;> cases C ω <;> simp
  have h2 : S \ A = {ω | L ω = true ∧ T ω = false ∧ C ω = true} := by
    ext ω
    simp only [S, A, Set.mem_sdiff, Set.mem_ofPred_eq]
    cases L ω <;> cases T ω <;> cases C ω <;> simp
  rw [h1, h2] at hpart
  linarith

/-- Eq. (1), identity 5 (`eq-flux`): $\bar{f}^X = 1 - (\cell{:}{0:} - \cell{0:}{:}) =
\cell{:}{1:} + \cell{0:}{:}$. -/
theorem cellFluxCompl_eq_bot_true_add_left_false {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {L T C : Ω → Bool}
    (hL : Measurable L) (hT : Measurable T) (hC : Measurable C) :
    cellFluxCompl μ L T C =
      μ.real {ω | (cellStep (C ω) (L ω) (T ω)).1 = true} + μ.real {ω | L ω = false} := by
  rw [cellFluxCompl_def, probCompl_def, cellFlux_eq_bot_false_sub_left_false μ hL]
  have hB : MeasurableSet {ω | (cellStep (C ω) (L ω) (T ω)).1 = false} :=
    (measurable_cellStep_fst hL hT hC) (measurableSet_singleton false)
  have hcompl := probReal_compl_eq_one_sub (μ := μ) hB
  have hset : ({ω | (cellStep (C ω) (L ω) (T ω)).1 = false} : Set Ω)ᶜ =
      {ω | (cellStep (C ω) (L ω) (T ω)).1 = true} := by
    ext ω; simp
  rw [hset] at hcompl
  linarith

/-- **Erratum #1 (`cs-problem_jms.tex:855`)**: the three sums of a horizontal/vertical site
probability and its complement on line 855 equal $u + \bar{u} = 1$, not $1 / 2$. -/
theorem erratum_line855_sum_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B R : Ω → Bool) {u : ℝ}
    (hB1 : μ.real {ω | B ω = true} = u)
    (hB0 : μ.real {ω | B ω = false} = probCompl u)
    (hR1 : μ.real {ω | R ω = true} = probCompl u)
    (hR0 : μ.real {ω | R ω = false} = u) :
    u + probCompl u = 1 ∧
      μ.real {ω | B ω = true} + μ.real {ω | R ω = true} = 1 ∧
      μ.real {ω | B ω = true} + μ.real {ω | B ω = false} = 1 ∧
      μ.real {ω | R ω = false} + μ.real {ω | R ω = true} = 1 ∧
      (1 : ℝ) ≠ 1 / 2 := by
  refine ⟨add_probCompl u, ?_, ?_, ?_, by norm_num⟩ <;>
    simp only [hB1, hB0, hR1, hR0, add_probCompl]

/-- Averaging the complementary horizontal and vertical site densities gives $1 / 2$ (correcting
the missing factor $1 / 2$ in `cs-problem_jms.tex:855`). -/
theorem peakDensity_half_avg_eq_half {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B R : Ω → Bool) {u : ℝ}
    (hB1 : μ.real {ω | B ω = true} = u)
    (hB0 : μ.real {ω | B ω = false} = probCompl u)
    (hR1 : μ.real {ω | R ω = true} = probCompl u)
    (hR0 : μ.real {ω | R ω = false} = u) :
    (u + probCompl u) / 2 = 1 / 2 ∧
      (μ.real {ω | B ω = true} + μ.real {ω | R ω = true}) / 2 = 1 / 2 ∧
      (μ.real {ω | B ω = true} + μ.real {ω | B ω = false}) / 2 = 1 / 2 ∧
      (μ.real {ω | R ω = false} + μ.real {ω | R ω = true}) / 2 = 1 / 2 := by
  obtain ⟨h0, h1, h2, h3, _⟩ := erratum_line855_sum_eq_one μ B R hB1 hB0 hR1 hR0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Explicit probability-space witness showing the hypotheses of `erratum_line855_sum_eq_one` are
jointly satisfied (`u = 1 / 3` on `bernoulliBoolMeasure`), refuting the `= 1 / 2` claim on line
855 while confirming the average is `1 / 2`. -/
theorem erratum_line855_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (B R : Bool → Bool) (u : ℝ),
      u = 1 / 3 ∧
        μ.real {ω | B ω = true} = u ∧
        μ.real {ω | B ω = false} = probCompl u ∧
        μ.real {ω | R ω = true} = probCompl u ∧
        μ.real {ω | R ω = false} = u ∧
        μ.real {ω | B ω = true} + μ.real {ω | R ω = true} = 1 ∧
        μ.real {ω | B ω = true} + μ.real {ω | B ω = false} = 1 ∧
        μ.real {ω | R ω = false} + μ.real {ω | R ω = true} = 1 ∧
        (μ.real {ω | B ω = true} + μ.real {ω | R ω = true}) / 2 = 1 / 2 := by
  have hp : (1 / 3 : NNReal) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
  let μ := bernoulliBoolMeasure (1 / 3) hp
  have h1 : μ.real {ω : Bool | ω = true} = 1 / 3 := by
    rw [show {ω : Bool | ω = true} = {true} by ext x; simp, Measure.real_def,
      bernoulliBoolMeasure_singleton_true]
    norm_num
  have h0 : μ.real {ω : Bool | ω = false} = probCompl (1 / 3) := by
    rw [show {ω : Bool | ω = false} = {false} by ext x; simp, Measure.real_def,
      bernoulliBoolMeasure_singleton_false, ENNReal.coe_toReal, NNReal.coe_sub hp, probCompl_def]
    norm_num
  have hR1 : μ.real {ω : Bool | Bool.not ω = true} = probCompl (1 / 3) := by
    rwa [show {ω : Bool | Bool.not ω = true} = {ω : Bool | ω = false} by ext x; cases x <;> simp]
  have hR0 : μ.real {ω : Bool | Bool.not ω = false} = 1 / 3 := by
    rwa [show {ω : Bool | Bool.not ω = false} = {ω : Bool | ω = true} by ext x; cases x <;> simp]
  obtain ⟨_, a1, a2, a3, _⟩ := erratum_line855_sum_eq_one μ id Bool.not h1 h0 hR1 hR0
  obtain ⟨_, b1, _, _⟩ := peakDensity_half_avg_eq_half μ id Bool.not h1 h0 hR1 hR0
  exact ⟨μ, inferInstance, id, Bool.not, 1 / 3, rfl, h1, h0, hR1, hR0, a1, a2, a3, b1⟩

/-! ### Section 6.3: Main-diagonal scaling limit for Model `CS` -/

/-- Main-diagonal duality of site probabilities in Model `CS` (`cs-problem_jms.tex:843–847`). -/
theorem csDiagState_site_prob_dual (n : ℕ) (s : ℤ) (b : Bool) :
    csMeasure.real {ω | csDiagState ω.1 ω.2 n s = b} =
      csMeasure.real {ω | csDiagState ω.1 ω.2 n (-1 - s) = !b} := by
  let f : (ℕ → Bool) × (ℕ → Bool) → SiteConfig := fun ω ↦ csDiagState ω.1 ω.2 n
  let fDual : (ℕ → Bool) × (ℕ → Bool) → SiteConfig :=
    fun ω ↦ dualSiteConfig (csDiagState ω.1 ω.2 n)
  have hm : Measurable f := measurable_csDiagState n
  have hmDual : Measurable fDual := measurable_dualSiteConfig.comp hm
  have hs : MeasurableSet ((fun ξ : SiteConfig ↦ ξ s) ⁻¹' {b}) :=
    (measurable_pi_apply s) (measurableSet_singleton b)
  have hdual : Measure.map fDual csMeasure = Measure.map f csMeasure := csDiagState_dual_map n
  have heq1 : {ω : (ℕ → Bool) × (ℕ → Bool) | csDiagState ω.1 ω.2 n s = b} =
      f ⁻¹' ((fun ξ : SiteConfig ↦ ξ s) ⁻¹' {b}) := rfl
  have heq2 : {ω : (ℕ → Bool) × (ℕ → Bool) | csDiagState ω.1 ω.2 n (-1 - s) = !b} =
      fDual ⁻¹' ((fun ξ : SiteConfig ↦ ξ s) ⁻¹' {b}) := by
    ext ω; simp [fDual, dualSiteConfig_apply, Bool.not_eq_eq_eq_not]
  rw [heq1, heq2, ← map_measureReal_apply hm hs, ← hdual, map_measureReal_apply hmDual hs]

/-- Number of particles at nonnegative sites $s \ge 0$ after `n` diagonal steps of Model `CS`
(equivalently $\sum_{s = 0}^{2n - 1} \xi_s$). -/
def csNonnegParticles (n : ℕ) (ω : (ℕ → Bool) × (ℕ → Bool)) : ℕ :=
  ∑ s ∈ Finset.Ico (0 : ℤ) (2 * (n : ℤ)), (csDiagState ω.1 ω.2 n s).toNat

lemma csNonnegParticles_def (n : ℕ) (ω : (ℕ → Bool) × (ℕ → Bool)) :
    csNonnegParticles n ω =
      ∑ s ∈ Finset.Ico (0 : ℤ) (2 * (n : ℤ)), (csDiagState ω.1 ω.2 n s).toNat := by rfl

theorem csNonnegParticles_eq_sub_lcsLength (n : ℕ) (ω : (ℕ → Bool) × (ℕ → Bool)) :
    csNonnegParticles n ω =
      n - List.lcsLength (List.ofFn (fun i : Fin n ↦ ω.1 i))
        (List.ofFn (fun j : Fin n ↦ ω.2 j)) :=
  csDiagState_nonneg_particle_count ω.1 ω.2 n

theorem csNonnegParticles_eq_tsum (n : ℕ) (ω : (ℕ → Bool) × (ℕ → Bool)) :
    (csNonnegParticles n ω : ℕ) =
      ∑' s : ℤ, if 0 ≤ s then (csDiagState ω.1 ω.2 n s).toNat else 0 := by
  rw [csNonnegParticles_eq_sub_lcsLength]
  have h := csDiagState_particle_count_tsum ω.1 ω.2 (n := n) (k := n) (by omega)
  simpa [show 2 * (n : ℤ) - 2 * (n : ℤ) = 0 by ring, show 2 * n - n = n by omega] using h.symm

lemma csNonnegParticles_le (n : ℕ) (ω : (ℕ → Bool) × (ℕ → Bool)) :
    csNonnegParticles n ω ≤ n := by
  rw [csNonnegParticles_eq_sub_lcsLength]; exact Nat.sub_le n _

lemma measurable_csNonnegParticles (n : ℕ) : Measurable (csNonnegParticles n) := by
  have hfun : csNonnegParticles n =
      fun ω ↦ ∑ s ∈ Finset.Ico (0 : ℤ) (2 * (n : ℤ)), (csDiagState ω.1 ω.2 n s).toNat :=
    funext (csNonnegParticles_def n)
  rw [hfun]
  refine Finset.measurable_sum _ fun s _ ↦ ?_
  exact (measurable_of_finite Bool.toNat).comp
    ((measurable_pi_apply s).comp (measurable_csDiagState n))

lemma integrable_csNonnegParticles (n : ℕ) :
    Integrable (fun ω ↦ (csNonnegParticles n ω : ℝ)) csMeasure := by
  refine Integrable.of_bound
    ((measurable_from_top.comp (measurable_csNonnegParticles n)).aestronglyMeasurable) (n : ℝ) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast csNonnegParticles_le n ω

private lemma uniformStringMeasure_prefix_eq {n : ℕ} (u : Fin n → Bool) :
    uniformStringMeasure {a : ℕ → Bool | ∀ i : Fin n, a i = u i} = (1 / 2 : ENNReal) ^ n := by
  let t : ℕ → Set Bool := fun k ↦ if hk : k < n then {u ⟨k, hk⟩} else Set.univ
  have hset : {a : ℕ → Bool | ∀ i : Fin n, a i = u i} = Set.pi (Finset.range n) t := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_pi, Set.mem_Iio, t]
    constructor
    · intro ha k hk; simp only [hk, ↓reduceDIte, Set.mem_singleton_iff]; exact ha ⟨k, hk⟩
    · intro ha i; have := ha i.1 i.2; simpa [i.2] using this
  rw [uniformStringMeasure_def, bernoulliStringMeasure_def, hset,
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ bernoulliBoolMeasure (1 / 2) (by norm_num))
      (s := Finset.range n) (t := t) (fun k hk ↦ by
        rw [Finset.mem_range] at hk; dsimp [t]; simp [hk])]
  have hprod : ∏ k ∈ Finset.range n, bernoulliBoolMeasure (1 / 2) (by norm_num) (t k) =
      ∏ _k ∈ Finset.range n, (1 / 2 : ENNReal) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hlt : k < n := Finset.mem_range.mp hk
    dsimp [t]
    split_ifs
    rw [← uniformBoolMeasure_def, uniformBoolMeasure_singleton]
  rw [hprod, Finset.prod_const, Finset.card_range]

/-- Exact expected count of particles at nonnegative sites after $n$ diagonal steps of Model
`CS`: $\mathbb{E}[\text{particles at } s \ge 0] = n - \mathbb{E}[\mathrm{LCS}(a_{<n}, b_{<n})]$.
-/
theorem integral_csNonnegParticles (n : ℕ) :
    ∫ ω, (csNonnegParticles n ω : ℝ) ∂csMeasure = (n : ℝ) - List.expectedLcsLength Bool n := by
  let restr : ((ℕ → Bool) × (ℕ → Bool)) → (Fin n → Bool) × (Fin n → Bool) :=
    fun ω ↦ (fun i : Fin n ↦ ω.1 i, fun j : Fin n ↦ ω.2 j)
  let μfin : Measure ((Fin n → Bool) × (Fin n → Bool)) :=
    (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure).prod
      (Measure.pi fun _ : Fin n ↦ uniformBoolMeasure)
  have hm_restr : Measurable restr := by
    refine Measurable.prodMk ?_ ?_
    · refine measurable_pi_iff.mpr fun i ↦ ?_
      exact (measurable_pi_apply (i : ℕ)).comp measurable_fst
    · refine measurable_pi_iff.mpr fun j ↦ ?_
      exact (measurable_pi_apply (j : ℕ)).comp measurable_snd
  have hmap : csMeasure.map restr = μfin := by
    refine Measure.ext_of_singleton fun p ↦ ?_
    rcases p with ⟨u, v⟩
    have hpre : restr ⁻¹' {(u, v)} =
        {a : ℕ → Bool | ∀ i : Fin n, a i = u i} ×ˢ
          {b : ℕ → Bool | ∀ j : Fin n, b j = v j} := by
      ext ⟨a, b⟩
      simp [restr, funext_iff]
    have hprod : ({(u, v)} : Set ((Fin n → Bool) × (Fin n → Bool))) = {u} ×ˢ {v} := by
      ext y; simp [Prod.ext_iff]
    rw [Measure.map_apply hm_restr (measurableSet_singleton _), hpre, csMeasure_def,
      Measure.prod_prod, uniformStringMeasure_prefix_eq u, uniformStringMeasure_prefix_eq v,
      show μfin {(u, v)} = μfin ({u} ×ˢ {v}) by rw [hprod], Measure.prod_prod,
      Measure.pi_singleton, Measure.pi_singleton]
    simp [uniformBoolMeasure_singleton]
  let g : (Fin n → Bool) × (Fin n → Bool) → ℝ :=
    fun p ↦ (n : ℝ) - (List.lcsLength (List.ofFn p.1) (List.ofFn p.2) : ℝ)
  have hcongr : (fun ω ↦ (csNonnegParticles n ω : ℝ)) = fun ω ↦ g (restr ω) := by
    ext ω
    have hle : List.lcsLength (List.ofFn (fun i : Fin n ↦ ω.1 i))
        (List.ofFn (fun j : Fin n ↦ ω.2 j)) ≤ n := by
      simpa [List.length_ofFn] using List.lcsLength_le_length_left
        (List.ofFn (fun i : Fin n ↦ ω.1 i)) (List.ofFn (fun j : Fin n ↦ ω.2 j))
    rw [csNonnegParticles_eq_sub_lcsLength, Nat.cast_sub hle]
  have hsing : ∀ p : (Fin n → Bool) × (Fin n → Bool),
      μfin.real {p} = ((1 / 2 : ℝ) ^ (2 * n)) := by
    rintro ⟨u, v⟩
    have hprod : ({(u, v)} : Set ((Fin n → Bool) × (Fin n → Bool))) = {u} ×ˢ {v} := by
      ext y; simp [Prod.ext_iff]
    rw [Measure.real_def, show μfin {(u, v)} = μfin ({u} ×ˢ {v}) by rw [hprod],
      Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton]
    simp only [uniformBoolMeasure_singleton, Finset.prod_const, Finset.card_fin, ← pow_add,
      show n + n = 2 * n by ring, ENNReal.toReal_pow]
    norm_num
  rw [hcongr, ← integral_map hm_restr.aemeasurable
    (measurable_of_finite g).aestronglyMeasurable, hmap,
    integral_fintype (Integrable.of_finite)]
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum, g, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) = (2 : ℝ) ^ (2 * n) := by
    simp [Fintype.card_prod, Fintype.card_bool, ← pow_add, show n + n = 2 * n by ring]
  have h1 : (1 / 2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (2 * n) * (n : ℝ)) = (n : ℝ) := by
    calc (1 / 2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (2 * n) * (n : ℝ))
        = ((1 / 2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * n)) * (n : ℝ) := (mul_assoc _ _ _).symm
      _ = 1 * (n : ℝ) := by rw [← mul_pow]; norm_num
      _ = (n : ℝ) := one_mul _
  rw [hcard, mul_sub, h1, List.expectedLcsLength_def, Fintype.card_bool, Nat.cast_ofNat]
  congr 1
  rw [one_div, inv_pow, div_eq_inv_mul]

/-- Exact finite-$n$ bridge (`cs-problem_jms.tex:867–869`): normalized expected LCS length equals
$1 - n^{-1} \mathbb{E}[\text{particles at } s \ge 0]$. -/
theorem expectedLcsLength_div_eq_one_sub_nonnegParticles {n : ℕ} (hn : n ≠ 0) :
    List.expectedLcsLength Bool n / (n : ℝ) =
      1 - (∫ ω, (csNonnegParticles n ω : ℝ) ∂csMeasure) / (n : ℝ) := by
  rw [integral_csNonnegParticles]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn0]
  ring

/-- Equivalence between convergence of the Model `CS` main-diagonal particle scaling limit and
convergence of the normalized LCS length (`cs-problem_jms.tex:867–869`). -/
theorem tendsto_cs_mainDiagonal_iff_tendsto_expectedLcsLength (L : ℝ) :
    Filter.Tendsto
        (fun n : ℕ ↦ 1 - (∫ ω, (csNonnegParticles n ω : ℝ) ∂csMeasure) / (n : ℝ))
        Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun n : ℕ ↦ List.expectedLcsLength Bool n / (n : ℝ))
        Filter.atTop (nhds L) := by
  refine Filter.tendsto_congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn
  exact (expectedLcsLength_div_eq_one_sub_nonnegParticles hn).symm

/-- **Model `CS` main-diagonal scaling limit (`cs-problem_jms.tex:865–878`)**:
$1 - \lim_{n \to \infty} n^{-1} \mathbb{E}[\text{particles at } s \ge 0] = \gamma$, where $\gamma$
is the binary Chvátal–Sankoff constant `List.chvatalSankoffConstant Bool`. -/
theorem cs_mainDiagonal_scalingLimit_eq_chvatalSankoffConstant :
    Filter.Tendsto
      (fun n : ℕ ↦ 1 - (∫ ω, (csNonnegParticles n ω : ℝ) ∂csMeasure) / (n : ℝ))
      Filter.atTop (nhds (List.chvatalSankoffConstant Bool)) :=
  (tendsto_cs_mainDiagonal_iff_tendsto_expectedLcsLength
    (List.chvatalSankoffConstant Bool)).mpr (List.tendsto_expectedLcsLength_div_atTop)

end Papers.arxiv_2212_01582
