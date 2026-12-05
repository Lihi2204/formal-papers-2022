module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Petrov, "Asymptotics of Landau--Okhotin
   function", arXiv:2209.07362 (v1), https://arxiv.org/abs/2209.07362. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.CongruentPrimes.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.PrimeCounting

/-!
# Prime Number Theorem Asymptotics and Power-Logarithmic Inversion

This module establishes the analytic number theory infrastructure used in Petrov's determination of
the sharp logarithmic asymptotics of the Landau--Okhotin function, proved unconditionally under
standard Lean axioms:

- **Power-logarithmic asymptotic inversion**: if $X, Y \to +\infty$ along a filter $l$ and
  $X \sim c Y^\alpha (\log Y)^\theta$ with $\alpha > 0$ and $\theta \in \mathbb{R}$, then
  $\log X \sim \alpha \log Y$ and $Y^\alpha \sim c^{-1} \alpha^\theta X / (\log X)^\theta$.
- **Prime Number Theorem equivalent forms**: bridged unconditionally from the Dedekind-zeta Prime
  Ideal Theorem over $\mathbb{Q}$ (`TauCeti.primeIdealTheorem`) to Mathlib's Chebyshev functions
  $\psi, \vartheta$, `Nat.primeCounting`, `Nat.lcmUpto`, and the $1$-indexed prime sequence
  $p_k$ (`Nat.nthPrimeOne`), yielding:
  - $\log \mathrm{lcm}(1, \dots, k) \sim k$,
  - $p_k \sim k \log k$,
  - $\sum_{i=1}^k \log p_i = \log(p_1 \cdots p_k) \sim k \log k$,
  - $\sum_{i=1}^k p_i^\theta \sim \frac{1}{\theta + 1} k^{\theta + 1} (\log k)^\theta$ for every
    real exponent $\theta > -1$, together with its specializations at $\theta = 1$ and
    $\theta = 1 / 2$ and the global positive constant lower bound
    $c_0 l^2 \log l \le \sum_{i=1}^l p_i$ for all $l \in \mathbb{N}$.
- **Pairwise-coprime prime majorization**: for any pairwise coprime family $q_1, \dots, q_m > 1$
  and any monotone function $\Phi : \mathbb{N} \to \mathbb{R}$,
  $\sum_{j=1}^m \Phi(p_j) \le \sum_{i=1}^m \Phi(q_i)$.

## Main declarations

- `Papers.arxiv_2209_07362.isEquivalent_log_of_isEquivalent_mul_rpow_log`,
  `Papers.arxiv_2209_07362.isEquivalent_rpow_of_isEquivalent_mul_rpow_log`: power-logarithmic
  asymptotic inversion along arbitrary filters.
- `Papers.arxiv_2209_07362.isEquivalent_log_lcmUpto`,
  `Papers.arxiv_2209_07362.isEquivalent_nthPrimeOne`,
  `Papers.arxiv_2209_07362.isEquivalent_sum_log_nthPrimeOne`,
  `Papers.arxiv_2209_07362.isEquivalent_log_prod_nthPrimeOne`,
  `Papers.arxiv_2209_07362.isEquivalent_sum_rpow_nthPrimeOne`: equivalent forms of the Prime
  Number Theorem.
- `Papers.arxiv_2209_07362.isEquivalent_sum_nthPrimeOne`,
  `Papers.arxiv_2209_07362.isEquivalent_sum_sqrt_nthPrimeOne`,
  `Papers.arxiv_2209_07362.exists_pos_mul_sq_log_le_sum_nthPrimeOne`: specializations at
  $\theta = 1$ and $\theta = 1 / 2$ and global lower bound on partial prime sums.
- `Papers.arxiv_2209_07362.sum_mono_nthPrimeOne_le_of_pairwise_coprime`: monotone sum comparison
  between pairwise coprime integers exceeding $1$ and the first $m$ primes.

## Source correspondence

- `main.tex`:
  - Lemma 1 and its proof (lines 94--108):
    `isEquivalent_log_of_isEquivalent_mul_rpow_log`,
    `isEquivalent_rpow_of_isEquivalent_mul_rpow_log`,
    `tendsto_log_div_of_isEquivalent_mul_rpow_log`,
    `tendsto_rpow_div_of_isEquivalent_mul_rpow_log`,
    `isEquivalent_of_isEquivalent_mul_rpow_log`.
  - Equivalent form (A) of the Prime Number Theorem (line 113):
    `isEquivalent_nthPrimeOne`, `tendsto_nthPrimeOne_div`, `isEquivalent_log_nthPrimeOne`.
  - Equivalent form (B) of the Prime Number Theorem (lines 115--116, 168, 230, 256--258):
    `isEquivalent_sum_rpow_nthPrimeOne`, `tendsto_sum_rpow_nthPrimeOne_div`,
    `isEquivalent_sum_nthPrimeOne`, `isEquivalent_sum_sqrt_nthPrimeOne`,
    `exists_pos_mul_sq_log_le_sum_nthPrimeOne`.
  - Equivalent form (C) of the Prime Number Theorem (lines 118, 164):
    `isEquivalent_sum_log_nthPrimeOne`, `isEquivalent_log_prod_nthPrimeOne`,
    `tendsto_sum_log_nthPrimeOne_div`, `tendsto_log_prod_nthPrimeOne_div`.
  - Equivalent form (D) of the Prime Number Theorem (lines 120, 249):
    `isEquivalent_log_lcmUpto`, `tendsto_log_lcmUpto_div`.
  - Pairwise-coprime comparison with the first primes (lines 224--225, 256):
    `sum_mono_nthPrimeOne_le_of_pairwise_coprime`,
    `sum_nthPrimeOne_le_of_pairwise_coprime`,
    `sum_sqrt_nthPrimeOne_le_of_pairwise_coprime`,
    `prod_nthPrimeOne_le_of_pairwise_coprime`.

## Formalization Notes

None. (The minor typographical slip `$x, \alpha > 0$` for `$c, \alpha > 0$` in Lemma 1 at
line 96 of `main.tex` is handled seamlessly because $c > 0$ follows from $X, Y \to +\infty$
along any nontrivial filter.)
-/

public section

namespace Papers.arxiv_2209_07362

open Asymptotics Filter
open scoped Topology NumberField

/-! ### Power-logarithmic asymptotic inversion -/

/-- A real function tending to $+\infty$ along $l$ makes every constant $o(f)$ along $l$. -/
private theorem isLittleO_const_of_tendsto_atTop {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) (c : ℝ) : (fun _ : ι ↦ c) =o[l] f :=
  isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hf))

/-- If $u \sim v$ along $l$ and $v$ is eventually positive, then $\log u - \log v \to 0$. -/
private theorem tendsto_log_sub_of_isEquivalent {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (huv : u ~[l] v) (hv : ∀ᶠ t in l, 0 < v t) :
    Tendsto (fun t ↦ Real.log (u t) - Real.log (v t)) l (𝓝 0) := by
  obtain ⟨φ, hφ, heq⟩ := huv.exists_eq_mul
  have hφ_pos : ∀ᶠ t in l, 0 < φ t := hφ.eventually (Ioi_mem_nhds zero_lt_one)
  have hlogφ : Tendsto (fun t ↦ Real.log (φ t)) l (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hφ
  refine hlogφ.congr' ?_
  filter_upwards [heq, hφ_pos, hv] with t ht hφt hvt
  rw [ht, Pi.mul_apply, Real.log_mul hφt.ne' hvt.ne', add_sub_cancel_right]

/-- If $u \sim v$ along $l$ and $v \to +\infty$, then $\log u \sim \log v$. -/
theorem isEquivalent_log_of_isEquivalent {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (huv : u ~[l] v) (hv : Tendsto v l atTop) :
    (fun t ↦ Real.log (u t)) ~[l] fun t ↦ Real.log (v t) := by
  have hsub := tendsto_log_sub_of_isEquivalent huv (hv.eventually_gt_atTop 0)
  have h1 : (fun t ↦ Real.log (u t) - Real.log (v t)) =o[l] fun _ : ι ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).mpr hsub
  have h2 : (fun _ : ι ↦ (1 : ℝ)) =o[l] fun t ↦ Real.log (v t) :=
    isLittleO_const_of_tendsto_atTop (Real.tendsto_log_atTop.comp hv) 1
  exact h1.trans h2

/-- If $u \sim v$ along $l$ and $v$ is eventually positive, then $u^r \sim v^r$ for every
$r \in \mathbb{R}$. -/
theorem isEquivalent_rpow_of_isEquivalent {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (huv : u ~[l] v) (hv : ∀ᶠ t in l, 0 < v t) (r : ℝ) :
    (fun t ↦ u t ^ r) ~[l] fun t ↦ v t ^ r := by
  obtain ⟨φ, hφ, heq⟩ := huv.exists_eq_mul
  have hφ_pos : ∀ᶠ t in l, 0 < φ t := hφ.eventually (Ioi_mem_nhds zero_lt_one)
  have hφ_rpow : Tendsto (fun t ↦ φ t ^ r) l (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)).tendsto.comp hφ
  refine isEquivalent_iff_exists_eq_mul.mpr ⟨fun t ↦ φ t ^ r, hφ_rpow, ?_⟩
  filter_upwards [heq, hφ_pos, hv] with t ht hφt hvt
  rw [ht, Pi.mul_apply, Pi.mul_apply, Real.mul_rpow hφt.le hvt.le]

/-- When $l$ is nontrivial, $X, Y \to +\infty$, $\alpha > 0$, and
$X \sim c Y^\alpha (\log Y)^\theta$, the leading constant $c$ is forced to be positive. -/
private theorem pos_const_of_isEquivalent_mul_rpow_log {ι : Type*} {l : Filter ι} [l.NeBot]
    {X Y : ι → ℝ} {c α θ : ℝ} (hX : Tendsto X l atTop) (hY : Tendsto Y l atTop)
    (hXY : X ~[l] fun t ↦ c * Y t ^ α * (Real.log (Y t)) ^ θ) : 0 < c := by
  have hZ : Tendsto (fun t ↦ c * Y t ^ α * (Real.log (Y t)) ^ θ) l atTop :=
    hXY.tendsto_atTop hX
  obtain ⟨t, hZt, hYt⟩ := ((hZ.eventually_gt_atTop 0).and (hY.eventually_gt_atTop 1)).exists
  have hprod_pos : 0 < Y t ^ α * (Real.log (Y t)) ^ θ :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hYt) α)
      (Real.rpow_pos_of_pos (Real.log_pos hYt) θ)
  rw [mul_assoc] at hZt
  exact pos_of_mul_pos_left hZt hprod_pos.le

/-- Logarithmic asymptotic consequence of $X \sim c Y^\alpha (\log Y)^\theta$: when
$X, Y \to +\infty$ along $l$ and $\alpha > 0$, one has $\log X \sim \alpha \log Y$. -/
theorem isEquivalent_log_of_isEquivalent_mul_rpow_log {ι : Type*} {l : Filter ι} {X Y : ι → ℝ}
    {c α θ : ℝ} (hX : Tendsto X l atTop) (hY : Tendsto Y l atTop) (hα : 0 < α)
    (hXY : X ~[l] fun t ↦ c * Y t ^ α * (Real.log (Y t)) ^ θ) :
    (fun t ↦ Real.log (X t)) ~[l] fun t ↦ α * Real.log (Y t) := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · exact isLittleO_bot _ _
  · have : l.NeBot := ⟨hl⟩
    have hc : 0 < c := pos_const_of_isEquivalent_mul_rpow_log hX hY hXY
    have hlogXZ := isEquivalent_log_of_isEquivalent hXY (hXY.tendsto_atTop hX)
    have hlogY : Tendsto (fun t ↦ Real.log (Y t)) l atTop := Real.tendsto_log_atTop.comp hY
    have hrem1 : (fun _ : ι ↦ Real.log c) =o[l] fun t ↦ Real.log (Y t) :=
      isLittleO_const_of_tendsto_atTop hlogY (Real.log c)
    have hrem2 : (fun t ↦ θ * Real.log (Real.log (Y t))) =o[l] fun t ↦ Real.log (Y t) :=
      (Real.isLittleO_log_id_atTop.comp_tendsto hlogY).const_mul_left θ
    have hrem : (fun t ↦ Real.log c + θ * Real.log (Real.log (Y t))) =o[l]
        fun t ↦ α * Real.log (Y t) :=
      (hrem1.add hrem2).const_mul_right hα.ne'
    refine hlogXZ.trans ((hrem.add_isEquivalent IsEquivalent.refl).congr_left ?_)
    filter_upwards [hY.eventually_gt_atTop 1] with t ht
    have hYt : 0 < Y t := zero_lt_one.trans ht
    have hlogYt : 0 < Real.log (Y t) := Real.log_pos ht
    have hYα : 0 < Y t ^ α := Real.rpow_pos_of_pos hYt α
    have hlogθ : 0 < (Real.log (Y t)) ^ θ := Real.rpow_pos_of_pos hlogYt θ
    rw [Pi.add_apply, Real.log_mul (mul_pos hc hYα).ne' hlogθ.ne',
      Real.log_mul hc.ne' hYα.ne', Real.log_rpow hYt, Real.log_rpow hlogYt]
    ring

/-- Power-logarithmic asymptotic inversion: if $X, Y \to +\infty$ along $l$, $\alpha > 0$, and
$X \sim c Y^\alpha (\log Y)^\theta$, then
$Y^\alpha \sim c^{-1} \alpha^\theta X / (\log X)^\theta$. -/
theorem isEquivalent_rpow_of_isEquivalent_mul_rpow_log {ι : Type*} {l : Filter ι} {X Y : ι → ℝ}
    {c α θ : ℝ} (hX : Tendsto X l atTop) (hY : Tendsto Y l atTop) (hα : 0 < α)
    (hXY : X ~[l] fun t ↦ c * Y t ^ α * (Real.log (Y t)) ^ θ) :
    (fun t ↦ Y t ^ α) ~[l] fun t ↦ c⁻¹ * α ^ θ * X t / (Real.log (X t)) ^ θ := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · exact isLittleO_bot _ _
  · have : l.NeBot := ⟨hl⟩
    have hc : 0 < c := pos_const_of_isEquivalent_mul_rpow_log hX hY hXY
    have hlog := isEquivalent_log_of_isEquivalent_mul_rpow_log hX hY hα hXY
    have hpos : ∀ᶠ t in l, 0 < α * Real.log (Y t) := by
      filter_upwards [hY.eventually_gt_atTop 1] with t ht
      exact mul_pos hα (Real.log_pos ht)
    have hlog_rpow :
        (fun t ↦ (Real.log (X t)) ^ θ) ~[l] fun t ↦ α ^ θ * (Real.log (Y t)) ^ θ := by
      refine (isEquivalent_rpow_of_isEquivalent hlog hpos θ).congr_right ?_
      filter_upwards [hY.eventually_gt_atTop 1] with t ht
      exact Real.mul_rpow hα.le (Real.log_pos ht).le
    have hcomb := ((IsEquivalent.refl (u := fun _ : ι ↦ c⁻¹ * α ^ θ)).mul hXY).div hlog_rpow
    refine (hcomb.congr_right ?_).symm
    filter_upwards [hY.eventually_gt_atTop 1] with t ht
    have hc0 : c ≠ 0 := hc.ne'
    have hα0 : α ^ θ ≠ 0 := (Real.rpow_pos_of_pos hα θ).ne'
    have hlog0 : (Real.log (Y t)) ^ θ ≠ 0 := (Real.rpow_pos_of_pos (Real.log_pos ht) θ).ne'
    simp only [Pi.mul_apply, Pi.div_apply]
    field_simp

/-- Direct inversion for $Y$ when $X \sim c Y^\alpha (\log Y)^\theta$ with $X, Y \to +\infty$ and
$\alpha > 0$: $Y \sim (c^{-1} \alpha^\theta X / (\log X)^\theta)^{1 / \alpha}$. -/
theorem isEquivalent_of_isEquivalent_mul_rpow_log {ι : Type*} {l : Filter ι} {X Y : ι → ℝ}
    {c α θ : ℝ} (hX : Tendsto X l atTop) (hY : Tendsto Y l atTop) (hα : 0 < α)
    (hXY : X ~[l] fun t ↦ c * Y t ^ α * (Real.log (Y t)) ^ θ) :
    Y ~[l] fun t ↦ (c⁻¹ * α ^ θ * X t / (Real.log (X t)) ^ θ) ^ α⁻¹ := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · exact isLittleO_bot _ _
  · have : l.NeBot := ⟨hl⟩
    have hc : 0 < c := pos_const_of_isEquivalent_mul_rpow_log hX hY hXY
    have hrpow := isEquivalent_rpow_of_isEquivalent_mul_rpow_log hX hY hα hXY
    have hrhs_pos : ∀ᶠ t in l, 0 < c⁻¹ * α ^ θ * X t / (Real.log (X t)) ^ θ := by
      filter_upwards [hX.eventually_gt_atTop 1] with t ht
      exact div_pos (mul_pos (mul_pos (inv_pos.mpr hc) (Real.rpow_pos_of_pos hα θ))
        (zero_lt_one.trans ht)) (Real.rpow_pos_of_pos (Real.log_pos ht) θ)
    refine (isEquivalent_rpow_of_isEquivalent hrpow hrhs_pos α⁻¹).congr_left ?_
    filter_upwards [hY.eventually_gt_atTop 0] with t ht
    rw [← Real.rpow_mul ht.le, mul_inv_cancel₀ hα.ne', Real.rpow_one]

/-- Ratio-limit form of logarithmic asymptotic inversion: if $X, Y \to +\infty$ along $l$,
$\alpha > 0$, and $X \sim c Y^\alpha (\log Y)^\theta$, then $\log X / (\alpha \log Y) \to 1$. -/
theorem tendsto_log_div_of_isEquivalent_mul_rpow_log {ι : Type*} {l : Filter ι}
    {X Y : ι → ℝ} {c α θ : ℝ} (hX : Tendsto X l atTop) (hY : Tendsto Y l atTop) (hα : 0 < α)
    (hXY : X ~[l] fun t ↦ c * Y t ^ α * (Real.log (Y t)) ^ θ) :
    Tendsto (fun t ↦ Real.log (X t) / (α * Real.log (Y t))) l (𝓝 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp
    (isEquivalent_log_of_isEquivalent_mul_rpow_log hX hY hα hXY)
  filter_upwards [hY.eventually_gt_atTop 1] with t ht
  exact mul_ne_zero hα.ne' (Real.log_pos ht).ne'

/-- Ratio-limit form of power-logarithmic asymptotic inversion: if $l$ is a nontrivial filter,
$X, Y \to +\infty$ along $l$, $\alpha > 0$, and $X \sim c Y^\alpha (\log Y)^\theta$, then
$Y^\alpha / (c^{-1} \alpha^\theta X / (\log X)^\theta) \to 1$. -/
theorem tendsto_rpow_div_of_isEquivalent_mul_rpow_log {ι : Type*} {l : Filter ι} [l.NeBot]
    {X Y : ι → ℝ} {c α θ : ℝ} (hX : Tendsto X l atTop) (hY : Tendsto Y l atTop) (hα : 0 < α)
    (hXY : X ~[l] fun t ↦ c * Y t ^ α * (Real.log (Y t)) ^ θ) :
    Tendsto (fun t ↦ Y t ^ α / (c⁻¹ * α ^ θ * X t / (Real.log (X t)) ^ θ)) l (𝓝 1) := by
  have hc : 0 < c := pos_const_of_isEquivalent_mul_rpow_log hX hY hXY
  refine (isEquivalent_iff_tendsto_one ?_).mp
    (isEquivalent_rpow_of_isEquivalent_mul_rpow_log hX hY hα hXY)
  filter_upwards [hX.eventually_gt_atTop 1] with t ht
  exact (div_pos (mul_pos (mul_pos (inv_pos.mpr hc) (Real.rpow_pos_of_pos hα θ))
    (zero_lt_one.trans ht)) (Real.rpow_pos_of_pos (Real.log_pos ht) θ)).ne'

/-! ### Bridge from the Prime Ideal Theorem over $\mathbb{Q}$ to Chebyshev and prime counting -/

/-- Over $\mathbb{Q}$, the von Mangoldt coefficient of `Set.univ` coincides with Mathlib's
arithmetic von Mangoldt function $\Lambda$. -/
private theorem primeVonMangoldtCoeff_rat_univ_eq (m : ℕ) :
    TauCeti.primeVonMangoldtCoeff ℚ Set.univ m = ArithmeticFunction.vonMangoldt m := by
  by_cases hm : IsPrimePow m
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hm
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    rw [← hv, TauCeti.primeVonMangoldtCoeff_rat_natGenerator_pow Set.univ v hk,
      ite_eq_left (Set.mem_univ v), hv, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · rw [TauCeti.primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hm,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm]

/-- Over $\mathbb{Q}$, `TauCeti.primePsi ℚ Set.univ` at a natural number agrees with
`Chebyshev.psi`. -/
private theorem primePsi_rat_univ_natCast (n : ℕ) :
    TauCeti.primePsi ℚ Set.univ (n : ℝ) = Chebyshev.psi (n : ℝ) := by
  rw [TauCeti.primePsi_natCast_eq_sum_range, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
    Nat.range_succ_eq_Icc_zero]
  exact Finset.sum_congr rfl fun m _ ↦ primeVonMangoldtCoeff_rat_univ_eq m

/-- Over $\mathbb{Q}$, `TauCeti.primePsi ℚ Set.univ` agrees with `Chebyshev.psi` at every real
cutoff. -/
private theorem primePsi_rat_univ_eq_chebyshev_psi (x : ℝ) :
    TauCeti.primePsi ℚ Set.univ x = Chebyshev.psi x := by
  rcases lt_or_ge x 2 with hx | hx
  · rw [TauCeti.primePsi_eq_zero_of_lt_two Set.univ hx, Chebyshev.psi_eq_zero_of_lt_two hx]
  · rw [TauCeti.primePsi_eq_sum_range, ← TauCeti.primePsi_natCast_eq_sum_range,
      primePsi_rat_univ_natCast, ← Chebyshev.psi_eq_psi_coe_floor]

/-- Over $\mathbb{Q}$, `TauCeti.primeCount ℚ Set.univ u` equals `(Nat.primeCounting ⌊u⌋₊ : ℝ)`. -/
private theorem primeCount_rat_univ_eq_primeCounting (u : ℝ) :
    TauCeti.primeCount ℚ Set.univ u = (Nat.primeCounting ⌊u⌋₊ : ℝ) := by
  classical
  rcases lt_or_ge u 2 with hu | hu
  · rw [TauCeti.primeCount_eq_zero_of_lt_two Set.univ hu]
    have hfl : ⌊u⌋₊ ≤ 1 := by
      rcases lt_or_ge u 0 with hu0 | hu0
      · simp [Nat.floor_of_nonpos hu0.le]
      · have hlt : ⌊u⌋₊ < 2 := (Nat.floor_lt hu0).mpr (by norm_num [hu])
        omega
    simp [Nat.primeCounting_eq_zero_iff.mpr hfl]
  · have hu0 : 0 ≤ u := by linarith
    rw [TauCeti.primeCount_eq_card Set.univ u, Finset.filter_true_of_mem fun _ _ ↦ Set.mem_univ _,
      ← Nat.primesLE_card_eq_primeCounting]
    congr 1
    refine Finset.card_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_
    · intro v hv
      rw [TauCeti.mem_normLE] at hv
      refine Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hu0).mpr hv, ?_⟩
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    · intro v₁ _ v₂ _ hnorm
      apply IsDedekindDomain.HeightOneSpectrum.ext
      rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v₁.asIdeal,
        ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v₂.asIdeal, hnorm]
    · intro p hp
      rw [Nat.mem_primesLE] at hp
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2
      refine ⟨v, ?_, hv⟩
      rw [TauCeti.mem_normLE, hv]
      exact (Nat.cast_le.mpr hp.1).trans (Nat.floor_le hu0)

/-- Chebyshev's function $\psi(x)$ satisfies $\psi(x) \sim x$ as $x \to +\infty$. -/
theorem isEquivalent_chebyshev_psi :
    Chebyshev.psi ~[atTop] fun x : ℝ ↦ x :=
  (TauCeti.primeIdealTheorem ℚ).1.congr_left
    (Eventually.of_forall primePsi_rat_univ_eq_chebyshev_psi)

/-- Chebyshev's function $\vartheta(x)$ satisfies $\vartheta(x) \sim x$ as $x \to +\infty$. -/
theorem isEquivalent_chebyshev_theta :
    Chebyshev.theta ~[atTop] fun x : ℝ ↦ x := by
  have hlog : Real.log =o[atTop] fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hsqrt_log : (fun x : ℝ ↦ 2 * Real.sqrt x * Real.log x) =o[atTop] fun x : ℝ ↦ x := by
    have hmul := (isBigO_refl (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) atTop).mul_isLittleO hlog
    refine (hmul.const_mul_left 2).congr' ?_ ?_
    · filter_upwards with x; rw [Real.sqrt_eq_rpow, mul_assoc]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; rw [← Real.rpow_add hx]; norm_num
  have hdiff : (fun x : ℝ ↦ Chebyshev.theta x - Chebyshev.psi x) =o[atTop] fun x : ℝ ↦ x := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) hsqrt_log
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hrhs_nn : 0 ≤ 2 * Real.sqrt x * Real.log x :=
      mul_nonneg (by positivity) (Real.log_nonneg hx)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hrhs_nn]
    exact Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
  have hθψ : Chebyshev.theta ~[atTop] Chebyshev.psi :=
    hdiff.trans_isEquivalent isEquivalent_chebyshev_psi.symm
  exact hθψ.trans isEquivalent_chebyshev_psi

/-- The prime counting function at real cutoffs satisfies $\pi(\lfloor u \rfloor_+) \sim u / \log u$
as $u \to +\infty$. -/
theorem isEquivalent_primeCounting_floor :
    (fun u : ℝ ↦ (Nat.primeCounting ⌊u⌋₊ : ℝ)) ~[atTop] fun u : ℝ ↦ u / Real.log u :=
  (TauCeti.primeCount_univ_isEquivalent_div_log ℚ).congr_left
    (Eventually.of_forall primeCount_rat_univ_eq_primeCounting)

/-- The prime counting function on $\mathbb{N}$ satisfies $\pi(n) \sim n / \log n$ as
$n \to +\infty$. -/
theorem isEquivalent_primeCounting :
    (fun n : ℕ ↦ (Nat.primeCounting n : ℝ)) ~[atTop] fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) :=
  (isEquivalent_primeCounting_floor.comp_tendsto tendsto_natCast_atTop_atTop).congr_left
    (Eventually.of_forall fun n ↦ by simp [Function.comp_apply])

/-! ### Prime Number Theorem forms for $\mathrm{lcm}(1, \dots, k)$, $p_k$, and $\sum \log p_i$ -/

/-- The logarithm of the least common multiple of $\{1, \dots, k\}$ satisfies
$\log \mathrm{lcm}(1, \dots, k) \sim k$ as $k \to +\infty$. -/
theorem isEquivalent_log_lcmUpto :
    (fun k : ℕ ↦ Real.log (Nat.lcmUpto k : ℝ)) ~[atTop] fun k : ℕ ↦ (k : ℝ) :=
  (isEquivalent_chebyshev_psi.comp_tendsto tendsto_natCast_atTop_atTop).congr_left
    (Eventually.of_forall Chebyshev.psi_eq_log_lcmUpto)

/-- Ratio-limit form of the least-common-multiple Prime Number Theorem:
$\log \mathrm{lcm}(1, \dots, k) / k \to 1$ as $k \to +\infty$. -/
theorem tendsto_log_lcmUpto_div :
    Tendsto (fun k : ℕ ↦ Real.log (Nat.lcmUpto k : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_log_lcmUpto
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact Nat.cast_ne_zero.mpr (by omega)

/-- The $1$-indexed prime sequence cast to $\mathbb{R}$ tends to $+\infty$. -/
private theorem tendsto_nthPrimeOne_real_atTop :
    Tendsto (fun k : ℕ ↦ (Nat.nthPrimeOne k : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ Nat.cast_le.mpr (Nat.le_nthPrimeOne k)) tendsto_natCast_atTop_atTop

/-- The $k$-th prime in the $1$-indexed prime sequence satisfies $p_k \sim k \log k$ as
$k \to +\infty$. -/
theorem isEquivalent_nthPrimeOne :
    (fun k : ℕ ↦ (Nat.nthPrimeOne k : ℝ)) ~[atTop] fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ) := by
  have hpi := isEquivalent_primeCounting_floor.comp_tendsto tendsto_nthPrimeOne_real_atTop
  have hk_equiv :
      (fun k : ℕ ↦ (k : ℝ)) ~[atTop]
        fun k : ℕ ↦
          (1 : ℝ) * (Nat.nthPrimeOne k : ℝ) ^ (1 : ℝ) *
            (Real.log (Nat.nthPrimeOne k : ℝ)) ^ (-1 : ℝ) := by
    refine (hpi.congr_left ?_).congr_right ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      simp only [Function.comp_apply, Nat.floor_natCast]
      rw [Nat.nthPrimeOne_def, Nat.primeCounting_nth_prime]
      exact_mod_cast Nat.sub_add_cancel hk
    · filter_upwards with k
      simp only [Function.comp_apply, one_mul, Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
  have hinv := isEquivalent_rpow_of_isEquivalent_mul_rpow_log tendsto_natCast_atTop_atTop
    tendsto_nthPrimeOne_real_atTop zero_lt_one hk_equiv
  refine (hinv.congr_left (Eventually.of_forall fun k ↦ Real.rpow_one _)).congr_right ?_
  filter_upwards [eventually_ge_atTop 2] with k _
  rw [inv_one, Real.one_rpow, one_mul, one_mul, Real.rpow_neg_one, div_inv_eq_mul]

/-- Ratio-limit form of the $k$-th prime asymptotic: $p_k / (k \log k) \to 1$ as
$k \to +\infty$. -/
theorem tendsto_nthPrimeOne_div :
    Tendsto (fun k : ℕ ↦ (Nat.nthPrimeOne k : ℝ) / ((k : ℝ) * Real.log (k : ℝ))) atTop (𝓝 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_nthPrimeOne
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Real.log_pos (by exact_mod_cast hk)).ne'

/-- The logarithm of the $k$-th prime satisfies $\log p_k \sim \log k$ as $k \to +\infty$. -/
theorem isEquivalent_log_nthPrimeOne :
    (fun k : ℕ ↦ Real.log (Nat.nthPrimeOne k : ℝ)) ~[atTop] fun k : ℕ ↦ Real.log (k : ℝ) := by
  have hk_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ)) atTop atTop :=
    isEquivalent_nthPrimeOne.tendsto_atTop tendsto_nthPrimeOne_real_atTop
  have hlog := isEquivalent_log_of_isEquivalent isEquivalent_nthPrimeOne hk_atTop
  have hrem :
      (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) =o[atTop] fun k : ℕ ↦ Real.log (k : ℝ) :=
    Real.isLittleO_log_id_atTop.comp_tendsto
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine hlog.trans ((IsEquivalent.refl.add_isLittleO hrem).congr_left ?_)
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  rw [Pi.add_apply, Real.log_mul hk_pos.ne' hlog_pos.ne']

/-- Ratio-limit form of the logarithmic prime asymptotic: $\log p_k / \log k \to 1$ as
$k \to +\infty$. -/
theorem tendsto_log_nthPrimeOne_div :
    Tendsto (fun k : ℕ ↦ Real.log (Nat.nthPrimeOne k : ℝ) / Real.log (k : ℝ)) atTop (𝓝 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_log_nthPrimeOne
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact (Real.log_pos (by exact_mod_cast hk)).ne'

/-- For $k \ge 1$, the sum of $\log p_i$ over $1 \le i \le k$ equals $\vartheta(p_k)$. -/
private theorem sum_log_nthPrimeOne_eq_theta {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, Real.log (Nat.nthPrimeOne i : ℝ) =
      Chebyshev.theta (Nat.nthPrimeOne k : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log,
    Nat.sum_primesLE_eq_sum_range_nth (fun p ↦ Real.log (p : ℝ)),
    Nat.nthPrimeOne_def, Nat.primeCounting_nth_prime, Nat.sub_add_cancel hk]
  refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro i hi; rw [Finset.mem_Icc] at hi; omega
  · intro j _; omega
  · intro i _; rfl

/-- The sum of the logarithms of the first $k$ primes satisfies
$\sum_{i=1}^k \log p_i \sim k \log k$ as $k \to +\infty$. -/
theorem isEquivalent_sum_log_nthPrimeOne :
    (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, Real.log (Nat.nthPrimeOne i : ℝ)) ~[atTop]
      fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ) := by
  have htheta := isEquivalent_chebyshev_theta.comp_tendsto tendsto_nthPrimeOne_real_atTop
  have h1 :
      (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, Real.log (Nat.nthPrimeOne i : ℝ)) ~[atTop]
        fun k : ℕ ↦ (Nat.nthPrimeOne k : ℝ) := by
    refine htheta.congr_left ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (sum_log_nthPrimeOne_eq_theta hk).symm
  exact h1.trans isEquivalent_nthPrimeOne

/-- Ratio-limit form of the prime-logarithm sum asymptotic:
$(\sum_{i=1}^k \log p_i) / (k \log k) \to 1$ as $k \to +\infty$. -/
theorem tendsto_sum_log_nthPrimeOne_div :
    Tendsto
      (fun k : ℕ ↦
        (∑ i ∈ Finset.Icc 1 k, Real.log (Nat.nthPrimeOne i : ℝ)) /
          ((k : ℝ) * Real.log (k : ℝ)))
      atTop (𝓝 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_sum_log_nthPrimeOne
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Real.log_pos (by exact_mod_cast hk)).ne'

/-- The logarithm of the product of the first $k$ primes satisfies
$\log(p_1 \cdots p_k) \sim k \log k$ as $k \to +\infty$. -/
theorem isEquivalent_log_prod_nthPrimeOne :
    (fun k : ℕ ↦ Real.log ((∏ i ∈ Finset.Icc 1 k, Nat.nthPrimeOne i : ℕ) : ℝ)) ~[atTop]
      fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ) := by
  refine isEquivalent_sum_log_nthPrimeOne.congr_left (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [Nat.cast_prod, Real.log_prod]
  intro i _
  exact Nat.cast_ne_zero.mpr (Nat.nthPrimeOne_pos i).ne'

/-- Ratio-limit form of the primorial-logarithm asymptotic:
$\log(p_1 \cdots p_k) / (k \log k) \to 1$ as $k \to +\infty$. -/
theorem tendsto_log_prod_nthPrimeOne_div :
    Tendsto
      (fun k : ℕ ↦
        Real.log ((∏ i ∈ Finset.Icc 1 k, Nat.nthPrimeOne i : ℕ) : ℝ) /
          ((k : ℝ) * Real.log (k : ℝ)))
      atTop (𝓝 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_log_prod_nthPrimeOne
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (Real.log_pos (by exact_mod_cast hk)).ne'

/-! ### Power sums $\sum_{i=1}^k i^\theta$ and $\sum_{i=1}^k p_i^\theta$ for $\theta > -1$ -/

/-- Mean-value step for $x^{\theta + 1} / (\theta + 1)$ on $[n, n + 1]$ for $n \ge 1$. -/
private theorem exists_rpow_eq_diff_div {θ : ℝ} (hθ : -1 < θ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ c ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
      c ^ θ = ((n : ℝ) + 1) ^ (θ + 1) / (θ + 1) - (n : ℝ) ^ (θ + 1) / (θ + 1) := by
  have hθ1 : θ + 1 ≠ 0 := by linarith
  have hn_pos : 0 < (n : ℝ) := by positivity
  let F : ℝ → ℝ := fun x ↦ x ^ (θ + 1) / (θ + 1)
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt F (x ^ θ) x := by
    intro x hx
    have hd := (Real.hasDerivAt_rpow_const (p := θ + 1) (Or.inl hx.ne')).div_const (θ + 1)
    convert hd using 1
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hθ1]
  have hcont : ContinuousOn F (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    fun x hx ↦ (hderiv x (hn_pos.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ x ^ θ) (by linarith) hcont
    (fun x hx ↦ hderiv x (hn_pos.trans hx.1))
  exact ⟨c, hc, by rw [hslope]; simp only [F]; ring⟩

/-- Explicit two-sided telescoping bounds on $\sum_{i=1}^k i^\theta$ for all $\theta > -1$ and
$k \ge 1$. -/
private theorem sum_rpow_bounds {θ : ℝ} (hθ : -1 < θ) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (θ + 1) / (θ + 1) - 1 / (θ + 1) ≤ ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ θ ∧
      ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ θ ≤ (k : ℝ) ^ (θ + 1) / (θ + 1) + 1 + (k : ℝ) ^ θ := by
  have hθ_pos : 0 < θ + 1 := by linarith
  let F : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (θ + 1) / (θ + 1)
  have hF1 : F 1 = 1 / (θ + 1) := by simp [F]
  have hbij : ∑ i ∈ Finset.Icc 2 k, (i : ℝ) ^ θ =
      ∑ j ∈ Finset.Ico 1 k, ((j + 1 : ℕ) : ℝ) ^ θ := by
    refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_ <;> intro x hx
    · rw [Finset.mem_Icc] at hx; rw [Finset.mem_Ico]; omega
    · rw [Finset.mem_Ico] at hx; rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc] at hx; omega
    · omega
    · rw [Finset.mem_Icc] at hx; congr 2; omega
  have hsplit_head : ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ θ =
      1 + ∑ i ∈ Finset.Icc 2 k, (i : ℝ) ^ θ := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc hk, Finset.sum_insert (by simp)]
    simp
  rcases le_or_gt 0 θ with hθ0 | hθ0
  · have hstep : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ θ ≤ F (n + 1) - F n ∧
        F (n + 1) - F n ≤ ((n + 1 : ℕ) : ℝ) ^ θ := by
      intro n hn
      obtain ⟨c, hc, hceq⟩ := exists_rpow_eq_diff_div hθ hn
      have hdiff : F (n + 1) - F n = c ^ θ := by
        simp only [F, Nat.cast_add, Nat.cast_one]; exact hceq.symm
      rw [hdiff]
      have hn0 : 0 ≤ (n : ℝ) := by positivity
      exact ⟨Real.rpow_le_rpow hn0 hc.1.le hθ0,
        Real.rpow_le_rpow (hn0.trans hc.1.le) (by push_cast; exact hc.2.le) hθ0⟩
    constructor
    · have htel : F k - F 1 ≤ ∑ i ∈ Finset.Icc 2 k, (i : ℝ) ^ θ := by
        rw [← Finset.sum_Ico_sub F hk, hbij]
        exact Finset.sum_le_sum fun j hj ↦ (hstep j (Finset.mem_Ico.mp hj).1).2
      rw [← hF1, hsplit_head]
      linarith
    · rcases eq_or_lt_of_le hk with rfl | _
      · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow,
          le_add_iff_nonneg_left]
        positivity
      · have hsplit_tail : ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ θ =
            (∑ i ∈ Finset.Ico 1 k, (i : ℝ) ^ θ) + (k : ℝ) ^ θ := by
          rw [← Finset.insert_right_Ico hk, Finset.sum_insert (by simp), add_comm]
        have htel : ∑ i ∈ Finset.Ico 1 k, (i : ℝ) ^ θ ≤ F k - F 1 := by
          rw [← Finset.sum_Ico_sub F hk]
          exact Finset.sum_le_sum fun i hi ↦ (hstep i (Finset.mem_Ico.mp hi).1).1
        have hF1_pos : 0 < F 1 := by rw [hF1]; positivity
        rw [hsplit_tail]; linarith
  · have hstep : ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℕ) : ℝ) ^ θ ≤ F (n + 1) - F n ∧
        F (n + 1) - F n ≤ (n : ℝ) ^ θ := by
      intro n hn
      obtain ⟨c, hc, hceq⟩ := exists_rpow_eq_diff_div hθ hn
      have hdiff : F (n + 1) - F n = c ^ θ := by
        simp only [F, Nat.cast_add, Nat.cast_one]; exact hceq.symm
      rw [hdiff]
      have hn_pos : 0 < (n : ℝ) := by positivity
      exact ⟨Real.rpow_le_rpow_of_nonpos (hn_pos.trans hc.1) (by push_cast; exact hc.2.le) hθ0.le,
        Real.rpow_le_rpow_of_nonpos hn_pos hc.1.le hθ0.le⟩
    constructor
    · have htel : F (k + 1) - F 1 ≤ ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ θ := by
        rw [← Finset.sum_Ico_sub F (by omega : 1 ≤ k + 1), Finset.Ico_add_one_right_eq_Icc]
        exact Finset.sum_le_sum fun i hi ↦ (hstep i (Finset.mem_Icc.mp hi).1).2
      have hFk_le : F k ≤ F (k + 1) := by simp only [F]; gcongr; exact Nat.le_succ k
      rw [← hF1]; linarith
    · have htel : ∑ i ∈ Finset.Icc 2 k, (i : ℝ) ^ θ ≤ F k - F 1 := by
        rw [← Finset.sum_Ico_sub F hk, hbij]
        exact Finset.sum_le_sum fun j hj ↦ (hstep j (Finset.mem_Ico.mp hj).1).1
      have hF1_pos : 0 < F 1 := by rw [hF1]; positivity
      have hkθ_pos : 0 < (k : ℝ) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
      rw [hsplit_head]; linarith

/-- Uniform upper bound $\sum_{i=1}^m i^\theta \le (1 / (\theta + 1) + 2) m^{\theta + 1}$ for all
$\theta > -1$ and $m \ge 1$. -/
private theorem sum_rpow_le_const_mul {θ : ℝ} (hθ : -1 < θ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ θ ≤ (1 / (θ + 1) + 2) * (m : ℝ) ^ (θ + 1) := by
  have hup := (sum_rpow_bounds hθ hm).2
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ (θ + 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : (0 : ℝ) ≤ θ + 1)
  have hmθ_le : (m : ℝ) ^ θ ≤ (m : ℝ) ^ (θ + 1) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  linarith [show (m : ℝ) ^ (θ + 1) / (θ + 1) = 1 / (θ + 1) * (m : ℝ) ^ (θ + 1) by ring]

/-- For every real exponent $\theta > -1$, the power sum $\sum_{i=1}^k i^\theta$ satisfies
$\sum_{i=1}^k i^\theta \sim \frac{1}{\theta + 1} k^{\theta + 1}$ as $k \to +\infty$. -/
theorem isEquivalent_sum_rpow {θ : ℝ} (hθ : -1 < θ) :
    (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ θ) ~[atTop]
      fun k : ℕ ↦ 1 / (θ + 1) * (k : ℝ) ^ (θ + 1) := by
  have hθ_pos : 0 < θ + 1 := by linarith
  have hdiff :
      (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ θ - 1 / (θ + 1) * (k : ℝ) ^ (θ + 1)) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (θ + 1) := by
    have h1 : (fun _ : ℕ ↦ (1 / (θ + 1) + 1 : ℝ)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (θ + 1) :=
      isLittleO_const_of_tendsto_atTop
        ((tendsto_rpow_atTop hθ_pos).comp tendsto_natCast_atTop_atTop) _
    have h2 : (fun k : ℕ ↦ (k : ℝ) ^ θ) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (θ + 1) := by
      refine isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with k hk h0
        exact ((Real.rpow_pos_of_pos (by positivity : 0 < (k : ℝ)) _).ne' h0).elim
      · have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        rw [← Real.rpow_sub (by positivity : 0 < (k : ℝ))]
        ring_nf
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) (h1.add h2)
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨hlo, hhi⟩ := sum_rpow_bounds hθ hk
    have hpos_rhs : 0 ≤ 1 / (θ + 1) + 1 + (k : ℝ) ^ θ := by positivity
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos_rhs, abs_le]
    constructor <;> linarith [show (k : ℝ) ^ (θ + 1) / (θ + 1) =
      1 / (θ + 1) * (k : ℝ) ^ (θ + 1) by ring,
      show 0 ≤ (k : ℝ) ^ θ by positivity, show 0 < 1 / (θ + 1) by positivity]
  exact hdiff.const_mul_right (one_div_ne_zero hθ_pos.ne')

/-- Specialization of power-sum asymptotics at $\theta = 1 / 2$:
$\sum_{i=1}^k \sqrt{i} \sim \frac{2}{3} k^{3 / 2}$ as $k \to +\infty$. -/
theorem isEquivalent_sum_sqrt :
    (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, Real.sqrt (i : ℝ)) ~[atTop]
      fun k : ℕ ↦ (2 / 3 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) := by
  have h := isEquivalent_sum_rpow (θ := 1 / 2) (by norm_num)
  refine (h.congr_left (Eventually.of_forall fun k ↦ ?_)).congr_right
    (Eventually.of_forall fun k ↦ ?_)
  · exact Finset.sum_congr rfl fun i _ ↦ (Real.sqrt_eq_rpow (i : ℝ)).symm
  · norm_num

/-- Helper: $\log k > 1$ for every integer $k \ge 3$, and splitting $\sum_{i=1}^k$ at $m \le k$. -/
private theorem log_natCast_gt_one {k : ℕ} (hk : 3 ≤ k) : 1 < Real.log (k : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  exact Real.exp_one_lt_three.trans_le (by exact_mod_cast hk)

private theorem sum_Icc_one_split (f : ℕ → ℝ) {m k : ℕ} (hmk : m ≤ k) :
    (∑ i ∈ Finset.Icc 1 m, f i) + (∑ i ∈ Finset.Ioc m k, f i) = ∑ i ∈ Finset.Icc 1 k, f i := by
  have h1 : Finset.Icc 1 m = Finset.Ioc 0 m := by ext i; simp [Nat.succ_le_iff]
  have h2 : Finset.Icc 1 k = Finset.Ioc 0 k := by ext i; simp [Nat.succ_le_iff]
  rw [h1, h2]
  exact Finset.sum_Ioc_consecutive f (Nat.zero_le m) hmk

/-- Auxiliary cutoff sequence $m_B(k) = \lfloor k / (\log k)^B \rfloor_+$ tending to $+\infty$
for every natural exponent $B$. -/
private theorem tendsto_cutoff_atTop (B : ℕ) :
    Tendsto (fun k : ℕ ↦ ⌊(k : ℝ) / (Real.log (k : ℝ)) ^ B⌋₊) atTop atTop := by
  have hreal : Tendsto (fun x : ℝ ↦ x / (Real.log x) ^ B) atTop atTop := by
    have hlo : (fun x : ℝ ↦ (Real.log x) ^ (B : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
      isLittleO_log_rpow_rpow_atTop (B : ℝ) (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hlo.bound zero_lt_one, eventually_ge_atTop (3 : ℝ)] with x hx hx3
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hpow_pos : 0 < (Real.log x) ^ B := pow_pos hlog_pos B
    have hx_pos : 0 < x := by linarith
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), Real.rpow_natCast] at hx
    rw [le_div_iff₀ hpow_pos]
    calc
      x ^ (1 / 2 : ℝ) * (Real.log x) ^ B ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by gcongr
      _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
  have hseq := hreal.comp tendsto_natCast_atTop_atTop
  rw [tendsto_atTop_atTop] at hseq ⊢
  intro b
  obtain ⟨K, hK⟩ := hseq (b : ℝ)
  exact ⟨K, fun k hk ↦ Nat.le_floor (hK k hk)⟩

/-- Upper bound $(m_B(k))^{\theta + 1} \le k^{\theta + 1} / (\log k)^{B(\theta + 1)}$ for
$k \ge 3$ and $\theta > -1$. -/
private theorem cutoff_rpow_le {θ : ℝ} (hθ_pos : 0 < θ + 1) (B : ℕ) {k : ℕ} (hk3 : 3 ≤ k) :
    (⌊(k : ℝ) / (Real.log (k : ℝ)) ^ B⌋₊ : ℝ) ^ (θ + 1) ≤
      (k : ℝ) ^ (θ + 1) / (Real.log (k : ℝ)) ^ ((B : ℝ) * (θ + 1)) := by
  have hlogk_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans (log_natCast_gt_one hk3)
  calc
    (⌊(k : ℝ) / (Real.log (k : ℝ)) ^ B⌋₊ : ℝ) ^ (θ + 1) ≤
        ((k : ℝ) / (Real.log (k : ℝ)) ^ B) ^ (θ + 1) :=
      Real.rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) hθ_pos.le
    _ = (k : ℝ) ^ (θ + 1) / (Real.log (k : ℝ)) ^ ((B : ℝ) * (θ + 1)) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hlogk_pos.le]

/-- Head estimate for $\sum_{i=1}^{m(k)} p_i^\theta$ when $(B : \mathbb{R})(\theta + 1) >
|\theta| + 1$ and $B \ge 1$. -/
private theorem head_sum_rpow_nthPrimeOne_isLittleO {θ : ℝ} (hθ : -1 < θ) {B : ℕ} (hB1 : 1 ≤ B)
    (hB : |θ| + 1 < (B : ℝ) * (θ + 1)) :
    (fun k : ℕ ↦
        ∑ i ∈ Finset.Icc 1 ⌊(k : ℝ) / (Real.log (k : ℝ)) ^ B⌋₊, (Nat.nthPrimeOne i : ℝ) ^ θ)
      =o[atTop] fun k : ℕ ↦ 1 / (θ + 1) * (k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ := by
  let m : ℕ → ℕ := fun k ↦ ⌊(k : ℝ) / (Real.log (k : ℝ)) ^ B⌋₊
  have hθ_pos : 0 < θ + 1 := by linarith
  have hm_atTop : Tendsto m atTop atTop := tendsto_cutoff_atTop B
  suffices h :
      (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 (m k), (Nat.nthPrimeOne i : ℝ) ^ θ) =o[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ by
    refine (h.const_mul_right (one_div_ne_zero hθ_pos.ne')).congr' EventuallyEq.rfl ?_
    filter_upwards with k; ring
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with k hk h0
    have hpos : 0 < (k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_pos_of_pos (zero_lt_one.trans (log_natCast_gt_one hk)) _)
    exact (hpos.ne' h0).elim
  · rcases le_or_gt 0 θ with hθ0 | hθ0
    · have hp_bound :
          ∀ᶠ n : ℕ in atTop, (Nat.nthPrimeOne n : ℝ) ≤ 2 * (n : ℝ) * Real.log (n : ℝ) := by
        filter_upwards [tendsto_nthPrimeOne_div.eventually
          (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)), eventually_ge_atTop 2] with n hn hn2
        have hden : 0 < (n : ℝ) * Real.log (n : ℝ) :=
          mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hn2))
        have hlt : (Nat.nthPrimeOne n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) < 2 := hn
        rw [div_lt_iff₀ hden] at hlt; linarith
      have hexp_pos : 0 < (B : ℝ) * (θ + 1) := mul_pos (by exact_mod_cast hB1) hθ_pos
      have hdecay :
          Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ θ * (Real.log (k : ℝ)) ^ (-((B : ℝ) * (θ + 1))))
            atTop (𝓝 0) := by
        simpa [Function.comp_def, mul_zero] using
          ((tendsto_rpow_neg_atTop hexp_pos).comp
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul ((2 : ℝ) ^ θ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
      · filter_upwards [eventually_ge_atTop 3] with k hk
        exact div_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity)
          (mul_nonneg (by positivity)
            (Real.rpow_nonneg (zero_lt_one.trans (log_natCast_gt_one hk)).le _))
      · filter_upwards [hm_atTop.eventually hp_bound, hm_atTop.eventually_ge_atTop 2,
          eventually_ge_atTop 3] with k hpm hmk2 hk3
        have hlogk_gt1 : 1 < Real.log (k : ℝ) := log_natCast_gt_one hk3
        have hlogk_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans hlogk_gt1
        have hmk_le_k : (m k : ℝ) ≤ (k : ℝ) :=
          (Nat.floor_le (by positivity)).trans
            (div_le_self (by positivity) (one_le_pow₀ hlogk_gt1.le))
        have hpm' : (Nat.nthPrimeOne (m k) : ℝ) ≤ 2 * (m k : ℝ) * Real.log (k : ℝ) :=
          hpm.trans (by gcongr)
        have hsum_le :
            ∑ i ∈ Finset.Icc 1 (m k), (Nat.nthPrimeOne i : ℝ) ^ θ ≤
              (m k : ℝ) * (Nat.nthPrimeOne (m k) : ℝ) ^ θ := by
          calc
            ∑ i ∈ Finset.Icc 1 (m k), (Nat.nthPrimeOne i : ℝ) ^ θ ≤
                ∑ _i ∈ Finset.Icc 1 (m k), (Nat.nthPrimeOne (m k) : ℝ) ^ θ :=
              Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow (by positivity)
                (by exact_mod_cast Nat.nthPrimeOne_le_nthPrimeOne (Finset.mem_Icc.mp hi).2) hθ0
            _ = (m k : ℝ) * (Nat.nthPrimeOne (m k) : ℝ) ^ θ := by simp [Nat.card_Icc]
        have hprod_le :
            (m k : ℝ) * (Nat.nthPrimeOne (m k) : ℝ) ^ θ ≤
              (2 : ℝ) ^ θ * (m k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ := by
          have hrpow := Real.rpow_le_rpow (by positivity) hpm' hθ0
          have h1θ : 1 + θ ≠ 0 := by linarith
          calc
            (m k : ℝ) * (Nat.nthPrimeOne (m k) : ℝ) ^ θ ≤
                (m k : ℝ) * (2 * (m k : ℝ) * Real.log (k : ℝ)) ^ θ := by gcongr
            _ = (2 : ℝ) ^ θ * ((m k : ℝ) * (m k : ℝ) ^ θ) * (Real.log (k : ℝ)) ^ θ := by
              rw [Real.mul_rpow (by positivity) hlogk_pos.le,
                Real.mul_rpow (by positivity) (by positivity)]; ring
            _ = (2 : ℝ) ^ θ * (m k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ := by
              congr 2; rw [← Real.rpow_one_add' (by positivity : 0 ≤ (m k : ℝ)) h1θ, add_comm]
        have hmk_rpow := cutoff_rpow_le hθ_pos B hk3
        rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_pos_of_pos hlogk_pos _))]
        calc
          ∑ i ∈ Finset.Icc 1 (m k), (Nat.nthPrimeOne i : ℝ) ^ θ ≤
              (2 : ℝ) ^ θ * (m k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ :=
            hsum_le.trans hprod_le
          _ ≤ (2 : ℝ) ^ θ *
                ((k : ℝ) ^ (θ + 1) / (Real.log (k : ℝ)) ^ ((B : ℝ) * (θ + 1))) *
                (Real.log (k : ℝ)) ^ θ := by gcongr
          _ = (2 : ℝ) ^ θ * (Real.log (k : ℝ)) ^ (-((B : ℝ) * (θ + 1))) *
                ((k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ) := by
            rw [Real.rpow_neg hlogk_pos.le, div_eq_mul_inv]; ring
    · have hexp_pos : 0 < (B : ℝ) * (θ + 1) + θ := by linarith [neg_le_abs θ]
      let C : ℝ := 1 / (θ + 1) + 2
      have hdecay :
          Tendsto (fun k : ℕ ↦ C * (Real.log (k : ℝ)) ^ (-((B : ℝ) * (θ + 1) + θ)))
            atTop (𝓝 0) := by
        simpa [Function.comp_def, mul_zero] using
          ((tendsto_rpow_neg_atTop hexp_pos).comp
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
      · filter_upwards [eventually_ge_atTop 3] with k hk
        exact div_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity)
          (mul_nonneg (by positivity)
            (Real.rpow_nonneg (zero_lt_one.trans (log_natCast_gt_one hk)).le _))
      · filter_upwards [hm_atTop.eventually_ge_atTop 1, eventually_ge_atTop 3] with k hmk1 hk3
        have hlogk_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans (log_natCast_gt_one hk3)
        have hsum_le :
            ∑ i ∈ Finset.Icc 1 (m k), (Nat.nthPrimeOne i : ℝ) ^ θ ≤ C * (m k : ℝ) ^ (θ + 1) := by
          refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (sum_rpow_le_const_mul hθ hmk1)
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          exact Real.rpow_le_rpow_of_nonpos (by positivity)
            (Nat.cast_le.mpr (Nat.le_nthPrimeOne i)) hθ0.le
        have hmk_rpow := cutoff_rpow_le hθ_pos B hk3
        have hC_pos : 0 < C := by positivity
        rw [div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_pos_of_pos hlogk_pos _))]
        calc
          ∑ i ∈ Finset.Icc 1 (m k), (Nat.nthPrimeOne i : ℝ) ^ θ ≤ C * (m k : ℝ) ^ (θ + 1) :=
            hsum_le
          _ ≤ C * ((k : ℝ) ^ (θ + 1) / (Real.log (k : ℝ)) ^ ((B : ℝ) * (θ + 1))) := by gcongr
          _ = C * (Real.log (k : ℝ)) ^ (-((B : ℝ) * (θ + 1) + θ)) *
                ((k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hlogk_pos.le]
            have hexp :
                (Real.log (k : ℝ)) ^ (-((B : ℝ) * (θ + 1) + θ)) * (Real.log (k : ℝ)) ^ θ =
                  (Real.log (k : ℝ)) ^ (-((B : ℝ) * (θ + 1))) := by
              rw [← Real.rpow_add hlogk_pos]; ring_nf
            rw [← hexp]; ring

/-- Uniform sandwich on $p_i^\theta$ over $i \in (m_B(k), k]$ for sufficiently large $k$. -/
private theorem eventually_tail_term_sandwich {θ δ : ℝ} (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (B : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ i ∈ Finset.Ioc ⌊(k : ℝ) / (Real.log (k : ℝ)) ^ B⌋₊ k,
      (1 - δ) ^ 2 * (Real.log (k : ℝ)) ^ θ * (i : ℝ) ^ θ ≤ (Nat.nthPrimeOne i : ℝ) ^ θ ∧
        (Nat.nthPrimeOne i : ℝ) ^ θ ≤ (1 + δ) ^ 2 * (Real.log (k : ℝ)) ^ θ * (i : ℝ) ^ θ := by
  let m : ℕ → ℕ := fun k ↦ ⌊(k : ℝ) / (Real.log (k : ℝ)) ^ B⌋₊
  have hm_atTop : Tendsto m atTop atTop := tendsto_cutoff_atTop B
  have hcont1 : ContinuousAt (fun x : ℝ ↦ x ^ θ) 1 :=
    Real.continuousAt_rpow_const 1 θ (Or.inl one_ne_zero)
  have hp_rpow :
      Tendsto (fun i : ℕ ↦ ((Nat.nthPrimeOne i : ℝ) / ((i : ℝ) * Real.log (i : ℝ))) ^ θ)
        atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using hcont1.tendsto.comp tendsto_nthPrimeOne_div
  have hlog_ratio_zero :
      Tendsto (fun k : ℕ ↦ (B : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))
        atTop (𝓝 0) :=
    ((Real.isLittleO_log_id_atTop.comp_tendsto
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_left
      (B : ℝ)).tendsto_div_nhds_zero
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont1 δ hδ_pos
  let η' : ℝ := min η (1 / 2)
  have hη'_pos : 0 < η' := lt_min hη_pos (by norm_num)
  obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp
    (hp_rpow.eventually (Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ)))
  filter_upwards [hm_atTop.eventually_ge_atTop (max I₀ 2),
    hlog_ratio_zero.eventually (Ioo_mem_nhds (by linarith : -η' < 0) hη'_pos),
    eventually_ge_atTop 3] with k hmkI hlogr hk3 i hi
  rw [Finset.mem_Ioc] at hi
  have hlogk_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans (log_natCast_gt_one hk3)
  have hi_ge : max I₀ 2 ≤ i := hmkI.trans hi.1.le
  have hi2 : 2 ≤ i := (le_max_right I₀ 2).trans hi_ge
  have hlogi_pos : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast hi2)
  obtain ⟨hpi_lo, hpi_hi⟩ := hI₀ i ((le_max_left I₀ 2).trans hi_ge)
  have hi_gt_div : (k : ℝ) / (Real.log (k : ℝ)) ^ B < (i : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hi.1)
  have hlog_lo :
      Real.log (k : ℝ) - (B : ℝ) * Real.log (Real.log (k : ℝ)) < Real.log (i : ℝ) := by
    have hlt := Real.log_lt_log (by positivity) hi_gt_div
    rwa [Real.log_div (by positivity) (by positivity), Real.log_pow] at hlt
  have hratio_lo : 1 - η' < Real.log (i : ℝ) / Real.log (k : ℝ) := by
    have h1 := div_lt_div_of_pos_right hlog_lo hlogk_pos
    rw [sub_div, div_self hlogk_pos.ne'] at h1
    linarith [hlogr.2]
  have hratio_hi : Real.log (i : ℝ) / Real.log (k : ℝ) ≤ 1 :=
    (div_le_one hlogk_pos).mpr (Real.log_le_log (by positivity) (by exact_mod_cast hi.2))
  have hdist : dist (Real.log (i : ℝ) / Real.log (k : ℝ)) 1 < η := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [min_le_left η (1 / 2)], by linarith [min_le_left η (1 / 2)]⟩
  have hd := hη hdist
  rw [Real.one_rpow, Real.dist_eq] at hd
  obtain ⟨hlog_lo', hlog_hi'⟩ := abs_lt.mp hd
  have hden_i : 0 < (i : ℝ) ^ θ * (Real.log (i : ℝ)) ^ θ :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hlogi_pos _)
  rw [Real.div_rpow (by positivity) (mul_pos (by positivity) hlogi_pos).le,
    Real.mul_rpow (by positivity) hlogi_pos.le, lt_div_iff₀ hden_i] at hpi_lo
  rw [Real.div_rpow (by positivity) (mul_pos (by positivity) hlogi_pos).le,
    Real.mul_rpow (by positivity) hlogi_pos.le, div_lt_iff₀ hden_i] at hpi_hi
  have hlog_rpow_lo : (1 - δ) * (Real.log (k : ℝ)) ^ θ ≤ (Real.log (i : ℝ)) ^ θ := by
    have hlt : 1 - δ < (Real.log (i : ℝ) / Real.log (k : ℝ)) ^ θ := by linarith
    rw [Real.div_rpow hlogi_pos.le hlogk_pos.le,
      lt_div_iff₀ (Real.rpow_pos_of_pos hlogk_pos _)] at hlt
    exact hlt.le
  have hlog_rpow_hi : (Real.log (i : ℝ)) ^ θ ≤ (1 + δ) * (Real.log (k : ℝ)) ^ θ := by
    have hlt : (Real.log (i : ℝ) / Real.log (k : ℝ)) ^ θ < 1 + δ := by linarith
    rw [Real.div_rpow hlogi_pos.le hlogk_pos.le,
      div_lt_iff₀ (Real.rpow_pos_of_pos hlogk_pos _)] at hlt
    exact hlt.le
  have h1δ_nn : 0 ≤ 1 - δ := by linarith
  refine ⟨?_, ?_⟩
  · calc
      (1 - δ) ^ 2 * (Real.log (k : ℝ)) ^ θ * (i : ℝ) ^ θ =
          (1 - δ) * ((i : ℝ) ^ θ * ((1 - δ) * (Real.log (k : ℝ)) ^ θ)) := by ring
      _ ≤ (1 - δ) * ((i : ℝ) ^ θ * (Real.log (i : ℝ)) ^ θ) := by gcongr
      _ ≤ (Nat.nthPrimeOne i : ℝ) ^ θ := hpi_lo.le
  · calc
      (Nat.nthPrimeOne i : ℝ) ^ θ ≤ (1 + δ) * ((i : ℝ) ^ θ * (Real.log (i : ℝ)) ^ θ) := hpi_hi.le
      _ ≤ (1 + δ) * ((i : ℝ) ^ θ * ((1 + δ) * (Real.log (k : ℝ)) ^ θ)) := by gcongr
      _ = (1 + δ) ^ 2 * (Real.log (k : ℝ)) ^ θ * (i : ℝ) ^ θ := by ring

/-- Tail asymptotic for $\sum_{i=m(k)+1}^k p_i^\theta$ for any positive exponent $B \ge 1$. -/
private theorem tail_sum_rpow_nthPrimeOne_isEquivalent {θ : ℝ} (hθ : -1 < θ) {B : ℕ}
    (hB1 : 1 ≤ B) :
    (fun k : ℕ ↦
        ∑ i ∈ Finset.Ioc ⌊(k : ℝ) / (Real.log (k : ℝ)) ^ B⌋₊ k, (Nat.nthPrimeOne i : ℝ) ^ θ)
      ~[atTop] fun k : ℕ ↦ 1 / (θ + 1) * (k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ := by
  let m : ℕ → ℕ := fun k ↦ ⌊(k : ℝ) / (Real.log (k : ℝ)) ^ B⌋₊
  have hθ_pos : 0 < θ + 1 := by linarith
  have hm_atTop : Tendsto m atTop atTop := tendsto_cutoff_atTop B
  have htail_idx :
      Tendsto
        (fun k : ℕ ↦
          (∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) / (1 / (θ + 1) * (k : ℝ) ^ (θ + 1)))
        atTop (𝓝 1) := by
    have hfull :
        Tendsto
          (fun k : ℕ ↦
            (∑ i ∈ Finset.Icc 1 k, (i : ℝ) ^ θ) / (1 / (θ + 1) * (k : ℝ) ^ (θ + 1)))
          atTop (𝓝 1) := by
      refine (isEquivalent_iff_tendsto_one ?_).mp (isEquivalent_sum_rpow hθ)
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)).ne'
    have hhead0 :
        Tendsto
          (fun k : ℕ ↦
            (∑ i ∈ Finset.Icc 1 (m k), (i : ℝ) ^ θ) / (1 / (θ + 1) * (k : ℝ) ^ (θ + 1)))
          atTop (𝓝 0) := by
      let C : ℝ := (1 / (θ + 1) + 2) / (1 / (θ + 1))
      have hexp_pos : 0 < (B : ℝ) * (θ + 1) := mul_pos (by exact_mod_cast hB1) hθ_pos
      have hdecay :
          Tendsto (fun k : ℕ ↦ C * (Real.log (k : ℝ)) ^ (-((B : ℝ) * (θ + 1)))) atTop (𝓝 0) := by
        simpa [Function.comp_def, mul_zero] using
          ((tendsto_rpow_neg_atTop hexp_pos).comp
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with k hk
        exact div_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity) (by positivity)
      · filter_upwards [hm_atTop.eventually_ge_atTop 1, eventually_ge_atTop 3] with k hmk1 hk3
        have hlogk_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans (log_natCast_gt_one hk3)
        have hmk_rpow := cutoff_rpow_le hθ_pos B hk3
        rw [div_le_iff₀ (by positivity : 0 < 1 / (θ + 1) * (k : ℝ) ^ (θ + 1))]
        calc
          ∑ i ∈ Finset.Icc 1 (m k), (i : ℝ) ^ θ ≤ (1 / (θ + 1) + 2) * (m k : ℝ) ^ (θ + 1) :=
            sum_rpow_le_const_mul hθ hmk1
          _ ≤ (1 / (θ + 1) + 2) *
                ((k : ℝ) ^ (θ + 1) / (Real.log (k : ℝ)) ^ ((B : ℝ) * (θ + 1))) := by gcongr
          _ = C * (Real.log (k : ℝ)) ^ (-((B : ℝ) * (θ + 1))) *
                (1 / (θ + 1) * (k : ℝ) ^ (θ + 1)) := by
            simp only [C]; rw [Real.rpow_neg hlogk_pos.le]; field_simp
    have hsub := hfull.sub hhead0
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with k hk3
    have hmk_le_k : m k ≤ k := by
      have hle : (m k : ℝ) ≤ (k : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          (div_le_self (by positivity) (one_le_pow₀ (log_natCast_gt_one hk3).le))
      exact_mod_cast hle
    rw [← sub_div]; congr 1
    linarith [sum_Icc_one_split (fun i ↦ (i : ℝ) ^ θ) hmk_le_k]
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hk)) _)).ne'
  · rw [tendsto_order]
    constructor
    · intro a ha
      rcases le_or_gt a 0 with ha0 | ha0
      · filter_upwards [eventually_ge_atTop 3] with k hk3
        have hlogk_gt1 : 1 < Real.log (k : ℝ) := log_natCast_gt_one hk3
        have hlt_mk_k : m k < k := by
          have hdiv_lt : (k : ℝ) / (Real.log (k : ℝ)) ^ B < (k : ℝ) :=
            div_lt_self (by positivity) (one_lt_pow₀ hlogk_gt1 (by omega))
          exact_mod_cast (Nat.floor_le (by positivity)).trans_lt hdiv_lt
        have hnum_pos : 0 < ∑ i ∈ Finset.Ioc (m k) k, (Nat.nthPrimeOne i : ℝ) ^ θ :=
          Finset.sum_pos' (fun i _ ↦ by positivity)
            ⟨k, Finset.mem_Ioc.mpr ⟨hlt_mk_k, le_rfl⟩,
              Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.nthPrimeOne_pos k)) _⟩
        have hden_pos : 0 < 1 / (θ + 1) * (k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ :=
          mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
            (Real.rpow_pos_of_pos (zero_lt_one.trans hlogk_gt1) _)
        exact ha0.trans_lt (div_pos hnum_pos hden_pos)
      · let δ : ℝ := (1 - a) / 4
        have hδ_pos : 0 < δ := by positivity
        have hδ_le1 : δ ≤ 1 := by simp only [δ]; linarith
        have hcube : a < (1 - δ) ^ 3 := by simp only [δ]; nlinarith [sq_nonneg (1 - a)]
        filter_upwards [eventually_tail_term_sandwich (θ := θ) hδ_pos hδ_le1 B,
          htail_idx.eventually (Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ)),
          eventually_ge_atTop 3] with k hsand hidx hk3
        have hlogk_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans (log_natCast_gt_one hk3)
        have hsum_ge :
            (1 - δ) ^ 2 * (Real.log (k : ℝ)) ^ θ * (∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) ≤
              ∑ i ∈ Finset.Ioc (m k) k, (Nat.nthPrimeOne i : ℝ) ^ θ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ (hsand i hi).1
        have hden1_pos : 0 < 1 / (θ + 1) * (k : ℝ) ^ (θ + 1) := by positivity
        have hlogθ_pos : 0 < (Real.log (k : ℝ)) ^ θ := Real.rpow_pos_of_pos hlogk_pos _
        have hratio_ge :
            (1 - δ) ^ 2 * ((∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) /
                (1 / (θ + 1) * (k : ℝ) ^ (θ + 1))) ≤
              (∑ i ∈ Finset.Ioc (m k) k, (Nat.nthPrimeOne i : ℝ) ^ θ) /
                (1 / (θ + 1) * (k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ) := by
          rw [le_div_iff₀ (mul_pos hden1_pos hlogθ_pos)]
          calc
            (1 - δ) ^ 2 * ((∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) /
                  (1 / (θ + 1) * (k : ℝ) ^ (θ + 1))) *
                (1 / (θ + 1) * (k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ) =
                (1 - δ) ^ 2 * (Real.log (k : ℝ)) ^ θ *
                  (∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) := by field_simp
            _ ≤ ∑ i ∈ Finset.Ioc (m k) k, (Nat.nthPrimeOne i : ℝ) ^ θ := hsum_ge
        have hcube_le :
            (1 - δ) ^ 3 ≤
              (1 - δ) ^ 2 * ((∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) /
                (1 / (θ + 1) * (k : ℝ) ^ (θ + 1))) := by
          calc
            (1 - δ) ^ 3 = (1 - δ) ^ 2 * (1 - δ) := by ring
            _ ≤ (1 - δ) ^ 2 * ((∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) /
                  (1 / (θ + 1) * (k : ℝ) ^ (θ + 1))) := by gcongr; exact hidx.1.le
        exact hcube.trans_le (hcube_le.trans hratio_ge)
    · intro b hb
      let δ : ℝ := min ((b - 1) / 8) 1
      have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
      have hδ_le1 : δ ≤ 1 := min_le_right _ _
      have hcube : (1 + δ) ^ 3 < b := by
        have h8 : 8 * δ ≤ b - 1 := by linarith [min_le_left ((b - 1) / 8) 1]
        have hsq : δ ^ 2 ≤ δ := by nlinarith
        have hcu : δ ^ 3 ≤ δ := by nlinarith
        nlinarith
      filter_upwards [eventually_tail_term_sandwich (θ := θ) hδ_pos hδ_le1 B,
        htail_idx.eventually (Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ)),
        eventually_ge_atTop 3] with k hsand hidx hk3
      have hlogk_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans (log_natCast_gt_one hk3)
      have hsum_le :
          ∑ i ∈ Finset.Ioc (m k) k, (Nat.nthPrimeOne i : ℝ) ^ θ ≤
            (1 + δ) ^ 2 * (Real.log (k : ℝ)) ^ θ * (∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ (hsand i hi).2
      have hden1_pos : 0 < 1 / (θ + 1) * (k : ℝ) ^ (θ + 1) := by positivity
      have hlogθ_pos : 0 < (Real.log (k : ℝ)) ^ θ := Real.rpow_pos_of_pos hlogk_pos _
      have hratio_le :
          (∑ i ∈ Finset.Ioc (m k) k, (Nat.nthPrimeOne i : ℝ) ^ θ) /
              (1 / (θ + 1) * (k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ) ≤
            (1 + δ) ^ 2 * ((∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) /
              (1 / (θ + 1) * (k : ℝ) ^ (θ + 1))) := by
        rw [div_le_iff₀ (mul_pos hden1_pos hlogθ_pos)]
        calc
          ∑ i ∈ Finset.Ioc (m k) k, (Nat.nthPrimeOne i : ℝ) ^ θ ≤
              (1 + δ) ^ 2 * (Real.log (k : ℝ)) ^ θ *
                (∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) := hsum_le
          _ = (1 + δ) ^ 2 * ((∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) /
                (1 / (θ + 1) * (k : ℝ) ^ (θ + 1))) *
              (1 / (θ + 1) * (k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ) := by field_simp
      have hcube_ge :
          (1 + δ) ^ 2 * ((∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) /
              (1 / (θ + 1) * (k : ℝ) ^ (θ + 1))) ≤ (1 + δ) ^ 3 := by
        calc
          (1 + δ) ^ 2 * ((∑ i ∈ Finset.Ioc (m k) k, (i : ℝ) ^ θ) /
              (1 / (θ + 1) * (k : ℝ) ^ (θ + 1))) ≤ (1 + δ) ^ 2 * (1 + δ) := by
            gcongr; exact hidx.2.le
          _ = (1 + δ) ^ 3 := by ring
      exact (hratio_le.trans hcube_ge).trans_lt hcube

/-- For every real exponent $\theta > -1$, the sum of the $\theta$-th powers of the first $k$
primes satisfies $\sum_{i=1}^k p_i^\theta \sim \frac{1}{\theta + 1} k^{\theta + 1} (\log k)^\theta$
as $k \to +\infty$. -/
theorem isEquivalent_sum_rpow_nthPrimeOne {θ : ℝ} (hθ : -1 < θ) :
    (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, (Nat.nthPrimeOne i : ℝ) ^ θ) ~[atTop]
      fun k : ℕ ↦ 1 / (θ + 1) * (k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ := by
  have hθ_pos : 0 < θ + 1 := by linarith
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt ((|θ| + 1) / (θ + 1))
  let B : ℕ := B₀ + 1
  have hB1 : 1 ≤ B := Nat.le_add_left 1 B₀
  have hB : |θ| + 1 < (B : ℝ) * (θ + 1) := by
    rw [div_lt_iff₀ hθ_pos] at hB₀
    have hle : (B₀ : ℝ) < (B : ℝ) := by simp [B]
    nlinarith
  refine ((head_sum_rpow_nthPrimeOne_isLittleO hθ hB1 hB).add_isEquivalent
    (tail_sum_rpow_nthPrimeOne_isEquivalent hθ hB1)).congr_left ?_
  filter_upwards [eventually_ge_atTop 3] with k hk3
  rw [Pi.add_apply]
  have hm_le_k : ⌊(k : ℝ) / (Real.log (k : ℝ)) ^ B⌋₊ ≤ k := by
    have hle : (⌊(k : ℝ) / (Real.log (k : ℝ)) ^ B⌋₊ : ℝ) ≤ (k : ℝ) :=
      (Nat.floor_le (by positivity)).trans
        (div_le_self (by positivity) (one_le_pow₀ (log_natCast_gt_one hk3).le))
    exact_mod_cast hle
  exact sum_Icc_one_split (fun i ↦ (Nat.nthPrimeOne i : ℝ) ^ θ) hm_le_k

/-- Ratio-limit form of the prime-power sum asymptotic: for every $\theta > -1$,
$(\sum_{i=1}^k p_i^\theta) / (\frac{1}{\theta + 1} k^{\theta + 1} (\log k)^\theta) \to 1$ as
$k \to +\infty$. -/
theorem tendsto_sum_rpow_nthPrimeOne_div {θ : ℝ} (hθ : -1 < θ) :
    Tendsto
      (fun k : ℕ ↦
        (∑ i ∈ Finset.Icc 1 k, (Nat.nthPrimeOne i : ℝ) ^ θ) /
          (1 / (θ + 1) * (k : ℝ) ^ (θ + 1) * (Real.log (k : ℝ)) ^ θ))
      atTop (𝓝 1) := by
  have hθ_pos : 0 < θ + 1 := by linarith
  refine (isEquivalent_iff_tendsto_one ?_).mp (isEquivalent_sum_rpow_nthPrimeOne hθ)
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hk)) _)).ne'

/-! ### Concrete specializations at $\theta = 1$ and $\theta = 1 / 2$ and universal lower bound -/

/-- The sum of the first $k$ primes satisfies $\sum_{i=1}^k p_i \sim \frac{1}{2} k^2 \log k$ as
$k \to +\infty$. -/
theorem isEquivalent_sum_nthPrimeOne :
    (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, (Nat.nthPrimeOne i : ℝ)) ~[atTop]
      fun k : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by
  have h := isEquivalent_sum_rpow_nthPrimeOne (θ := 1) (by norm_num)
  refine (h.congr_left (Eventually.of_forall fun k ↦ ?_)).congr_right ?_
  · exact Finset.sum_congr rfl fun i _ ↦ Real.rpow_one _
  · filter_upwards [eventually_ge_atTop 1] with k _
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, Real.rpow_one]

/-- Ratio-limit form of the partial-prime-sum asymptotic:
$(\sum_{i=1}^k p_i) / (\frac{1}{2} k^2 \log k) \to 1$ as $k \to +\infty$. -/
theorem tendsto_sum_nthPrimeOne_div :
    Tendsto
      (fun k : ℕ ↦
        (∑ i ∈ Finset.Icc 1 k, (Nat.nthPrimeOne i : ℝ)) /
          ((1 / 2 : ℝ) * (k : ℝ) ^ 2 * Real.log (k : ℝ)))
      atTop (𝓝 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_sum_nthPrimeOne
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact (mul_pos (mul_pos (by positivity) (by positivity))
    (Real.log_pos (by exact_mod_cast hk))).ne'

/-- The sum of the square roots of the first $k$ primes satisfies
$\sum_{i=1}^k \sqrt{p_i} \sim \frac{2}{3} k^{3 / 2} (\log k)^{1 / 2}$ as $k \to +\infty$. -/
theorem isEquivalent_sum_sqrt_nthPrimeOne :
    (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, Real.sqrt (Nat.nthPrimeOne i : ℝ)) ~[atTop]
      fun k : ℕ ↦ (2 / 3 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) * (Real.log (k : ℝ)) ^ (1 / 2 : ℝ) := by
  have h := isEquivalent_sum_rpow_nthPrimeOne (θ := 1 / 2) (by norm_num)
  refine (h.congr_left (Eventually.of_forall fun k ↦ ?_)).congr_right
    (Eventually.of_forall fun k ↦ ?_)
  · exact Finset.sum_congr rfl fun i _ ↦ (Real.sqrt_eq_rpow _).symm
  · norm_num

/-- Ratio-limit form of the prime-square-root sum asymptotic:
$(\sum_{i=1}^k \sqrt{p_i}) / (\frac{2}{3} k^{3 / 2} (\log k)^{1 / 2}) \to 1$ as $k \to +\infty$. -/
theorem tendsto_sum_sqrt_nthPrimeOne_div :
    Tendsto
      (fun k : ℕ ↦
        (∑ i ∈ Finset.Icc 1 k, Real.sqrt (Nat.nthPrimeOne i : ℝ)) /
          ((2 / 3 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) * (Real.log (k : ℝ)) ^ (1 / 2 : ℝ)))
      atTop (𝓝 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_sum_sqrt_nthPrimeOne
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hk)) _)).ne'

/-- Universal positive constant lower bound on partial sums of the primes: there exists
$c_0 > 0$ such that $c_0 l^2 \log l \le \sum_{i=1}^l p_i$ for every $l \in \mathbb{N}$. -/
theorem exists_pos_mul_sq_log_le_sum_nthPrimeOne :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ l : ℕ,
      c₀ * (l : ℝ) ^ 2 * Real.log (l : ℝ) ≤ ∑ i ∈ Finset.Icc 1 l, (Nat.nthPrimeOne i : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_sum_nthPrimeOne_div.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let L₀ : ℕ := max N 2
  have hL₀2 : 2 ≤ L₀ := le_max_right N 2
  have hdenL₀ : 0 < (L₀ : ℝ) ^ 2 * Real.log (L₀ : ℝ) :=
    mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hL₀2))
  let c₀ : ℝ := min (1 / 4) (2 / ((L₀ : ℝ) ^ 2 * Real.log (L₀ : ℝ)))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (div_pos zero_lt_two hdenL₀)
  refine ⟨c₀, hc₀_pos, fun l ↦ ?_⟩
  rcases lt_or_ge l 2 with hl2 | hl2
  · interval_cases l <;> simp
  · rcases lt_or_ge l L₀ with hlL | hlL
    · have hl_le : (l : ℝ) ^ 2 * Real.log (l : ℝ) ≤ (L₀ : ℝ) ^ 2 * Real.log (L₀ : ℝ) := by
        have hcast : (l : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hlL.le
        have hlog_nonneg : 0 ≤ Real.log (l : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l))
        gcongr
      have hc₀_le : c₀ ≤ 2 / ((L₀ : ℝ) ^ 2 * Real.log (L₀ : ℝ)) := min_le_right _ _
      have hp1_le : (2 : ℝ) ≤ ∑ i ∈ Finset.Icc 1 l, (Nat.nthPrimeOne i : ℝ) := by
        have hmem : (1 : ℕ) ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hle := Finset.single_le_sum (f := fun i : ℕ ↦ (Nat.nthPrimeOne i : ℝ))
          (fun i _ ↦ by positivity) hmem
        simpa [Nat.nthPrimeOne_one] using hle
      calc
        c₀ * (l : ℝ) ^ 2 * Real.log (l : ℝ) = c₀ * ((l : ℝ) ^ 2 * Real.log (l : ℝ)) := by ring
        _ ≤ (2 / ((L₀ : ℝ) ^ 2 * Real.log (L₀ : ℝ))) * ((L₀ : ℝ) ^ 2 * Real.log (L₀ : ℝ)) :=
          mul_le_mul hc₀_le hl_le (mul_nonneg (by positivity)
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l)))) (by positivity)
        _ = 2 := div_mul_cancel₀ 2 hdenL₀.ne'
        _ ≤ ∑ i ∈ Finset.Icc 1 l, (Nat.nthPrimeOne i : ℝ) := hp1_le
    · have hgt : (1 / 2 : ℝ) <
          (∑ i ∈ Finset.Icc 1 l, (Nat.nthPrimeOne i : ℝ)) /
            ((1 / 2 : ℝ) * (l : ℝ) ^ 2 * Real.log (l : ℝ)) :=
        hN l ((le_max_left N 2).trans hlL)
      have hden_pos : 0 < (1 / 2 : ℝ) * (l : ℝ) ^ 2 * Real.log (l : ℝ) :=
        mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hl2))
      rw [lt_div_iff₀ hden_pos] at hgt
      have hc₀_le : c₀ ≤ 1 / 4 := min_le_left _ _
      have hprod_nonneg : 0 ≤ (l : ℝ) ^ 2 * Real.log (l : ℝ) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l)))
      calc
        c₀ * (l : ℝ) ^ 2 * Real.log (l : ℝ) = c₀ * ((l : ℝ) ^ 2 * Real.log (l : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) * ((l : ℝ) ^ 2 * Real.log (l : ℝ)) :=
          mul_le_mul_of_nonneg_right hc₀_le hprod_nonneg
        _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (l : ℝ) ^ 2 * Real.log (l : ℝ)) := by ring
        _ ≤ ∑ i ∈ Finset.Icc 1 l, (Nat.nthPrimeOne i : ℝ) := hgt.le

/-! ### Pairwise-coprime comparison with the first $m$ primes -/

/-- Sorted elements of a finset $S$ of prime numbers are bounded below pointwise by the $0$-indexed
prime enumeration `Nat.nth Nat.Prime`. -/
private theorem nth_prime_le_orderEmbOfFin {m : ℕ} {S : Finset ℕ} (hcard : S.card = m)
    (hprime : ∀ x ∈ S, x.Prime) :
    ∀ n : ℕ, (hn : n < m) → Nat.nth Nat.Prime n ≤ S.orderEmbOfFin hcard ⟨n, hn⟩ := by
  intro n
  induction n with
  | zero =>
    intro hn
    rw [Nat.nth_prime_zero_eq_two]
    exact (hprime _ (Finset.orderEmbOfFin_mem S hcard ⟨0, hn⟩)).two_le
  | succ n ih =>
    intro hn1
    have hn : n < m := Nat.lt_of_succ_lt hn1
    have hlt_emb : S.orderEmbOfFin hcard ⟨n, hn⟩ < S.orderEmbOfFin hcard ⟨n + 1, hn1⟩ :=
      (S.orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
    have hgt : Nat.nth Nat.Prime n < S.orderEmbOfFin hcard ⟨n + 1, hn1⟩ :=
      (ih hn).trans_lt hlt_emb
    have hp : (S.orderEmbOfFin hcard ⟨n + 1, hn1⟩).Prime :=
      hprime _ (Finset.orderEmbOfFin_mem S hcard ⟨n + 1, hn1⟩)
    have hcnt : n + 1 ≤ Nat.count Nat.Prime (S.orderEmbOfFin hcard ⟨n + 1, hn1⟩) := by
      by_contra! hle
      have hmono :
          Nat.nth Nat.Prime (Nat.count Nat.Prime (S.orderEmbOfFin hcard ⟨n + 1, hn1⟩)) ≤
            Nat.nth Nat.Prime n :=
        (Nat.nth_monotone Nat.infinite_setOfPred_prime) (Nat.lt_succ_iff.mp hle)
      rw [Nat.nth_count hp] at hmono
      exact not_le_of_gt hgt hmono
    calc
      Nat.nth Nat.Prime (n + 1) ≤
          Nat.nth Nat.Prime (Nat.count Nat.Prime (S.orderEmbOfFin hcard ⟨n + 1, hn1⟩)) :=
        (Nat.nth_monotone Nat.infinite_setOfPred_prime) hcnt
      _ = S.orderEmbOfFin hcard ⟨n + 1, hn1⟩ := Nat.nth_count hp

/-- If $q_1, \dots, q_m$ are pairwise coprime integers strictly greater than $1$ and
$\Phi : \mathbb{N} \to \mathbb{R}$ is monotone, then
$\sum_{j=1}^m \Phi(p_j) \le \sum_{i=1}^m \Phi(q_i)$. -/
theorem sum_mono_nthPrimeOne_le_of_pairwise_coprime {m : ℕ} {q : Fin m → ℕ}
    (hq : ∀ i, 1 < q i) (hcop : Pairwise (Function.onFun Nat.Coprime q))
    {Φ : ℕ → ℝ} (hΦ : Monotone Φ) :
    ∑ j ∈ Finset.Icc 1 m, Φ (Nat.nthPrimeOne j) ≤ ∑ i : Fin m, Φ (q i) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · let p : Fin m → ℕ := fun i ↦ (q i).minFac
    have hp_prime : ∀ i, (p i).Prime := fun i ↦ Nat.minFac_prime (hq i).ne'
    have hp_le : ∀ i, p i ≤ q i := fun i ↦ Nat.minFac_le (Nat.zero_lt_of_lt (hq i))
    have hp_inj : Function.Injective p := by
      intro i j hij
      by_contra hne
      have hcop_ij : Nat.Coprime (q i) (q j) := hcop hne
      exact (hp_prime i).not_dvd_one
        (hcop_ij.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd (q i)) (hij ▸ Nat.minFac_dvd (q j)))
    let S : Finset ℕ := Finset.univ.image p
    have hcard : S.card = m := by
      rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
    have hS_prime : ∀ x ∈ S, x.Prime := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hp_prime i
    let e : Fin m ↪o ℕ := S.orderEmbOfFin hcard
    have himg_e : Finset.univ.image e = S := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.orderEmbOfFin_mem S hcard k
      · rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin, hcard]
    have hbij_lhs :
        ∑ j ∈ Finset.Icc 1 m, Φ (Nat.nthPrimeOne j) =
          ∑ k : Fin m, Φ (Nat.nth Nat.Prime k.val) := by
      refine Finset.sum_nbij' (fun j ↦ ⟨(j - 1) % m, Nat.mod_lt _ hm⟩) (fun k ↦ k.val + 1)
        ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        simp only [Nat.mod_eq_of_lt (by omega : j - 1 < m)]
        omega
      · intro k _; ext; simp [Nat.mod_eq_of_lt k.isLt]
      · intro j hj
        rw [Finset.mem_Icc] at hj
        simp only [Nat.mod_eq_of_lt (by omega : j - 1 < m), Nat.nthPrimeOne_def]
    calc
      ∑ j ∈ Finset.Icc 1 m, Φ (Nat.nthPrimeOne j) =
          ∑ k : Fin m, Φ (Nat.nth Nat.Prime k.val) := hbij_lhs
      _ ≤ ∑ k : Fin m, Φ (e k) :=
        Finset.sum_le_sum fun k _ ↦ hΦ (nth_prime_le_orderEmbOfFin hcard hS_prime k.val k.isLt)
      _ = ∑ x ∈ S, Φ x := by rw [← himg_e, Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
      _ = ∑ i : Fin m, Φ (p i) := Finset.sum_image fun _ _ _ _ h ↦ hp_inj h
      _ ≤ ∑ i : Fin m, Φ (q i) := Finset.sum_le_sum fun i _ ↦ hΦ (hp_le i)

/-- Specialization of pairwise-coprime prime comparison to natural sums: if $q_1, \dots, q_m > 1$
are pairwise coprime, then $\sum_{j=1}^m p_j \le \sum_{i=1}^m q_i$. -/
theorem sum_nthPrimeOne_le_of_pairwise_coprime {m : ℕ} {q : Fin m → ℕ}
    (hq : ∀ i, 1 < q i) (hcop : Pairwise (Function.onFun Nat.Coprime q)) :
    ∑ j ∈ Finset.Icc 1 m, Nat.nthPrimeOne j ≤ ∑ i : Fin m, q i := by
  have h := sum_mono_nthPrimeOne_le_of_pairwise_coprime hq hcop
    (Φ := fun n : ℕ ↦ (n : ℝ)) (fun _ _ hle ↦ Nat.cast_le.mpr hle)
  exact_mod_cast h

/-- Specialization of pairwise-coprime prime comparison to square-root sums: if
$q_1, \dots, q_m > 1$ are pairwise coprime, then
$\sum_{j=1}^m \sqrt{p_j} \le \sum_{i=1}^m \sqrt{q_i}$. -/
theorem sum_sqrt_nthPrimeOne_le_of_pairwise_coprime {m : ℕ} {q : Fin m → ℕ}
    (hq : ∀ i, 1 < q i) (hcop : Pairwise (Function.onFun Nat.Coprime q)) :
    ∑ j ∈ Finset.Icc 1 m, Real.sqrt (Nat.nthPrimeOne j : ℝ) ≤
      ∑ i : Fin m, Real.sqrt (q i : ℝ) :=
  sum_mono_nthPrimeOne_le_of_pairwise_coprime hq hcop fun _ _ hle ↦
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hle)

/-- Product form of pairwise-coprime prime comparison: if $q_1, \dots, q_m > 1$ are pairwise
coprime, then $\prod_{j=1}^m p_j \le \prod_{i=1}^m q_i$. -/
theorem prod_nthPrimeOne_le_of_pairwise_coprime {m : ℕ} {q : Fin m → ℕ}
    (hq : ∀ i, 1 < q i) (hcop : Pairwise (Function.onFun Nat.Coprime q)) :
    ∏ j ∈ Finset.Icc 1 m, Nat.nthPrimeOne j ≤ ∏ i : Fin m, q i := by
  have hΦ : Monotone (fun n : ℕ ↦ if n = 0 then (-1 : ℝ) else Real.log (n : ℝ)) := by
    intro a b hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact le_rfl
      · simp only [↓reduceIte, hb.ne']
        linarith [Real.log_nonneg (by exact_mod_cast hb : (1 : ℝ) ≤ (b : ℝ))]
    · have hb : 0 < b := ha.trans_le hab
      simp only [ha.ne', hb.ne', ↓reduceIte]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hab)
  have hsum := sum_mono_nthPrimeOne_le_of_pairwise_coprime hq hcop hΦ
  have hlhs :
      ∑ j ∈ Finset.Icc 1 m,
          (if Nat.nthPrimeOne j = 0 then (-1 : ℝ) else Real.log (Nat.nthPrimeOne j : ℝ)) =
        Real.log ((∏ j ∈ Finset.Icc 1 m, Nat.nthPrimeOne j : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [(Nat.nthPrimeOne_pos j).ne']
    · exact fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.nthPrimeOne_pos j).ne'
  have hrhs :
      ∑ i : Fin m, (if q i = 0 then (-1 : ℝ) else Real.log (q i : ℝ)) =
        Real.log ((∏ i : Fin m, q i : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [(Nat.zero_lt_of_lt (hq i)).ne']
    · exact fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt (hq i)).ne'
  rw [hlhs, hrhs] at hsum
  have hprod_lhs_pos : 0 < ∏ j ∈ Finset.Icc 1 m, Nat.nthPrimeOne j :=
    Finset.prod_pos fun j _ ↦ Nat.nthPrimeOne_pos j
  have hprod_rhs_pos : 0 < ∏ i : Fin m, q i :=
    Finset.prod_pos fun i _ ↦ Nat.zero_lt_of_lt (hq i)
  rw [Real.log_le_log_iff (by exact_mod_cast hprod_lhs_pos) (by exact_mod_cast hprod_rhs_pos)]
    at hsum
  exact_mod_cast hsum

end Papers.arxiv_2209_07362
