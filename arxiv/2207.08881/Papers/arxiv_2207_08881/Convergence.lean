module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Fermo, Domenico Mezzanotte, Donatella
   Occorsio, "A product integration rule on equispaced nodes for highly oscillating integrals",
   arXiv:2207.08881, https://arxiv.org/abs/2207.08881. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.IteratedBernsteinConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2207_08881.GaussError
public import Papers.arxiv_2207_08881.ProductRule
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Sobolev Convergence Rates and Combined Product-Rule Error Bounds (`arXiv:2207.08881v1`)

Stability, Ditzian--Totik weighted Sobolev convergence rates, combined discrete product-rule error
bounds, and unconditional uniform convergence as $m \to \infty$ for Luisa Fermo, Domenico
Mezzanotte, and Donatella Occorsio (`arXiv:2207.08881v1`, Sections 3 and 5):

- Supremum-over-degree stability bound
  $\sup_{m \in \mathbb{N}} \|\mathcal{I}_{m, \ell}^\omega(f)\|_{C([-a, a])} \le
  C \|f\|_{C([-a, a])}$ with explicit `BddAbove` certificate (`theorem31_stability`).
- Scale-sharp semi-discrete remainder bound
  $\|\mathcal{R}_{m, \ell}^\omega(f)\|_{C([-a, a])} \le
  C \frac{a \|f\|_{W_r([-a, a])}}{(\sqrt{m})^r}$ with $C > 0$ independent of $a, \omega, m, f$
  (`intervalSupNorm_bernsteinProductRemainder_le_sobolev_sharp`), together with the fixed-interval
  formulation $\|\mathcal{R}_{m, \ell}^\omega(f)\|_{C([-a, a])} \le
  C \left(\frac{a^{r + 1} \|f\|_{W_r([-a, a])}}{(\sqrt{m})^r}\right)$ (`theorem31_convergence`,
  `abs_bernsteinProductRemainder_le_sobolev`) and full stability-plus-convergence statement
  (`theorem31_stability_and_convergence`).
- Combined discrete product-rule error bound
  $$|\mathcal{I}^\omega(f, y) - \widetilde{\mathcal{I}}_{m, \ell}^\omega(f, y)| \le
  C \|f\|_{W_r([-a, a])} \left[\frac{a^{r + 1}}{(\sqrt{m})^r} + m^{3 / 2} \|C_{m, \ell}\|_\infty
  \left(\frac{a}{N} \cdot \frac{m + \omega}{2m - 1}\right)^m\right]$$
  valid for all $m \ge 1$, $f \in W_r([-a, a])$ ($1 \le r \le 2\ell$), and $y \in [-a, a]$
  (`discreteProductRule_error_sobolev`).
- Uniform convergence $\widetilde{\mathcal{I}}_{m, \ell}^\omega(f, \cdot) \to
  \mathcal{I}^\omega(f, \cdot)$ on $[-a, a]$ as $m \to \infty$ for every $a > 0$, $\omega \ge 0$,
  $1 \le r \le 2\ell$, and $f \in W_r([-a, a])$
  (`tendsto_intervalSupNorm_discreteProductRule_error`, `tendstoUniformlyOn_discreteProductRule`).

## Main declarations
- `Papers.arxiv_2207_08881.theorem31_stability`,
  `Papers.arxiv_2207_08881.intervalSupNorm_bernsteinProductRemainder_le_sobolev_sharp`,
  `Papers.arxiv_2207_08881.abs_bernsteinProductRemainder_le_sobolev`,
  `Papers.arxiv_2207_08881.theorem31_convergence`,
  `Papers.arxiv_2207_08881.theorem31_stability_and_convergence`.
- `Papers.arxiv_2207_08881.discreteProductRule_error_sobolev`,
  `Papers.arxiv_2207_08881.tendsto_intervalSupNorm_discreteProductRule_error`,
  `Papers.arxiv_2207_08881.tendstoUniformlyOn_discreteProductRule`.

## Source correspondence
- `FMO2022_2.tex` (`arXiv:2207.08881v1`):
  Theorem 3.1 (`FMO2022_2.tex:222–231`, Eqs. (3.4)–(3.5)) and Section 5 proof of Theorem 3.1
  (`FMO2022_2.tex:335–346`, `theorem31_stability`,
  `intervalSupNorm_bernsteinProductRemainder_le_sobolev_sharp`,
  `abs_bernsteinProductRemainder_le_sobolev`, `theorem31_convergence`,
  `theorem31_stability_and_convergence`),
  Section 3.1 combined error estimate following Eq. (3.7) (`FMO2022_2.tex:261–263`,
  `discreteProductRule_error_sobolev`, `tendsto_intervalSupNorm_discreteProductRule_error`,
  `tendstoUniformlyOn_discreteProductRule`).

## Formalization Notes
- The hypotheses `1 ≤ m` (in `theorem31_convergence`, `discreteProductRule_error_sobolev`, etc.)
  and `0 ≤ ω` (in the Section 3.1 discrete estimates) make explicit the implicit domain conditions
  avoiding division by $(\sqrt{0})^r$ or $2 \cdot 0 - 1$ and ensuring
  $N = \lfloor \omega a / \pi \rfloor + 1 \ge 1$ and $m + \omega \ge 0$ (`FMO2022_2.tex:165,
  227–263`); moreover `discreteProductRule_error_sobolev` holds for every $m \ge 1$, strengthening
  the asymptotic $m > m_0$ phrasing in `FMO2022_2.tex:261`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_08881

open Filter
open scoped Matrix.Norms.Operator Topology

/-! ### 1. Semi-Discrete Stability and Weighted Sobolev Remainder Rates -/

/-- Uniform-over-degree stability of the semi-discrete generalized-Bernstein product integration
rule on $[-a, a]$ ($a > 0$): for every Boolean iteration order $\ell \in \mathbb{N}$, there exists a
strictly positive constant $C > 0$ independent of $m$, $f$, $\omega$, and $\kappa$ such that for all
$\kappa \in \{\sin, \cos\}$, $\omega \in \mathbb{R}$, and $f \in C^0([-a, a])$, the sequence
$\{\|\mathcal{I}_{m, \ell}^\omega(f)\|_{C([-a, a])}\}_{m \in \mathbb{N}}$ is bounded above and
satisfies $\sup_{m \in \mathbb{N}} \|\mathcal{I}_{m, \ell}^\omega(f)\|_{C([-a, a])} \le
C \|f\|_{C([-a, a])}$. -/
theorem theorem31_stability {a : ℝ} (ha : 0 < a) (ℓ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : OscillatoryKernelKind) (ω : ℝ) {f : ℝ → ℝ},
      ContinuousOn f (Set.Icc (-a) a) →
        (∀ m : ℕ, Approximation.intervalSupNorm (-a) a (bernsteinProductRule k a ω m ℓ f) ≤
          C * Approximation.intervalSupNorm (-a) a f) ∧
        BddAbove (Set.range fun m : ℕ ↦
          Approximation.intervalSupNorm (-a) a (bernsteinProductRule k a ω m ℓ f)) ∧
        (⨆ m : ℕ, Approximation.intervalSupNorm (-a) a (bernsteinProductRule k a ω m ℓ f)) ≤
          C * Approximation.intervalSupNorm (-a) a f := by
  let C : ℝ := 2 * a * (2 : ℝ) ^ ℓ
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun k ω {f} hf ↦ ?_⟩
  have hbound : ∀ m : ℕ,
      Approximation.intervalSupNorm (-a) a (bernsteinProductRule k a ω m ℓ f) ≤
        C * Approximation.intervalSupNorm (-a) a f := by
    intro m
    have h1 := intervalSupNorm_bernsteinProductRule_le ha k ω m ℓ hf
    have hle : 2 * a * ((2 : ℝ) ^ ℓ - 1) ≤ C := by simp only [C]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hle (Approximation.intervalSupNorm_nonneg (-a) a f))
  refine ⟨hbound, ⟨C * Approximation.intervalSupNorm (-a) a f, ?_⟩, ciSup_le hbound⟩
  rintro _ ⟨m, rfl⟩
  exact hbound m

/-- Scale-sharp semi-discrete remainder bound on $W_r([-a, a])$ ($0 < r \le 2\ell$) with a
universal constant $C > 0$ depending only on $\ell$ and $r$ (independent of $a, \omega, \kappa, m$,
and $f$):
$$\|\mathcal{R}_{m, \ell}^\omega(f)\|_{C([-a, a])} \le
C \frac{a \|f\|_{W_r([-a, a])}}{(\sqrt{m})^r}.$$ -/
theorem intervalSupNorm_bernsteinProductRemainder_le_sobolev_sharp (ℓ r : ℕ) (hr : 0 < r)
    (hrℓ : r ≤ 2 * ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → ∀ (k : OscillatoryKernelKind) (ω : ℝ) (m : ℕ),
      1 ≤ m → ∀ (f : ℝ → ℝ), Approximation.InDitzianTotikSobolev (-a) a r f →
        Approximation.intervalSupNorm (-a) a (bernsteinProductRemainder k a ω m ℓ f) ≤
          C * (a * Approximation.ditzianTotikSobolevNorm (-a) a r f / (Real.sqrt m) ^ r) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hr1 : 1 ≤ r := by omega
  obtain ⟨C₀, hC₀_pos, hgz⟩ := Approximation.gonska_zhou_iteratedBernstein ℓ r hℓ1 hr1 hrℓ
  refine ⟨2 * C₀, by positivity, fun {a} ha k ω m hm f hf ↦ ?_⟩
  have hab : -a < a := by linarith
  have hrem := intervalSupNorm_bernsteinProductRemainder_le ha k ω m ℓ hf.2.1
  have happr := hgz hab m hm f hf
  calc Approximation.intervalSupNorm (-a) a (bernsteinProductRemainder k a ω m ℓ f)
      ≤ 2 * a * Approximation.intervalSupNorm (-a) a
          (fun x ↦ f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x) := hrem
    _ ≤ 2 * a * (C₀ / (Real.sqrt m) ^ r * Approximation.ditzianTotikSobolevNorm (-a) a r f) :=
        mul_le_mul_of_nonneg_left happr (by positivity)
    _ = (2 * C₀) * (a * Approximation.ditzianTotikSobolevNorm (-a) a r f / (Real.sqrt m) ^ r) := by
        ring

/-- Pointwise semi-discrete remainder bound on $W_r([-a, a])$ ($0 < r \le 2\ell$) for fixed
half-length $a > 0$, with $C > 0$ independent of $m$, $f$, $y$, $\omega$, and $\kappa$:
$$|\mathcal{R}_{m, \ell}^\omega(f, y)| \le
C \left(\frac{a^{r + 1} \|f\|_{W_r([-a, a])}}{(\sqrt{m})^r}\right).$$ -/
theorem abs_bernsteinProductRemainder_le_sobolev {a : ℝ} (ha : 0 < a) (ℓ r : ℕ) (hr : 0 < r)
    (hrℓ : r ≤ 2 * ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : OscillatoryKernelKind) (ω : ℝ) (m : ℕ), 1 ≤ m →
      ∀ (f : ℝ → ℝ), Approximation.InDitzianTotikSobolev (-a) a r f → ∀ y : ℝ,
        |bernsteinProductRemainder k a ω m ℓ f y| ≤
          C * (a ^ (r + 1) * Approximation.ditzianTotikSobolevNorm (-a) a r f /
            (Real.sqrt m) ^ r) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hr1 : 1 ≤ r := by omega
  obtain ⟨C₀, hC₀_pos, hgz⟩ := Approximation.gonska_zhou_iteratedBernstein ℓ r hℓ1 hr1 hrℓ
  refine ⟨2 * C₀ / a ^ r, by positivity, fun k ω m hm f hf y ↦ ?_⟩
  have hab : -a < a := by linarith
  have hrem := abs_bernsteinProductRemainder_le ha k ω m ℓ hf.2.1 y
  have happr := hgz hab m hm f hf
  have har_ne : a ^ r ≠ 0 := pow_ne_zero r ha.ne'
  calc |bernsteinProductRemainder k a ω m ℓ f y|
      ≤ 2 * a * Approximation.intervalSupNorm (-a) a
          (fun x ↦ f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x) := hrem
    _ ≤ 2 * a * (C₀ / (Real.sqrt m) ^ r * Approximation.ditzianTotikSobolevNorm (-a) a r f) :=
        mul_le_mul_of_nonneg_left happr (by positivity)
    _ = (2 * C₀ / a ^ r) *
          (a ^ (r + 1) * Approximation.ditzianTotikSobolevNorm (-a) a r f /
            (Real.sqrt m) ^ r) := by
        rw [pow_succ']
        field_simp [har_ne]

/-- Uniform-norm semi-discrete remainder convergence rate on $W_r([-a, a])$ ($0 < r \le 2\ell$):
for fixed $a > 0$, $\kappa \in \{\sin, \cos\}$, $\omega \in \mathbb{R}$, and $0 < r \le 2\ell$,
there exists a positive constant $C > 0$ independent of $m$ and $f$ such that for all $m \ge 1$ and
$f \in W_r([-a, a])$,
$$\|\mathcal{R}_{m, \ell}^\omega(f)\|_{C([-a, a])} \le
C \left(\frac{a^{r + 1} \|f\|_{W_r([-a, a])}}{(\sqrt{m})^r}\right).$$ -/
theorem theorem31_convergence {a : ℝ} (ha : 0 < a) (k : OscillatoryKernelKind) (ω : ℝ)
    (ℓ r : ℕ) (hr : 0 < r) (hrℓ : r ≤ 2 * ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (f : ℝ → ℝ),
      Approximation.InDitzianTotikSobolev (-a) a r f →
        Approximation.intervalSupNorm (-a) a (bernsteinProductRemainder k a ω m ℓ f) ≤
          C * (a ^ (r + 1) * Approximation.ditzianTotikSobolevNorm (-a) a r f /
            (Real.sqrt m) ^ r) := by
  obtain ⟨C, hC_pos, hpt⟩ := abs_bernsteinProductRemainder_le_sobolev ha ℓ r hr hrℓ
  refine ⟨C, hC_pos, fun m hm f hf ↦ ?_⟩
  have hM_nn : 0 ≤ C * (a ^ (r + 1) * Approximation.ditzianTotikSobolevNorm (-a) a r f /
      (Real.sqrt m) ^ r) :=
    mul_nonneg hC_pos.le (div_nonneg
      (mul_nonneg (pow_nonneg ha.le _) (Approximation.ditzianTotikSobolevNorm_nonneg (-a) a r f))
      (pow_nonneg (Real.sqrt_nonneg _) _))
  exact Approximation.intervalSupNorm_le hM_nn fun y _ ↦ hpt k ω m hm f hf y

/-- Combined stability on $C^0([-a, a])$ and weighted Sobolev convergence rate on $W_r([-a, a])$
($0 < r \le 2\ell$) for the semi-discrete generalized-Bernstein product integration rule. -/
theorem theorem31_stability_and_convergence {a : ℝ} (ha : 0 < a) (k : OscillatoryKernelKind)
    (ω : ℝ) (ℓ r : ℕ) (hr : 0 < r) (hrℓ : r ≤ 2 * ℓ) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc (-a) a) →
      BddAbove (Set.range fun m : ℕ ↦
        Approximation.intervalSupNorm (-a) a (bernsteinProductRule k a ω m ℓ f)) ∧
      (⨆ m : ℕ, Approximation.intervalSupNorm (-a) a (bernsteinProductRule k a ω m ℓ f)) ≤
        C₁ * Approximation.intervalSupNorm (-a) a f) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (f : ℝ → ℝ),
      Approximation.InDitzianTotikSobolev (-a) a r f →
        Approximation.intervalSupNorm (-a) a (bernsteinProductRemainder k a ω m ℓ f) ≤
          C₂ * (a ^ (r + 1) * Approximation.ditzianTotikSobolevNorm (-a) a r f /
            (Real.sqrt m) ^ r)) := by
  obtain ⟨C₁, hC₁, hstab⟩ := theorem31_stability ha ℓ
  refine ⟨⟨C₁, hC₁, fun {f} hf ↦ ⟨(hstab k ω hf).2.1, (hstab k ω hf).2.2⟩⟩,
    theorem31_convergence ha k ω ℓ r hr hrℓ⟩

/-! ### 2. Combined Fully Discrete Product-Rule Error Estimate and Uniform Convergence -/

private lemma intervalSupNorm_le_ditzianTotikSobolevNorm (a b : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    Approximation.intervalSupNorm a b f ≤ Approximation.ditzianTotikSobolevNorm a b r f := by
  rw [Approximation.ditzianTotikSobolevNorm_def]
  linarith [Approximation.ditzianTotikSeminorm_nonneg a b r f]

private lemma mul_sqrt_eq_rpow_three_div_two {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.sqrt m = (m : ℝ) ^ ((3 : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  calc (m : ℝ) * Real.sqrt m
      = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = (m : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hm_pos 1 (1 / 2)).symm
    _ = (m : ℝ) ^ ((3 : ℝ) / 2) := by norm_num

/-- Combined error bound for the fully discrete equispaced product integration rule on
$W_r([-a, a])$ ($1 \le r \le 2\ell$): for $a > 0$, $\omega \ge 0$, $\kappa \in \{\sin, \cos\}$, and
$1 \le r \le 2\ell$, there exists a constant $C > 0$ independent of $m$, $f$, and $y$ such that for
every $m \ge 1$, every $f \in W_r([-a, a])$, and every $y \in [-a, a]$,
$$|\mathcal{I}^\omega(f, y) - \widetilde{\mathcal{I}}_{m, \ell}^\omega(f, y)| \le
C \|f\|_{W_r([-a, a])} \left[\frac{a^{r + 1}}{(\sqrt{m})^r} + m^{\frac{3}{2}} \|C_{m, \ell}\|_\infty
\left(\frac{a}{N} \cdot \frac{m + \omega}{2m - 1}\right)^m\right].$$ -/
theorem discreteProductRule_error_sobolev {a ω : ℝ} (ha : 0 < a) (hω : 0 ≤ ω)
    (k : OscillatoryKernelKind) (ℓ r : ℕ) (hr : 1 ≤ r) (hrℓ : r ≤ 2 * ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (f : ℝ → ℝ),
      Approximation.InDitzianTotikSobolev (-a) a r f →
      ∀ {y : ℝ}, y ∈ Set.Icc (-a) a →
        |oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y| ≤
          C * Approximation.ditzianTotikSobolevNorm (-a) a r f *
            (a ^ (r + 1) / (Real.sqrt m) ^ r +
              (m : ℝ) ^ ((3 : ℝ) / 2) *
                ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
                (a / (subintervalCount a ω : ℝ) *
                  (((m : ℝ) + ω) / (2 * (m : ℝ) - 1))) ^ m) := by
  obtain ⟨C₁, hC₁_pos, hrem⟩ := abs_bernsteinProductRemainder_le_sobolev ha ℓ r hr hrℓ
  let C₂ : ℝ := 8 * a * Real.exp (2 * ω)
  have hC₂_pos : 0 < C₂ := by positivity
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left C₁ C₂)
  refine ⟨C, hC_pos, fun m hm f hf {y} _ ↦ ?_⟩
  let Em : ℝ := 4 * Real.exp (2 * ω) * (a / (subintervalCount a ω : ℝ)) ^ m * Real.sqrt m *
    (((m : ℝ) + ω) / (2 * (m : ℝ) - 1)) ^ m
  have hprop := abs_oscillatoryIntegral_sub_discreteProductRule_le_linftyOpNorm ha k ω m ℓ
    hf.2.1 y (E_m := Em) fun i h ↦ abs_subintervalGaussError_all_le ha hω k hm i h y
  have hrem_y := hrem k ω m hm f hf y
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm_add_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
  have hratio_nn : 0 ≤ ((m : ℝ) + ω) / (2 * (m : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  have hEm_nn : 0 ≤ Em := by
    dsimp only [Em]
    positivity
  have hnorm_le : Approximation.intervalSupNorm (-a) a f ≤
      Approximation.ditzianTotikSobolevNorm (-a) a r f :=
    intervalSupNorm_le_ditzianTotikSobolevNorm (-a) a r f
  have hnorm_nn : 0 ≤ Approximation.ditzianTotikSobolevNorm (-a) a r f :=
    Approximation.ditzianTotikSobolevNorm_nonneg (-a) a r f
  have hmat_nn : 0 ≤ ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ := norm_nonneg _
  have hterm1 : |bernsteinProductRemainder k a ω m ℓ f y| ≤
      C * Approximation.ditzianTotikSobolevNorm (-a) a r f *
        (a ^ (r + 1) / (Real.sqrt m) ^ r) := by
    have hC₁_le : C₁ ≤ C := le_max_left C₁ C₂
    have ht1_nn : 0 ≤ a ^ (r + 1) * Approximation.ditzianTotikSobolevNorm (-a) a r f /
        (Real.sqrt m) ^ r := by positivity
    calc |bernsteinProductRemainder k a ω m ℓ f y|
        ≤ C₁ * (a ^ (r + 1) * Approximation.ditzianTotikSobolevNorm (-a) a r f /
            (Real.sqrt m) ^ r) := hrem_y
      _ ≤ C * (a ^ (r + 1) * Approximation.ditzianTotikSobolevNorm (-a) a r f /
            (Real.sqrt m) ^ r) := mul_le_mul_of_nonneg_right hC₁_le ht1_nn
      _ = C * Approximation.ditzianTotikSobolevNorm (-a) a r f *
            (a ^ (r + 1) / (Real.sqrt m) ^ r) := by ring
  have hterm2 : a * ((m : ℝ) + 1) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
        Approximation.intervalSupNorm (-a) a f * Em ≤
      C * Approximation.ditzianTotikSobolevNorm (-a) a r f *
        ((m : ℝ) ^ ((3 : ℝ) / 2) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
          (a / (subintervalCount a ω : ℝ) *
            (((m : ℝ) + ω) / (2 * (m : ℝ) - 1))) ^ m) := by
    have hC₂_le : C₂ ≤ C := le_max_right C₁ C₂
    have hstep : a * ((m : ℝ) + 1) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
          Approximation.intervalSupNorm (-a) a f * Em ≤
        a * (2 * (m : ℝ)) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
          Approximation.ditzianTotikSobolevNorm (-a) a r f * Em := by
      have hCf_nn : 0 ≤ Approximation.intervalSupNorm (-a) a f :=
        Approximation.intervalSupNorm_nonneg (-a) a f
      gcongr
    refine hstep.trans ?_
    have halg : a * (2 * (m : ℝ)) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
          Approximation.ditzianTotikSobolevNorm (-a) a r f * Em =
        C₂ * Approximation.ditzianTotikSobolevNorm (-a) a r f *
          ((m : ℝ) ^ ((3 : ℝ) / 2) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
            (a / (subintervalCount a ω : ℝ) *
              (((m : ℝ) + ω) / (2 * (m : ℝ) - 1))) ^ m) := by
      dsimp only [C₂, Em]
      rw [mul_pow, ← mul_sqrt_eq_rpow_three_div_two hm]
      ring
    rw [halg]
    have hrhs_nn : 0 ≤ (m : ℝ) ^ ((3 : ℝ) / 2) *
        ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
        (a / (subintervalCount a ω : ℝ) * (((m : ℝ) + ω) / (2 * (m : ℝ) - 1))) ^ m :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) hmat_nn)
        (pow_nonneg (mul_nonneg (div_nonneg ha.le (Nat.cast_nonneg _)) hratio_nn) m)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂_le hnorm_nn) hrhs_nn
  calc |oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y|
      ≤ |bernsteinProductRemainder k a ω m ℓ f y| +
          a * ((m : ℝ) + 1) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
            Approximation.intervalSupNorm (-a) a f * Em := hprop
    _ ≤ C * Approximation.ditzianTotikSobolevNorm (-a) a r f *
          (a ^ (r + 1) / (Real.sqrt m) ^ r) +
        C * Approximation.ditzianTotikSobolevNorm (-a) a r f *
          ((m : ℝ) ^ ((3 : ℝ) / 2) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
            (a / (subintervalCount a ω : ℝ) *
              (((m : ℝ) + ω) / (2 * (m : ℝ) - 1))) ^ m) := add_le_add hterm1 hterm2
    _ = C * Approximation.ditzianTotikSobolevNorm (-a) a r f *
          (a ^ (r + 1) / (Real.sqrt m) ^ r +
            (m : ℝ) ^ ((3 : ℝ) / 2) * ‖Approximation.iteratedBernsteinMatrix (-a) a m ℓ‖ *
              (a / (subintervalCount a ω : ℝ) *
                (((m : ℝ) + ω) / (2 * (m : ℝ) - 1))) ^ m) := by ring

private lemma tendsto_discrete_error_majorant (a ω : ℝ)
    (ℓ r : ℕ) (hr : 1 ≤ r) (C₀ Nf Cf : ℝ) :
    Tendsto (fun m : ℕ ↦
      2 * a * (C₀ * Nf) * ((Real.sqrt m) ^ r)⁻¹ +
        4 * a * ((2 : ℝ) ^ ℓ - 1) * Cf *
          ((2 * (ω * (a / (subintervalCount a ω : ℝ)))) ^ m / (m.factorial : ℝ)))
      atTop (𝓝 0) := by
  have ht1 : Tendsto (fun m : ℕ ↦ ((Real.sqrt m) ^ r)⁻¹) atTop (𝓝 0) :=
    ((Filter.tendsto_pow_atTop (by omega : r ≠ 0)).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have ht2 : Tendsto (fun m : ℕ ↦
      (2 * (ω * (a / (subintervalCount a ω : ℝ)))) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop (2 * (ω * (a / (subintervalCount a ω : ℝ))))
  have h1 := ht1.const_mul (2 * a * (C₀ * Nf))
  have h2 := ht2.const_mul (4 * a * ((2 : ℝ) ^ ℓ - 1) * Cf)
  simpa using h1.add h2

private lemma abs_discreteProductRule_error_le_majorant {a ω : ℝ} (ha : 0 < a) (hω : 0 ≤ ω)
    (k : OscillatoryKernelKind) {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r ≤ 2 * ℓ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {f : ℝ → ℝ},
      Approximation.InDitzianTotikSobolev (-a) a r f → ∀ y : ℝ,
        |oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y| ≤
          2 * a * (C₀ * Approximation.ditzianTotikSobolevNorm (-a) a r f) *
            ((Real.sqrt m) ^ r)⁻¹ +
          4 * a * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f *
            ((2 * (ω * (a / (subintervalCount a ω : ℝ)))) ^ m / (m.factorial : ℝ)) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨C₀, hC₀_pos, hgz⟩ := Approximation.gonska_zhou_iteratedBernstein ℓ r hℓ1 hr hrℓ
  refine ⟨C₀, hC₀_pos, fun {m} hm {f} hf y ↦ ?_⟩
  have hab : -a < a := by linarith
  let X : ℝ := ω * (a / (subintervalCount a ω : ℝ))
  have hX_nn : 0 ≤ X := mul_nonneg hω (div_nonneg ha.le (Nat.cast_nonneg _))
  have hprop := abs_oscillatoryIntegral_sub_discreteProductRule_le_uniform ha k ω m ℓ hf.2.1 y
    (E_m := 4 * X ^ m / (m.factorial : ℝ)) fun i h ↦
      abs_subintervalGaussError_le_factorial ha hω k hm i h y
  have hrem := abs_bernsteinProductRemainder_le ha k ω m ℓ hf.2.1 y
  have happr := hgz hab m hm f hf
  have ht1 : |bernsteinProductRemainder k a ω m ℓ f y| ≤
      2 * a * (C₀ * Approximation.ditzianTotikSobolevNorm (-a) a r f) *
        ((Real.sqrt m) ^ r)⁻¹ := by
    calc |bernsteinProductRemainder k a ω m ℓ f y|
        ≤ 2 * a * Approximation.intervalSupNorm (-a) a
            (fun x ↦ f x - Approximation.iteratedBernsteinOp (-a) a m ℓ f x) := hrem
      _ ≤ 2 * a * (C₀ / (Real.sqrt m) ^ r *
            Approximation.ditzianTotikSobolevNorm (-a) a r f) :=
          mul_le_mul_of_nonneg_left happr (by positivity)
      _ = 2 * a * (C₀ * Approximation.ditzianTotikSobolevNorm (-a) a r f) *
            ((Real.sqrt m) ^ r)⁻¹ := by
          rw [div_eq_mul_inv]
          ring
  have hm_two_pow : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self
  have hpow_nn : 0 ≤ (2 : ℝ) ^ ℓ - 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    linarith
  have hCf_nn : 0 ≤ Approximation.intervalSupNorm (-a) a f :=
    Approximation.intervalSupNorm_nonneg (-a) a f
  have ht2 : a * ((m : ℝ) + 1) * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f *
        (4 * X ^ m / (m.factorial : ℝ)) ≤
      4 * a * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f *
        ((2 * X) ^ m / (m.factorial : ℝ)) := by
    calc a * ((m : ℝ) + 1) * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f *
          (4 * X ^ m / (m.factorial : ℝ))
        ≤ a * (2 : ℝ) ^ m * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f *
            (4 * X ^ m / (m.factorial : ℝ)) := by
          gcongr
      _ = 4 * a * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f *
            (((2 : ℝ) ^ m * X ^ m) / (m.factorial : ℝ)) := by ring
      _ = 4 * a * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f *
            ((2 * X) ^ m / (m.factorial : ℝ)) := by rw [← mul_pow]
  exact hprop.trans (add_le_add ht1 ht2)

/-- Uniform-norm convergence to zero of the fully discrete equispaced product integration rule error
on $[-a, a]$ as $m \to \infty$, valid unconditionally for every $a > 0$, $\omega \ge 0$,
$\kappa \in \{\sin, \cos\}$, $1 \le r \le 2\ell$, and $f \in W_r([-a, a])$:
$$\lim_{m \to \infty}
\|\mathcal{I}^\omega(f) - \widetilde{\mathcal{I}}_{m, \ell}^\omega(f)\|_{C([-a, a])} = 0.$$ -/
theorem tendsto_intervalSupNorm_discreteProductRule_error {a ω : ℝ} (ha : 0 < a) (hω : 0 ≤ ω)
    (k : OscillatoryKernelKind) {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r ≤ 2 * ℓ) {f : ℝ → ℝ}
    (hf : Approximation.InDitzianTotikSobolev (-a) a r f) :
    Tendsto (fun m : ℕ ↦ Approximation.intervalSupNorm (-a) a
      (fun y ↦ oscillatoryIntegral k a ω f y - discreteProductRule k a ω m ℓ f y))
      atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀_pos, hmaj⟩ := abs_discreteProductRule_error_le_majorant ha hω k hr hrℓ
  let B : ℕ → ℝ := fun m ↦
    2 * a * (C₀ * Approximation.ditzianTotikSobolevNorm (-a) a r f) * ((Real.sqrt m) ^ r)⁻¹ +
      4 * a * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f *
        ((2 * (ω * (a / (subintervalCount a ω : ℝ)))) ^ m / (m.factorial : ℝ))
  have hB_tendsto : Tendsto B atTop (𝓝 0) :=
    tendsto_discrete_error_majorant a ω ℓ r hr C₀
      (Approximation.ditzianTotikSobolevNorm (-a) a r f)
      (Approximation.intervalSupNorm (-a) a f)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tendsto ?_ ?_
  · exact Eventually.of_forall fun m ↦ Approximation.intervalSupNorm_nonneg (-a) a _
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hpow_nn : 0 ≤ (2 : ℝ) ^ ℓ - 1 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
      linarith
    have hB_nn : 0 ≤ B m := by
      dsimp only [B]
      refine add_nonneg ?_ ?_
      · exact mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg hC₀_pos.le (Approximation.ditzianTotikSobolevNorm_nonneg (-a) a r f)))
          (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) _))
      · exact mul_nonneg
          (mul_nonneg (mul_nonneg (by positivity) hpow_nn)
            (Approximation.intervalSupNorm_nonneg (-a) a f))
          (div_nonneg (pow_nonneg (mul_nonneg zero_le_two
            (mul_nonneg hω (div_nonneg ha.le (Nat.cast_nonneg _)))) m) (Nat.cast_nonneg _))
    exact Approximation.intervalSupNorm_le hB_nn fun y _ ↦ hmaj hm hf y

/-- Uniform convergence on $[-a, a]$ of the fully discrete equispaced product integration rule
$\widetilde{\mathcal{I}}_{m, \ell}^\omega(f, \cdot)$ to the oscillatory integral
$\mathcal{I}^\omega(f, \cdot)$ as $m \to \infty$, valid for every $a > 0$, $\omega \ge 0$,
$\kappa \in \{\sin, \cos\}$, $1 \le r \le 2\ell$, and $f \in W_r([-a, a])$. -/
theorem tendstoUniformlyOn_discreteProductRule {a ω : ℝ} (ha : 0 < a) (hω : 0 ≤ ω)
    (k : OscillatoryKernelKind) {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r ≤ 2 * ℓ) {f : ℝ → ℝ}
    (hf : Approximation.InDitzianTotikSobolev (-a) a r f) :
    TendstoUniformlyOn (fun (m : ℕ) (y : ℝ) ↦ discreteProductRule k a ω m ℓ f y)
      (oscillatoryIntegral k a ω f) atTop (Set.Icc (-a) a) := by
  obtain ⟨C₀, hC₀_pos, hmaj⟩ := abs_discreteProductRule_error_le_majorant ha hω k hr hrℓ
  let B : ℕ → ℝ := fun m ↦
    2 * a * (C₀ * Approximation.ditzianTotikSobolevNorm (-a) a r f) * ((Real.sqrt m) ^ r)⁻¹ +
      4 * a * ((2 : ℝ) ^ ℓ - 1) * Approximation.intervalSupNorm (-a) a f *
        ((2 * (ω * (a / (subintervalCount a ω : ℝ)))) ^ m / (m.factorial : ℝ))
  have hB_tendsto : Tendsto B atTop (𝓝 0) :=
    tendsto_discrete_error_majorant a ω ℓ r hr C₀
      (Approximation.ditzianTotikSobolevNorm (-a) a r f)
      (Approximation.intervalSupNorm (-a) a f)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp hB_tendsto).2 ε hε] with m hm hBm y _
  rw [Real.dist_eq]
  exact (hmaj hm hf y).trans_lt hBm

end Papers.arxiv_2207_08881
