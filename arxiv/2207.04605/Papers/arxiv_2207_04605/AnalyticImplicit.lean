module

/- Source paper attribution (adapted work):
   Adapted from: Kyung Soo Rim, "Analytic Implicit Functions", arXiv:2207.04605 (v1),
   https://arxiv.org/abs/2207.04605.
   Copyright (c) 2022 Kyung Soo Rim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2207_04605.Defs
public import Papers.arxiv_2207_04605.HistopolationError
public import Papers.arxiv_2207_04605.PolynomialImplicit
public import Papers.arxiv_2207_04605.RungeAndDyadic

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Papers.arxiv_2207_04605.IntegralRepresentation
import Papers.arxiv_2207_04605.VandermondeTensor

/-!
# Analytic Implicit Functions

Formalization of Section 4 (`\label{aif}`, lines 943–1081) of Kyung Soo Rim's *Analytic Implicit
Functions* (`arXiv:2207.04605v1`), establishing uniform and weak-star convergence of equispaced
polynomial histopolation approximations `\tilde g_N` to real-analytic implicit functions, together
with the $C^1$ and real-analytic implicit function corollaries and the sphere instantiation.

## Main declarations

* `HasBoxPowerSeriesOn`, `hasBoxPowerSeriesOn_def`, `HasBoxPowerSeriesOn.continuousOn`,
  `HasBoxPowerSeriesOn.memLp_top`, `HasBoxPowerSeriesOn.integrableOn`,
  `HasBoxPowerSeriesOn.rescale`: convergent multivariate power series on an expanded box
  `∏ k, [a k - (1 + δ) r k, a k + (1 + δ) r k]`, continuity, `L^∞` membership, and affine
  rescaling to the unit cube `[-1, 1]^n`.
* `exists_box_hasBoxPowerSeriesOn_of_analyticAt`: bridge from Mathlib's `AnalyticAt ℝ g a` to
  `HasBoxPowerSeriesOn g a r` on every sufficiently small coordinate box around `a`.
* `analyticApproxPoly`, `analyticApproxPoly_def`, `continuous_analyticApproxPoly`,
  `memLp_top_analyticApproxPoly`, `analyticApproxPoly_eq_histoPoly`: the degree-`< N`
  approximation polynomial `\tilde g_N` built from `polyCoeffTensor` and its identification with
  `histoPoly`.
* `tendstoUniformlyOn_histoPoly_of_hasBoxPowerSeriesOn`,
  `tendsto_toWeakStarL1Dual_of_tendstoUniformlyOn`, `lemma_uniform_limit`,
  `lemma_uniform_limit_unitCube`: Lemma 4.1 (`\label{uniform limit}`), proving both uniform
  convergence on `R` and weak-star convergence in `WeakDual ℝ (Lp ℝ 1 (volume.restrict R))`.
* `theorem_analytic_solution`, `theorem_analytic_solution_of_hasSingleJumpOn`,
  `theorem_analytic_solution_unitCube`: Theorem 4.2 (`\label{analytic solution}`).
* `corollary_analytic_cor`, `corollary_analytic_cor_zero`,
  `corollary_analytic_cor_of_analyticAt`: Corollary 4.2.1 (`\label{analytic cor}`) and its
  real-analytic implicit function theorem specialization.
* `ex41SphereG_hasPowerSeriesOn`, `ex41Sphere_analytic_convergence`: concrete non-vacuity
  instantiation on Example 4.1 (`\label{sphere_ex}`, `x^2 + y^2 + z^2 - 1 = 0` on
  `[-1/2, 1/2]^2 × [0, 3/2]`).

## Source correspondence

* `Implicit_function_theorem2022-v12_final.tex` (`arXiv:2207.04605v1`), Section 4 (`\label{aif}`,
  lines 943–1081): expanded-box power series representation (lines 951–954, 978–979), Lemma 4.1
  (`\label{uniform limit}`, lines 1024–1044), Theorem 4.2 (`\label{analytic solution}`,
  `\eqref{coefficients in poly}`, lines 1049–1063), Corollary 4.2.1 (`\label{analytic cor}`,
  lines 1071–1080), and Example 4.1 (`\label{sphere_ex}`, lines 1082–1099).

## Formalization notes

See `README.md#formalization-notes` Item 3 and `RungeAndDyadic.lean` for the Runge counterexample
refuting
fixed-rectangle weak-star convergence without origin-polydisk power-series convergence
(`HasBoxPowerSeriesOn`), as well as `HistopolationError.lean` for the tail-bound index and
constant correction in `\eqref{vanish of tail}` (lines 984–992).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Papers.arxiv_2207_04605

/-! ### Convergent Multivariate Power Series on an Expanded Box -/

section BoxPowerSeries

/-- Convergent multivariate power series expansion `g(x) = ∑' β, c β * ∏ k, (x k - a k)^(β k)` on
`boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)` with geometric coefficient bound
`|c β| * ∏ k, ((1 + δ) * r k)^(β k) ≤ C` for some `δ > 0`, `C ≥ 0`, and `r > 0`. -/
def HasBoxPowerSeriesOn {n : ℕ} (g : (Fin n → ℝ) → ℝ) (a r : Fin n → ℝ) : Prop :=
  (∀ k, 0 < r k) ∧
    ∃ (c : (Fin n → ℕ) → ℝ) (δ C : ℝ),
      0 < δ ∧ 0 ≤ C ∧
      (∀ β : Fin n → ℕ, |c β| * (∏ k : Fin n, ((1 + δ) * r k) ^ (β k)) ≤ C) ∧
      ∀ x ∈ boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k),
        HasSum (fun β : Fin n → ℕ ↦ c β * ∏ k : Fin n, (x k - a k) ^ (β k)) (g x)

theorem hasBoxPowerSeriesOn_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) (a r : Fin n → ℝ) :
    HasBoxPowerSeriesOn g a r ↔
      (∀ k, 0 < r k) ∧
        ∃ (c : (Fin n → ℕ) → ℝ) (δ C : ℝ),
          0 < δ ∧ 0 ≤ C ∧
          (∀ β : Fin n → ℕ, |c β| * (∏ k : Fin n, ((1 + δ) * r k) ^ (β k)) ≤ C) ∧
          ∀ x ∈ boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k),
            HasSum (fun β : Fin n → ℕ ↦ c β * ∏ k : Fin n, (x k - a k) ^ (β k)) (g x) :=
  Iff.rfl

private theorem rescaled_coeff_bound {n : ℕ} {r : Fin n → ℝ} {c : (Fin n → ℕ) → ℝ} {δ C : ℝ}
    (hr : ∀ k, 0 < r k)
    (hc : ∀ β : Fin n → ℕ, |c β| * (∏ k : Fin n, ((1 + δ) * r k) ^ (β k)) ≤ C)
    (β : Fin n → ℕ) :
    |c β * ∏ k : Fin n, (r k) ^ (β k)| * (1 + δ) ^ (∑ k : Fin n, β k) ≤ C := by
  have hr_prod : 0 ≤ ∏ k : Fin n, (r k) ^ (β k) :=
    Finset.prod_nonneg fun k _ ↦ pow_nonneg (hr k).le _
  rw [abs_mul, abs_of_nonneg hr_prod, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
    ← Finset.prod_mul_distrib]
  refine (le_of_eq ?_).trans (hc β)
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [mul_comm, ← mul_pow]

/-- Any function admitting a convergent multivariate power series on an expanded box around
`boxRect (a - r) (a + r)` is continuous on `boxRect (a - r) (a + r)`. -/
theorem HasBoxPowerSeriesOn.continuousOn {n : ℕ} {g : (Fin n → ℝ) → ℝ} {a r : Fin n → ℝ}
    (hg : HasBoxPowerSeriesOn g a r) :
    ContinuousOn g (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) := by
  obtain ⟨hr, c, δ, C, hδ, _, hc, hsum⟩ := (hasBoxPowerSeriesOn_def g a r).mp hg
  let R := boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)
  let c1 : (Fin n → ℕ) → ℝ := fun β ↦ c β * ∏ k : Fin n, (r k) ^ (β k)
  have hu_sum : Summable fun β : Fin n → ℕ ↦ |c1 β| * (1 : ℝ) ^ (∑ k : Fin n, β k) :=
    summable_abs_mul_pow_sum hδ zero_le_one (by linarith) (rescaled_coeff_bound hr hc)
  have hcont_tsum : ContinuousOn
      (fun x : Fin n → ℝ ↦ ∑' β : Fin n → ℕ, c β * ∏ k : Fin n, (x k - a k) ^ (β k)) R := by
    refine continuousOn_tsum (fun β ↦ (by fun_prop : Continuous fun x : Fin n → ℝ ↦
        c β * ∏ k : Fin n, (x k - a k) ^ (β k)).continuousOn) hu_sum fun β x hx ↦ ?_
    have hx_sub : ∀ k, |x k - a k| ≤ r k := fun k ↦ by
      have hk := mem_boxRect.mp hx k
      rw [abs_le]
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hr_prod : 0 ≤ ∏ k : Fin n, (r k) ^ (β k) :=
      Finset.prod_nonneg fun k _ ↦ pow_nonneg (hr k).le _
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, one_pow, mul_one]
    dsimp only [c1]
    rw [abs_mul, abs_of_nonneg hr_prod]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx_sub k) _
  exact hcont_tsum.congr fun x hx ↦ (hsum x hx).tsum_eq.symm

/-- Any function satisfying `HasBoxPowerSeriesOn g a r` belongs to `L^∞` on
`boxRect (a - r) (a + r)`. -/
theorem HasBoxPowerSeriesOn.memLp_top {n : ℕ} {g : (Fin n → ℝ) → ℝ} {a r : Fin n → ℝ}
    (hg : HasBoxPowerSeriesOn g a r) :
    MemLp g ⊤ (volume.restrict (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k))) :=
  memLp_top_of_continuousOn_boxRect hg.continuousOn

/-- Any function satisfying `HasBoxPowerSeriesOn g a r` is integrable on
`boxRect (a - r) (a + r)`. -/
theorem HasBoxPowerSeriesOn.integrableOn {n : ℕ} {g : (Fin n → ℝ) → ℝ} {a r : Fin n → ℝ}
    (hg : HasBoxPowerSeriesOn g a r) :
    IntegrableOn g (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) volume :=
  hg.continuousOn.integrableOn_compact (isCompact_boxRect _ _)

/-- Rescaling a convergent multivariate power series on `boxRect (a - r) (a + r)` to the unit
cube `[-1, 1]^n` centered at `0`. -/
theorem HasBoxPowerSeriesOn.rescale {n : ℕ} {g : (Fin n → ℝ) → ℝ} {a r : Fin n → ℝ}
    (hg : HasBoxPowerSeriesOn g a r) :
    HasBoxPowerSeriesOn (fun u : Fin n → ℝ ↦ g (fun k ↦ a k + r k * u k)) 0 (fun _ ↦ 1) := by
  obtain ⟨hr, c, δ, C, hδ, hC, hc, hsum⟩ := (hasBoxPowerSeriesOn_def g a r).mp hg
  rw [hasBoxPowerSeriesOn_def]
  refine ⟨fun _ ↦ zero_lt_one, fun β ↦ c β * ∏ k : Fin n, (r k) ^ (β k), δ, C, hδ, hC,
    fun β ↦ ?_, fun u hu ↦ ?_⟩
  · have h1 := rescaled_coeff_bound hr hc β
    rw [← Finset.prod_pow_eq_pow_sum] at h1
    simpa [mul_one] using h1
  · have hmem : (fun k ↦ a k + r k * u k) ∈
        boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k) := by
      rw [mem_boxRect] at hu ⊢
      intro k
      have hk := hu k
      simp only [Pi.zero_apply, zero_sub, zero_add] at hk
      exact ⟨by nlinarith [hr k, hk.1], by nlinarith [hr k, hk.2]⟩
    convert hsum (fun k ↦ a k + r k * u k) hmem using 1
    ext β
    simp only [Pi.zero_apply, sub_zero, add_sub_cancel_left, mul_pow, Finset.prod_mul_distrib]
    ring

end BoxPowerSeries

/-! ### Bridge from Mathlib's `AnalyticAt ℝ g a` to `HasBoxPowerSeriesOn` -/

section AnalyticAtBridge

private def multiIdx {n m : ℕ} (σ : Fin m → Fin n) : Fin n → ℕ :=
  fun k ↦ (Finset.univ.filter fun j : Fin m ↦ σ j = k).card

private theorem sum_multiIdx {n m : ℕ} (σ : Fin m → Fin n) :
    ∑ k : Fin n, multiIdx σ k = m := by
  simp only [multiIdx, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem prod_apply_eq_prod_pow_multiIdx {n m : ℕ} (y : Fin n → ℝ) (σ : Fin m → Fin n) :
    ∏ j : Fin m, y (σ j) = ∏ k : Fin n, (y k) ^ (multiIdx σ k) := by
  have huniv : (Finset.univ : Finset (Fin m)) =
      Finset.univ.biUnion fun k : Fin n ↦ Finset.univ.filter fun j : Fin m ↦ σ j = k := by
    ext j
    simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
      (fun k : Fin n ↦ Finset.univ.filter fun j : Fin m ↦ σ j = k) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro j _ h1 h2
    exact hne (h1.symm.trans h2)
  conv_lhs => rw [huniv, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hcongr : ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ σ j = k), y (σ j) =
      ∏ _j ∈ Finset.univ.filter (fun j : Fin m ↦ σ j = k), y k :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr, Finset.prod_const, multiIdx]

private noncomputable def multilinearCoeffDeg {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) (m : ℕ) (β : Fin n → ℕ) : ℝ :=
  ∑ σ ∈ (Finset.univ : Finset (Fin m → Fin n)).filter (fun σ ↦ multiIdx σ = β),
    p m (fun j ↦ Pi.single (σ j) (1 : ℝ))

private def degBoxFinset (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.univ.image fun β : Fin n → Fin (m + 1) ↦ fun k ↦ (β k : ℕ)).filter
    fun β ↦ ∑ k : Fin n, β k = m

private theorem mem_degBoxFinset_iff {n m : ℕ} {β : Fin n → ℕ} :
    β ∈ degBoxFinset n m ↔ ∑ k : Fin n, β k = m := by
  simp only [degBoxFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hsum
  refine ⟨fun k ↦ ⟨β k, Nat.lt_succ_of_le ?_⟩, funext fun _ ↦ rfl⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)

private theorem cml_apply_const_eq_sum_degBox {n m : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) (y : Fin n → ℝ) :
    p m (fun _ : Fin m ↦ y) =
      ∑ β ∈ degBoxFinset n m,
        multilinearCoeffDeg p m β * ∏ k : Fin n, (y k) ^ (β k) := by
  have hy_expand : y = ∑ k : Fin n, y k • Pi.single k (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hy_expand, (p m).map_sum]
  have hterm : ∀ σ : Fin m → Fin n,
      p m (fun j : Fin m ↦ y (σ j) • Pi.single (σ j) (1 : ℝ)) =
        p m (fun j : Fin m ↦ Pi.single (σ j) (1 : ℝ)) *
          ∏ k : Fin n, (y k) ^ (multiIdx σ k) := by
    intro σ
    rw [(p m).map_smul_univ (fun j ↦ y (σ j)) (fun j ↦ Pi.single (σ j) (1 : ℝ)),
      smul_eq_mul, prod_apply_eq_prod_pow_multiIdx, mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := multiIdx) (t := degBoxFinset n m)
    (fun σ _ ↦ mem_degBoxFinset_iff.mpr (sum_multiIdx σ))]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [multilinearCoeffDeg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [(Finset.mem_filter.mp hσ).2]

private theorem abs_multilinearCoeffDeg_le {n m : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin n → ℝ) ℝ) (β : Fin n → ℕ) :
    |multilinearCoeffDeg p m β| ≤ ((max n 1 : ℕ) : ℝ) ^ m * ‖p m‖ := by
  rw [multilinearCoeffDeg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Fin m → Fin n,
      |p m (fun j ↦ Pi.single (σ j) (1 : ℝ))| ≤ ‖p m‖ := fun σ ↦ by
    rw [← Real.norm_eq_abs]
    refine ((p m).le_opNorm _).trans ?_
    have hprod : ∏ j : Fin m, ‖(Pi.single (σ j) (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
        rw [Pi.norm_single, Real.norm_eq_abs, abs_one]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod
  calc ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Fin n ↦ multiIdx σ = β),
          |p m (fun j ↦ Pi.single (σ j) (1 : ℝ))|
      ≤ ∑ _σ ∈ Finset.univ.filter (fun σ : Fin m → Fin n ↦ multiIdx σ = β), ‖p m‖ :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = ((Finset.univ.filter (fun σ : Fin m → Fin n ↦ multiIdx σ = β)).card : ℝ) * ‖p m‖ := by
        simp
    _ ≤ ((max n 1 : ℕ) : ℝ) ^ m * ‖p m‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hcard : (Finset.univ.filter (fun σ : Fin m → Fin n ↦ multiIdx σ = β)).card ≤
            (max n 1) ^ m := by
          calc (Finset.univ.filter (fun σ : Fin m → Fin n ↦ multiIdx σ = β)).card
              ≤ (Finset.univ : Finset (Fin m → Fin n)).card := Finset.card_filter_le _ _
            _ = n ^ m := by simp
            _ ≤ (max n 1) ^ m := Nat.pow_le_pow_left (le_max_left n 1) m
        exact_mod_cast hcard

/-- Any real-analytic function `g : (Fin n → ℝ) → ℝ` at `a` admits a convergent multivariate power
series representation `HasBoxPowerSeriesOn g a r` on every sufficiently small coordinate box
around `a`. -/
theorem exists_box_hasBoxPowerSeriesOn_of_analyticAt {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} {a : Fin n → ℝ} (hg : AnalyticAt ℝ g a) :
    ∃ ρ > 0, ∀ r : Fin n → ℝ, (∀ k, 0 < r k ∧ r k ≤ ρ) → HasBoxPowerSeriesOn g a r := by
  obtain ⟨p, r₀, hp⟩ := hg
  obtain ⟨s, hs0, hsr₀⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hs0)
  obtain ⟨C, hC_pos, hC_bound⟩ := p.norm_mul_pow_le_of_lt_radius (hsr₀.trans_le hp.r_le)
  let M : ℝ := ((max n 1 : ℕ) : ℝ)
  have hM_ge : (1 : ℝ) ≤ M := by
    dsimp only [M]
    exact_mod_cast le_max_right n 1
  have hM_pos : 0 < M := by linarith
  refine ⟨(s : ℝ) / (4 * M), div_pos hs_pos (by linarith), fun r hr ↦ ?_⟩
  let c : (Fin n → ℕ) → ℝ := fun β ↦ multilinearCoeffDeg p (∑ k : Fin n, β k) β
  have hc_bound : ∀ β : Fin n → ℕ, |c β| * (∏ k : Fin n, ((1 + 1) * r k) ^ (β k)) ≤ C := by
    intro β
    let m := ∑ k : Fin n, β k
    have hprod_le : ∏ k : Fin n, ((1 + 1) * r k) ^ (β k) ≤ ((s : ℝ) / M) ^ m := by
      have hterm : ∀ k : Fin n, ((1 + 1) * r k) ^ (β k) ≤ ((s : ℝ) / M) ^ (β k) := fun k ↦ by
        refine pow_le_pow_left₀ (mul_nonneg (by norm_num) (hr k).1.le) ?_ _
        have hrk : r k ≤ (s : ℝ) / (4 * M) := (hr k).2
        have h24 : (s : ℝ) / (2 * M) ≤ (s : ℝ) / M :=
          div_le_div_of_nonneg_left hs_pos.le hM_pos (by linarith)
        have h2_eq : (1 + 1) * ((s : ℝ) / (4 * M)) = (s : ℝ) / (2 * M) := by
          field_simp [hM_pos.ne']
          ring
        linarith
      exact (Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg
        (mul_nonneg (by norm_num) (hr k).1.le) _) fun k _ ↦ hterm k).trans_eq
        (Finset.prod_pow_eq_pow_sum _ _ _)
    calc |c β| * ∏ k : Fin n, ((1 + 1) * r k) ^ (β k)
        ≤ (M ^ m * ‖p m‖) * ((s : ℝ) / M) ^ m :=
          mul_le_mul (abs_multilinearCoeffDeg_le p β) hprod_le
            (Finset.prod_nonneg fun k _ ↦ pow_nonneg
              (mul_nonneg (by norm_num) (hr k).1.le) _)
            (mul_nonneg (pow_nonneg hM_pos.le m) (norm_nonneg _))
      _ = ‖p m‖ * (s : ℝ) ^ m := by
          rw [div_pow]
          field_simp [hM_pos.ne']
      _ ≤ C := hC_bound m
  rw [hasBoxPowerSeriesOn_def]
  refine ⟨fun k ↦ (hr k).1, c, 1, C, zero_lt_one, hC_pos.le, hc_bound, fun x hx ↦ ?_⟩
  let y : Fin n → ℝ := x - a
  have hy_norm : ‖y‖ < (s : ℝ) := by
    have hle : ‖y‖ ≤ (s : ℝ) / (4 * M) := by
      rw [pi_norm_le_iff_of_nonneg (div_nonneg hs_pos.le (by linarith))]
      intro k
      have hk := mem_boxRect.mp hx k
      dsimp only [y]
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hk.1, (hr k).2], by linarith [hk.2, (hr k).2]⟩
    have hlt : (s : ℝ) / (4 * M) < (s : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    exact hle.trans_lt hlt
  have hy_eball : y ∈ Metric.eball (0 : Fin n → ℝ) r₀ := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    have hof : ENNReal.ofReal ‖y‖ < (s : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hy_norm
    exact hof.trans hsr₀
  have hp_hasSum : HasSum (fun m : ℕ ↦ p m (fun _ : Fin m ↦ y)) (g x) := by
    have hax : a + y = x := add_sub_cancel a x
    simpa only [hax] using hp.hasSum hy_eball
  let fβ : (Fin n → ℕ) → ℝ := fun β ↦ c β * ∏ k : Fin n, (y k) ^ (β k)
  have hfβ_summable : Summable fβ := by
    have h1 := summable_abs_mul_pow_sum zero_lt_one zero_le_one (by norm_num : (1 : ℝ) < 1 + 1)
      (rescaled_coeff_bound (fun k ↦ (hr k).1) hc_bound)
    refine Summable.of_norm (h1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun β ↦ ?_)
    have hyk : ∀ k, |y k| ≤ r k := fun k ↦ by
      have hk := mem_boxRect.mp hx k
      dsimp only [y]
      rw [Pi.sub_apply, abs_le]
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hr_prod : 0 ≤ ∏ k : Fin n, (r k) ^ (β k) :=
      Finset.prod_nonneg fun k _ ↦ pow_nonneg (hr k).1.le _
    dsimp only [fβ]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hr_prod, Finset.abs_prod, one_pow,
      mul_one]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hyk k) _) (abs_nonneg _)
  let deg : (Fin n → ℕ) → ℕ := fun β ↦ ∑ k : Fin n, β k
  have hfiber : ∀ m : ℕ, HasSum (fun b : {β : Fin n → ℕ // deg β = m} ↦ fβ b.1)
      (p m (fun _ : Fin m ↦ y)) := by
    intro m
    let e : {β : Fin n → ℕ // deg β = m} ≃ {β : Fin n → ℕ // β ∈ degBoxFinset n m} :=
      Equiv.subtypeEquivRight fun _ ↦ mem_degBoxFinset_iff.symm
    refine (e.hasSum_iff (f := fun b : {β : Fin n → ℕ // β ∈ degBoxFinset n m} ↦ fβ b.1)).mpr ?_
    have hfin := hasSum_fintype (fun b : {β : Fin n → ℕ // β ∈ degBoxFinset n m} ↦ fβ b.1)
    have hsum_eq : ∑ b : {β : Fin n → ℕ // β ∈ degBoxFinset n m}, fβ b.1 =
        p m (fun _ : Fin m ↦ y) := by
      rw [Finset.sum_coe_sort (degBoxFinset n m) fβ, cml_apply_const_eq_sum_degBox]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hdeg_eq : ∑ k : Fin n, β k = m := mem_degBoxFinset_iff.mp hβ
      dsimp only [fβ, c, y]
      rw [hdeg_eq]
    rwa [hsum_eq] at hfin
  have hsigma : HasSum (fun q : (m : ℕ) × {β : Fin n → ℕ // deg β = m} ↦ fβ q.2.1)
      (∑' β : Fin n → ℕ, fβ β) :=
    (Equiv.sigmaFiberEquiv deg).hasSum_iff.mpr hfβ_summable.hasSum
  have hp_hasSum' : HasSum (fun m : ℕ ↦ p m (fun _ : Fin m ↦ y)) (∑' β : Fin n → ℕ, fβ β) :=
    hsigma.sigma hfiber
  have htsum_gx : ∑' β : Fin n → ℕ, fβ β = g x := hp_hasSum'.unique hp_hasSum
  dsimp only [fβ, y] at htsum_gx
  rw [← htsum_gx]
  exact hfβ_summable.hasSum

end AnalyticAtBridge

/-! ### Approximation Polynomial `\tilde{g}_N` -/

section ApproximationPolynomial

/-- Degree-`< N` equispaced polynomial approximation `\tilde g_N` centered at `a`, constructed
from the cell integral data `d_α` of `f` on `boxRect ξ η × [c, d]`. -/
noncomputable def analyticApproxPoly {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ)
    (ξ η a : Fin n → ℝ) (c d : ℝ) (N : ℕ) : (Fin n → ℝ) → ℝ :=
  evalGridPoly (fun _ ↦ N) (polyCoeffTensor f ξ η a c d (fun _ ↦ N)) a

theorem analyticApproxPoly_def {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ)
    (ξ η a : Fin n → ℝ) (c d : ℝ) (N : ℕ) :
    analyticApproxPoly f ξ η a c d N =
      evalGridPoly (fun _ ↦ N) (polyCoeffTensor f ξ η a c d (fun _ ↦ N)) a := by
  unfold analyticApproxPoly
  rfl

/-- Continuity of `analyticApproxPoly f ξ η a c d N` on `Fin n → ℝ`. -/
theorem continuous_analyticApproxPoly {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ)
    (ξ η a : Fin n → ℝ) (c d : ℝ) (N : ℕ) :
    Continuous (analyticApproxPoly f ξ η a c d N) := by
  rw [analyticApproxPoly_def]
  exact continuous_evalGridPoly _ _ _

/-- Every approximation polynomial `analyticApproxPoly f ξ η a c d N` belongs to
`L^∞(volume.restrict (boxRect ξ η))`. -/
theorem memLp_top_analyticApproxPoly {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ)
    (ξ η a : Fin n → ℝ) (c d : ℝ) (N : ℕ) :
    MemLp (analyticApproxPoly f ξ η a c d N) ⊤ (volume.restrict (boxRect ξ η)) :=
  memLp_top_of_continuousOn_boxRect (continuous_analyticApproxPoly f ξ η a c d N).continuousOn

/-- Under `HasOrientedUniqueRootOn` and continuity of `f` on `boxRect ξ η × [c, d]`,
`analyticApproxPoly f ξ η a c d N` equals the equispaced histopolant
`histoPoly ξ η a (fun _ ↦ N) g` for `0 < N`. -/
theorem analyticApproxPoly_eq_histoPoly {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η a : Fin n → ℝ} {c d : ℝ} {g : (Fin n → ℝ) → ℝ} {N : ℕ}
    (hξη : ∀ k, ξ k < η k) (hN : 0 < N)
    (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d)
    (hg_int : IntegrableOn g (boxRect ξ η) volume)
    (hg : ∀ x ∈ boxRect ξ η, g x ∈ Icc c d ∧ f (x, g x) = 0) :
    analyticApproxPoly f ξ η a c d N = histoPoly ξ η a (fun _ ↦ N) g := by
  rw [analyticApproxPoly_def, histoPoly_def]
  congr 1
  rw [polyCoeffTensor_def, histoCoeffs_def]
  congr 2
  ext α
  exact cellData_eq_setIntegral_of_hasOrientedUniqueRootOn
    (fun k ↦ (hξη k).le) (fun _ ↦ hN) hf hroot hg_int hg α

end ApproximationPolynomial

/-! ### Lemma 4.1 (`\label{uniform limit}`): Uniform and Weak-Star Convergence -/

section UniformAndWeakStarLimit

/-- Uniform convergence on `boxRect (a - r) (a + r)` of the equispaced histopolation
polynomials `histoPoly (a - r) (a + r) a (fun _ ↦ N) g` when `g` admits a convergent
multivariate power series on an expanded box around `boxRect (a - r) (a + r)`. -/
theorem tendstoUniformlyOn_histoPoly_of_hasBoxPowerSeriesOn {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} {a r : Fin n → ℝ} (hg : HasBoxPowerSeriesOn g a r) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ histoPoly (fun k ↦ a k - r k) (fun k ↦ a k + r k) a (fun _ ↦ N) g)
      g atTop (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) := by
  have hr : ∀ k, 0 < r k := ((hasBoxPowerSeriesOn_def g a r).mp hg).1
  obtain ⟨_, c1, δ, C, hδ, _, hc1, hsum_u⟩ :=
    (hasBoxPowerSeriesOn_def _ 0 (fun _ ↦ 1)).mp hg.rescale
  let U := boxRect (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ))
  let R := boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)
  let g1 : (Fin n → ℝ) → ℝ := fun u ↦ ∑' β : Fin n → ℕ, c1 β * ∏ k : Fin n, (u k) ^ (β k)
  have hc1_bound : ∀ β : Fin n → ℕ, |c1 β| * (1 + δ) ^ (∑ k : Fin n, β k) ≤ C := by
    intro β
    simpa [Finset.prod_pow_eq_pow_sum] using hc1 β
  have hg1_eq : ∀ u ∈ U, g (fun k ↦ a k + r k * u k) = g1 u := fun u hu ↦ by
    have h1 := hsum_u u (by simpa [U] using hu)
    simp only [Pi.zero_apply, sub_zero] at h1
    exact h1.tsum_eq.symm
  let ρ : ℝ := 1 + δ / 2
  have hρ_gt : 1 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < 1 + δ := by dsimp only [ρ]; linarith
  obtain ⟨K, hK_pos, q, hq_mem, hmono⟩ := exists_histoPoly_monomial_bound (n := n) hρ_gt
  have hS_sum : Summable fun β : Fin n → ℕ ↦ |c1 β| * ρ ^ (∑ k : Fin n, β k) :=
    summable_abs_mul_pow_sum hδ (by linarith) hρ_lt hc1_bound
  let M : ℝ := K * ∑' β : Fin n → ℕ, |c1 β| * ρ ^ (∑ k : Fin n, β k)
  have hM_nonneg : 0 ≤ M := mul_nonneg hK_pos.le (tsum_nonneg fun _ ↦ by positivity)
  have hbound : ∀ {N : ℕ}, 0 < N → ∀ x ∈ R,
      |histoPoly (fun k ↦ a k - r k) (fun k ↦ a k + r k) a (fun _ ↦ N) g x - g x| ≤
        M * q ^ N := by
    intro N hN x hx
    let u : Fin n → ℝ := fun k ↦ (x k - a k) / r k
    have hu_mem : u ∈ U := by
      rw [mem_boxRect] at hx ⊢
      intro k
      have hk := hx k
      dsimp only [u]
      rw [le_div_iff₀ (hr k), div_le_iff₀ (hr k)]
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have haxu : (fun k ↦ a k + r k * u k) = x := funext fun k ↦ by
      dsimp only [u]
      field_simp [(hr k).ne']
      ring
    have hcongr_g : histoPoly (fun k ↦ a k - r k) (fun k ↦ a k + r k) a (fun _ ↦ N) g =
        histoPoly (fun k ↦ a k - r k) (fun k ↦ a k + r k) a (fun _ ↦ N)
          (fun y ↦ g1 (fun k ↦ (y k - a k) / r k)) := by
      rw [histoPoly_def, histoPoly_def]
      congr 1
      rw [histoCoeffs_def, histoCoeffs_def]
      congr 2
      ext α
      refine setIntegral_congr_fun (measurableSet_boxRect _ _) fun y hy ↦ ?_
      have hyR : y ∈ R := gridBlock_subset_boxRect (fun k ↦ by linarith [hr k]) (fun _ ↦ hN) α hy
      have hyU : (fun k ↦ (y k - a k) / r k) ∈ U := by
        rw [mem_boxRect] at hyR ⊢
        intro k
        have hk := hyR k
        rw [le_div_iff₀ (hr k), div_le_iff₀ (hr k)]
        exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
      rw [← hg1_eq _ hyU]
      congr 1
      ext k
      field_simp [(hr k).ne']
      ring
    have haffine : histoPoly (fun k ↦ a k - r k) (fun k ↦ a k + r k) a (fun _ ↦ N) g x =
        histoPoly (fun _ ↦ -1) (fun _ ↦ 1) 0 (fun _ ↦ N) g1 u := by
      rw [hcongr_g]
      exact histoPoly_comp_affine hr (fun _ ↦ hN) g1 x
    have hterm_int : ∀ β : Fin n → ℕ,
        IntegrableOn (fun v : Fin n → ℝ ↦ c1 β * ∏ k : Fin n, (v k) ^ (β k)) U volume := fun β ↦
      (by fun_prop : Continuous fun v : Fin n → ℝ ↦
        c1 β * ∏ k : Fin n, (v k) ^ (β k)).continuousOn.integrableOn_compact (isCompact_boxRect _ _)
    have hterm_sum : Summable fun β : Fin n → ℕ ↦
        ∫ v in U, ‖c1 β * ∏ k : Fin n, (v k) ^ (β k)‖ := by
      have h1 := summable_abs_mul_pow_sum hδ zero_le_one (by linarith : (1 : ℝ) < 1 + δ) hc1_bound
      refine (h1.mul_right (volume.real U)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun β ↦ ?_
      have hle : ∀ v ∈ U, ‖c1 β * ∏ k : Fin n, (v k) ^ (β k)‖ ≤ |c1 β| := fun v hv ↦ by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (mem_boxRect.mp hv k))
      have hU_fin : volume U ≠ ⊤ := by
        dsimp only [U]
        rw [volume_boxRect]
        exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne
      calc ∫ v in U, ‖c1 β * ∏ k : Fin n, (v k) ^ (β k)‖
          ≤ ∫ _v in U, |c1 β| :=
            setIntegral_mono_on (hterm_int β).norm
              (integrableOn_const (hs := hU_fin)) (measurableSet_boxRect _ _) hle
        _ = |c1 β| * (1 : ℝ) ^ (∑ k : Fin n, β k) * volume.real U := by
            rw [setIntegral_const, smul_eq_mul, one_pow, mul_one, mul_comm]
    have htsum_histo : histoPoly (fun _ ↦ -1) (fun _ ↦ 1) 0 (fun _ ↦ N) g1 u =
        ∑' β : Fin n → ℕ, c1 β *
          histoPoly (fun _ ↦ -1) (fun _ ↦ 1) 0 (fun _ ↦ N)
            (fun v ↦ ∏ k : Fin n, (v k) ^ (β k)) u := by
      dsimp only [g1]
      rw [histoPoly_tsum (fun _ ↦ by norm_num) (fun _ ↦ hN) hterm_int hterm_sum u]
      exact tsum_congr fun β ↦ histoPoly_smul _ _ _ _ _ _ _
    have hsum1 : Summable fun β : Fin n → ℕ ↦
        c1 β * histoPoly (fun _ ↦ -1) (fun _ ↦ 1) 0 (fun _ ↦ N)
          (fun v ↦ ∏ k : Fin n, (v k) ^ (β k)) u := by
      refine Summable.of_norm ((hS_sum.mul_left (1 + K)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun β ↦ ?_)
      have hdiff := hmono hN β hu_mem
      have hmon_le : |∏ k : Fin n, (u k) ^ (β k)| ≤ ρ ^ (∑ k : Fin n, β k) := by
        rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_le.mpr (mem_boxRect.mp hu_mem k)).trans hρ_gt.le) _
      have hKq_le : K * ρ ^ (∑ k : Fin n, β k) * q ^ N ≤ K * ρ ^ (∑ k : Fin n, β k) :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq_mem.1.le hq_mem.2.le)
      have htri := abs_sub_abs_le_abs_sub
        (histoPoly (fun _ ↦ -1) (fun _ ↦ 1) 0 (fun _ ↦ N)
          (fun v ↦ ∏ k : Fin n, (v k) ^ (β k)) u)
        (∏ k : Fin n, (u k) ^ (β k))
      rw [Real.norm_eq_abs, abs_mul]
      calc |c1 β| * |histoPoly (fun _ ↦ -1) (fun _ ↦ 1) 0 (fun _ ↦ N)
              (fun v ↦ ∏ k : Fin n, (v k) ^ (β k)) u|
          ≤ |c1 β| * ((1 + K) * ρ ^ (∑ k : Fin n, β k)) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = (1 + K) * (|c1 β| * ρ ^ (∑ k : Fin n, β k)) := by ring
    have hsum2 : Summable fun β : Fin n → ℕ ↦ c1 β * ∏ k : Fin n, (u k) ^ (β k) := by
      have h1 := summable_abs_mul_pow_sum hδ zero_le_one (by linarith : (1 : ℝ) < 1 + δ) hc1_bound
      refine Summable.of_norm (h1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun β ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, one_pow, mul_one]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (mem_boxRect.mp hu_mem k))
    have hsum_dom : Summable fun β : Fin n → ℕ ↦
        (K * q ^ N) * (|c1 β| * ρ ^ (∑ k : Fin n, β k)) :=
      hS_sum.mul_left (K * q ^ N)
    rw [haffine, ← haxu, hg1_eq u hu_mem, htsum_histo]
    dsimp only [g1]
    rw [← hsum1.tsum_sub hsum2, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · refine hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun β ↦ ?_
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hmono hN β hu_mem) (abs_nonneg _)).trans_eq (by ring)
    · refine (Summable.tsum_le_tsum (fun β ↦ ?_) ?_ hsum_dom).trans_eq ?_
      · rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hmono hN β hu_mem) (abs_nonneg _)).trans_eq (by ring)
      · refine hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun β ↦ ?_
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hmono hN β hu_mem) (abs_nonneg _)).trans_eq (by ring)
      · rw [tsum_mul_left]
        dsimp only [M]
        ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun N : ℕ ↦ M * q ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_mem.1.le hq_mem.2).const_mul M
  filter_upwards [(tendsto_order.mp htend).2 ε hε, eventually_ge_atTop 1] with N hNε hN1 x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact (hbound hN1 x hx).trans_lt hNε

/-- Uniform convergence on a compact rectangle `boxRect ξ η` implies weak-star convergence in
`WeakDual ℝ (Lp ℝ 1 (volume.restrict (boxRect ξ η)))`. -/
theorem tendsto_toWeakStarL1Dual_of_tendstoUniformlyOn {n : ℕ}
    {ξ η : Fin n → ℝ} {gSeq : ℕ → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hgSeq : ∀ N, ContinuousOn (gSeq N) (boxRect ξ η))
    (hg : ContinuousOn g (boxRect ξ η))
    (hunif : TendstoUniformlyOn gSeq g atTop (boxRect ξ η)) :
    Tendsto
      (fun N ↦ toWeakStarL1Dual (boxRect ξ η) (gSeq N)
        (memLp_top_of_continuousOn_boxRect (hgSeq N)))
      atTop
      (𝓝 (toWeakStarL1Dual (boxRect ξ η) g (memLp_top_of_continuousOn_boxRect hg))) := by
  rw [tendsto_toWeakStarL1Dual_iff]
  intro φ
  let R := boxRect ξ η
  let μ := volume.restrict R
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_boxRect ξ η
  have hφ_int : Integrable (fun x : Fin n → ℝ ↦ ‖(φ : (Fin n → ℝ) → ℝ) x‖) μ :=
    ((Lp.memLp φ).integrable le_rfl).norm
  have hint_prod : ∀ h : (Fin n → ℝ) → ℝ, ContinuousOn h R →
      Integrable (fun x : Fin n → ℝ ↦ h x * (φ : (Fin n → ℝ) → ℝ) x) μ := by
    intro h hh
    obtain ⟨C, hC⟩ :=
      ((isCompact_boxRect ξ η).image_of_continuousOn hh).isBounded.subset_closedBall 0
    have hmeas : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ h x * (φ : (Fin n → ℝ) → ℝ) x) μ :=
      (hh.aestronglyMeasurable (measurableSet_boxRect ξ η)).mul (Lp.memLp φ).aestronglyMeasurable
    refine (hφ_int.const_mul C).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_boxRect ξ η)] with x hx
    have hhx : |h x| ≤ C := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨x, hx, rfl⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hhx (abs_nonneg _)
  let I : ℝ := ∫ x in R, ‖(φ : (Fin n → ℝ) → ℝ) x‖
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (I + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif δ hδ_pos)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hint_prod (gSeq N) (hgSeq N)) (hint_prod g hg)]
  have hsub_eq : (fun x : Fin n → ℝ ↦ gSeq N x * (φ : (Fin n → ℝ) → ℝ) x -
      g x * (φ : (Fin n → ℝ) → ℝ) x) =
      fun x ↦ (gSeq N x - g x) * (φ : (Fin n → ℝ) → ℝ) x := funext fun _ ↦ by ring
  rw [hsub_eq]
  have hbound : ∫ x in R, ‖(gSeq N x - g x) * (φ : (Fin n → ℝ) → ℝ) x‖ ≤ δ * I := by
    have hdom : Integrable (fun x : Fin n → ℝ ↦ δ * ‖(φ : (Fin n → ℝ) → ℝ) x‖) μ :=
      hφ_int.const_mul δ
    have hdom_lhs :
        Integrable (fun x : Fin n → ℝ ↦ ‖(gSeq N x - g x) * (φ : (Fin n → ℝ) → ℝ) x‖) μ :=
      ((hint_prod (gSeq N) (hgSeq N)).sub (hint_prod g hg)).norm.congr
        (Eventually.of_forall fun _ ↦ by simp [sub_mul])
    calc ∫ x in R, ‖(gSeq N x - g x) * (φ : (Fin n → ℝ) → ℝ) x‖
        ≤ ∫ x in R, δ * ‖(φ : (Fin n → ℝ) → ℝ) x‖ := by
          refine setIntegral_mono_ae_restrict hdom_lhs hdom ?_
          filter_upwards [ae_restrict_mem (measurableSet_boxRect ξ η)] with x hx
          have hdist : |gSeq N x - g x| ≤ δ := by
            have h1 := hN₀ N hN x hx
            rw [Real.dist_eq, abs_sub_comm] at h1
            exact h1.le
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right hdist (abs_nonneg _)
      _ = δ * I := integral_const_mul δ _
  have hδI_lt : δ * I < ε := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  exact (norm_integral_le_integral_norm _).trans_lt (hbound.trans_lt hδI_lt)

/-- **Lemma 4.1 (`\label{uniform limit}`)**: if `g` admits a convergent multivariate power series
on an expanded box around `boxRect (a - r) (a + r)`, then the equispaced histopolation
polynomials `histoPoly (a - r) (a + r) a (fun _ ↦ N) g` converge to `g` both uniformly on
`boxRect (a - r) (a + r)` and weak-star in `WeakDual ℝ (Lp ℝ 1 (volume.restrict R))`. -/
theorem lemma_uniform_limit {n : ℕ} {g : (Fin n → ℝ) → ℝ} {a r : Fin n → ℝ}
    (hg : HasBoxPowerSeriesOn g a r) :
    TendstoUniformlyOn
        (fun N : ℕ ↦ histoPoly (fun k ↦ a k - r k) (fun k ↦ a k + r k) a (fun _ ↦ N) g)
        g atTop (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) ∧
      Tendsto
        (fun N : ℕ ↦ toWeakStarL1Dual (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k))
          (histoPoly (fun k ↦ a k - r k) (fun k ↦ a k + r k) a (fun _ ↦ N) g)
          (memLp_top_of_continuousOn_boxRect (continuous_histoPoly _ _ _ _ _).continuousOn))
        atTop
        (𝓝 (toWeakStarL1Dual (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) g
          hg.memLp_top)) := by
  have hunif := tendstoUniformlyOn_histoPoly_of_hasBoxPowerSeriesOn hg
  exact ⟨hunif, tendsto_toWeakStarL1Dual_of_tendstoUniformlyOn
    (fun _ ↦ (continuous_histoPoly _ _ _ _ _).continuousOn) hg.continuousOn hunif⟩

private theorem tendsto_toWeakStarL1Dual_congr_boxRect {n : ℕ}
    {ξ₁ η₁ ξ₂ η₂ : Fin n → ℝ} (hξ : ξ₁ = ξ₂) (hη : η₁ = η₂)
    {gSeq₁ gSeq₂ : ℕ → (Fin n → ℝ) → ℝ} (hgSeq : gSeq₁ = gSeq₂) {g : (Fin n → ℝ) → ℝ}
    {hgSeq₁ : ∀ N, MemLp (gSeq₁ N) ⊤ (volume.restrict (boxRect ξ₁ η₁))}
    {hg₁ : MemLp g ⊤ (volume.restrict (boxRect ξ₁ η₁))}
    {hgSeq₂ : ∀ N, MemLp (gSeq₂ N) ⊤ (volume.restrict (boxRect ξ₂ η₂))}
    {hg₂ : MemLp g ⊤ (volume.restrict (boxRect ξ₂ η₂))}
    (h : Tendsto (fun N ↦ toWeakStarL1Dual (boxRect ξ₁ η₁) (gSeq₁ N) (hgSeq₁ N))
      atTop (𝓝 (toWeakStarL1Dual (boxRect ξ₁ η₁) g hg₁))) :
    Tendsto (fun N ↦ toWeakStarL1Dual (boxRect ξ₂ η₂) (gSeq₂ N) (hgSeq₂ N))
      atTop (𝓝 (toWeakStarL1Dual (boxRect ξ₂ η₂) g hg₂)) := by
  subst hξ hη hgSeq
  exact h

/-- Unit-cube normalization of Lemma 4.1 on `[-1, 1]^n` centered at `0`. -/
theorem lemma_uniform_limit_unitCube {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : HasBoxPowerSeriesOn g 0 (fun _ ↦ 1)) :
    TendstoUniformlyOn
        (fun N : ℕ ↦ histoPoly (fun _ ↦ -1) (fun _ ↦ 1) 0 (fun _ ↦ N) g)
        g atTop (boxRect (fun _ ↦ -1) (fun _ ↦ 1)) ∧
      Tendsto
        (fun N : ℕ ↦ toWeakStarL1Dual (boxRect (fun _ ↦ -1) (fun _ ↦ 1))
          (histoPoly (fun _ ↦ -1) (fun _ ↦ 1) 0 (fun _ ↦ N) g)
          (memLp_top_of_continuousOn_boxRect (continuous_histoPoly _ _ _ _ _).continuousOn))
        atTop
        (𝓝 (toWeakStarL1Dual (boxRect (fun _ ↦ -1) (fun _ ↦ 1)) g
          (memLp_top_of_continuousOn_boxRect
            (by simpa only [Pi.zero_apply, zero_sub, zero_add] using hg.continuousOn)))) := by
  have hlo : (fun k : Fin n ↦ (0 : Fin n → ℝ) k - 1) = fun _ ↦ -1 := funext fun _ ↦ zero_sub 1
  have hhi : (fun k : Fin n ↦ (0 : Fin n → ℝ) k + 1) = fun _ ↦ 1 := funext fun _ ↦ zero_add 1
  obtain ⟨hunif, hweak⟩ := lemma_uniform_limit hg
  refine ⟨by rwa [hlo, hhi] at hunif, ?_⟩
  exact tendsto_toWeakStarL1Dual_congr_boxRect hlo hhi (by simp only [hlo, hhi]) hweak

end UniformAndWeakStarLimit

/-! ### Theorem 4.2 (`\label{analytic solution}`) and Corollary 4.2.1 (`\label{analytic cor}`) -/

section AnalyticImplicitTheorems

/-- **Theorem 4.2 (`\label{analytic solution}`)**: if `f` is continuous on
`boxRect (a - r) (a + r) × [c, d]` and satisfies `HasOrientedUniqueRootOn`, and `g` is the
implicit root (`g x ∈ [c, d]`, `f (x, g x) = 0`) admitting a convergent power series on an
expanded box around `boxRect (a - r) (a + r)`, then `analyticApproxPoly f (a - r) (a + r) a c d N`
converges to `g` both uniformly on `boxRect (a - r) (a + r)` and weak-star in
`WeakDual ℝ (Lp ℝ 1 (volume.restrict (boxRect (a - r) (a + r))))`. -/
theorem theorem_analytic_solution {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {a r : Fin n → ℝ} {c d : ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k) ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) c d)
    (hg_ps : HasBoxPowerSeriesOn g a r)
    (hg : ∀ x ∈ boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k),
      g x ∈ Icc c d ∧ f (x, g x) = 0) :
    TendstoUniformlyOn
        (analyticApproxPoly f (fun k ↦ a k - r k) (fun k ↦ a k + r k) a c d)
        g atTop (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) ∧
      Tendsto
        (fun N : ℕ ↦ toWeakStarL1Dual (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k))
          (analyticApproxPoly f (fun k ↦ a k - r k) (fun k ↦ a k + r k) a c d N)
          (memLp_top_analyticApproxPoly _ _ _ _ _ _ _))
        atTop
        (𝓝 (toWeakStarL1Dual (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) g
          hg_ps.memLp_top)) := by
  have hr : ∀ k, 0 < r k := ((hasBoxPowerSeriesOn_def g a r).mp hg_ps).1
  have hev : ∀ᶠ N : ℕ in atTop,
      analyticApproxPoly f (fun k ↦ a k - r k) (fun k ↦ a k + r k) a c d N =
        histoPoly (fun k ↦ a k - r k) (fun k ↦ a k + r k) a (fun _ ↦ N) g := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact analyticApproxPoly_eq_histoPoly (fun k ↦ by linarith [hr k]) hN hf hroot
      hg_ps.integrableOn hg
  obtain ⟨hunif, hweak⟩ := lemma_uniform_limit hg_ps
  refine ⟨hunif.congr (hev.mono fun _ h _ _ ↦ congrFun h.symm _), hweak.congr' ?_⟩
  filter_upwards [hev] with N hN
  simp only [hN]

/-- Specialization of Theorem 4.2 under the interior single-jump condition `HasSingleJumpOn`. -/
theorem theorem_analytic_solution_of_hasSingleJumpOn {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {a r : Fin n → ℝ} {c d : ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k) ×ˢ Icc c d))
    (hjump : HasSingleJumpOn f (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) c d)
    (hg_ps : HasBoxPowerSeriesOn g a r)
    (hg : ∀ x ∈ boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k),
      g x ∈ Icc c d ∧ f (x, g x) = 0) :
    TendstoUniformlyOn
        (analyticApproxPoly f (fun k ↦ a k - r k) (fun k ↦ a k + r k) a c d)
        g atTop (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) ∧
      Tendsto
        (fun N : ℕ ↦ toWeakStarL1Dual (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k))
          (analyticApproxPoly f (fun k ↦ a k - r k) (fun k ↦ a k + r k) a c d N)
          (memLp_top_analyticApproxPoly _ _ _ _ _ _ _))
        atTop
        (𝓝 (toWeakStarL1Dual (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) g
          hg_ps.memLp_top)) :=
  theorem_analytic_solution hf hjump.hasOrientedUniqueRootOn hg_ps hg

/-- Unit-cube normalization of Theorem 4.2 on `[-1, 1]^n × [c, d]` centered at `0`. -/
theorem theorem_analytic_solution_unitCube {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {c d : ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (boxRect (fun _ ↦ -1) (fun _ ↦ 1) ×ˢ Icc c d))
    (hjump : HasSingleJumpOn f (boxRect (fun _ ↦ -1) (fun _ ↦ 1)) c d)
    (hg_ps : HasBoxPowerSeriesOn g 0 (fun _ ↦ 1))
    (hg : ∀ x ∈ boxRect (fun _ ↦ -1) (fun _ ↦ 1), g x ∈ Icc c d ∧ f (x, g x) = 0) :
    TendstoUniformlyOn
        (analyticApproxPoly f (fun _ ↦ -1) (fun _ ↦ 1) 0 c d)
        g atTop (boxRect (fun _ ↦ -1) (fun _ ↦ 1)) ∧
      Tendsto
        (fun N : ℕ ↦ toWeakStarL1Dual (boxRect (fun _ ↦ -1) (fun _ ↦ 1))
          (analyticApproxPoly f (fun _ ↦ -1) (fun _ ↦ 1) 0 c d N)
          (memLp_top_analyticApproxPoly _ _ _ _ _ _ _))
        atTop
        (𝓝 (toWeakStarL1Dual (boxRect (fun _ ↦ -1) (fun _ ↦ 1)) g
          (memLp_top_of_continuousOn_boxRect
            (by simpa only [Pi.zero_apply, zero_sub, zero_add] using hg_ps.continuousOn)))) := by
  have hlo : (fun k : Fin n ↦ (0 : Fin n → ℝ) k - 1) = fun _ ↦ -1 := funext fun _ ↦ zero_sub 1
  have hhi : (fun k : Fin n ↦ (0 : Fin n → ℝ) k + 1) = fun _ ↦ 1 := funext fun _ ↦ zero_add 1
  obtain ⟨hunif, hweak⟩ := theorem_analytic_solution_of_hasSingleJumpOn
    (by rwa [hlo, hhi]) (by rwa [hlo, hhi]) hg_ps (by rwa [hlo, hhi])
  refine ⟨by rwa [hlo, hhi] at hunif, ?_⟩
  exact tendsto_toWeakStarL1Dual_congr_boxRect hlo hhi (by simp only [hlo, hhi]) hweak

/-- **Corollary 4.2.1 (`\label{analytic cor}`)**: if `f` is $C^1$ at `(a, b)` with `f (a, b) = 0`
and `∂_y f (a, b) ≠ 0`, and `g` is a local implicit function (`g a = b`, `f (x, g x) = 0` near `a`)
that is real-analytic at `a`, then there exist a compact rectangle
`boxRect (a - r) (a + r) × [c, d]` around `(a, b)` on which `HasSingleJumpOn` holds, `g` maps
into `(c, d)` solving `f (x, g x) = 0`, `g` admits a convergent power series on an expanded box,
and `analyticApproxPoly` converges to `g` both uniformly and weak-star in `L^∞`. -/
theorem corollary_analytic_cor {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {a : Fin n → ℝ} {b : ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 1 f (a, b)) (hfab : f (a, b) = 0)
    (hderiv : deriv (fun y ↦ f (a, y)) b ≠ 0)
    (hga : g a = b) (hzero : ∀ᶠ x in 𝓝 a, f (x, g x) = 0)
    (hg_an : AnalyticAt ℝ g a) :
    ∃ (r : Fin n → ℝ) (c d : ℝ) (hg_ps : HasBoxPowerSeriesOn g a r),
      (∀ k, 0 < r k) ∧ c < b ∧ b < d ∧
      ContinuousOn f (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k) ×ˢ Icc c d) ∧
      HasSingleJumpOn f (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) c d ∧
      (∀ x ∈ boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k),
        g x ∈ Ioo c d ∧ f (x, g x) = 0) ∧
      TendstoUniformlyOn
        (analyticApproxPoly f (fun k ↦ a k - r k) (fun k ↦ a k + r k) a c d)
        g atTop (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) ∧
      Tendsto
        (fun N : ℕ ↦ toWeakStarL1Dual (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k))
          (analyticApproxPoly f (fun k ↦ a k - r k) (fun k ↦ a k + r k) a c d N)
          (memLp_top_analyticApproxPoly _ _ _ _ _ _ _))
        atTop
        (𝓝 (toWeakStarL1Dual (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) g
          hg_ps.memLp_top)) := by
  obtain ⟨ξ₀, η₀, c, d, hξη₀, hcb, hbd, hf_cont₀, hjump₀⟩ :=
    exists_boxRect_hasSingleJumpOn_of_contDiffAt hf hfab hderiv
  obtain ⟨ρ, hρ_pos, hρ⟩ := exists_box_hasBoxPowerSeriesOn_of_analyticAt hg_an
  have hg_Ioo : ∀ᶠ x in 𝓝 a, g x ∈ Ioo c d :=
    hg_an.continuousAt.eventually (Ioo_mem_nhds (hga.symm ▸ hcb) (hga.symm ▸ hbd))
  have hbox₀_nhds : ∀ᶠ x in 𝓝 a, x ∈ boxRect ξ₀ η₀ := by
    have hop : (Set.univ.pi fun k : Fin n ↦ Ioo (ξ₀ k) (η₀ k)) ∈ 𝓝 a :=
      set_pi_mem_nhds Set.finite_univ fun k _ ↦ Ioo_mem_nhds (hξη₀ k).1 (hξη₀ k).2
    refine Filter.mem_of_superset hop fun x hx ↦ mem_boxRect.mpr fun k ↦ ?_
    exact ⟨(hx k (Set.mem_univ k)).1.le, (hx k (Set.mem_univ k)).2.le⟩
  obtain ⟨ε, hε_pos, hε_ball⟩ :=
    Metric.mem_nhds_iff.mp (Filter.Eventually.and hbox₀_nhds (hg_Ioo.and hzero))
  let r : Fin n → ℝ := fun _ ↦ min ρ (ε / 2)
  have hr_pos : ∀ k, 0 < r k := fun _ ↦ lt_min hρ_pos (half_pos hε_pos)
  have hbox_ball : boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k) ⊆ Metric.ball a ε := by
    intro x hx
    rw [mem_boxRect] at hx
    rw [Metric.mem_ball]
    refine ((dist_pi_le_iff (le_of_lt (lt_min hρ_pos (half_pos hε_pos)))).mpr fun k ↦ ?_).trans_lt
      ((min_le_right ρ (ε / 2)).trans_lt (half_lt_self hε_pos))
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩
  have hsub : boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k) ⊆ boxRect ξ₀ η₀ :=
    fun x hx ↦ (hε_ball (hbox_ball hx)).1
  have hg_ps : HasBoxPowerSeriesOn g a r :=
    hρ r fun k ↦ ⟨hr_pos k, min_le_left ρ (ε / 2)⟩
  have hf_cont : ContinuousOn f (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k) ×ˢ Icc c d) :=
    hf_cont₀.mono (Set.prod_mono hsub Subset.rfl)
  have hjump : HasSingleJumpOn f (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) c d :=
    ⟨hjump₀.1, fun x hx ↦ hjump₀.2 x (hsub hx)⟩
  have hg_props : ∀ x ∈ boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k),
      g x ∈ Ioo c d ∧ f (x, g x) = 0 :=
    fun x hx ↦ (hε_ball (hbox_ball hx)).2
  obtain ⟨hunif, hweak⟩ := theorem_analytic_solution_of_hasSingleJumpOn hf_cont hjump hg_ps
    fun x hx ↦ ⟨Ioo_subset_Icc_self (hg_props x hx).1, (hg_props x hx).2⟩
  exact ⟨r, c, d, hg_ps, hr_pos, hcb, hbd, hf_cont, hjump, hg_props, hunif, hweak⟩

/-- Origin-centered specialization of Corollary 4.2.1 at `(a, b) = (0, 0)`. -/
theorem corollary_analytic_cor_zero {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 1 f (0, 0)) (hf0 : f (0, 0) = 0)
    (hderiv : deriv (fun y ↦ f (0, y)) 0 ≠ 0)
    (hg0 : g 0 = 0) (hzero : ∀ᶠ x in 𝓝 0, f (x, g x) = 0)
    (hg_an : AnalyticAt ℝ g 0) :
    ∃ (r : Fin n → ℝ) (c d : ℝ) (hg_ps : HasBoxPowerSeriesOn g 0 r),
      (∀ k, 0 < r k) ∧ c < 0 ∧ 0 < d ∧
      ContinuousOn f (boxRect (fun k ↦ -r k) r ×ˢ Icc c d) ∧
      HasSingleJumpOn f (boxRect (fun k ↦ -r k) r) c d ∧
      (∀ x ∈ boxRect (fun k ↦ -r k) r, g x ∈ Ioo c d ∧ f (x, g x) = 0) ∧
      TendstoUniformlyOn (analyticApproxPoly f (fun k ↦ -r k) r 0 c d)
        g atTop (boxRect (fun k ↦ -r k) r) ∧
      Tendsto
        (fun N : ℕ ↦ toWeakStarL1Dual (boxRect (fun k ↦ -r k) r)
          (analyticApproxPoly f (fun k ↦ -r k) r 0 c d N)
          (memLp_top_analyticApproxPoly _ _ _ _ _ _ _))
        atTop
        (𝓝 (toWeakStarL1Dual (boxRect (fun k ↦ -r k) r) g
          (memLp_top_of_continuousOn_boxRect
            (by simpa only [Pi.zero_apply, zero_sub, zero_add] using hg_ps.continuousOn)))) := by
  obtain ⟨r, c, d, hg_ps, hr_pos, hcb, hbd, hf_cont, hjump, hg_props, hunif, hweak⟩ :=
    corollary_analytic_cor hf hf0 hderiv hg0 hzero hg_an
  have hlo : (fun k : Fin n ↦ (0 : Fin n → ℝ) k - r k) = fun k ↦ -r k :=
    funext fun _ ↦ zero_sub _
  have hhi : (fun k : Fin n ↦ (0 : Fin n → ℝ) k + r k) = r :=
    funext fun _ ↦ zero_add _
  refine ⟨r, c, d, hg_ps, hr_pos, hcb, hbd, by rwa [hlo, hhi] at hf_cont,
    by rwa [hlo, hhi] at hjump, by rwa [hlo, hhi] at hg_props,
    by rwa [hlo, hhi] at hunif, ?_⟩
  exact tendsto_toWeakStarL1Dual_congr_boxRect hlo hhi (by simp only [hlo, hhi]) hweak

/-- **Real-analytic implicit function corollary (lines 1079–1080)**: if `f` is real-analytic at
`(a, b)` with `f (a, b) = 0` and `∂_y f (a, b) ≠ 0`, then there exists a local real-analytic
implicit function `g` with `g a = b` satisfying all conclusions of Corollary 4.2.1. -/
theorem corollary_analytic_cor_of_analyticAt {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {a : Fin n → ℝ} {b : ℝ}
    (hf : AnalyticAt ℝ f (a, b)) (hfab : f (a, b) = 0)
    (hderiv : deriv (fun y ↦ f (a, y)) b ≠ 0) :
    ∃ g : (Fin n → ℝ) → ℝ,
      AnalyticAt ℝ g a ∧ g a = b ∧
      ∃ (r : Fin n → ℝ) (c d : ℝ) (hg_ps : HasBoxPowerSeriesOn g a r),
        (∀ k, 0 < r k) ∧ c < b ∧ b < d ∧
        ContinuousOn f (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k) ×ˢ Icc c d) ∧
        HasSingleJumpOn f (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) c d ∧
        (∀ x ∈ boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k),
          g x ∈ Ioo c d ∧ f (x, g x) = 0) ∧
        TendstoUniformlyOn
          (analyticApproxPoly f (fun k ↦ a k - r k) (fun k ↦ a k + r k) a c d)
          g atTop (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) ∧
        Tendsto
          (fun N : ℕ ↦ toWeakStarL1Dual (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k))
            (analyticApproxPoly f (fun k ↦ a k - r k) (fun k ↦ a k + r k) a c d N)
            (memLp_top_analyticApproxPoly _ _ _ _ _ _ _))
          atTop
          (𝓝 (toWeakStarL1Dual (boxRect (fun k ↦ a k - r k) (fun k ↦ a k + r k)) g
            hg_ps.memLp_top)) := by
  let F : (Fin n → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p ↦ ![f (p.1, p.2 0)]
  have hF_an : AnalyticAt ℝ F (a, ![b]) := by
    let φ : (Fin n → ℝ) × (Fin 1 → ℝ) → (Fin n → ℝ) × ℝ := fun p ↦ (p.1, p.2 0)
    have hφ_an : AnalyticAt ℝ φ (a, ![b]) :=
      analyticAt_fst.prod
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticAt
          ((a, (![b] : Fin 1 → ℝ)).2) |>.comp analyticAt_snd)
    have hf_phi : AnalyticAt ℝ f (φ (a, ![b])) := by simpa [φ] using hf
    have hcomp : AnalyticAt ℝ (fun p ↦ f (φ p)) (a, ![b]) := hf_phi.comp hφ_an
    refine AnalyticAt.pi fun i ↦ ?_
    fin_cases i
    exact hcomp
  have hFab : F (a, ![b]) = 0 := by
    ext i
    fin_cases i
    simpa [F] using hfab
  have hdet : (jacobianY F a ![b]).det ≠ 0 := by
    rw [Matrix.det_fin_one, jacobianY_apply]
    have hcurve : (fun t : ℝ ↦ F (a, Function.update (![b] : Fin 1 → ℝ) 0 t) 0) =
        fun t ↦ f (a, t) := funext fun t ↦ by simp [F]
    rwa [hcurve]
  obtain ⟨ξ, η, c₁, d₁, G, hξη, _, hGa, _, _, hG_an, hG_zero, _, _⟩ :=
    analytic_implicit_function_rect hF_an hFab hdet
  let g : (Fin n → ℝ) → ℝ := fun x ↦ G x 0
  have hga : g a = b := by
    simpa [g] using congrFun hGa 0
  have hg_an : AnalyticAt ℝ g a :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticAt (G a)).comp
      (hG_an a (mem_boxRect.mpr fun k ↦ ⟨(hξη k).1.le, (hξη k).2.le⟩))
  have hbox_nhds : boxRect ξ η ∈ 𝓝 a := by
    have hop : (Set.univ.pi fun k : Fin n ↦ Ioo (ξ k) (η k)) ∈ 𝓝 a :=
      set_pi_mem_nhds Set.finite_univ fun k _ ↦ Ioo_mem_nhds (hξη k).1 (hξη k).2
    refine Filter.mem_of_superset hop fun x hx ↦ mem_boxRect.mpr fun k ↦ ?_
    exact ⟨(hx k (Set.mem_univ k)).1.le, (hx k (Set.mem_univ k)).2.le⟩
  have hzero : ∀ᶠ x in 𝓝 a, f (x, g x) = 0 := by
    filter_upwards [hbox_nhds] with x hx
    simpa [F, g] using congrFun (hG_zero x hx).2 0
  exact ⟨g, hg_an, hga, corollary_analytic_cor (hf.contDiffAt.of_le le_top) hfab hderiv hga hzero
    hg_an⟩

end AnalyticImplicitTheorems

/-! ### Non-Vacuity Instantiation on Example 4.1 (`\label{sphere_ex}`) -/

section SphereApplication

/-- The upper-hemisphere implicit function `ex41SphereG x = (1 - x_0^2 - x_1^2)^(1/2)` admits a
convergent bivariate power series on the expanded box `[-3/5, 3/5]^2` around `[-1/2, 1/2]^2`. -/
theorem ex41SphereG_hasPowerSeriesOn :
    HasBoxPowerSeriesOn ex41SphereG 0 ![1 / 2, 1 / 2] := by
  rw [hasBoxPowerSeriesOn_def]
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, ex41SphereCoeff, 1 / 5, 1,
    by norm_num, zero_le_one, fun β ↦ ?_, fun x hx ↦ ?_⟩
  · have hprod : ∏ k : Fin 2, ((1 + (1 / 5 : ℝ)) * ![1 / 2, 1 / 2] k) ^ (β k) =
        (1 / 2 + 1 / 10 : ℝ) ^ (∑ k : Fin 2, β k) := by
      rw [Fin.prod_univ_two, Fin.sum_univ_two, pow_add]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hprod]
    exact ex41SphereG_hasPowerSeries.1 β
  · have hx' : x ∈ boxRect ![-1 / 2 - 1 / 10, -1 / 2 - 1 / 10]
        ![1 / 2 + 1 / 10, 1 / 2 + 1 / 10] := by
      rw [mem_boxRect] at hx ⊢
      intro k
      have hk := hx k
      fin_cases k <;> simp at hk ⊢ <;> constructor <;> linarith
    simpa only [Pi.zero_apply, sub_zero] using ex41SphereG_hasPowerSeries.2 x hx'

/-- Concrete non-vacuity instantiation on Example 4.1 (`\label{sphere_ex}`): on
`[-1/2, 1/2]^2 × [0, 3/2]`, the equispaced polynomial approximations
`analyticApproxPoly ex41Sphere ![-1/2, -1/2] ![1/2, 1/2] 0 0 (3/2) N` converge both uniformly on
`[-1/2, 1/2]^2` and weak-star in
`WeakDual ℝ (Lp ℝ 1 (volume.restrict (boxRect ![-1/2, -1/2] ![1/2, 1/2])))` to `ex41SphereG`. -/
theorem ex41Sphere_analytic_convergence :
    TendstoUniformlyOn
        (analyticApproxPoly ex41Sphere ![-1 / 2, -1 / 2] ![1 / 2, 1 / 2] 0 0 (3 / 2))
        ex41SphereG atTop (boxRect ![-1 / 2, -1 / 2] ![1 / 2, 1 / 2]) ∧
      Tendsto
        (fun N : ℕ ↦ toWeakStarL1Dual (boxRect ![-1 / 2, -1 / 2] ![1 / 2, 1 / 2])
          (analyticApproxPoly ex41Sphere ![-1 / 2, -1 / 2] ![1 / 2, 1 / 2] 0 0 (3 / 2) N)
          (memLp_top_analyticApproxPoly _ _ _ _ _ _ _))
        atTop
        (𝓝 (toWeakStarL1Dual (boxRect ![-1 / 2, -1 / 2] ![1 / 2, 1 / 2]) ex41SphereG
          (memLp_top_of_continuousOn_boxRect
            (by
              have hlo : (fun k : Fin 2 ↦ (0 : Fin 2 → ℝ) k - ![1 / 2, 1 / 2] k) =
                  ![-1 / 2, -1 / 2] := by ext k; fin_cases k <;> norm_num
              have hhi : (fun k : Fin 2 ↦ (0 : Fin 2 → ℝ) k + ![1 / 2, 1 / 2] k) =
                  ![1 / 2, 1 / 2] := by ext k; fin_cases k <;> norm_num
              simpa only [hlo, hhi] using ex41SphereG_hasPowerSeriesOn.continuousOn)))) := by
  have hlo : (fun k : Fin 2 ↦ (0 : Fin 2 → ℝ) k - ![1 / 2, 1 / 2] k) = ![-1 / 2, -1 / 2] := by
    ext k
    fin_cases k <;> norm_num
  have hhi : (fun k : Fin 2 ↦ (0 : Fin 2 → ℝ) k + ![1 / 2, 1 / 2] k) = ![1 / 2, 1 / 2] := by
    ext k
    fin_cases k <;> norm_num
  have hcont_f : ContinuousOn ex41Sphere
      (boxRect ![-1 / 2, -1 / 2] ![1 / 2, 1 / 2] ×ˢ Icc (0 : ℝ) (3 / 2)) := by
    have hcont : Continuous ex41Sphere := by
      have heq : ex41Sphere = fun p : (Fin 2 → ℝ) × ℝ ↦ (p.1 0) ^ 2 + (p.1 1) ^ 2 + p.2 ^ 2 - 1 :=
        funext ex41Sphere_def
      rw [heq]
      fun_prop
    exact hcont.continuousOn
  obtain ⟨hunif, hweak⟩ := theorem_analytic_solution_of_hasSingleJumpOn
    (a := 0) (r := ![1 / 2, 1 / 2])
    (by rw [hlo, hhi]; exact hcont_f)
    (by rw [hlo, hhi]; exact ex41Sphere_hasSingleJumpOn)
    ex41SphereG_hasPowerSeriesOn
    (fun x hx ↦ by
      rw [hlo, hhi] at hx
      exact ⟨Ioo_subset_Icc_self (ex41Sphere_implicit x hx).1, (ex41Sphere_implicit x hx).2⟩)
  refine ⟨by rwa [hlo, hhi] at hunif, ?_⟩
  exact tendsto_toWeakStarL1Dual_congr_boxRect hlo hhi (by simp only [hlo, hhi]) hweak

end SphereApplication

end Papers.arxiv_2207_04605
