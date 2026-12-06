module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11696.DriftConvergence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Catalan Asymptotics and Drift Riccati Perturbation Series Solution

This module formalizes the Catalan closed form and Stirling asymptotic equivalence for the
drift majorant sequence, and proves that the convergent perturbation series uniquely solves the
first-order drift Riccati ODE on $[0, \frac{1}{2\delta}]$ in Metsch, Neuhauser, Jouffroy,
Laleg-Kirati, and Reger, *Accelerating Extremum Seeking Convergence by Richardson Extrapolation
Methods* (`arXiv:2203.11696v1`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2203_11696.driftAlpha_eq_catalan`,
  `Papers.arxiv_2203_11696.catalan_stirling_isEquivalent`,
  `Papers.arxiv_2203_11696.driftAlpha_stirling_isEquivalent`:
  Catalan closed form for $\alpha_n$ and Stirling asymptotic equivalence.
- `Papers.arxiv_2203_11696.drift_perturbSeries_solves_riccati`,
  `Papers.arxiv_2203_11696.drift_riccati_unique_on_Icc`,
  `Papers.arxiv_2203_11696.drift_riccati_eq_perturbSeries`,
  `Papers.arxiv_2203_11696.drift_riccati_sub_z0_bound`:
  proof that $\sum_{n=0}^\infty z_n(t)\delta^n$ uniquely solves the first-order drift Riccati ODE
  on $[0, \frac{1}{2\delta}]$ and explicit zeroth-order truncation error bound.

## Source correspondence
- Section III.B, Equations (15)–(17), Section IV.C, Appendix E, Equations (23)–(25), and
  Supplementary Section H, Lemma H.4, Equations (42)–(45).
-/

public section

namespace Papers.arxiv_2203_11696

private theorem continuous_finset_sum_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [show (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t from funext (fun _ ↦ Finset.sum_insert ha)]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem hasDerivAt_finset_sum_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    {f' : α → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun u : ℝ ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    rw [show (fun u : ℝ ↦ ∑ i ∈ insert a s, f i u) =
        fun u : ℝ ↦ f a u + ∑ i ∈ s, f i u from funext (fun _ ↦ Finset.sum_insert ha),
      Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem sum_range_triangle_eq (a b : ℕ → ℝ) (M : ℕ) :
    (∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M - j + 1), a j * b k) =
      ∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1), a j * b (n - j) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : (∑ j ∈ Finset.range (m + 2), ∑ k ∈ Finset.range (m + 1 - j + 1), a j * b k) =
        (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - j + 1), a j * b k) +
          ∑ j ∈ Finset.range (m + 2), a j * b (m + 1 - j) := by
      rw [Finset.sum_range_succ (fun j ↦ ∑ k ∈ Finset.range (m + 1 - j + 1), a j * b k) (m + 1),
        Finset.sum_range_succ (fun j ↦ a j * b (m + 1 - j)) (m + 1)]
      have hlast : (∑ k ∈ Finset.range (m + 1 - (m + 1) + 1), a (m + 1) * b k) =
          a (m + 1) * b (m + 1 - (m + 1)) := by simp
      rw [hlast, ← add_assoc, ← Finset.sum_add_distrib]
      refine congrArg (· + _) (Finset.sum_congr rfl (fun j hj ↦ ?_))
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Finset.sum_range_succ]
    rw [hsplit, ih, Finset.sum_range_succ (fun n ↦
      ∑ j ∈ Finset.range (n + 1), a j * b (n - j)) (m + 1)]

private theorem driftHorizon_pos {δ : ℝ} (hδ : 0 < δ) : 0 < driftHorizon δ := by
  rw [driftHorizon_def]; positivity

private theorem driftRecursionConst_nonneg {ε ω q₀ δ : ℝ} (hδ : 0 < δ) :
    0 ≤ driftRecursionConst ε ω q₀ δ := by
  rw [driftRecursionConst_def]; positivity

private theorem driftAlpha_nonneg {ε ω q₀ δ z₀_init : ℝ} (hδ : 0 < δ) (n : ℕ) :
    0 ≤ driftAlpha ε ω q₀ δ z₀_init n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · rw [driftAlpha_zero, driftAlphaZero_def, driftHorizon_def]; positivity
    · rw [driftAlpha_succ]
      exact mul_nonneg (driftRecursionConst_nonneg hδ) (Finset.sum_nonneg (fun j hj ↦
        mul_nonneg (ih j (Finset.mem_range.mp hj))
          (ih (m - j) (Nat.lt_succ_of_le (Nat.sub_le m j)))))

/-! ### Part 3: Catalan Closed Form and Stirling Asymptotics for the Majorant Series -/

/-- Closed-form representation of the majorant sequence in terms of the Catalan numbers:
$\alpha_n = C^n \alpha_0^{n+1} C_n$. -/
theorem driftAlpha_eq_catalan (ε ω q₀ δ z₀_init : ℝ) (n : ℕ) :
    driftAlpha ε ω q₀ δ z₀_init n =
      driftRecursionConst ε ω q₀ δ ^ n * driftAlphaZero ε ω δ z₀_init ^ (n + 1) *
        (catalan n : ℝ) := by
  let C : ℝ := driftRecursionConst ε ω q₀ δ
  let α₀ : ℝ := driftAlphaZero ε ω δ z₀_init
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · rw [driftAlpha_zero, catalan_zero]; simp
    · rw [driftAlpha_succ]
      have hsum : (∑ j ∈ Finset.range (m + 1),
            driftAlpha ε ω q₀ δ z₀_init j * driftAlpha ε ω q₀ δ z₀_init (m - j)) =
          C ^ m * α₀ ^ (m + 2) *
            ∑ j ∈ Finset.range (m + 1), (catalan j : ℝ) * (catalan (m - j) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj ↦ ?_)
        have hj_lt : j < m + 1 := Finset.mem_range.mp hj
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj_lt
        rw [ih j hj_lt, ih (m - j) (Nat.lt_succ_of_le (Nat.sub_le m j))]
        have hCpow : C ^ j * C ^ (m - j) = C ^ m := by rw [← pow_add, Nat.add_sub_of_le hj_le]
        have hαpow : α₀ ^ (j + 1) * α₀ ^ (m - j + 1) = α₀ ^ (m + 2) := by
          rw [← pow_add]; congr 1; omega
        rw [show C ^ j * α₀ ^ (j + 1) * (catalan j : ℝ) *
              (C ^ (m - j) * α₀ ^ (m - j + 1) * (catalan (m - j) : ℝ)) =
            (C ^ j * C ^ (m - j)) * (α₀ ^ (j + 1) * α₀ ^ (m - j + 1)) *
              ((catalan j : ℝ) * (catalan (m - j) : ℝ)) by ring, hCpow, hαpow]
      have hcat : (catalan (m + 1) : ℝ) =
          ∑ j ∈ Finset.range (m + 1), (catalan j : ℝ) * (catalan (m - j) : ℝ) := by
        rw [catalan_succ, Nat.cast_sum, Fin.sum_univ_eq_sum_range
          (fun j ↦ ((catalan j * catalan (m - j) : ℕ) : ℝ))]
        exact Finset.sum_congr rfl (fun j _ ↦ by push_cast; rfl)
      rw [hsum, ← hcat]
      dsimp [C, α₀]
      rw [pow_succ']
      ring

/-- Stirling asymptotic equivalence for the Catalan numbers:
$C_n \sim \frac{4^n}{\sqrt{\pi}\, n^{3/2}}$ as $n \to \infty$. -/
theorem catalan_stirling_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (catalan n : ℝ))
      (fun n : ℕ ↦ (4 : ℝ) ^ n / (Real.sqrt Real.pi * (n : ℝ) ^ ((3 : ℝ) / 2))) := by
  have hcat_eq : ∀ n : ℕ, (catalan n : ℝ) =
      ((2 * n).factorial : ℝ) / (((n : ℝ) + 1) * ((n.factorial : ℝ) * (n.factorial : ℝ))) := by
    intro n
    have hmul : (n + 1) * catalan n * (n.factorial * n.factorial) = (2 * n).factorial := by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n two_pos)
      have hsub : 2 * n - n = n := by omega
      rw [hsub] at hch
      linarith [mul_assoc ((2 * n).choose n) n.factorial n.factorial]
    have hmulR : ((n : ℝ) + 1) * (catalan n : ℝ) *
        ((n.factorial : ℝ) * (n.factorial : ℝ)) = ((2 * n).factorial : ℝ) := by exact_mod_cast hmul
    rw [eq_div_iff (by positivity : ((n : ℝ) + 1) * ((n.factorial : ℝ) * (n.factorial : ℝ)) ≠ 0)]
    linarith
  have h1 := Stirling.factorial_isEquivalent_stirling
  have ht2 : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have h2 := h1.comp_tendsto ht2
  have hsucc : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (n : ℝ) + 1) (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · have hEq : ∀ᶠ n : ℕ in Filter.atTop, ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      refine Filter.Tendsto.congr' (hEq.mono (fun _ h ↦ h.symm)) ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact Nat.cast_ne_zero.mpr (by omega)
  have hquot := h2.div (hsucc.mul (h1.mul h1))
  refine (hquot.congr_left (Filter.Eventually.of_forall (fun n ↦ (hcat_eq n).symm))).congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpow_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  have hpow_num : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * (((n : ℝ) / Real.exp 1) ^ n * ((n : ℝ) / Real.exp 1) ^ n) := by
    push_cast
    rw [show (2 : ℝ) * (n : ℝ) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by ring,
      mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, two_mul, pow_add]
  have hsqrt_num : Real.sqrt (2 * ((2 * n : ℕ) : ℝ) * Real.pi) =
      2 * (Real.sqrt (n : ℝ) * Real.sqrt Real.pi) := by
    push_cast
    rw [show (2 : ℝ) * (2 * (n : ℝ)) * Real.pi = 2 ^ 2 * ((n : ℝ) * Real.pi) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul hn_pos.le]
  have hsqrt_den : Real.sqrt (2 * (n : ℝ) * Real.pi) * Real.sqrt (2 * (n : ℝ) * Real.pi) =
      2 * (n : ℝ) * Real.pi := Real.mul_self_sqrt (by positivity)
  have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hn_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
  have hnsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  change Real.sqrt (2 * ((2 * n : ℕ) : ℝ) * Real.pi) *
      (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) /
      ((n : ℝ) * (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n *
        (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n))) =
    (4 : ℝ) ^ n / (Real.sqrt Real.pi * (n : ℝ) ^ ((3 : ℝ) / 2))
  rw [hsqrt_num, hpow_num, hrpow]
  have hden_simp : (n : ℝ) * (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n *
        (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n)) =
      2 * (n : ℝ) ^ 2 * Real.pi *
        (((n : ℝ) / Real.exp 1) ^ n * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [show (n : ℝ) * (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n *
          (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n)) =
        (n : ℝ) * (Real.sqrt (2 * (n : ℝ) * Real.pi) * Real.sqrt (2 * (n : ℝ) * Real.pi)) *
          (((n : ℝ) / Real.exp 1) ^ n * ((n : ℝ) / Real.exp 1) ^ n) by ring, hsqrt_den]
    ring
  rw [hden_simp]
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hspi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  field_simp [hpow_ne, hn_pos.ne', hpi_pos.ne', hsq_pos.ne', hspi_pos.ne']
  nlinarith [hpi_sq, hnsq]

/-- Stirling asymptotic equivalence for the scaled majorant terms $\alpha_n \delta^n$:
$\alpha_n \delta^n \sim \frac{\alpha_0}{\sqrt{\pi}} \frac{(4 C \alpha_0 \delta)^n}{n^{3/2}}$
as $n \to \infty$, exhibiting the convergence threshold $4 C \alpha_0 \delta < 1$. -/
theorem driftAlpha_stirling_isEquivalent (ε ω q₀ δ z₀_init : ℝ) :
    let C : ℝ := driftRecursionConst ε ω q₀ δ
    let α₀ : ℝ := driftAlphaZero ε ω δ z₀_init
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ driftAlpha ε ω q₀ δ z₀_init n * δ ^ n)
      (fun n : ℕ ↦ α₀ / Real.sqrt Real.pi * (4 * C * α₀ * δ) ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  intro C α₀
  have hmul := (Asymptotics.IsEquivalent.refl (l := Filter.atTop)
    (u := fun n : ℕ ↦ α₀ * (C * α₀ * δ) ^ n)).mul catalan_stirling_isEquivalent
  refine (hmul.congr_left (Filter.Eventually.of_forall (fun n ↦ ?_))).congr_right
    (Filter.Eventually.of_forall (fun n ↦ ?_))
  · rw [driftAlpha_eq_catalan]; dsimp [C, α₀]; rw [mul_pow, mul_pow, pow_succ']; ring
  · dsimp
    rw [show (4 * C * α₀ * δ) ^ n = (4 : ℝ) ^ n * (C * α₀ * δ) ^ n by
      rw [← mul_pow]; congr 1; ring]
    ring

/-! ### Part 4: Perturbation Series Uniquely Solves the Drift Riccati ODE -/

/-- Under the convergence criterion $\Gamma < 1$ with $0 < \epsilon < \delta$ and $\omega > 0$,
the perturbation series $Z(t) = \sum_{n=0}^\infty z_n(t)\delta^n$ satisfies
$Z(0) = z_{0,\mathrm{init}}$ and solves the first-order drift Riccati ODE on
$[0, \frac{1}{2\delta}]$. -/
theorem drift_perturbSeries_solves_riccati {ε ω q₀ δ z₀_init : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω)
    (hΓ : driftGamma ε ω q₀ δ z₀_init < 1) :
    let z : ℕ → ℝ → ℝ := driftPerturbSeq ε ω q₀ δ z₀_init
    let Z : ℝ → ℝ := fun t ↦ ∑' n : ℕ, z n t * δ ^ n
    Z 0 = z₀_init ∧ IsDriftRiccatiSolOn ε ω q₀ δ (driftHorizon δ) Z := by
  intro z Z
  have hδ : 0 < δ := hε.trans hεδ
  have ht0_pos : 0 < driftHorizon δ := driftHorizon_pos hδ
  have hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z := driftPerturbSeq_isHierarchy hω.ne'
  have hconv := suppconvergencelemma hε hεδ hω hz hΓ
  have hα_sum : Summable (fun n : ℕ ↦ driftAlpha ε ω q₀ δ z₀_init n * δ ^ n) := hconv.1
  have hZ0 : Z 0 = z₀_init := by
    have hsum0 : Summable (fun n : ℕ ↦ z n 0 * δ ^ n) :=
      (hconv.2 0 ⟨le_rfl, ht0_pos.le⟩).2
    dsimp [Z]
    rw [hsum0.tsum_eq_zero_add, hz.zero_init, pow_zero, mul_one]
    have htail : (∑' n : ℕ, z (n + 1) 0 * δ ^ (n + 1)) = 0 := by simp [hz.succ_init]
    rw [htail, add_zero]
  let S : ℕ → ℝ → ℝ := fun N s ↦ ∑ n ∈ Finset.range (N + 1), z n s * δ ^ n
  let Q : ℕ → ℝ → ℝ := fun N s ↦
    ∑ n ∈ Finset.range N, δ ^ n * ∑ j ∈ Finset.range (n + 1), z j s * z (n - j) s
  let F : ℕ → ℝ → ℝ := fun N s ↦
    2 * ε * Real.sin (ω * s) ^ 2 * S N s - δ * driftSignal q₀ δ s * Q N s + Real.sin (ω * s)
  let F_lim : ℝ → ℝ := fun s ↦
    2 * ε * Real.sin (ω * s) ^ 2 * Z s - δ * driftSignal q₀ δ s * Z s ^ 2 + Real.sin (ω * s)
  have hS_unif : TendstoUniformlyOn S Z Filter.atTop (Set.Icc 0 (driftHorizon δ)) := by
    have hbase := tendstoUniformlyOn_tsum_nat (f := fun n s ↦ z n s * δ ^ n) hα_sum
      (s := Set.Icc 0 (driftHorizon δ)) (fun n s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ n)]
        exact mul_le_mul_of_nonneg_right
          ((drift_un_le_alpha hε hεδ.le hω hz n).2 s hs) (pow_nonneg hδ.le n))
    exact fun u hu ↦ (Filter.tendsto_add_atTop_nat 1).eventually (hbase u hu)
  have hS_cont : ∀ N : ℕ, Continuous (S N) := fun N ↦
    continuous_finset_sum_real _ (fun n _ ↦ (hz.continuous n).mul continuous_const)
  have hZ_cont : ContinuousOn Z (Set.Icc 0 (driftHorizon δ)) :=
    hS_unif.continuousOn (Filter.Frequently.of_forall (fun N ↦ (hS_cont N).continuousOn))
  let v : ℕ → ℝ := fun n ↦
    ∑ j ∈ Finset.range (n + 1),
      (driftAlpha ε ω q₀ δ z₀_init j * δ ^ j) *
        (driftAlpha ε ω q₀ δ z₀_init (n - j) * δ ^ (n - j))
  have hv_nonneg : ∀ n : ℕ, 0 ≤ v n := fun n ↦ Finset.sum_nonneg (fun j _ ↦
    mul_nonneg (mul_nonneg (driftAlpha_nonneg hδ j) (pow_nonneg hδ.le j))
      (mul_nonneg (driftAlpha_nonneg hδ (n - j)) (pow_nonneg hδ.le (n - j))))
  have hv_sum : Summable v := by
    refine summable_of_sum_range_le
      (c := (∑' j : ℕ, driftAlpha ε ω q₀ δ z₀_init j * δ ^ j) ^ 2) hv_nonneg (fun N ↦ ?_)
    rcases N with _ | M
    · simp only [Finset.range_zero, Finset.sum_empty]; positivity
    · have htri : (∑ n ∈ Finset.range (M + 1), v n) ≤
          (∑ j ∈ Finset.range (M + 1), driftAlpha ε ω q₀ δ z₀_init j * δ ^ j) ^ 2 := by
        dsimp [v]
        rw [← sum_range_triangle_eq
          (fun j ↦ driftAlpha ε ω q₀ δ z₀_init j * δ ^ j)
          (fun k ↦ driftAlpha ε ω q₀ δ z₀_init k * δ ^ k) M, sq, Finset.sum_mul]
        refine Finset.sum_le_sum (fun j _ ↦ ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le M j)))
          (fun k _ _ ↦ mul_nonneg
            (mul_nonneg (driftAlpha_nonneg hδ j) (pow_nonneg hδ.le j))
            (mul_nonneg (driftAlpha_nonneg hδ k) (pow_nonneg hδ.le k)))
      have hle_tsum : (∑ j ∈ Finset.range (M + 1), driftAlpha ε ω q₀ δ z₀_init j * δ ^ j) ≤
          ∑' j : ℕ, driftAlpha ε ω q₀ δ z₀_init j * δ ^ j :=
        hα_sum.sum_le_tsum (Finset.range (M + 1))
          (fun j _ ↦ mul_nonneg (driftAlpha_nonneg hδ j) (pow_nonneg hδ.le j))
      exact htri.trans (pow_le_pow_left₀
        (Finset.sum_nonneg (fun j _ ↦ mul_nonneg (driftAlpha_nonneg hδ j) (pow_nonneg hδ.le j)))
        hle_tsum 2)
  have hQ_term_eq : ∀ n : ℕ, ∀ s : ℝ,
      δ ^ n * ∑ j ∈ Finset.range (n + 1), z j s * z (n - j) s =
        ∑ j ∈ Finset.range (n + 1), (z j s * δ ^ j) * (z (n - j) s * δ ^ (n - j)) := by
    intro n s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      δ ^ n * (z j s * z (n - j) s)
          = (δ ^ j * δ ^ (n - j)) * (z j s * z (n - j) s) := by
            rw [← pow_add, Nat.add_sub_of_le hj_le]
      _ = (z j s * δ ^ j) * (z (n - j) s * δ ^ (n - j)) := by ring
  have hQ_unif : TendstoUniformlyOn Q (fun s ↦ Z s ^ 2) Filter.atTop
      (Set.Icc 0 (driftHorizon δ)) := by
    have hbase := tendstoUniformlyOn_tsum_nat
      (f := fun n s ↦ δ ^ n * ∑ j ∈ Finset.range (n + 1), z j s * z (n - j) s) hv_sum
      (s := Set.Icc 0 (driftHorizon δ)) (fun n s hs ↦ by
        rw [Real.norm_eq_abs, hQ_term_eq n s]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ ↦ ?_))
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hδ j),
          abs_of_pos (pow_pos hδ (n - j))]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right ((drift_un_le_alpha hε hεδ.le hω hz j).2 s hs)
            (pow_nonneg hδ.le j))
          (mul_le_mul_of_nonneg_right ((drift_un_le_alpha hε hεδ.le hω hz (n - j)).2 s hs)
            (pow_nonneg hδ.le (n - j)))
          (mul_nonneg (abs_nonneg _) (pow_nonneg hδ.le (n - j)))
          (mul_nonneg (driftAlpha_nonneg hδ j) (pow_nonneg hδ.le j)))
    refine hbase.congr_right (fun s hs ↦ ?_)
    have hnorm : Summable (fun n : ℕ ↦ ‖z n s * δ ^ n‖) := by
      simpa only [Real.norm_eq_abs] using (hconv.2 s hs).1
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm hnorm
    dsimp [Z]
    rw [sq, hcauchy]
    exact tsum_congr (fun n ↦ hQ_term_eq n s)
  have hF_unif : TendstoUniformlyOn F F_lim Filter.atTop (Set.Icc 0 (driftHorizon δ)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hS_unif hQ_unif ⊢
    intro r hr
    let M₁ : ℝ := 2 * ε + 1
    let M₂ : ℝ := δ * |q₀| + 1
    have hM₁_pos : 0 < M₁ := by dsimp [M₁]; linarith
    have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
    filter_upwards [hS_unif (r / (2 * M₁)) (by positivity),
      hQ_unif (r / (2 * M₂)) (by positivity)] with N hSN hQN s hs
    have hsin_le : |Real.sin (ω * s) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.neg_one_le_sin (ω * s), Real.sin_le_one (ω * s)]
    have hq_le : |driftSignal q₀ δ s| ≤ |q₀| := by
      rw [driftSignal_def, abs_mul, abs_of_pos (Real.exp_pos (-δ * s))]
      exact mul_le_of_le_one_right (abs_nonneg q₀)
        (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    have hdistS : |Z s - S N s| < r / (2 * M₁) := by simpa [Real.dist_eq] using hSN s hs
    have hdistQ : |Z s ^ 2 - Q N s| < r / (2 * M₂) := by simpa [Real.dist_eq] using hQN s hs
    rw [Real.dist_eq, show F_lim s - F N s = 2 * ε * Real.sin (ω * s) ^ 2 * (Z s - S N s) -
      δ * driftSignal q₀ δ s * (Z s ^ 2 - Q N s) by dsimp [F_lim, F]; ring]
    have h1 : |2 * ε * Real.sin (ω * s) ^ 2 * (Z s - S N s)| < r / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * ε)]
      calc 2 * ε * |Real.sin (ω * s) ^ 2| * |Z s - S N s|
          ≤ M₁ * |Z s - S N s| :=
            mul_le_mul_of_nonneg_right (by dsimp [M₁]; nlinarith) (abs_nonneg _)
        _ < M₁ * (r / (2 * M₁)) := mul_lt_mul_of_pos_left hdistS hM₁_pos
        _ = r / 2 := by field_simp
    have h2 : |δ * driftSignal q₀ δ s * (Z s ^ 2 - Q N s)| < r / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hδ]
      calc δ * |driftSignal q₀ δ s| * |Z s ^ 2 - Q N s|
          ≤ M₂ * |Z s ^ 2 - Q N s| :=
            mul_le_mul_of_nonneg_right (by dsimp [M₂]; nlinarith) (abs_nonneg _)
        _ < M₂ * (r / (2 * M₂)) := mul_lt_mul_of_pos_left hdistQ hM₂_pos
        _ = r / 2 := by field_simp
    exact (abs_sub _ _).trans_lt (by linarith)
  have hQ_cont : ∀ N : ℕ, Continuous (Q N) := fun N ↦
    continuous_finset_sum_real _ (fun n _ ↦
      continuous_const.mul (continuous_finset_sum_real _ (fun j _ ↦
        (hz.continuous j).mul (hz.continuous (n - j)))))
  have hF_cont : ∀ N : ℕ, Continuous (F N) := fun N ↦ by
    dsimp [F]; have := hS_cont N; have := hQ_cont N; fun_prop
  have hF_lim_cont : ContinuousOn F_lim (Set.Icc 0 (driftHorizon δ)) := by
    dsimp [F_lim]
    exact (((by fun_prop : Continuous fun s ↦ 2 * ε * Real.sin (ω * s) ^ 2).continuousOn.mul
      hZ_cont).sub ((continuous_const.mul (continuous_driftSignal q₀ δ)).continuousOn.mul
      (hZ_cont.pow 2))).add (by fun_prop : Continuous fun s ↦ Real.sin (ω * s)).continuousOn
  have hS_deriv : ∀ N : ℕ, ∀ s : ℝ, HasDerivAt (S N) (F N s) s := by
    intro N s
    have hd : HasDerivAt (S N) (∑ n ∈ Finset.range (N + 1), deriv (z n) s * δ ^ n) s :=
      hasDerivAt_finset_sum_real _ (fun n _ ↦ ((hz.differentiable n s).hasDerivAt).mul_const _)
    convert hd using 1
    rw [Finset.sum_range_succ' _ N]
    have h0 : deriv (z 0) s * δ ^ 0 =
        2 * ε * Real.sin (ω * s) ^ 2 * (z 0 s * δ ^ 0) + Real.sin (ω * s) := by
      rw [pow_zero, mul_one, mul_one]; linarith [hz.zero_ode s]
    have hsucc : (∑ n ∈ Finset.range N, deriv (z (n + 1)) s * δ ^ (n + 1)) =
        (∑ n ∈ Finset.range N, 2 * ε * Real.sin (ω * s) ^ 2 * (z (n + 1) s * δ ^ (n + 1))) -
          δ * driftSignal q₀ δ s * Q N s := by
      have hterm : ∀ n ∈ Finset.range N,
          deriv (z (n + 1)) s * δ ^ (n + 1) =
            2 * ε * Real.sin (ω * s) ^ 2 * (z (n + 1) s * δ ^ (n + 1)) -
              δ * driftSignal q₀ δ s *
                (δ ^ n * ∑ j ∈ Finset.range (n + 1), z j s * z (n - j) s) := by
        intro n _
        have hode := hz.succ_ode n s
        have h1 : deriv (z (n + 1)) s =
            2 * ε * Real.sin (ω * s) ^ 2 * z (n + 1) s -
              driftSignal q₀ δ s * ∑ j ∈ Finset.range (n + 1), z j s * z (n - j) s := by linarith
        rw [h1, pow_succ']; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      congr 1; dsimp [Q]; rw [Finset.mul_sum]
    have hS_split : 2 * ε * Real.sin (ω * s) ^ 2 * S N s =
        (∑ n ∈ Finset.range N, 2 * ε * Real.sin (ω * s) ^ 2 * (z (n + 1) s * δ ^ (n + 1))) +
          2 * ε * Real.sin (ω * s) ^ 2 * (z 0 s * δ ^ 0) := by
      dsimp [S]; rw [Finset.sum_range_succ' _ N, mul_add, Finset.mul_sum]
    dsimp [F]; linarith
  have hS0 : ∀ N : ℕ, S N 0 = z₀_init := fun N ↦ by
    dsimp [S]
    rw [Finset.sum_range_succ' _ N, hz.zero_init, pow_zero, mul_one,
      Finset.sum_eq_zero (fun n _ ↦ by rw [hz.succ_init n, zero_mul]), zero_add]
  have hvolterra : ∀ t ∈ Set.Icc 0 (driftHorizon δ),
      Z t = z₀_init + ∫ s in (0 : ℝ)..t, F_lim s := by
    intro t ht
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc 0 (driftHorizon δ) := by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
    have hint_lim : Filter.Tendsto (fun N : ℕ ↦ ∫ s in (0 : ℝ)..t, F N s) Filter.atTop
        (nhds (∫ s in (0 : ℝ)..t, F_lim s)) :=
      (hF_unif.mono hsub).tendsto_intervalIntegral_of_continuousOn
        (Filter.Eventually.of_forall (fun N ↦ (hF_cont N).continuousOn))
    have hS_lim : Filter.Tendsto (fun N : ℕ ↦ S N t - z₀_init) Filter.atTop
        (nhds (Z t - z₀_init)) :=
      (hS_unif.tendsto_at ht).sub tendsto_const_nhds
    have heq_N : ∀ N : ℕ, ∫ s in (0 : ℝ)..t, F N s = S N t - z₀_init := fun N ↦ by
      rw [← hS0 N]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hS_deriv N s) ((hF_cont N).intervalIntegrable 0 t)
    linarith [tendsto_nhds_unique (hint_lim.congr heq_N) hS_lim]
  refine ⟨hZ0, hZ_cont, fun t ht ↦ ?_⟩
  have hInt : IntervalIntegrable F_lim MeasureTheory.volume 0 t :=
    (hF_lim_cont.mono
      (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hF_aesm : MeasureTheory.AEStronglyMeasurable F_lim
      (MeasureTheory.volume.restrict (Set.Icc 0 (driftHorizon δ))) :=
    hF_lim_cont.aestronglyMeasurable measurableSet_Icc
  have hderiv_int :
      HasDerivWithinAt (fun u : ℝ ↦ z₀_init + ∫ s in (0 : ℝ)..u, F_lim s) (F_lim t)
        (Set.Icc 0 (driftHorizon δ)) t := by
    have hd : HasDerivWithinAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, F_lim s) (F_lim t)
        (Set.Icc 0 (driftHorizon δ)) t := by
      by_cases h0 : t = 0
      · subst h0
        exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici 0) hInt
          ⟨Set.Icc 0 (driftHorizon δ),
            nhdsWithin_mono 0 Set.Ioi_subset_Ici_self (Icc_mem_nhdsGE ht0_pos), hF_aesm⟩
          (((hF_lim_cont 0 ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht0_pos)).mono
            Set.Ioi_subset_Ici_self)).mono Set.Icc_subset_Ici_self
      · by_cases htop : t = driftHorizon δ
        · subst htop
          exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Iic (driftHorizon δ))
            hInt ⟨Set.Icc 0 (driftHorizon δ), Icc_mem_nhdsLE ht0_pos, hF_aesm⟩
            ((hF_lim_cont (driftHorizon δ) ht).mono_of_mem_nhdsWithin
              (Icc_mem_nhdsLE ht0_pos))).mono Set.Icc_subset_Iic_self
        · have hmem : Set.Icc 0 (driftHorizon δ) ∈ nhds t :=
            Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm h0)) (lt_of_le_of_ne ht.2 htop)
          exact (intervalIntegral.integral_hasDerivAt_right hInt
            ⟨Set.Icc 0 (driftHorizon δ), hmem, hF_aesm⟩
            (hF_lim_cont.continuousAt hmem)).hasDerivWithinAt
    exact hd.const_add z₀_init
  exact hderiv_int.congr hvolterra (hvolterra t ht)

/-- Uniqueness of solutions to the first-order drift Riccati ODE on $[0, T_{\max}]$: any two
solutions with the same initial value at $0$ coincide on $[0, T_{\max}]$. -/
theorem drift_riccati_unique_on_Icc {ε ω q₀ δ Tmax : ℝ}
    {z₁ z₂ : ℝ → ℝ}
    (hz₁ : IsDriftRiccatiSolOn ε ω q₀ δ Tmax z₁)
    (hz₂ : IsDriftRiccatiSolOn ε ω q₀ δ Tmax z₂)
    (hinit : z₁ 0 = z₂ 0) :
    ∀ s ∈ Set.Icc 0 Tmax, z₁ s = z₂ s := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) Tmax) := isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hz₁.continuousOn
  obtain ⟨M₂, hM₂⟩ := hcomp.exists_bound_of_continuousOn hz₂.continuousOn
  obtain ⟨Mq, hMq⟩ := hcomp.exists_bound_of_continuousOn
    (continuous_driftSignal q₀ δ).continuousOn
  let M : ℝ := max (max |M₁| |M₂|) 0
  let Q : ℝ := max |Mq| 0
  let K : ℝ := 2 * |ε| + 2 * |δ| * Q * M
  let d : ℝ → ℝ := fun s ↦ z₁ s - z₂ s
  let d' : ℝ → ℝ := fun s ↦
    (2 * ε * Real.sin (ω * s) ^ 2 - δ * driftSignal q₀ δ s * (z₁ s + z₂ s)) * d s
  have hd_cont : ContinuousOn d (Set.Icc 0 Tmax) := hz₁.continuousOn.sub hz₂.continuousOn
  have hd_deriv : ∀ s ∈ Set.Ico 0 Tmax, HasDerivWithinAt d (d' s) (Set.Ici s) s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc 0 Tmax := ⟨hs.1, hs.2.le⟩
    have hsub_mem : Set.Icc 0 Tmax ∈ nhdsWithin s (Set.Ici s) :=
      Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Set.Icc_subset_Icc_left hs.1)
    convert ((hz₁.hasDerivWithinAt s hs_icc).mono_of_mem_nhdsWithin hsub_mem).sub
      ((hz₂.hasDerivWithinAt s hs_icc).mono_of_mem_nhdsWithin hsub_mem) using 1
    dsimp [d, d']; ring
  have hd_bound : ∀ s ∈ Set.Ico 0 Tmax, ‖d' s‖ ≤ K * ‖d s‖ := by
    intro s hs
    have hs_icc : s ∈ Set.Icc 0 Tmax := ⟨hs.1, hs.2.le⟩
    have hz1_le : |z₁ s| ≤ M := by
      have h := hM₁ s hs_icc; rw [Real.norm_eq_abs] at h
      exact h.trans ((le_abs_self M₁).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hz2_le : |z₂ s| ≤ M := by
      have h := hM₂ s hs_icc; rw [Real.norm_eq_abs] at h
      exact h.trans ((le_abs_self M₂).trans ((le_max_right _ _).trans (le_max_left _ _)))
    have hq_le : |driftSignal q₀ δ s| ≤ Q := by
      have h := hMq s hs_icc; rw [Real.norm_eq_abs] at h
      exact h.trans ((le_abs_self Mq).trans (le_max_left _ _))
    have hsin_le : |Real.sin (ω * s) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.neg_one_le_sin (ω * s), Real.sin_le_one (ω * s)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [d']; rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 : |2 * ε * Real.sin (ω * s) ^ 2| ≤ 2 * |ε| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [abs_nonneg ε]
    have h2 : |δ * driftSignal q₀ δ s * (z₁ s + z₂ s)| ≤ 2 * |δ| * Q * M := by
      rw [abs_mul, abs_mul]
      have hsum : |z₁ s + z₂ s| ≤ 2 * M := by linarith [abs_add_le (z₁ s) (z₂ s)]
      calc |δ| * |driftSignal q₀ δ s| * |z₁ s + z₂ s|
          ≤ |δ| * Q * (2 * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq_le (abs_nonneg δ)) hsum
              (abs_nonneg _) (mul_nonneg (abs_nonneg δ) (le_max_right _ _))
        _ = 2 * |δ| * Q * M := by ring
    exact (abs_sub _ _).trans (by dsimp [K]; linarith)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hd_cont hd_deriv (by dsimp [d]; linarith) hd_bound
  exact fun s hs ↦ sub_eq_zero.mp (hzero s hs)

/-- Any solution of the first-order drift Riccati ODE on $[0, \frac{1}{2\delta}]$ with initial
value $z(0) = z_{0,\mathrm{init}}$ coincides with the perturbation series
$\sum_{n=0}^\infty z_n(s)\delta^n$ whenever $0 < \epsilon < \delta$, $\omega > 0$, and
$\Gamma < 1$. -/
theorem drift_riccati_eq_perturbSeries {ε ω q₀ δ z₀_init : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω)
    (hΓ : driftGamma ε ω q₀ δ z₀_init < 1)
    {z : ℝ → ℝ} (hz : IsDriftRiccatiSolOn ε ω q₀ δ (driftHorizon δ) z)
    (hinit : z 0 = z₀_init) :
    ∀ s ∈ Set.Icc 0 (driftHorizon δ),
      z s = ∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n := by
  obtain ⟨hZ0, hZsol⟩ := drift_perturbSeries_solves_riccati hε hεδ hω hΓ
  exact drift_riccati_unique_on_Icc hz hZsol (hinit.trans hZ0.symm)

/-- Explicit zeroth-order truncation error bound: under $0 < \epsilon < \delta$, $\omega > 0$,
and $\Gamma < 1$, any solution $z$ of the drift Riccati ODE on $[0, \frac{1}{2\delta}]$ with
$z(0) = z_{0,\mathrm{init}}$ satisfies
$|z(s) - z_0(s)| \le 4 C \alpha_0^2 \delta$ for all $s \in [0, \frac{1}{2\delta}]$. -/
theorem drift_riccati_sub_z0_bound {ε ω q₀ δ z₀_init : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω)
    (hΓ : driftGamma ε ω q₀ δ z₀_init < 1)
    {z : ℝ → ℝ} (hz : IsDriftRiccatiSolOn ε ω q₀ δ (driftHorizon δ) z)
    (hinit : z 0 = z₀_init) :
    ∀ s ∈ Set.Icc 0 (driftHorizon δ),
      |z s - driftPerturbSeq ε ω q₀ δ z₀_init 0 s| ≤
        4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ := by
  intro s hs
  have hδ : 0 < δ := hε.trans hεδ
  have hhier : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init (driftPerturbSeq ε ω q₀ δ z₀_init) :=
    driftPerturbSeq_isHierarchy hω.ne'
  have hconv := suppconvergencelemma hε hεδ hω hhier hΓ
  have hcrit : 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init * δ ≤ 1 :=
    (drift_four_C_alpha0_delta_le_gamma hε hεδ.le hω).trans hΓ.le
  have hsum_z : Summable (fun n : ℕ ↦ driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n) :=
    (hconv.2 s hs).2
  have hsum_abs : Summable (fun n : ℕ ↦ |driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n|) :=
    (hconv.2 s hs).1
  have hsum_α : Summable (fun n : ℕ ↦ driftAlpha ε ω q₀ δ z₀_init n * δ ^ n) := hconv.1
  rw [drift_riccati_eq_perturbSeries hε hεδ hω hΓ hz hinit s hs]
  have hsplit : (∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n) -
      driftPerturbSeq ε ω q₀ δ z₀_init 0 s =
      ∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init (n + 1) s * δ ^ (n + 1) := by
    have h0 := hsum_z.tsum_eq_zero_add; rw [pow_zero, mul_one] at h0; linarith
  rw [hsplit]
  have htail_norm :
      Summable (fun n : ℕ ↦ ‖driftPerturbSeq ε ω q₀ δ z₀_init (n + 1) s * δ ^ (n + 1)‖) := by
    simpa only [Real.norm_eq_abs] using (summable_nat_add_iff 1).mpr hsum_abs
  have htail_α : Summable (fun n : ℕ ↦ driftAlpha ε ω q₀ δ z₀_init (n + 1) * δ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_α
  have habs_le : |∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init (n + 1) s * δ ^ (n + 1)| ≤
      ∑' n : ℕ, driftAlpha ε ω q₀ δ z₀_init (n + 1) * δ ^ (n + 1) := by
    have h1 : ‖∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init (n + 1) s * δ ^ (n + 1)‖ ≤
        ∑' n : ℕ, ‖driftPerturbSeq ε ω q₀ δ z₀_init (n + 1) s * δ ^ (n + 1)‖ :=
      norm_tsum_le_tsum_norm htail_norm
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (Summable.tsum_le_tsum (fun n ↦ ?_) htail_norm htail_α)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ (n + 1))]
    exact mul_le_mul_of_nonneg_right
      ((drift_un_le_alpha hε hεδ.le hω hhier (n + 1)).2 s hs) (pow_nonneg hδ.le (n + 1))
  let A : ℝ := ∑' n : ℕ, driftAlpha ε ω q₀ δ z₀_init n * δ ^ n
  let C : ℝ := driftRecursionConst ε ω q₀ δ
  let α₀ : ℝ := driftAlphaZero ε ω δ z₀_init
  have htail_eq : (∑' n : ℕ, driftAlpha ε ω q₀ δ z₀_init (n + 1) * δ ^ (n + 1)) = A - α₀ := by
    have h0 := hsum_α.tsum_eq_zero_add
    rw [driftAlpha_zero, pow_zero, mul_one] at h0; dsimp [A, α₀]; linarith
  have hA_nonneg : 0 ≤ A :=
    tsum_nonneg (fun n ↦ mul_nonneg (driftAlpha_nonneg hδ n) (pow_nonneg hδ.le n))
  have hA_le : A ≤ 2 * α₀ := (drift_alpha_summable hδ hδ.le hcrit).2
  have hquad : C * δ * A ^ 2 = A - α₀ := drift_alpha_tsum_quadratic hδ hδ.le hcrit
  have hsq_le : A ^ 2 ≤ (2 * α₀) ^ 2 := pow_le_pow_left₀ hA_nonneg hA_le 2
  have hbound : A - α₀ ≤ 4 * C * α₀ ^ 2 * δ := by
    rw [← hquad]
    calc C * δ * A ^ 2 ≤ C * δ * (2 * α₀) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (driftRecursionConst_nonneg hδ) hδ.le)
      _ = 4 * C * α₀ ^ 2 * δ := by ring
  exact habs_le.trans (htail_eq.le.trans hbound)

end Papers.arxiv_2203_11696
