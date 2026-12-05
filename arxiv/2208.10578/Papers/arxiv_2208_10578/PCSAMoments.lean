module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Pettie, Dingyu Wang, "Simpler and
   Better Cardinality Estimators for HyperLogLog and PCSA", arXiv:2208.10578,
   https://arxiv.org/abs/2208.10578. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10578.Dartboard
public import Papers.arxiv_2208_10578.Integrals

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Moment, Tail, and Measurability Foundations for the PCSA `τ`-GRA (`arXiv:2208.10578`, Section 5)

This module establishes the definitions and analytic/probabilistic foundations for Section 5
(`main.tex:910-1027`) of Seth Pettie and Dingyu Wang, *Simpler and Better Cardinality Estimators
for HyperLogLog and PCSA* (`arXiv:2208.10578`):

- Core PCSA `τ`-GRA definitions: subsketch `τ`-GRA `pcsaSubsketchGRA` and bias normalization
  constant `pcsaBiasConst`.
- Uniform Riemann-sum bounds for the `ψ`-integrand (`summable_and_abs_psi_riemannSum_le`,
  `summable_and_le_psi_col_sum`).
- Exact measurability, a.s. summability, a.s. positivity, exact mean, exact variance, uniform
  fourth-moment bound, uniform negative-moment bound (`α = (2τ)⁻¹`), and joint `AEMeasurable`
  product regularity for `pcsaSubsketchGRA`.

## Main definitions

- `Papers.arxiv_2208_10578.pcsaSubsketchGRA`: subsketch `τ`-GRA (`main.tex:937`).
- `Papers.arxiv_2208_10578.pcsaBiasConst`: bias normalization constant (`main.tex:1002`).

## Main results

- `measurable_pcsaSubsketchGRA`, `iIndepFun_pcsaSubsketchGRA`: measurability and column
  independence.
- `ae_summable_and_integral_pcsaSubsketchGRA`, `ae_pos_pcsaSubsketchGRA`: a.s. summability,
  positivity, and exact mean.
- `memLp2_and_variance_pcsaSubsketchGRA`: `L²` integrability and exact variance.
- `pcsaSubsketchGRA_fourth_moment_bound`, `pcsaSubsketchGRA_neg_moment_bound`: uniform `L⁴` and
  negative-moment bounds across all `m ≥ 1`, `i : Fin m`, and offsets `r ∈ ℝ`.
- `aemeasurable_pcsaSubsketchGRA_prod`: joint `AEMeasurable` regularity on product spaces.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_10578

/-! ### Core PCSA definitions (`main.tex:937, 958, 998-1003`) -/

/-- Subsketch `τ`-generalized remaining area for PCSA (`main.tex:937`):
`A_{λ;τ}^{(i)} = ∑_{j ∈ ℤ} 1{N(cell_{i,j}(r)) = 0} * 2^{-(j + r) τ}`. -/
@[expose] noncomputable def pcsaSubsketchGRA (m : ℕ) (i : Fin m) (r τ : ℝ)
    (N : Measure (ℝ × ℝ)) : ℝ :=
  ∑' j : ℤ, if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0

/-- Series expansion of `pcsaSubsketchGRA`. -/
theorem pcsaSubsketchGRA_eq_tsum (m : ℕ) (i : Fin m) (r τ : ℝ) (N : Measure (ℝ × ℝ)) :
    pcsaSubsketchGRA m i r τ N =
      ∑' j : ℤ, if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0 :=
  rfl

/-- Transport of `pcsaSubsketchGRA` under a measurable dartboard transformation mapping cells
`(i, j)` with offset `r` onto cells `(i', j + q)` with offset `r'`. -/
theorem pcsaSubsketchGRA_map_of_preimage {m : ℕ} {i i' : Fin m} {r r' τ lam c : ℝ}
    {q : ℤ} {f : ℝ × ℝ → ℝ × ℝ} (hf : Measurable f) (hlam2 : (2 : ℝ) ^ c = lam)
    (hshift : (q : ℝ) + r' = r - c)
    (hcell : ∀ j : ℤ, f ⁻¹' dartboardCell m i' r' (j + q) = dartboardCell m i r j)
    (N : Measure (ℝ × ℝ)) :
    pcsaSubsketchGRA m i r τ N =
      lam ^ (-τ) * pcsaSubsketchGRA m i' r' τ (N.map f) := by
  unfold pcsaSubsketchGRA
  rw [← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight q).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.coe_addRight]
  change (if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0) =
    lam ^ (-τ) * (if (N.map f) (dartboardCell m i' r' (j + q)) = 0
      then (2 : ℝ) ^ (-(((j + q : ℤ) : ℝ) + r') * τ) else 0)
  rw [Measure.map_apply hf (measurableSet_dartboardCell m i' r' (j + q)), hcell j]
  split_ifs
  · have hw : lam ^ (-τ) * (2 : ℝ) ^ (-(((j + q : ℤ) : ℝ) + r') * τ) =
        (2 : ℝ) ^ (-((j : ℝ) + r) * τ) := by
      rw [← hlam2, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      congr 1; push_cast
      have h1 : (j : ℝ) + (q : ℝ) + r' = (j : ℝ) + r - c := by linarith
      rw [h1]; ring
    exact hw.symm
  · rw [mul_zero]

/-- Bias normalization constant `(Γ(τ) / log 2)^{τ⁻¹}` for the PCSA `τ`-GRA estimator
(`thm:pcsa-tGRA`, `main.tex:1002`). -/
@[expose] noncomputable def pcsaBiasConst (τ : ℝ) : ℝ :=
  (Real.Gamma τ / Real.log 2) ^ τ⁻¹

/-- Positivity of `pcsaBiasConst τ` for `τ > 0`. -/
theorem pcsaBiasConst_pos {τ : ℝ} (hτ : 0 < τ) : 0 < pcsaBiasConst τ :=
  Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos hτ) (Real.log_pos one_lt_two)) _

/-- Cancellation identity `pcsaBiasConst τ * (λ^{-τ} Γ(τ) / log 2)^{-τ⁻¹} = λ`. -/
theorem pcsaBiasConst_mul_rpow_neg {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    pcsaBiasConst τ * (lam ^ (-τ) * (Real.Gamma τ / Real.log 2)) ^ (-τ⁻¹) = lam := by
  have hc_pos : 0 < Real.Gamma τ / Real.log 2 :=
    div_pos (Real.Gamma_pos_of_pos hτ) (Real.log_pos one_lt_two)
  unfold pcsaBiasConst
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hlam _).le hc_pos.le, ← Real.rpow_mul hlam.le]
  have hexp : -τ * -τ⁻¹ = 1 := by field_simp [hτ.ne']
  rw [hexp, Real.rpow_one, ← mul_assoc, mul_comm _ lam, mul_assoc,
    ← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Square of `pcsaBiasConst τ` for `τ > 0`. -/
theorem pcsaBiasConst_sq {τ : ℝ} (hτ : 0 < τ) :
    (pcsaBiasConst τ) ^ 2 = (Real.Gamma τ / Real.log 2) ^ (2 * τ⁻¹) := by
  have hc_pos : 0 < Real.Gamma τ / Real.log 2 :=
    div_pos (Real.Gamma_pos_of_pos hτ) (Real.log_pos one_lt_two)
  unfold pcsaBiasConst
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le]; congr 1; push_cast; ring

/-! ### Uniform Riemann-sum bounds for the `ψ`-integrand -/

/-- Global maximum value of the unimodal `ψ`-integrand `x ↦ exp(-λ 2^{-x}) 2^{-α x}`. -/
@[expose] noncomputable def psiPeak (lam α : ℝ) : ℝ :=
  Real.exp (-(lam * (2 : ℝ) ^ (-(Real.log (lam / α) / Real.log 2)))) *
    (2 : ℝ) ^ (-(α * (Real.log (lam / α) / Real.log 2)))

/-- `psiPeak lam α` is strictly positive for all `lam, α`. -/
theorem psiPeak_pos (lam α : ℝ) : 0 < psiPeak lam α :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos two_pos _)

/-- Uniform `O(1/m)` Riemann-sum approximation for the `ψ`-integrand at base `q = 2`. -/
theorem summable_and_abs_psi_riemannSum_le {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {m : ℕ} (hm : 0 < m) (θ : ℝ) :
    Summable (fun n : ℤ ↦
      Real.exp (-(lam * (2 : ℝ) ^ (-((n : ℝ) / m + θ)))) *
        (2 : ℝ) ^ (-(α * ((n : ℝ) / m + θ)))) ∧
    |(m : ℝ)⁻¹ * (∑' n : ℤ,
        Real.exp (-(lam * (2 : ℝ) ^ (-((n : ℝ) / m + θ)))) *
          (2 : ℝ) ^ (-(α * ((n : ℝ) / m + θ)))) -
        lam ^ (-α) * Real.Gamma α / Real.log 2| ≤ 2 * psiPeak lam α / m := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-((2 : ℝ) ^ (-x) * lam)) * (2 : ℝ) ^ (-(α * x))
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos two_pos _).le
  have hf_int : Integrable f := integrable_psi_integrand hlam one_lt_two hα
  have huni := psi_integrand_unimodal hlam one_lt_two hα
  have hriem := summable_and_abs_riemannSum_sub_integral_le_of_unimodal
    hf_nn hf_int huni.1 huni.2 hm θ
  have hpsi : ∫ x : ℝ, f x = lam ^ (-α) * Real.Gamma α / Real.log 2 := by
    rw [integral_exp_neg_rpow_eq_psi hlam one_lt_two hα]; ring
  have hpeak : f (Real.log (lam / α) / Real.log 2) = psiPeak lam α := by
    simp only [f, psiPeak, mul_comm lam]
  have hfn_eq : (fun n : ℤ ↦ f ((n : ℝ) / m + θ)) =
      fun n : ℤ ↦ Real.exp (-(lam * (2 : ℝ) ^ (-((n : ℝ) / m + θ)))) *
        (2 : ℝ) ^ (-(α * ((n : ℝ) / m + θ))) := by
    ext n; simp only [f, mul_comm lam]
  rw [hfn_eq, hpsi, hpeak] at hriem
  exact hriem

/-- Single-column `ψ`-series summability and uniform upper bound independent of `m ≥ 1` and `r`. -/
theorem summable_and_le_psi_col_sum {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    {m : ℕ} (hm : 0 < m) (r : ℝ) :
    Summable (fun j : ℤ ↦
      Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
        ((m : ℝ) ^ (-α) * (2 : ℝ) ^ (-((j : ℝ) + r) * α))) ∧
    (∑' j : ℤ,
      Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
        ((m : ℝ) ^ (-α) * (2 : ℝ) ^ (-((j : ℝ) + r) * α))) ≤
      lam ^ (-α) * Real.Gamma α / Real.log 2 + 2 * psiPeak lam α := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let θ : ℝ := r + Real.logb 2 (m : ℝ)
  have h1 := summable_and_abs_psi_riemannSum_le hlam hα one_pos θ
  have h2log : (2 : ℝ) ^ (-Real.logb 2 (m : ℝ)) = (m : ℝ)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos one_lt_two.ne' hmR]
  have hterm : ∀ j : ℤ,
      Real.exp (-(lam * (2 : ℝ) ^ (-((j : ℝ) / (1 : ℕ) + θ)))) *
          (2 : ℝ) ^ (-(α * ((j : ℝ) / (1 : ℕ) + θ))) =
        Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
          ((m : ℝ) ^ (-α) * (2 : ℝ) ^ (-((j : ℝ) + r) * α)) := by
    intro j
    have he1 : (2 : ℝ) ^ (-((j : ℝ) / (1 : ℕ) + θ)) = (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r) := by
      simp only [Nat.cast_one, div_one, θ]
      have : -((j : ℝ) + (r + Real.logb 2 (m : ℝ))) = -Real.logb 2 (m : ℝ) + (-(j : ℝ) - r) := by
        ring
      rw [this, Real.rpow_add two_pos, h2log]
    have he2 : (2 : ℝ) ^ (-(α * ((j : ℝ) / (1 : ℕ) + θ))) =
        (m : ℝ) ^ (-α) * (2 : ℝ) ^ (-((j : ℝ) + r) * α) := by
      simp only [Nat.cast_one, div_one, θ]
      have : -(α * ((j : ℝ) + (r + Real.logb 2 (m : ℝ)))) =
          (-Real.logb 2 (m : ℝ)) * α + (-((j : ℝ) + r) * α) := by ring
      rw [this, Real.rpow_add two_pos, Real.rpow_mul zero_le_two, h2log, Real.inv_rpow hmR.le,
        Real.rpow_neg hmR.le]
    rw [he1, he2, mul_assoc]
  simp_rw [hterm] at h1
  refine ⟨h1.1, ?_⟩
  have hle := (abs_le.mp h1.2).2
  simp only [Nat.cast_one, inv_one, one_mul, div_one] at hle
  linarith

/-! ### Measurability, nonnegativity, restriction, and independence -/

/-- Each PCSA cell term is nonneg. -/
private lemma pcsaTerm_nonneg (m : ℕ) (i : Fin m) (r τ : ℝ) (j : ℤ) (N : Measure (ℝ × ℝ)) :
    0 ≤ (if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0) := by
  split_ifs
  · exact (Real.rpow_pos_of_pos two_pos _).le
  · exact le_rfl

/-- `pcsaSubsketchGRA` is everywhere nonnegative. -/
theorem pcsaSubsketchGRA_nonneg (m : ℕ) (i : Fin m) (r τ : ℝ) (N : Measure (ℝ × ℝ)) :
    0 ≤ pcsaSubsketchGRA m i r τ N :=
  tsum_nonneg fun j ↦ pcsaTerm_nonneg m i r τ j N

/-- `pcsaSubsketchGRA m i r τ N` depends only on `N.restrict (dartboardColumn m i)`. -/
theorem pcsaSubsketchGRA_restrict (m : ℕ) (i : Fin m) (r τ : ℝ) (N : Measure (ℝ × ℝ)) :
    pcsaSubsketchGRA m i r τ (N.restrict (dartboardColumn m i)) = pcsaSubsketchGRA m i r τ N := by
  unfold pcsaSubsketchGRA
  refine tsum_congr fun j ↦ ?_
  rw [Measure.restrict_apply (measurableSet_dartboardCell m i r j),
    inter_eq_self_of_subset_left (dartboardCell_subset_dartboardColumn m i r j)]

/-- For `τ > 0`, summability of the PCSA cell series holds iff only finitely many cells `j < 0`
are empty. -/
private lemma summable_pcsaTerm_iff (m : ℕ) (i : Fin m) (r : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (N : Measure (ℝ × ℝ)) :
    Summable (fun j : ℤ ↦
      if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0) ↔
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → N (dartboardCell m i r (-(k : ℤ))) ≠ 0 := by
  let f : ℤ → ℝ := fun j ↦
    if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0
  constructor
  · intro hsum
    have htend : Tendsto (fun k : ℕ ↦ f (-(k : ℤ))) atTop (𝓝 0) :=
      (hsum.comp_injective (i := fun k : ℕ ↦ -(k : ℤ))
        fun a b hab ↦ by dsimp at hab; omega).tendsto_atTop_zero
    have hpos : 0 < (2 : ℝ) ^ (-r * τ) := Real.rpow_pos_of_pos two_pos _
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend ((2 : ℝ) ^ (-r * τ)) hpos
    refine ⟨K, fun k hk h0 ↦ ?_⟩
    have hlt := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pcsaTerm_nonneg m i r τ _ N)] at hlt
    have hval : f (-(k : ℤ)) = (2 : ℝ) ^ (((k : ℝ) - r) * τ) := by
      simp only [f, h0, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
      congr 1; ring
    have hge : (2 : ℝ) ^ (-r * τ) ≤ (2 : ℝ) ^ (((k : ℝ) - r) * τ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  · rintro ⟨K, hK⟩
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (-r * τ) * ((2 : ℝ) ^ (-τ)) ^ n) := by
        have hlt : (2 : ℝ) ^ (-τ) < 1 := by
          rw [Real.rpow_neg zero_le_two]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hτ)
        exact (summable_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos _).le hlt).mul_left _
      refine Summable.of_nonneg_of_le (fun n ↦ pcsaTerm_nonneg m i r τ n N) (fun n ↦ ?_) hgeom
      have hterm : (2 : ℝ) ^ (-((n : ℝ) + r) * τ) = (2 : ℝ) ^ (-r * τ) * ((2 : ℝ) ^ (-τ)) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        congr 1; ring
      simp only [Int.cast_natCast]
      split_ifs
      · exact hterm.le
      · positivity
    · refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
      have hge : K ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      simp [hK k hge]

/-- Symmetric finite partial sum `∑ j ∈ [-K, K], pcsaTerm j` of `pcsaSubsketchGRA`. -/
private noncomputable def pcsaPartialSum (m : ℕ) (i : Fin m) (r τ : ℝ) (K : ℕ)
    (N : Measure (ℝ × ℝ)) : ℝ :=
  ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0

/-- For any summable series on `ℤ`, symmetric partial sums `Icc (-K) K` converge to the `tsum`. -/
private lemma tendsto_sum_Icc_tsum {f : ℤ → ℝ} (hsum : Summable f) :
    Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f j) atTop (𝓝 (∑' j : ℤ, f j)) := by
  have hhas : HasSum f (∑' j : ℤ, f j) := hsum.hasSum
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp hhas) ε hε
  let K : ℕ := s.sup fun j : ℤ ↦ j.natAbs
  refine ⟨K, fun n hn ↦ ?_⟩
  have hsub : s ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) := fun j hj ↦ by
    have hle : j.natAbs ≤ K := Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) hj
    rw [Finset.mem_Icc]; omega
  exact hs (Finset.Icc (-(n : ℤ)) (n : ℤ)) hsub

/-- `pcsaSubsketchGRA m i r τ` is measurable for every `r : ℝ` and `τ > 0`. -/
@[fun_prop]
theorem measurable_pcsaSubsketchGRA (m : ℕ) (i : Fin m) (r : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Measurable (pcsaSubsketchGRA m i r τ) := by
  classical
  let S : Set (Measure (ℝ × ℝ)) :=
    {N | ∃ K : ℕ, ∀ k : ℕ, K ≤ k → N (dartboardCell m i r (-(k : ℤ))) ≠ 0}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋃ K : ℕ, ⋂ k : ℕ, ⋂ _ : K ≤ k,
        {N : Measure (ℝ × ℝ) | N (dartboardCell m i r (-(k : ℤ))) ≠ 0} := by
      ext N; simp [S]
    rw [heq]
    exact MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_eq_fun (Measure.measurable_coe (measurableSet_dartboardCell m i r (-k)))
        measurable_const).compl
  have hpart_meas : ∀ K : ℕ, Measurable (fun N ↦ if N ∈ S then pcsaPartialSum m i r τ K N else 0) :=
    fun K ↦ by
      refine Measurable.ite hS_meas ?_ measurable_const
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      exact Measurable.ite
        (measurableSet_eq_fun (Measure.measurable_coe (measurableSet_dartboardCell m i r j))
          measurable_const) measurable_const measurable_const
  refine measurable_of_tendsto_metrizable hpart_meas (tendsto_pi_nhds.mpr fun N ↦ ?_)
  by_cases hN : N ∈ S
  · have hsum : Summable (fun j : ℤ ↦
        if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0) :=
      (summable_pcsaTerm_iff m i r hτ N).mpr hN
    simp only [hN, ↓reduceIte]
    exact tendsto_sum_Icc_tsum hsum
  · have hnsum : ¬ Summable (fun j : ℤ ↦
        if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0) :=
      fun hs ↦ hN ((summable_pcsaTerm_iff m i r hτ N).mp hs)
    simp only [hN, ↓reduceIte, pcsaSubsketchGRA, tsum_eq_zero_of_not_summable hnsum]
    exact tendsto_const_nhds

/-- For any offset vector `R : Fin m → ℝ` and `τ > 0`, the `m` PCSA subsketches are mutually
independent under `dartboardLaw lam`. -/
theorem iIndepFun_pcsaSubsketchGRA (m : ℕ) (R : Fin m → ℝ) {lam τ : ℝ} (hτ : 0 < τ) :
    iIndepFun (fun i N ↦ pcsaSubsketchGRA m i (R i) τ N) (dartboardLaw lam) := by
  have hcol := iIndepFun_restrict_dartboardColumn lam m
  have hcomp := hcol.comp (fun i ↦ pcsaSubsketchGRA m i (R i) τ)
    (fun i ↦ measurable_pcsaSubsketchGRA m i (R i) hτ)
  refine hcomp.congr fun i ↦ Eventually.of_forall fun N ↦ ?_
  exact pcsaSubsketchGRA_restrict m i (R i) τ N

/-! ### Exact first moment, a.s. summability, and a.s. positivity -/

/-- Exact `k`-th power integral of a single cell term `pcsaTerm j`. -/
private lemma integral_pcsaTerm_pow {m : ℕ} (i : Fin m) (r τ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (j : ℤ) {k : ℕ} (hk : 0 < k) :
    ∫ N, (if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0) ^ k
        ∂(dartboardLaw lam) =
      Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
        ((2 : ℝ) ^ (-((j : ℝ) + r) * τ)) ^ k := by
  let s : Set (Measure (ℝ × ℝ)) := {N | N (dartboardCell m i r j) = 0}
  have hs : MeasurableSet s :=
    measurableSet_eq_fun (Measure.measurable_coe (measurableSet_dartboardCell m i r j))
      measurable_const
  let c : ℝ := ((2 : ℝ) ^ (-((j : ℝ) + r) * τ)) ^ k
  have hfn : (fun N : Measure (ℝ × ℝ) ↦
      (if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0) ^ k) =
      s.indicator (fun _ ↦ c) := by
    ext N
    by_cases h : N (dartboardCell m i r j) = 0
    · simp [s, c, h]
    · simp [s, c, h, zero_pow hk.ne']
  rw [hfn, integral_indicator_const _ hs, smul_eq_mul, dartboardLaw_cell_free_prob hlam m i r j]

/-- Almost-sure summability, `L¹` integrability, and exact mean of `pcsaSubsketchGRA`. -/
theorem ae_summable_and_integral_pcsaSubsketchGRA {m : ℕ} (i : Fin m) (r : ℝ)
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    (∀ᵐ N ∂(dartboardLaw lam), Summable fun j : ℤ ↦
      if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0) ∧
    Integrable (pcsaSubsketchGRA m i r τ) (dartboardLaw lam) ∧
    ∫ N, pcsaSubsketchGRA m i r τ N ∂(dartboardLaw lam) =
      ∑' j : ℤ, Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
        (2 : ℝ) ^ (-((j : ℝ) + r) * τ) := by
  have hm : 0 < m := Fin.pos i
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let term : ℤ → Measure (ℝ × ℝ) → ℝ := fun j N ↦
    if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0
  let p : ℤ → ℝ := fun j ↦ Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r)))
  let w : ℤ → ℝ := fun j ↦ (2 : ℝ) ^ (-((j : ℝ) + r) * τ)
  have hterm_meas : ∀ j : ℤ, Measurable (term j) := fun j ↦
    Measurable.ite
      (measurableSet_eq_fun (Measure.measurable_coe (measurableSet_dartboardCell m i r j))
        measurable_const) measurable_const measurable_const
  have hpw_sum : Summable (fun j : ℤ ↦ p j * w j) := by
    have h := (summable_and_le_psi_col_sum hlam hτ hm r).1
    have hmul := h.mul_left ((m : ℝ) ^ τ)
    refine hmul.congr fun j ↦ ?_
    have hcan : (m : ℝ) ^ τ * (m : ℝ) ^ (-τ) = 1 := by
      rw [← Real.rpow_add hmR, add_neg_cancel, Real.rpow_zero]
    simp only [p, w]
    calc
      (m : ℝ) ^ τ * (Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
          ((m : ℝ) ^ (-τ) * (2 : ℝ) ^ (-((j : ℝ) + r) * τ)))
          = ((m : ℝ) ^ τ * (m : ℝ) ^ (-τ)) *
              (Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
                (2 : ℝ) ^ (-((j : ℝ) + r) * τ)) := by ring
      _ = Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
            (2 : ℝ) ^ (-((j : ℝ) + r) * τ) := by rw [hcan, one_mul]
  have hterm_lint : ∀ j : ℤ,
      ∫⁻ N, ENNReal.ofReal (term j N) ∂(dartboardLaw lam) = ENNReal.ofReal (p j * w j) := by
    intro j
    have h_int : Integrable (term j) (dartboardLaw lam) :=
      (integrable_const (w j)).mono' (hterm_meas j).aestronglyMeasurable
        (Eventually.of_forall fun N ↦ by
          rw [Real.norm_of_nonneg (pcsaTerm_nonneg m i r τ j N)]
          simp only [w]; split_ifs
          · exact le_rfl
          · exact (Real.rpow_pos_of_pos two_pos _).le)
    rw [← ofReal_integral_eq_lintegral_ofReal h_int
      (Eventually.of_forall fun N ↦ pcsaTerm_nonneg m i r τ j N)]
    have h1 := integral_pcsaTerm_pow i r τ hlam j one_pos
    simpa [term, p, w] using congrArg ENNReal.ofReal h1
  have hlint_sum : ∫⁻ N, (∑' j : ℤ, ENNReal.ofReal (term j N)) ∂(dartboardLaw lam) =
      ENNReal.ofReal (∑' j : ℤ, p j * w j) := by
    rw [lintegral_tsum fun j ↦ (hterm_meas j).ennreal_ofReal.aemeasurable]
    simp_rw [hterm_lint]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (Real.exp_pos _).le
      (Real.rpow_pos_of_pos two_pos _).le) hpw_sum).symm
  have htsum_meas : Measurable (fun N ↦ ∑' j : ℤ, ENNReal.ofReal (term j N)) := by
    have heq : (fun N ↦ ∑' j : ℤ, ENNReal.ofReal (term j N)) =
        fun N ↦ ⨆ s : Finset ℤ, ∑ j ∈ s, ENNReal.ofReal (term j N) := by
      ext N; exact tsum_eq_iSup_sum
    rw [heq]
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun j _ ↦ (hterm_meas j).ennreal_ofReal
  have hae_fin : ∀ᵐ N ∂(dartboardLaw lam), (∑' j : ℤ, ENNReal.ofReal (term j N)) < ∞ :=
    ae_lt_top htsum_meas (by rw [hlint_sum]; exact ENNReal.ofReal_ne_top)
  have hae_sum : ∀ᵐ N ∂(dartboardLaw lam), Summable (fun j : ℤ ↦ term j N) := by
    filter_upwards [hae_fin] with N hN
    have h1 := ENNReal.summable_toReal hN.ne
    exact h1.congr fun j ↦ ENNReal.toReal_ofReal (pcsaTerm_nonneg m i r τ j N)
  have hofReal_ae : (fun N ↦ ENNReal.ofReal (pcsaSubsketchGRA m i r τ N)) =ᵐ[dartboardLaw lam]
      fun N ↦ ∑' j : ℤ, ENNReal.ofReal (term j N) := by
    filter_upwards [hae_sum] with N hN
    exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pcsaTerm_nonneg m i r τ j N) hN
  have hlint_A : ∫⁻ N, ENNReal.ofReal (pcsaSubsketchGRA m i r τ N) ∂(dartboardLaw lam) =
      ENNReal.ofReal (∑' j : ℤ, p j * w j) := by
    rw [lintegral_congr_ae hofReal_ae, hlint_sum]
  have hA_int : Integrable (pcsaSubsketchGRA m i r τ) (dartboardLaw lam) := by
    refine ⟨(measurable_pcsaSubsketchGRA m i r hτ).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      lintegral_congr fun N ↦ Real.eNorm_eq_ofReal (pcsaSubsketchGRA_nonneg m i r τ N), hlint_A]
    exact ENNReal.ofReal_lt_top
  have hA_mean : ∫ N, pcsaSubsketchGRA m i r τ N ∂(dartboardLaw lam) = ∑' j : ℤ, p j * w j := by
    have h := ofReal_integral_eq_lintegral_ofReal hA_int
      (Eventually.of_forall fun N ↦ pcsaSubsketchGRA_nonneg m i r τ N)
    rw [hlint_A] at h
    have hnn_lhs : 0 ≤ ∫ N, pcsaSubsketchGRA m i r τ N ∂(dartboardLaw lam) :=
      integral_nonneg fun N ↦ pcsaSubsketchGRA_nonneg m i r τ N
    have hnn_rhs : 0 ≤ ∑' j : ℤ, p j * w j :=
      tsum_nonneg fun j ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos two_pos _).le
    exact (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).mp h
  exact ⟨hae_sum, hA_int, hA_mean⟩

/-- Almost-sure strict positivity of `pcsaSubsketchGRA m i r τ` under `dartboardLaw lam`. -/
theorem ae_pos_pcsaSubsketchGRA {m : ℕ} (i : Fin m) (r : ℝ) {lam τ : ℝ} (hlam : 0 < lam)
    (hτ : 0 < τ) :
    ∀ᵐ N ∂(dartboardLaw lam), 0 < pcsaSubsketchGRA m i r τ N := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  have hae_ex : ∀ᵐ N ∂(dartboardLaw lam), ∃ k : ℕ, N (dartboardCell m i r (k : ℤ)) = 0 := by
    rw [ae_iff]
    let S : Set (Measure (ℝ × ℝ)) := {N | ¬ ∃ k : ℕ, N (dartboardCell m i r (k : ℤ)) = 0}
    have hreal_le : ∀ k : ℕ, (dartboardLaw lam).real S ≤
        1 - Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ) - r))) := by
      intro k
      have hsub : S ⊆ ({N | N (dartboardCell m i r (k : ℤ)) = 0} : Set _)ᶜ :=
        fun N hN h0 ↦ hN ⟨k, h0⟩
      have hmeas0 : MeasurableSet {N : Measure (ℝ × ℝ) | N (dartboardCell m i r (k : ℤ)) = 0} :=
        measurableSet_eq_fun (Measure.measurable_coe (measurableSet_dartboardCell m i r k))
          measurable_const
      calc
        (dartboardLaw lam).real S
            ≤ (dartboardLaw lam).real {N | N (dartboardCell m i r (k : ℤ)) = 0}ᶜ :=
              measureReal_mono hsub
        _ = 1 - (dartboardLaw lam).real {N | N (dartboardCell m i r (k : ℤ)) = 0} :=
              probReal_compl_eq_one_sub hmeas0
        _ = 1 - Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ) - r))) := by
              rw [dartboardLaw_cell_free_prob hlam]; simp
    have htend : Tendsto
        (fun k : ℕ ↦ 1 - Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ) - r))))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℝ) - r)) atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
        have hm2 := h.mul_const ((2 : ℝ) ^ (-r))
        rw [zero_mul] at hm2
        refine hm2.congr fun k ↦ ?_
        rw [sub_eq_add_neg, Real.rpow_add two_pos]
        congr 1
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
      have hneg : Tendsto (fun k : ℕ ↦ -(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ) - r)))
          atTop (𝓝 0) := by simpa using (hpow.const_mul (lam * (m : ℝ)⁻¹)).neg
      simpa [Real.exp_zero] using ((Real.continuous_exp.tendsto 0).comp hneg).const_sub 1
    have h0 : (dartboardLaw lam).real S = 0 :=
      le_antisymm (ge_of_tendsto htend (Eventually.of_forall hreal_le)) measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  filter_upwards [(ae_summable_and_integral_pcsaSubsketchGRA i r hlam hτ).1, hae_ex] with
    N hsum ⟨k, hk⟩
  have hpos : 0 < (if N (dartboardCell m i r (k : ℤ)) = 0
      then (2 : ℝ) ^ (-(((k : ℤ) : ℝ) + r) * τ) else 0) := by
    simp only [hk, ↓reduceIte]; exact Real.rpow_pos_of_pos two_pos _
  exact lt_of_lt_of_le hpos (hsum.le_tsum (k : ℤ) fun j _ ↦ pcsaTerm_nonneg m i r τ j N)

/-! ### Exact variance and uniform fourth-moment bound via partial sums + MCT -/

/-- Exact `L²` integrability and variance formula for `pcsaSubsketchGRA m i r τ`. -/
theorem memLp2_and_variance_pcsaSubsketchGRA {m : ℕ} (i : Fin m) (r : ℝ)
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    MemLp (pcsaSubsketchGRA m i r τ) 2 (dartboardLaw lam) ∧
    variance (pcsaSubsketchGRA m i r τ) (dartboardLaw lam) =
      ∑' j : ℤ, (Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) -
          Real.exp (-(2 * lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r)))) *
        (2 : ℝ) ^ (-((j : ℝ) + r) * (2 * τ)) := by
  have hm : 0 < m := Fin.pos i
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let term : ℤ → Measure (ℝ × ℝ) → ℝ := fun j N ↦
    if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0
  let p : ℤ → ℝ := fun j ↦ Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r)))
  let w : ℤ → ℝ := fun j ↦ (2 : ℝ) ^ (-((j : ℝ) + r) * τ)
  let q : ℤ → ℝ := fun j ↦ Real.exp (-(2 * lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r)))
  have hp_sq : ∀ j : ℤ, p j ^ 2 = q j := fun j ↦ by
    simp only [p, q, sq, ← Real.exp_add]; congr 1; ring
  have hw_sq : ∀ j : ℤ, w j ^ 2 = (2 : ℝ) ^ (-((j : ℝ) + r) * (2 * τ)) := fun j ↦ by
    simp only [w, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
  have hterm_meas : ∀ j : ℤ, Measurable (term j) := fun j ↦
    Measurable.ite
      (measurableSet_eq_fun (Measure.measurable_coe (measurableSet_dartboardCell m i r j))
        measurable_const) measurable_const measurable_const
  have hterm_L2 : ∀ j : ℤ, MemLp (term j) 2 (dartboardLaw lam) := fun j ↦
    (memLp_const (w j)).mono (hterm_meas j).aestronglyMeasurable
      (Eventually.of_forall fun N ↦ by
        rw [Real.norm_of_nonneg (pcsaTerm_nonneg m i r τ j N),
          Real.norm_of_nonneg (Real.rpow_pos_of_pos two_pos _).le]
        split_ifs
        · exact le_rfl
        · exact (Real.rpow_pos_of_pos two_pos _).le)
  have hterm_indep : iIndepFun term (dartboardLaw lam) := by
    have hcell : iIndepFun (fun (j : ℤ) (N : Measure (ℝ × ℝ)) ↦ N (dartboardCell m i r j))
        (dartboardLaw lam) :=
      (isPoissonRandomMeasure_dartboardLaw lam).iIndepFun_eval
        (fun j ↦ measurableSet_dartboardCell m i r j) (pairwise_disjoint_dartboardCell_col m i r)
    exact hcell.comp (fun j x ↦ if x = 0 then w j else 0) fun j ↦
      Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const measurable_const
  have hterm_var : ∀ j : ℤ, variance (term j) (dartboardLaw lam) = (p j - q j) * w j ^ 2 := by
    intro j
    rw [variance_eq_sub (hterm_L2 j)]
    have h1 : ∫ N, term j N ∂(dartboardLaw lam) = p j * w j := by
      simpa [term, p, w, pow_one] using integral_pcsaTerm_pow i r τ hlam j one_pos
    have h2 : ∫ N, (term j N) ^ 2 ∂(dartboardLaw lam) = p j * (w j) ^ 2 := by
      simpa [term, p, w] using integral_pcsaTerm_pow i r τ hlam j two_pos
    change (∫ N, (term j N) ^ 2 ∂(dartboardLaw lam)) -
      (∫ N, term j N ∂(dartboardLaw lam)) ^ 2 = (p j - q j) * w j ^ 2
    rw [h2, h1, mul_pow, hp_sq j]
    ring
  have hpw_sum : Summable (fun j : ℤ ↦ p j * w j) := by
    have h := (summable_and_le_psi_col_sum hlam hτ hm r).1
    refine (h.mul_left ((m : ℝ) ^ τ)).congr fun j ↦ ?_
    have hcan : (m : ℝ) ^ τ * (m : ℝ) ^ (-τ) = 1 := by
      rw [← Real.rpow_add hmR, add_neg_cancel, Real.rpow_zero]
    simp only [p, w]
    calc
      (m : ℝ) ^ τ * (Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
          ((m : ℝ) ^ (-τ) * (2 : ℝ) ^ (-((j : ℝ) + r) * τ)))
          = ((m : ℝ) ^ τ * (m : ℝ) ^ (-τ)) * (p j * w j) := by simp only [p, w]; ring
      _ = p j * w j := by rw [hcan, one_mul]
  have hvar_sum : Summable (fun j : ℤ ↦ (p j - q j) * w j ^ 2) := by
    have h1 := (summable_and_le_psi_col_sum hlam (by positivity : 0 < 2 * τ) hm r).1
    have hp2 : Summable (fun j : ℤ ↦ p j * w j ^ 2) := by
      refine (h1.mul_left ((m : ℝ) ^ (2 * τ))).congr fun j ↦ ?_
      have hcan : (m : ℝ) ^ (2 * τ) * (m : ℝ) ^ (-(2 * τ)) = 1 := by
        rw [← Real.rpow_add hmR, add_neg_cancel, Real.rpow_zero]
      rw [hw_sq j]
      simp only [p]
      calc
        (m : ℝ) ^ (2 * τ) * (Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
            ((m : ℝ) ^ (-(2 * τ)) * (2 : ℝ) ^ (-((j : ℝ) + r) * (2 * τ))))
            = ((m : ℝ) ^ (2 * τ) * (m : ℝ) ^ (-(2 * τ))) *
                (Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
                  (2 : ℝ) ^ (-((j : ℝ) + r) * (2 * τ))) := by ring
        _ = _ := by rw [hcan, one_mul]
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hp2
    · have hle1 : p j ≤ 1 := by
        simp only [p, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (by positivity)
      rw [← hp_sq j]
      exact mul_nonneg (by nlinarith [Real.exp_pos (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r)))])
        (sq_nonneg _)
    · have hq_pos : 0 < q j := Real.exp_pos _
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  -- Compute exact `∫ (pcsaPartialSum K)^2` and pass to the limit via MCT
  have hpart_sq_int : ∀ K : ℕ,
      ∫ N, (pcsaPartialSum m i r τ K N) ^ 2 ∂(dartboardLaw lam) =
        (∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (p j - q j) * w j ^ 2) +
          (∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), p j * w j) ^ 2 := by
    intro K
    let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hS_L2 : MemLp (pcsaPartialSum m i r τ K) 2 (dartboardLaw lam) :=
      memLp_finsetSum I fun j _ ↦ hterm_L2 j
    have hS_var : variance (pcsaPartialSum m i r τ K) (dartboardLaw lam) =
        ∑ j ∈ I, (p j - q j) * w j ^ 2 := by
      have hsum_eq : pcsaPartialSum m i r τ K = ∑ j ∈ I, term j := by
        ext N; simp [pcsaPartialSum, term, I]
      rw [hsum_eq, variance_sum' fun j _ ↦ hterm_L2 j]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single j]
      · rw [covariance_self (hterm_L2 j).aemeasurable, hterm_var j]
      · intro l _ hlj
        exact (hterm_indep.indepFun hlj.symm).covariance_eq_zero (hterm_L2 j) (hterm_L2 l)
      · intro hnj; exact absurd hj hnj
    have hS_mean : ∫ N, pcsaPartialSum m i r τ K N ∂(dartboardLaw lam) = ∑ j ∈ I, p j * w j := by
      unfold pcsaPartialSum
      rw [integral_finsetSum I fun j _ ↦ (hterm_L2 j).integrable one_le_two]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa [term, p, w, pow_one] using integral_pcsaTerm_pow i r τ hlam j one_pos
    rw [variance_eq_sub hS_L2] at hS_var
    change (∫ N, (pcsaPartialSum m i r τ K N) ^ 2 ∂(dartboardLaw lam)) -
      (∫ N, pcsaPartialSum m i r τ K N ∂(dartboardLaw lam)) ^ 2 = _ at hS_var
    rw [hS_mean] at hS_var
    simp only [I] at hS_var
    linarith
  have hpart_mono :
      Monotone fun K : ℕ ↦ fun N ↦ ENNReal.ofReal ((pcsaPartialSum m i r τ K N) ^ 2) :=
    fun K₁ K₂ hle N ↦ by
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦
        pcsaTerm_nonneg m i r τ j N) ?_ 2)
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦
        pcsaTerm_nonneg m i r τ j N)
      rw [Finset.mem_Icc] at hj ⊢; omega
  have hpart_meas : ∀ K : ℕ, Measurable fun N ↦ ENNReal.ofReal ((pcsaPartialSum m i r τ K N) ^ 2) :=
    fun K ↦ ((Finset.measurable_sum _ fun j _ ↦ hterm_meas j).pow_const 2).ennreal_ofReal
  have hae_iSup : (fun N ↦ ENNReal.ofReal ((pcsaSubsketchGRA m i r τ N) ^ 2)) =ᵐ[dartboardLaw lam]
      fun N ↦ ⨆ K : ℕ, ENNReal.ofReal ((pcsaPartialSum m i r τ K N) ^ 2) := by
    filter_upwards [(ae_summable_and_integral_pcsaSubsketchGRA i r hlam hτ).1] with N hsum
    have ht1 := tendsto_sum_Icc_tsum hsum
    have ht2 : Tendsto (fun K : ℕ ↦ ENNReal.ofReal ((pcsaPartialSum m i r τ K N) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((pcsaSubsketchGRA m i r τ N) ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (ht1.pow 2)
    have ht3 : Tendsto (fun K : ℕ ↦ ENNReal.ofReal ((pcsaPartialSum m i r τ K N) ^ 2)) atTop
        (𝓝 (⨆ K : ℕ, ENNReal.ofReal ((pcsaPartialSum m i r τ K N) ^ 2))) :=
      tendsto_atTop_iSup (fun K₁ K₂ hle ↦ hpart_mono hle N)
    exact tendsto_nhds_unique ht2 ht3
  have hlim_seq : Tendsto (fun K : ℕ ↦
      ENNReal.ofReal (∫ N, (pcsaPartialSum m i r τ K N) ^ 2 ∂(dartboardLaw lam))) atTop
      (𝓝 (ENNReal.ofReal ((∑' j : ℤ, (p j - q j) * w j ^ 2) + (∑' j : ℤ, p j * w j) ^ 2))) := by
    simp_rw [hpart_sq_int]
    have ht1 := tendsto_sum_Icc_tsum hvar_sum
    have ht2 := tendsto_sum_Icc_tsum hpw_sum
    exact (ENNReal.continuous_ofReal.tendsto _).comp (ht1.add (ht2.pow 2))
  have hlint_part : ∀ K : ℕ,
      ∫⁻ N, ENNReal.ofReal ((pcsaPartialSum m i r τ K N) ^ 2) ∂(dartboardLaw lam) =
        ENNReal.ofReal (∫ N, (pcsaPartialSum m i r τ K N) ^ 2 ∂(dartboardLaw lam)) := fun K ↦ by
    have hL2 : MemLp (pcsaPartialSum m i r τ K) 2 (dartboardLaw lam) :=
      memLp_finsetSum _ fun j _ ↦ hterm_L2 j
    exact (ofReal_integral_eq_lintegral_ofReal hL2.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have hlint_sq : ∫⁻ N, ENNReal.ofReal ((pcsaSubsketchGRA m i r τ N) ^ 2) ∂(dartboardLaw lam) =
      ENNReal.ofReal ((∑' j : ℤ, (p j - q j) * w j ^ 2) + (∑' j : ℤ, p j * w j) ^ 2) := by
    rw [lintegral_congr_ae hae_iSup, lintegral_iSup hpart_meas hpart_mono]
    simp_rw [hlint_part]
    have hmono_int : Monotone fun K : ℕ ↦
        ENNReal.ofReal (∫ N, (pcsaPartialSum m i r τ K N) ^ 2 ∂(dartboardLaw lam)) :=
      fun K₁ K₂ hle ↦ by
        dsimp only
        rw [← hlint_part K₁, ← hlint_part K₂]
        exact lintegral_mono fun N ↦ hpart_mono hle N
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) hlim_seq
  have hA_L2 : MemLp (pcsaSubsketchGRA m i r τ) 2 (dartboardLaw lam) := by
    refine memLp_two_iff_integrable_sq (measurable_pcsaSubsketchGRA m i r hτ).aestronglyMeasurable
      |>.mpr ⟨((measurable_pcsaSubsketchGRA m i r hτ).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun N ↦ Real.eNorm_eq_ofReal (sq_nonneg _), hlint_sq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hA_L2, ?_⟩
  have hsq_eq : ∫ N, (pcsaSubsketchGRA m i r τ N) ^ 2 ∂(dartboardLaw lam) =
      (∑' j : ℤ, (p j - q j) * w j ^ 2) + (∑' j : ℤ, p j * w j) ^ 2 := by
    have h := ofReal_integral_eq_lintegral_ofReal hA_L2.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [hlint_sq] at h
    have hnn1 : 0 ≤ ∫ N, (pcsaSubsketchGRA m i r τ N) ^ 2 ∂(dartboardLaw lam) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ (∑' j : ℤ, (p j - q j) * w j ^ 2) + (∑' j : ℤ, p j * w j) ^ 2 := by
      refine add_nonneg (tsum_nonneg fun j ↦ ?_) (sq_nonneg _)
      have hle1 : p j ≤ 1 := by
        simp only [p, Real.exp_le_one_iff]; exact neg_nonpos.mpr (by positivity)
      have hp_pos : 0 < p j := Real.exp_pos _
      rw [← hp_sq j]; exact mul_nonneg (by nlinarith) (sq_nonneg _)
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp h
  rw [variance_eq_sub hA_L2]
  change (∫ N, (pcsaSubsketchGRA m i r τ N) ^ 2 ∂(dartboardLaw lam)) -
    (∫ N, pcsaSubsketchGRA m i r τ N ∂(dartboardLaw lam)) ^ 2 = _
  rw [hsq_eq, (ae_summable_and_integral_pcsaSubsketchGRA i r hlam hτ).2.2]
  simp only [p, q, hw_sq]
  ring

/-- Uniform fourth-moment bound for the rescaled PCSA subsketch `m ^ (-τ) * A_{λ;τ}^{(i)}` across
all `m ≥ 1`, `i : Fin m`, and offsets `r ∈ ℝ`. -/
theorem pcsaSubsketchGRA_fourth_moment_bound {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    ∃ C4 : ℝ, 0 < C4 ∧ ∀ {m : ℕ} (i : Fin m) (r : ℝ),
      Integrable (fun N ↦ ((m : ℝ) ^ (-τ) * pcsaSubsketchGRA m i r τ N) ^ 4) (dartboardLaw lam) ∧
      ∫ N, ((m : ℝ) ^ (-τ) * pcsaSubsketchGRA m i r τ N) ^ 4 ∂(dartboardLaw lam) ≤ C4 := by
  let B : ℕ → ℝ := fun k ↦
    lam ^ (-((k : ℝ) * τ)) * Real.Gamma ((k : ℝ) * τ) / Real.log 2 +
      2 * psiPeak lam ((k : ℝ) * τ)
  have hB_pos : ∀ k : ℕ, 0 < k → 0 < B k := fun k hk ↦ by
    have hkτ : 0 < (k : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hk) hτ
    have h1 : 0 < lam ^ (-((k : ℝ) * τ)) * Real.Gamma ((k : ℝ) * τ) / Real.log 2 :=
      div_pos (mul_pos (Real.rpow_pos_of_pos hlam _) (Real.Gamma_pos_of_pos hkτ))
        (Real.log_pos one_lt_two)
    have h2 : 0 < 2 * psiPeak lam ((k : ℝ) * τ) := mul_pos two_pos (psiPeak_pos _ _)
    linarith
  let C4 : ℝ := 4 * B 4 + 4 * B 1 * (2 * B 3 + 2 * B 1 * (B 2 + B 1 ^ 2))
  have hC4_pos : 0 < C4 := by
    have h1 := hB_pos 1 one_pos
    have h2 := hB_pos 2 two_pos
    have h3 := hB_pos 3 (by norm_num)
    have h4 := hB_pos 4 (by norm_num)
    positivity
  refine ⟨C4, hC4_pos, fun {m} i r ↦ ?_⟩
  have hm : 0 < m := Fin.pos i
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let p : ℤ → ℝ := fun j ↦ Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r)))
  let v : ℤ → ℝ := fun j ↦ (m : ℝ) ^ (-τ) * (2 : ℝ) ^ (-((j : ℝ) + r) * τ)
  let T : ℤ → Measure (ℝ × ℝ) → ℝ := fun j N ↦
    if N (dartboardCell m i r j) = 0 then v j else 0
  have hv_pos : ∀ j : ℤ, 0 < v j := fun j ↦
    mul_pos (Real.rpow_pos_of_pos hmR _) (Real.rpow_pos_of_pos two_pos _)
  have hT_nn : ∀ j N, 0 ≤ T j N := fun j N ↦ by
    simp only [T]; split_ifs
    · exact (hv_pos j).le
    · exact le_rfl
  have hT_meas : ∀ j : ℤ, Measurable (T j) := fun j ↦
    Measurable.ite
      (measurableSet_eq_fun (Measure.measurable_coe (measurableSet_dartboardCell m i r j))
        measurable_const) measurable_const measurable_const
  have hT_indep : iIndepFun T (dartboardLaw lam) := by
    have hcell : iIndepFun (fun (j : ℤ) (N : Measure (ℝ × ℝ)) ↦ N (dartboardCell m i r j))
        (dartboardLaw lam) :=
      (isPoissonRandomMeasure_dartboardLaw lam).iIndepFun_eval
        (fun j ↦ measurableSet_dartboardCell m i r j) (pairwise_disjoint_dartboardCell_col m i r)
    exact hcell.comp (fun j x ↦ if x = 0 then v j else 0) fun j ↦
      Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const measurable_const
  have hT_le_v : ∀ j N, T j N ≤ v j := fun j N ↦ by
    simp only [T]; split_ifs
    · exact le_rfl
    · exact (hv_pos j).le
  have hT_int_pow : ∀ (j : ℤ) {k : ℕ}, 0 < k →
      ∫ N, (T j N) ^ k ∂(dartboardLaw lam) = p j * (v j) ^ k := by
    intro j k hk
    have h1 := integral_pcsaTerm_pow i r τ hlam j hk
    have hfn : (fun N ↦ (T j N) ^ k) = fun N ↦ ((m : ℝ) ^ (-τ)) ^ k *
        (if N (dartboardCell m i r j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + r) * τ) else 0) ^ k := by
      ext N; simp only [T, v]
      split_ifs
      · rw [mul_pow]
      · simp [zero_pow hk.ne']
    rw [hfn, integral_const_mul, h1]
    simp only [p, v, mul_pow]; ring
  have hMk_le : ∀ {k : ℕ} (hk : 0 < k) (I : Finset ℤ),
      ∑ j ∈ I, p j * (v j) ^ k ≤ B k := by
    intro k hk I
    have hkτ : 0 < (k : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hk) hτ
    have hpsi := summable_and_le_psi_col_sum hlam hkτ hm r
    have hterm : ∀ j : ℤ, p j * (v j) ^ k =
        Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j : ℝ) - r))) *
          ((m : ℝ) ^ (-((k : ℝ) * τ)) * (2 : ℝ) ^ (-((j : ℝ) + r) * ((k : ℝ) * τ))) := by
      intro j
      simp only [p, v, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hmR.le,
        ← Real.rpow_mul zero_le_two]
      congr 2 <;> congr 1 <;> ring
    simp_rw [← hterm] at hpsi
    have hle_tsum : ∑ j ∈ I, p j * (v j) ^ k ≤ ∑' j : ℤ, p j * (v j) ^ k :=
      hpsi.1.sum_le_tsum I fun j _ ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg (hv_pos j).le k)
    exact hle_tsum.trans hpsi.2
  -- Bound `∫ S_K ^ 4 ≤ C4` for every symmetric partial sum `S_K`
  have hSK_eq : ∀ K N, (m : ℝ) ^ (-τ) * pcsaPartialSum m i r τ K N =
      ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), T j N := fun K N ↦ by
    unfold pcsaPartialSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [T, v]; split_ifs <;> ring
  have hSK4_le : ∀ K : ℕ,
      ∫ N, ((m : ℝ) ^ (-τ) * pcsaPartialSum m i r τ K N) ^ 4 ∂(dartboardLaw lam) ≤ C4 := by
    intro K
    let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    let S : Measure (ℝ × ℝ) → ℝ := fun N ↦ ∑ j ∈ I, T j N
    have hS_nn : ∀ N, 0 ≤ S N := fun N ↦ Finset.sum_nonneg fun j _ ↦ hT_nn j N
    have hS_meas : Measurable S := Finset.measurable_sum I fun j _ ↦ hT_meas j
    have hS_bdd : ∀ N, S N ≤ ∑ j ∈ I, v j := fun N ↦ Finset.sum_le_sum fun j _ ↦ hT_le_v j N
    have hS_int_pow : ∀ d : ℕ, Integrable (fun N ↦ (S N) ^ d) (dartboardLaw lam) := fun d ↦
      (integrable_const ((∑ j ∈ I, v j) ^ d)).mono' (hS_meas.pow_const d).aestronglyMeasurable
        (Eventually.of_forall fun N ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (hS_nn N) d)]
          exact pow_le_pow_left₀ (hS_nn N) (hS_bdd N) d)
    have hT_int_p : ∀ j d, Integrable (fun N ↦ (T j N) ^ d) (dartboardLaw lam) := fun j d ↦
      (integrable_const ((v j) ^ d)).mono' ((hT_meas j).pow_const d).aestronglyMeasurable
        (Eventually.of_forall fun N ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (hT_nn j N) d)]
          exact pow_le_pow_left₀ (hT_nn j N) (hT_le_v j N) d)
    -- Step 1: Decoupling `∫ T j * (S - T j)^d = (p j * v j) * ∫ (S - T j)^d ≤ (p j * v j) * ∫ S^d`
    have hdec : ∀ (j : ℤ) (hj : j ∈ I) (d : ℕ),
        Integrable (fun N ↦ T j N * (∑ l ∈ I.erase j, T l N) ^ d) (dartboardLaw lam) ∧
        ∫ N, T j N * (∑ l ∈ I.erase j, T l N) ^ d ∂(dartboardLaw lam) ≤
          (p j * v j) * ∫ N, (S N) ^ d ∂(dartboardLaw lam) := by
      intro j hj d
      let Rj : Measure (ℝ × ℝ) → ℝ := fun N ↦ ∑ l ∈ I.erase j, T l N
      have hRj_nn : ∀ N, 0 ≤ Rj N := fun N ↦ Finset.sum_nonneg fun l _ ↦ hT_nn l N
      have hRj_le : ∀ N, Rj N ≤ S N := fun N ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j I) fun l _ _ ↦ hT_nn l N
      have hRj_meas : Measurable Rj := Finset.measurable_sum _ fun l _ ↦ hT_meas l
      have hRj_int : Integrable (fun N ↦ (Rj N) ^ d) (dartboardLaw lam) :=
        (hS_int_pow d).mono' (hRj_meas.pow_const d).aestronglyMeasurable
          (Eventually.of_forall fun N ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (hRj_nn N) d)]
            exact pow_le_pow_left₀ (hRj_nn N) (hRj_le N) d)
      have hprod_int : Integrable (fun N ↦ T j N * (Rj N) ^ d) (dartboardLaw lam) :=
        ((hS_int_pow d).const_mul (v j)).mono'
          ((hT_meas j).mul (hRj_meas.pow_const d)).aestronglyMeasurable
          (Eventually.of_forall fun N ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hT_nn j N) (pow_nonneg (hRj_nn N) d))]
            exact mul_le_mul (hT_le_v j N) (pow_le_pow_left₀ (hRj_nn N) (hRj_le N) d)
              (pow_nonneg (hRj_nn N) d) (hv_pos j).le)
      have hind_fin := hT_indep.indepFun_finset {j} (I.erase j)
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j I)) hT_meas
      have hind_j : IndepFun (T j) (fun N ↦ (Rj N) ^ d) (dartboardLaw lam) := by
        have hφ_m : Measurable
            (fun g : ({j} : Finset ℤ) → ℝ ↦ g ⟨j, Finset.mem_singleton_self j⟩) :=
          measurable_pi_apply _
        have hψ_m : Measurable (fun g : (I.erase j) → ℝ ↦ (∑ x : I.erase j, g x) ^ d) :=
          (Finset.measurable_sum _ fun x _ ↦ measurable_pi_apply x).pow_const d
        have hcomp := hind_fin.comp hφ_m hψ_m
        refine hcomp.congr (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun N ↦ ?_)
        simp only [Function.comp_apply, Rj]
        congr 1
        exact Finset.sum_attach (I.erase j) fun l ↦ T l N
      refine ⟨hprod_int, ?_⟩
      rw [hind_j.integral_fun_mul_eq_mul_integral (hT_meas j).aestronglyMeasurable
        (hRj_meas.pow_const d).aestronglyMeasurable]
      have hT1 : ∫ N, T j N ∂(dartboardLaw lam) = p j * v j := by
        simpa using hT_int_pow j one_pos
      rw [hT1]
      exact mul_le_mul_of_nonneg_left
        (integral_mono hRj_int (hS_int_pow d) fun N ↦ pow_le_pow_left₀ (hRj_nn N) (hRj_le N) d)
        (mul_nonneg (Real.exp_pos _).le (hv_pos j).le)
    -- Step 2: `∫ S^2 ≤ B 2 + B 1 ^ 2`
    have hS2 : ∫ N, (S N) ^ 2 ∂(dartboardLaw lam) ≤ B 2 + B 1 ^ 2 := by
      have hS_L2 : MemLp S 2 (dartboardLaw lam) :=
        (memLp_two_iff_integrable_sq hS_meas.aestronglyMeasurable).mpr (hS_int_pow 2)
      have hT_L2 : ∀ j : ℤ, MemLp (T j) 2 (dartboardLaw lam) := fun j ↦
        (memLp_two_iff_integrable_sq (hT_meas j).aestronglyMeasurable).mpr (hT_int_p j 2)
      have hvarS : variance S (dartboardLaw lam) ≤ B 2 := by
        have hsum_eq : S = ∑ j ∈ I, T j := by ext N; simp [S]
        rw [hsum_eq, variance_sum' fun j _ ↦ hT_L2 j]
        have hdiag : (∑ j ∈ I, ∑ l ∈ I, covariance (T j) (T l) (dartboardLaw lam)) =
            ∑ j ∈ I, variance (T j) (dartboardLaw lam) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.sum_eq_single j]
          · exact covariance_self (hT_L2 j).aemeasurable
          · intro l _ hlj
            exact (hT_indep.indepFun hlj.symm).covariance_eq_zero (hT_L2 j) (hT_L2 l)
          · intro hnj; exact absurd hj hnj
        rw [hdiag]
        have hle : ∑ j ∈ I, variance (T j) (dartboardLaw lam) ≤ ∑ j ∈ I, p j * (v j) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [variance_eq_sub (hT_L2 j)]
          change (∫ N, (T j N) ^ 2 ∂(dartboardLaw lam)) -
            (∫ N, T j N ∂(dartboardLaw lam)) ^ 2 ≤ _
          rw [hT_int_pow j two_pos]
          linarith [sq_nonneg (∫ N, T j N ∂(dartboardLaw lam))]
        exact hle.trans (hMk_le two_pos I)
      have hmeanS : ∫ N, S N ∂(dartboardLaw lam) ≤ B 1 := by
        unfold S
        rw [integral_finsetSum I fun j _ ↦ (hT_L2 j).integrable one_le_two]
        have h1 : ∀ j : ℤ, ∫ N, T j N ∂(dartboardLaw lam) = p j * v j := fun j ↦ by
          simpa using hT_int_pow j one_pos
        simp_rw [h1]
        simpa using hMk_le one_pos I
      rw [variance_eq_sub hS_L2] at hvarS
      change (∫ N, (S N) ^ 2 ∂(dartboardLaw lam)) -
        (∫ N, S N ∂(dartboardLaw lam)) ^ 2 ≤ B 2 at hvarS
      have hsq1 : (∫ N, S N ∂(dartboardLaw lam)) ^ 2 ≤ B 1 ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg hS_nn) hmeanS 2
      linarith
    -- Step 3: `∫ S^3 ≤ 2 * B 3 + 2 * B 1 * (B 2 + B 1 ^ 2)`
    have hS3 : ∫ N, (S N) ^ 3 ∂(dartboardLaw lam) ≤ 2 * B 3 + 2 * B 1 * (B 2 + B 1 ^ 2) := by
      have hpw : ∀ N, (S N) ^ 3 ≤
          ∑ j ∈ I, (2 * (T j N) ^ 3 + 2 * (T j N * (∑ l ∈ I.erase j, T l N) ^ 2)) := fun N ↦ by
        have hsplit : (S N) ^ 3 = ∑ j ∈ I, T j N * (T j N + ∑ l ∈ I.erase j, T l N) ^ 2 := by
          calc
            (S N) ^ 3 = S N * (S N) ^ 2 := by ring
            _ = (∑ j ∈ I, T j N) * (S N) ^ 2 := rfl
            _ = ∑ j ∈ I, T j N * (S N) ^ 2 := Finset.sum_mul I _ _
            _ = ∑ j ∈ I, T j N * (T j N + ∑ l ∈ I.erase j, T l N) ^ 2 := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [show S N = T j N + ∑ l ∈ I.erase j, T l N from (Finset.add_sum_erase I _ hj).symm]
        rw [hsplit]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsq_le : (T j N + ∑ l ∈ I.erase j, T l N) ^ 2 ≤
            2 * (T j N) ^ 2 + 2 * (∑ l ∈ I.erase j, T l N) ^ 2 := by
          nlinarith [sq_nonneg (T j N - ∑ l ∈ I.erase j, T l N)]
        have hmul := mul_le_mul_of_nonneg_left hsq_le (hT_nn j N)
        linarith
      have hterm3_int : ∀ j ∈ I, Integrable
          (fun N ↦ 2 * (T j N) ^ 3 + 2 * (T j N * (∑ l ∈ I.erase j, T l N) ^ 2))
          (dartboardLaw lam) := fun j hj ↦
        ((hT_int_p j 3).const_mul 2).add ((hdec j hj 2).1.const_mul 2)
      have hrhs_int : Integrable (fun N ↦ ∑ j ∈ I,
          (2 * (T j N) ^ 3 + 2 * (T j N * (∑ l ∈ I.erase j, T l N) ^ 2))) (dartboardLaw lam) :=
        integrable_finsetSum I hterm3_int
      have hle1 := integral_mono (hS_int_pow 3) hrhs_int hpw
      rw [integral_finsetSum I hterm3_int] at hle1
      have hsum_le : (∑ j ∈ I, ∫ N, (2 * (T j N) ^ 3 +
          2 * (T j N * (∑ l ∈ I.erase j, T l N) ^ 2)) ∂(dartboardLaw lam)) ≤
          2 * (∑ j ∈ I, p j * (v j) ^ 3) +
            2 * (∑ j ∈ I, p j * v j) * ∫ N, (S N) ^ 2 ∂(dartboardLaw lam) := by
        have heq_step : ∀ j ∈ I,
            ∫ N, (2 * (T j N) ^ 3 + 2 * (T j N * (∑ l ∈ I.erase j, T l N) ^ 2))
                ∂(dartboardLaw lam) ≤
              2 * (p j * (v j) ^ 3) + 2 * (p j * v j) * ∫ N, (S N) ^ 2 ∂(dartboardLaw lam) := by
          intro j hj
          rw [integral_add ((hT_int_p j 3).const_mul 2) ((hdec j hj 2).1.const_mul 2),
            integral_const_mul, integral_const_mul, hT_int_pow j (by norm_num)]
          linarith [(hdec j hj 2).2]
        calc
          _ ≤ ∑ j ∈ I, (2 * (p j * (v j) ^ 3) +
                2 * (p j * v j) * ∫ N, (S N) ^ 2 ∂(dartboardLaw lam)) := Finset.sum_le_sum heq_step
          _ = 2 * (∑ j ∈ I, p j * (v j) ^ 3) +
                2 * (∑ j ∈ I, p j * v j) * ∫ N, (S N) ^ 2 ∂(dartboardLaw lam) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      have hM3 := hMk_le (by norm_num : 0 < 3) I
      have hM1 : ∑ j ∈ I, p j * v j ≤ B 1 := by simpa using hMk_le one_pos I
      have hM1_nn : 0 ≤ ∑ j ∈ I, p j * v j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos _).le (hv_pos j).le
      have hS2_nn : 0 ≤ ∫ N, (S N) ^ 2 ∂(dartboardLaw lam) := integral_nonneg fun _ ↦ sq_nonneg _
      have hB2_nn : 0 ≤ B 2 + B 1 ^ 2 := by linarith [hB_pos 2 two_pos, sq_nonneg (B 1)]
      nlinarith
    -- Step 4: `∫ S^4 ≤ 4 * B 4 + 4 * B 1 * ∫ S^3 ≤ C4`
    have hS4 : ∫ N, (S N) ^ 4 ∂(dartboardLaw lam) ≤ C4 := by
      have hpw : ∀ N, (S N) ^ 4 ≤
          ∑ j ∈ I, (4 * (T j N) ^ 4 + 4 * (T j N * (∑ l ∈ I.erase j, T l N) ^ 3)) := fun N ↦ by
        have hsplit : (S N) ^ 4 = ∑ j ∈ I, T j N * (T j N + ∑ l ∈ I.erase j, T l N) ^ 3 := by
          calc
            (S N) ^ 4 = S N * (S N) ^ 3 := by ring
            _ = (∑ j ∈ I, T j N) * (S N) ^ 3 := rfl
            _ = ∑ j ∈ I, T j N * (S N) ^ 3 := Finset.sum_mul I _ _
            _ = ∑ j ∈ I, T j N * (T j N + ∑ l ∈ I.erase j, T l N) ^ 3 := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [show S N = T j N + ∑ l ∈ I.erase j, T l N from (Finset.add_sum_erase I _ hj).symm]
        rw [hsplit]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hRj_nn : 0 ≤ ∑ l ∈ I.erase j, T l N := Finset.sum_nonneg fun l _ ↦ hT_nn l N
        have hcube_le : (T j N + ∑ l ∈ I.erase j, T l N) ^ 3 ≤
            4 * (T j N) ^ 3 + 4 * (∑ l ∈ I.erase j, T l N) ^ 3 := by
          have hfact : 4 * (T j N) ^ 3 + 4 * (∑ l ∈ I.erase j, T l N) ^ 3 -
              (T j N + ∑ l ∈ I.erase j, T l N) ^ 3 =
              3 * (T j N + ∑ l ∈ I.erase j, T l N) *
                (T j N - ∑ l ∈ I.erase j, T l N) ^ 2 := by ring
          have hnn : 0 ≤ 3 * (T j N + ∑ l ∈ I.erase j, T l N) *
              (T j N - ∑ l ∈ I.erase j, T l N) ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hT_nn j N) hRj_nn)) (sq_nonneg _)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hcube_le (hT_nn j N)
        linarith
      have hterm4_int : ∀ j ∈ I, Integrable
          (fun N ↦ 4 * (T j N) ^ 4 + 4 * (T j N * (∑ l ∈ I.erase j, T l N) ^ 3))
          (dartboardLaw lam) := fun j hj ↦
        ((hT_int_p j 4).const_mul 4).add ((hdec j hj 3).1.const_mul 4)
      have hrhs_int : Integrable (fun N ↦ ∑ j ∈ I,
          (4 * (T j N) ^ 4 + 4 * (T j N * (∑ l ∈ I.erase j, T l N) ^ 3))) (dartboardLaw lam) :=
        integrable_finsetSum I hterm4_int
      have hle1 := integral_mono (hS_int_pow 4) hrhs_int hpw
      rw [integral_finsetSum I hterm4_int] at hle1
      have hsum_le : (∑ j ∈ I, ∫ N, (4 * (T j N) ^ 4 +
          4 * (T j N * (∑ l ∈ I.erase j, T l N) ^ 3)) ∂(dartboardLaw lam)) ≤
          4 * (∑ j ∈ I, p j * (v j) ^ 4) +
            4 * (∑ j ∈ I, p j * v j) * ∫ N, (S N) ^ 3 ∂(dartboardLaw lam) := by
        have heq_step : ∀ j ∈ I,
            ∫ N, (4 * (T j N) ^ 4 + 4 * (T j N * (∑ l ∈ I.erase j, T l N) ^ 3))
                ∂(dartboardLaw lam) ≤
              4 * (p j * (v j) ^ 4) + 4 * (p j * v j) * ∫ N, (S N) ^ 3 ∂(dartboardLaw lam) := by
          intro j hj
          rw [integral_add ((hT_int_p j 4).const_mul 4) ((hdec j hj 3).1.const_mul 4),
            integral_const_mul, integral_const_mul, hT_int_pow j (by norm_num)]
          linarith [(hdec j hj 3).2]
        calc
          _ ≤ ∑ j ∈ I, (4 * (p j * (v j) ^ 4) +
                4 * (p j * v j) * ∫ N, (S N) ^ 3 ∂(dartboardLaw lam)) := Finset.sum_le_sum heq_step
          _ = 4 * (∑ j ∈ I, p j * (v j) ^ 4) +
                4 * (∑ j ∈ I, p j * v j) * ∫ N, (S N) ^ 3 ∂(dartboardLaw lam) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      have hM4 := hMk_le (by norm_num : 0 < 4) I
      have hM1 : ∑ j ∈ I, p j * v j ≤ B 1 := by simpa using hMk_le one_pos I
      have hM1_nn : 0 ≤ ∑ j ∈ I, p j * v j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos _).le (hv_pos j).le
      have hS3_nn : 0 ≤ ∫ N, (S N) ^ 3 ∂(dartboardLaw lam) :=
        integral_nonneg fun N ↦ pow_nonneg (hS_nn N) 3
      have hB3_nn : 0 ≤ 2 * B 3 + 2 * B 1 * (B 2 + B 1 ^ 2) := by
        have := hB_pos 1 one_pos; have := hB_pos 2 two_pos; have := hB_pos 3 (by norm_num)
        positivity
      simp only [C4]; nlinarith
    simpa only [S, I, ← hSK_eq K] using hS4
  -- Pass from `S_K ^ 4` to `((m : ℝ) ^ (-τ) * pcsaSubsketchGRA) ^ 4` via MCT
  have hpart4_mono : Monotone fun K : ℕ ↦ fun N ↦
      ENNReal.ofReal (((m : ℝ) ^ (-τ) * pcsaPartialSum m i r τ K N) ^ 4) :=
    fun K₁ K₂ hle N ↦ by
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg
        (Real.rpow_pos_of_pos hmR _).le (Finset.sum_nonneg fun j _ ↦
          pcsaTerm_nonneg m i r τ j N)) ?_ 4)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
        (fun j _ _ ↦ pcsaTerm_nonneg m i r τ j N)) (Real.rpow_pos_of_pos hmR _).le
      rw [Finset.mem_Icc] at hj ⊢; omega
  have hpart4_meas : ∀ K : ℕ, Measurable fun N ↦
      ENNReal.ofReal (((m : ℝ) ^ (-τ) * pcsaPartialSum m i r τ K N) ^ 4) := fun K ↦ by
    have hsm : Measurable (fun N ↦ (m : ℝ) ^ (-τ) * pcsaPartialSum m i r τ K N) := by
      simp_rw [hSK_eq K]; exact Finset.measurable_sum _ fun j _ ↦ hT_meas j
    exact (hsm.pow_const 4).ennreal_ofReal
  have hae_iSup4 : (fun N ↦ ENNReal.ofReal (((m : ℝ) ^ (-τ) * pcsaSubsketchGRA m i r τ N) ^ 4))
      =ᵐ[dartboardLaw lam]
      fun N ↦ ⨆ K : ℕ, ENNReal.ofReal (((m : ℝ) ^ (-τ) * pcsaPartialSum m i r τ K N) ^ 4) := by
    filter_upwards [(ae_summable_and_integral_pcsaSubsketchGRA i r hlam hτ).1] with N hsum
    have ht1 := (tendsto_sum_Icc_tsum hsum).const_mul ((m : ℝ) ^ (-τ))
    have ht2 := (ENNReal.continuous_ofReal.tendsto _).comp (ht1.pow 4)
    have ht3 := tendsto_atTop_iSup (fun K₁ K₂ hle ↦ hpart4_mono hle N)
    exact tendsto_nhds_unique ht2 ht3
  have hlint4_le : ∫⁻ N, ENNReal.ofReal (((m : ℝ) ^ (-τ) * pcsaSubsketchGRA m i r τ N) ^ 4)
      ∂(dartboardLaw lam) ≤ ENNReal.ofReal C4 := by
    rw [lintegral_congr_ae hae_iSup4, lintegral_iSup hpart4_meas hpart4_mono]
    refine iSup_le fun K ↦ ?_
    have hpart_int : Integrable (fun N ↦ ((m : ℝ) ^ (-τ) * pcsaPartialSum m i r τ K N) ^ 4)
        (dartboardLaw lam) := by
      simp_rw [hSK_eq K]
      refine (integrable_const ((∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), v j) ^ 4)).mono'
        ((Finset.measurable_sum _ fun j _ ↦ hT_meas j).pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun N ↦ ?_)
      have hnn : 0 ≤ ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), T j N :=
        Finset.sum_nonneg fun j _ ↦ hT_nn j N
      rw [Real.norm_of_nonneg (pow_nonneg hnn 4)]
      exact pow_le_pow_left₀ hnn (Finset.sum_le_sum fun j _ ↦ hT_le_v j N) 4
    rw [← ofReal_integral_eq_lintegral_ofReal hpart_int
      (Eventually.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (hSK4_le K)
  have hA4_int : Integrable (fun N ↦ ((m : ℝ) ^ (-τ) * pcsaSubsketchGRA m i r τ N) ^ 4)
      (dartboardLaw lam) := by
    refine ⟨(((measurable_const_mul _).comp (measurable_pcsaSubsketchGRA m i r hτ)).pow_const 4
      ).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun N ↦ Real.eNorm_eq_ofReal (by positivity)]
    exact lt_of_le_of_lt hlint4_le ENNReal.ofReal_lt_top
  refine ⟨hA4_int, ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hA4_int (Eventually.of_forall fun _ ↦ by positivity)
  rw [← h] at hlint4_le
  exact (ENNReal.ofReal_le_ofReal_iff hC4_pos.le).mp hlint4_le

/-! ### Uniform negative-moment bound (`α = (2τ)⁻¹`) -/

/-- Uniform negative-moment bound for the rescaled PCSA subsketch `m ^ (-τ) * A_{λ;τ}^{(i)}` at
exponent `α = (2τ)⁻¹`, uniform across all `m ≥ 1`, `i : Fin m`, and offsets `r ∈ ℝ`. -/
theorem pcsaSubsketchGRA_neg_moment_bound {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    ∃ Cneg : ℝ, 0 < Cneg ∧ ∀ {m : ℕ} (i : Fin m) (r : ℝ),
      Integrable (fun N ↦ ((m : ℝ) ^ (-τ) * pcsaSubsketchGRA m i r τ N) ^ (-(2 * τ)⁻¹))
        (dartboardLaw lam) ∧
      ∫ N, ((m : ℝ) ^ (-τ) * pcsaSubsketchGRA m i r τ N) ^ (-(2 * τ)⁻¹) ∂(dartboardLaw lam) ≤
        Cneg := by
  let α : ℝ := (2 * τ)⁻¹
  have hα : 0 < α := by positivity
  let C : ℝ := 2 * lam * (2 : ℝ) ^ τ⁻¹
  have hC_pos : 0 < C := by positivity
  refine ⟨1 + C, by positivity, fun {m} i r ↦ ?_⟩
  have hm : 0 < m := Fin.pos i
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let Y : Measure (ℝ × ℝ) → ℝ := fun N ↦ (m : ℝ) ^ (-τ) * pcsaSubsketchGRA m i r τ N
  have hY_meas : Measurable Y :=
    (measurable_const_mul _).comp (measurable_pcsaSubsketchGRA m i r hτ)
  have hY_nn : ∀ N, 0 ≤ Y N := fun N ↦
    mul_nonneg (Real.rpow_pos_of_pos hmR _).le (pcsaSubsketchGRA_nonneg m i r τ N)
  have hY_pos : ∀ᵐ N ∂(dartboardLaw lam), 0 < Y N := by
    filter_upwards [ae_pos_pcsaSubsketchGRA i r hlam hτ] with N hN
    exact mul_pos (Real.rpow_pos_of_pos hmR _) hN
  have hneg_meas : Measurable (fun N ↦ (Y N) ^ (-α)) := hY_meas.pow_const (-α)
  have hneg_nn : ∀ N, 0 ≤ (Y N) ^ (-α) := fun N ↦ Real.rpow_nonneg (hY_nn N) (-α)
  -- Tail bound: for `t > 1`, `ℙ(Y ^ (-α) ≥ t) ≤ C * t ^ (-2)`
  have htail : ∀ t : ℝ, 0 < t →
      dartboardLaw lam {N | t ≤ (Y N) ^ (-α)} ≤
        ENNReal.ofReal (if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · simp only [ht1, ↓reduceIte, ENNReal.ofReal_one]
      exact prob_le_one
    · simp only [ht1, ↓reduceIte]
      let y : ℝ := 2 * t ^ (-(2 * τ))
      have hy_pos : 0 < y := by positivity
      let j0 : ℤ := ⌊-Real.logb 2 ((m : ℝ) * y ^ τ⁻¹) - r⌋
      have hj0_le : (j0 : ℝ) ≤ -Real.logb 2 ((m : ℝ) * y ^ τ⁻¹) - r := Int.floor_le _
      have hj0_gt : -Real.logb 2 ((m : ℝ) * y ^ τ⁻¹) - r < (j0 : ℝ) + 1 := Int.lt_floor_add_one _
      have hmy_pos : 0 < (m : ℝ) * y ^ τ⁻¹ := mul_pos hmR (Real.rpow_pos_of_pos hy_pos _)
      have hlow_y : y ≤ (m : ℝ) ^ (-τ) * (2 : ℝ) ^ (-((j0 : ℝ) + r) * τ) := by
        have h1 : (m : ℝ) * y ^ τ⁻¹ ≤ (2 : ℝ) ^ (-(j0 : ℝ) - r) := by
          calc
            (m : ℝ) * y ^ τ⁻¹ = (2 : ℝ) ^ Real.logb 2 ((m : ℝ) * y ^ τ⁻¹) :=
              (Real.rpow_logb two_pos one_lt_two.ne' hmy_pos).symm
            _ ≤ (2 : ℝ) ^ (-(j0 : ℝ) - r) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        have h2 := Real.rpow_le_rpow hmy_pos.le h1 hτ.le
        rw [Real.mul_rpow hmR.le (Real.rpow_pos_of_pos hy_pos _).le, ← Real.rpow_mul hy_pos.le,
          inv_mul_cancel₀ hτ.ne', Real.rpow_one, ← Real.rpow_mul zero_le_two] at h2
        have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hmR (-τ)).le
        have hcan : (m : ℝ) ^ (-τ) * ((m : ℝ) ^ τ * y) = y := by
          rw [← mul_assoc, ← Real.rpow_add hmR, neg_add_cancel, Real.rpow_zero, one_mul]
        rw [hcan] at hmul
        refine hmul.trans_eq ?_
        congr 2; ring
      have hhigh_y : (2 : ℝ) ^ (-(j0 : ℝ) - r) ≤ 2 * ((m : ℝ) * y ^ τ⁻¹) := by
        calc
          (2 : ℝ) ^ (-(j0 : ℝ) - r)
              ≤ (2 : ℝ) ^ (1 + Real.logb 2 ((m : ℝ) * y ^ τ⁻¹)) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 2 * ((m : ℝ) * y ^ τ⁻¹) := by
                rw [Real.rpow_add two_pos, Real.rpow_one,
                  Real.rpow_logb two_pos one_lt_two.ne' hmy_pos]
      -- On the full-measure event, `t ≤ Y ^ (-α)` forces cell `j0` occupied
      have hae_sub : ∀ᵐ N ∂(dartboardLaw lam),
          t ≤ (Y N) ^ (-α) → N (dartboardCell m i r j0) ≠ 0 := by
        filter_upwards [(ae_summable_and_integral_pcsaSubsketchGRA i r hlam hτ).1, hY_pos] with
          N hsum hpos htY h0
        have hY_ge : y ≤ Y N := by
          have hterm_le : (2 : ℝ) ^ (-((j0 : ℝ) + r) * τ) ≤ pcsaSubsketchGRA m i r τ N := by
            have := hsum.le_tsum j0 fun j _ ↦ pcsaTerm_nonneg m i r τ j N
            simpa [h0, pcsaSubsketchGRA] using this
          exact hlow_y.trans (mul_le_mul_of_nonneg_left hterm_le (Real.rpow_pos_of_pos hmR _).le)
        have h1 : (Y N) ^ α ≤ t⁻¹ := by
          rw [Real.rpow_neg hpos.le] at htY
          exact (le_inv_comm₀ ht (Real.rpow_pos_of_pos hpos α)).mp htY
        have h2 : Y N ≤ t ^ (-(2 * τ)) := by
          have hp := Real.rpow_le_rpow (Real.rpow_pos_of_pos hpos α).le h1
            (by positivity : 0 ≤ 2 * τ)
          rw [← Real.rpow_mul hpos.le, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at hp
          have hmul : α * (2 * τ) = 1 := inv_mul_cancel₀ (by positivity)
          rwa [hmul, Real.rpow_one] at hp
        have hlt : t ^ (-(2 * τ)) < y := by
          simp only [y]; linarith [Real.rpow_pos_of_pos ht (-(2 * τ))]
        linarith
      have hmeas_le : dartboardLaw lam {N | t ≤ (Y N) ^ (-α)} ≤
          dartboardLaw lam {N | N (dartboardCell m i r j0) ≠ 0} :=
        measure_mono_ae hae_sub
      have hmeas_j0 : MeasurableSet {N : Measure (ℝ × ℝ) | N (dartboardCell m i r j0) = 0} :=
        measurableSet_eq_fun (Measure.measurable_coe (measurableSet_dartboardCell m i r j0))
          measurable_const
      have hreal_occ : (dartboardLaw lam).real {N | N (dartboardCell m i r j0) ≠ 0} ≤
          C * t ^ (-2 : ℝ) := by
        have hcompl : (dartboardLaw lam).real {N | N (dartboardCell m i r j0) ≠ 0} =
            1 - Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j0 : ℝ) - r))) := by
          have hset : ({N : Measure (ℝ × ℝ) | N (dartboardCell m i r j0) ≠ 0} : Set _) =
              {N | N (dartboardCell m i r j0) = 0}ᶜ := rfl
          rw [hset, probReal_compl_eq_one_sub hmeas_j0, dartboardLaw_cell_free_prob hlam]
        rw [hcompl]
        have hexp : 1 - Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j0 : ℝ) - r))) ≤
            lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j0 : ℝ) - r) := by
          linarith [Real.add_one_le_exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j0 : ℝ) - r)))]
        have hmul : lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(j0 : ℝ) - r) ≤ 2 * lam * y ^ τ⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_left hhigh_y (by positivity : 0 ≤ lam * (m : ℝ)⁻¹)
          refine h1.trans_eq ?_
          field_simp [hmR.ne']
        have hy_pow : 2 * lam * y ^ τ⁻¹ = C * t ^ (-2 : ℝ) := by
          simp only [y, C]
          rw [Real.mul_rpow zero_le_two (Real.rpow_pos_of_pos ht _).le, ← Real.rpow_mul ht.le]
          have hexp2 : -(2 * τ) * τ⁻¹ = -2 := by field_simp [hτ.ne']
          rw [hexp2]; ring
        linarith
      calc
        dartboardLaw lam {N | t ≤ (Y N) ^ (-α)}
            ≤ dartboardLaw lam {N | N (dartboardCell m i r j0) ≠ 0} := hmeas_le
        _ = ENNReal.ofReal ((dartboardLaw lam).real {N | N (dartboardCell m i r j0) ≠ 0}) :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (C * t ^ (-2 : ℝ)) := ENNReal.ofReal_le_ofReal hreal_occ
  -- Integrate the dominating tail on `(0, ∞)` to get `1 + C`
  have hdom_int : IntegrableOn
      (fun t : ℝ ↦ if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, integrableOn_union]
    constructor
    · refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).congr_fun
        (fun t ht ↦ by simp [ht.2]) measurableSet_Ioc
    · have hint_pow : IntegrableOn (fun t : ℝ ↦ C * t ^ (-2 : ℝ)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
      exact hint_pow.congr_fun (fun t ht ↦ by simp [not_le.mpr ht]) measurableSet_Ioi
  have hdom_nn : ∀ t : ℝ, 0 ≤ (if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) := fun t ↦ by
    split_ifs with h
    · exact zero_le_one
    · exact mul_nonneg hC_pos.le (Real.rpow_nonneg (zero_le_one.trans (le_of_not_ge h)) _)
  have hdom_val : ∫ t in Ioi (0 : ℝ), (if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) = 1 + C := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.2 h2
    have hi1 : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) (Ioc 0 1) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).congr_fun
        (fun t ht ↦ by simp [ht.2]) measurableSet_Ioc
    have hi2 : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) (Ioi 1) := by
      have hint_pow : IntegrableOn (fun t : ℝ ↦ C * t ^ (-2 : ℝ)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
      exact hint_pow.congr_fun (fun t ht ↦ by simp [not_le.mpr ht]) measurableSet_Ioi
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hi1 hi2]
    have hv1 : ∫ t in Ioc (0 : ℝ) 1, (if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by simp [ht.2],
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc]
      simp
    have hv2 : ∫ t in Ioi (1 : ℝ), (if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) = C := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ C * t ^ (-2 : ℝ))
          fun t ht ↦ by simp [not_le.mpr ht],
        integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
      norm_num
    rw [hv1, hv2]
  have hlint_le : ∫⁻ N, ENNReal.ofReal ((Y N) ^ (-α)) ∂(dartboardLaw lam) ≤
      ENNReal.ofReal (1 + C) := by
    rw [lintegral_eq_lintegral_meas_le _ (Eventually.of_forall hneg_nn) hneg_meas.aemeasurable]
    calc
      ∫⁻ t in Ioi (0 : ℝ), dartboardLaw lam {N | t ≤ (Y N) ^ (-α)}
          ≤ ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) :=
            setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall htail)
      _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) :=
            (ofReal_integral_eq_lintegral_ofReal hdom_int (Eventually.of_forall hdom_nn)).symm
      _ = ENNReal.ofReal (1 + C) := by rw [hdom_val]
  have hint : Integrable (fun N ↦ (Y N) ^ (-α)) (dartboardLaw lam) := by
    refine ⟨hneg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun N ↦ Real.eNorm_eq_ofReal (hneg_nn N)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hneg_nn)
  rw [← h] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le

/-! ### Joint `AEMeasurable` product regularity for shifted offsets -/

/-- Event of dartboard measures whose upper strips at offset `-1` are all finite. -/
private def finiteUpperStrips (m : ℕ) (i : Fin m) : Set (Measure (ℝ × ℝ)) :=
  {N | ∀ k : ℤ, N (dartboardUpperStrip m i (-1) k) < ⊤}

/-- Almost every Poisson dartboard lies in `finiteUpperStrips m i`. -/
private lemma ae_mem_finiteUpperStrips {m : ℕ} (i : Fin m) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ N ∂(dartboardLaw lam), N ∈ finiteUpperStrips m i := by
  change ∀ᵐ N ∂(dartboardLaw lam), ∀ k : ℤ, N (dartboardUpperStrip m i (-1) k) < ⊤
  rw [ae_all_iff]
  intro k
  have hP := isPoissonRandomMeasure_dartboardLaw lam
  have hA := measurableSet_dartboardUpperStrip m i (-1) k
  have hfin : dartboardIntensity lam (dartboardUpperStrip m i (-1) k) < ⊤ := by
    rw [dartboardIntensity_upperStrip hlam]; exact ENNReal.ofReal_lt_top
  have hlaw := hP.hasLaw hA hfin
  have hmeas_eval : Measurable (fun N : Measure (ℝ × ℝ) ↦ N (dartboardUpperStrip m i (-1) k)) :=
    Measure.measurable_coe hA
  have hzero : dartboardLaw lam {N : Measure (ℝ × ℝ) | N (dartboardUpperStrip m i (-1) k) = ⊤} =
      0 := by
    have hpre : (fun N : Measure (ℝ × ℝ) ↦ N (dartboardUpperStrip m i (-1) k)) ⁻¹' {⊤} =
        {N | N (dartboardUpperStrip m i (-1) k) = ⊤} := rfl
    have hmap : Measure.map (fun N : Measure (ℝ × ℝ) ↦ N (dartboardUpperStrip m i (-1) k))
        (dartboardLaw lam) =
        (poissonMeasure (dartboardIntensity lam (dartboardUpperStrip m i (-1) k)).toNNReal).map
          (Nat.cast : ℕ → ℝ≥0∞) := hlaw.map_eq
    rw [← hpre, ← Measure.map_apply hmeas_eval (measurableSet_singleton ⊤), hmap,
      Measure.map_apply measurable_from_top (measurableSet_singleton ⊤)]
    have hemp : ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {⊤}) = ∅ := by ext n; simp
    rw [hemp, measure_empty]
  rw [ae_iff]
  convert hzero using 2
  ext N; simp [lt_top_iff_ne_top]

/-- Countable `ℚ`-infimum surrogate for `N (dartboardUpperStrip m i r k)` on `ℝ × Measure`. -/
private noncomputable def pcsaUpperStripMeas (m : ℕ) (i : Fin m) (k : ℤ)
    (p : ℝ × Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ⨅ q : ℚ, if (q : ℝ) < p.1 then p.2 (dartboardUpperStrip m i (q : ℝ) k) else ⊤

/-- Joint measurability of `pcsaUpperStripMeas`. -/
private lemma measurable_pcsaUpperStripMeas (m : ℕ) (i : Fin m) (k : ℤ) :
    Measurable (pcsaUpperStripMeas m i k) := by
  unfold pcsaUpperStripMeas
  refine Measurable.iInf fun q : ℚ ↦ ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((Measure.measurable_coe (measurableSet_dartboardUpperStrip m i (q : ℝ) k)).comp measurable_snd)
    measurable_const

/-- Upper strips are antitone in offset `r`. -/
private lemma dartboardUpperStrip_mono_offset' (m : ℕ) (i : Fin m) (k : ℤ) {r₁ r₂ : ℝ}
    (h : r₁ ≤ r₂) :
    dartboardUpperStrip m i r₂ k ⊆ dartboardUpperStrip m i r₁ k := fun _ hp ↦
  ⟨hp.1, hp.2.1, hp.2.2.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))⟩

/-- On `r ≥ 0` and `N ∈ finiteUpperStrips m i`, `pcsaUpperStripMeas m i k (r, N)` agrees with
`N (dartboardUpperStrip m i r k)`. -/
private lemma pcsaUpperStripMeas_eq {m : ℕ} (i : Fin m) (k : ℤ) {r : ℝ} (hr : 0 ≤ r)
    {N : Measure (ℝ × ℝ)} (hN : N ∈ finiteUpperStrips m i) :
    pcsaUpperStripMeas m i k (r, N) = N (dartboardUpperStrip m i r k) := by
  apply le_antisymm
  · let a : ℕ → ℚ := fun n ↦ ((⌊r * (2 : ℝ) ^ (n + 1)⌋ - 1 : ℤ) : ℚ) / (2 : ℚ) ^ (n + 1)
    have ha_real : ∀ n : ℕ,
        (a n : ℝ) = ((⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) - 1) / (2 : ℝ) ^ (n + 1) := fun n ↦ by simp [a]
    have ha_lt : ∀ n : ℕ, (a n : ℝ) < r := fun n ↦ by
      rw [ha_real n, div_lt_iff₀ (by positivity)]
      linarith [Int.floor_le (r * (2 : ℝ) ^ (n + 1))]
    have ha_ge : ∀ n : ℕ, (-1 : ℝ) ≤ (a n : ℝ) := fun n ↦ by
      rw [ha_real n, le_div_iff₀ (by positivity)]
      have hfl : (0 : ℝ) ≤ (⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) := by
        exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hr (by positivity))
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ one_le_two
      linarith
    have ha_mono : Monotone fun n : ℕ ↦ (a n : ℝ) := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      rw [ha_real n, ha_real (n + 1)]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have h2pow : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ]; ring
      have hfl_step : (2 : ℤ) * ⌊r * (2 : ℝ) ^ (n + 1)⌋ ≤ ⌊r * (2 : ℝ) ^ (n + 2)⌋ := by
        rw [Int.le_floor]
        have hle := Int.floor_le (r * (2 : ℝ) ^ (n + 1))
        push_cast; rw [h2pow]; linarith
      have hflR : 2 * (⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) ≤ (⌊r * (2 : ℝ) ^ (n + 2)⌋ : ℝ) := by
        exact_mod_cast hfl_step
      rw [div_le_div_iff₀ h2pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 2)), h2pow]
      rw [h2pow] at hflR
      nlinarith
    have ha_tendsto : Tendsto (fun n : ℕ ↦ (a n : ℝ)) atTop (𝓝 r) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ r - 2 * ((2⁻¹ : ℝ) ^ (n + 1))) (h := fun _ ↦ r) ?_ tendsto_const_nhds
        (fun n ↦ ?_) (fun n ↦ (ha_lt n).le)
      · have h0 :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
        simpa using ((h0.comp (tendsto_add_atTop_nat 1)).const_mul 2).const_sub r
      · rw [ha_real n, sub_le_iff_le_add]
        have hlt := Int.lt_floor_add_one (r * (2 : ℝ) ^ (n + 1))
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
        have heq : (2 : ℝ) * (2⁻¹ : ℝ) ^ (n + 1) = 2 / (2 : ℝ) ^ (n + 1) := by
          rw [inv_pow, div_eq_mul_inv]
        rw [heq]
        have h2 : r < ((⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
          rw [lt_div_iff₀ h2pos]; linarith
        linarith [show ((⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) - 1) / (2 : ℝ) ^ (n + 1) +
            2 / (2 : ℝ) ^ (n + 1) = ((⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) + 1) / (2 : ℝ) ^ (n + 1)
            by ring]
    let s : ℕ → Set (ℝ × ℝ) := fun n ↦ dartboardUpperStrip m i (a n : ℝ) k
    have hs_anti : Antitone s := fun _ _ hle ↦ dartboardUpperStrip_mono_offset' m i k (ha_mono hle)
    have hs_inter : ⋂ n : ℕ, s n = dartboardUpperStrip m i r k := by
      ext p
      simp only [mem_iInter, s, mem_dartboardUpperStrip]
      constructor
      · intro hp
        refine ⟨(hp 0).1, (hp 0).2.1, ?_⟩
        have hpow_t : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(k : ℝ) - (a n : ℝ))) atTop
            (𝓝 ((2 : ℝ) ^ (-(k : ℝ) - r))) :=
          ((show Continuous (fun t : ℝ ↦ (2 : ℝ) ^ (-(k : ℝ) - t)) by fun_prop).tendsto r
            ).comp ha_tendsto
        exact ge_of_tendsto hpow_t (Eventually.of_forall fun n ↦ (hp n).2.2)
      · intro hp n
        exact mem_dartboardUpperStrip.mp
          (dartboardUpperStrip_mono_offset' m i k (ha_lt n).le (mem_dartboardUpperStrip.mpr hp))
    have hs_fin : N (s 0) ≠ ∞ :=
      (lt_of_le_of_lt (measure_mono (dartboardUpperStrip_mono_offset' m i k (ha_ge 0))) (hN k)).ne
    have htendN : Tendsto (fun n : ℕ ↦ N (s n)) atTop (𝓝 (N (dartboardUpperStrip m i r k))) := by
      rw [← hs_inter]
      exact tendsto_measure_iInter_atTop
        (fun n ↦ (measurableSet_dartboardUpperStrip m i (a n : ℝ) k).nullMeasurableSet)
        hs_anti ⟨0, hs_fin⟩
    exact ge_of_tendsto htendN (Eventually.of_forall fun n ↦
      iInf_le_of_le (a n) (by simp [ha_lt n, s]))
  · refine le_iInf fun q ↦ ?_
    by_cases hqr : (q : ℝ) < r
    · simp only [hqr, ↓reduceIte]
      exact measure_mono (dartboardUpperStrip_mono_offset' m i k hqr.le)
    · simp [hqr]

/-- Joint `AEMeasurable` regularity of `(u, N) ↦ pcsaSubsketchGRA m i (u + c) τ N` under
`μr.prod (dartboardLaw lam)` whenever `u + c ≥ 0` a.e. under `μr`. -/
theorem aemeasurable_pcsaSubsketchGRA_prod {m : ℕ} (i : Fin m) (c : ℝ) {lam τ : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) {μr : Measure ℝ}
    (hsupp : ∀ᵐ u ∂μr, 0 ≤ u + c) :
    AEMeasurable (fun ω : ℝ × Measure (ℝ × ℝ) ↦ pcsaSubsketchGRA m i (ω.1 + c) τ ω.2)
      (μr.prod (dartboardLaw lam)) := by
  classical
  let cellMeas : ℤ → (ℝ × Measure (ℝ × ℝ)) → ℝ≥0∞ := fun j p ↦
    pcsaUpperStripMeas m i (j - 1) (p.1 + c, p.2) - pcsaUpperStripMeas m i j (p.1 + c, p.2)
  have hcell_m : ∀ j : ℤ, Measurable (cellMeas j) := fun j ↦ by
    have hshift : Measurable (fun p : ℝ × Measure (ℝ × ℝ) ↦ (p.1 + c, p.2)) :=
      (measurable_fst.add measurable_const).prodMk measurable_snd
    exact ((measurable_pcsaUpperStripMeas m i (j - 1)).comp hshift).sub
      ((measurable_pcsaUpperStripMeas m i j).comp hshift)
  let S : Set (ℝ × Measure (ℝ × ℝ)) :=
    {p | ∃ K : ℕ, ∀ k : ℕ, K ≤ k → cellMeas (-(k : ℤ)) p ≠ 0}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋃ K : ℕ, ⋂ k : ℕ, ⋂ _ : K ≤ k, {p | cellMeas (-(k : ℤ)) p ≠ 0} := by
      ext p; simp [S]
    rw [heq]
    exact MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_eq_fun (hcell_m (-k)) measurable_const).compl
  let termM : ℤ → (ℝ × Measure (ℝ × ℝ)) → ℝ := fun j p ↦
    if cellMeas j p = 0 then (2 : ℝ) ^ (-((j : ℝ) + (p.1 + c)) * τ) else 0
  have htermM_m : ∀ j : ℤ, Measurable (termM j) := fun j ↦
    Measurable.ite (measurableSet_eq_fun (hcell_m j) measurable_const)
      (measurable_const.pow (((measurable_const.add (measurable_fst.add measurable_const)).neg).mul
        measurable_const)) measurable_const
  let g : (ℝ × Measure (ℝ × ℝ)) → ℝ := fun p ↦ if p ∈ S then ∑' j : ℤ, termM j p else 0
  have hg_meas : Measurable g := by
    have hpart_m : ∀ K : ℕ, Measurable (fun p ↦
        if p ∈ S then ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), termM j p else 0) := fun K ↦
      Measurable.ite hS_meas (Finset.measurable_sum _ fun j _ ↦ htermM_m j) measurable_const
    refine measurable_of_tendsto_metrizable hpart_m (tendsto_pi_nhds.mpr fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp only [g, hp, ↓reduceIte]
      have htermM_nn : ∀ j : ℤ, 0 ≤ termM j p := fun j ↦ by
        simp only [termM]; split_ifs
        · exact (Real.rpow_pos_of_pos two_pos _).le
        · exact le_rfl
      have hsum : Summable (fun j : ℤ ↦ termM j p) := by
        obtain ⟨K, hK⟩ := hp
        rw [summable_int_iff_summable_nat_and_neg]
        constructor
        · have hgeom : Summable (fun n : ℕ ↦
              (2 : ℝ) ^ (-(p.1 + c) * τ) * ((2 : ℝ) ^ (-τ)) ^ n) := by
            have hlt : (2 : ℝ) ^ (-τ) < 1 := by
              rw [Real.rpow_neg zero_le_two]
              exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hτ)
            exact (summable_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos _).le hlt).mul_left _
          refine Summable.of_nonneg_of_le (fun n ↦ htermM_nn n) (fun n ↦ ?_) hgeom
          have hpow : (2 : ℝ) ^ (-((n : ℝ) + (p.1 + c)) * τ) =
              (2 : ℝ) ^ (-(p.1 + c) * τ) * ((2 : ℝ) ^ (-τ)) ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
            congr 1; ring
          simp only [termM, Int.cast_natCast]
          split_ifs
          · exact hpow.le
          · positivity
        · refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
          simp [termM, hK k (not_lt.mp (Finset.mem_range.not.mp hk))]
      exact tendsto_sum_Icc_tsum hsum
    · simp only [g, hp, ↓reduceIte]
      exact tendsto_const_nhds
  -- Show `g = pcsaSubsketchGRA` almost everywhere under `μr.prod (dartboardLaw lam)`
  have hae_eq : (fun ω : ℝ × Measure (ℝ × ℝ) ↦ pcsaSubsketchGRA m i (ω.1 + c) τ ω.2) =ᵐ[
      μr.prod (dartboardLaw lam)] g := by
    have hgood : ∀ᵐ ω ∂(μr.prod (dartboardLaw lam)),
        0 ≤ ω.1 + c ∧ ω.2 ∈ finiteUpperStrips m i := by
      have h1 : ∀ᵐ ω ∂(μr.prod (dartboardLaw lam)), 0 ≤ ω.1 + c :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hsupp
      have h2 : ∀ᵐ ω ∂(μr.prod (dartboardLaw lam)), ω.2 ∈ finiteUpperStrips m i :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_mem_finiteUpperStrips i hlam)
      exact h1.and h2
    filter_upwards [hgood] with ⟨u, N⟩ ⟨hu, hN⟩
    have hcell_eq : ∀ j : ℤ, cellMeas j (u, N) = N (dartboardCell m i (u + c) j) := fun j ↦ by
      simp only [cellMeas, pcsaUpperStripMeas_eq i (j - 1) hu hN,
        pcsaUpperStripMeas_eq i j hu hN]
      have hsub : dartboardUpperStrip m i (u + c) j ⊆ dartboardUpperStrip m i (u + c) (j - 1) :=
        dartboardUpperStrip_antitone m i (u + c) (by omega)
      have hfin : N (dartboardUpperStrip m i (u + c) j) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (dartboardUpperStrip_mono_offset' m i j (by linarith)))
          (hN j)).ne
      rw [← dartboardUpperStrip_diff m i (u + c) j,
        measure_sdiff hsub (measurableSet_dartboardUpperStrip m i (u + c) j).nullMeasurableSet hfin]
    have hterm_eq : ∀ j : ℤ, termM j (u, N) =
        if N (dartboardCell m i (u + c) j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + (u + c)) * τ)
        else 0 := fun j ↦ by simp only [termM, hcell_eq j]
    by_cases hmem : (u, N) ∈ S
    · simp only [g, hmem, ↓reduceIte, pcsaSubsketchGRA, hterm_eq]
    · have hnsum : ¬ Summable (fun j : ℤ ↦
          if N (dartboardCell m i (u + c) j) = 0 then (2 : ℝ) ^ (-((j : ℝ) + (u + c)) * τ)
          else 0) := by
        rw [summable_pcsaTerm_iff m i (u + c) hτ N]
        intro h
        apply hmem
        simpa only [S, mem_ofPred_eq, hcell_eq] using h
      simp only [g, hmem, ↓reduceIte, pcsaSubsketchGRA, tsum_eq_zero_of_not_summable hnsum]
  exact hg_meas.aemeasurable.congr hae_eq.symm

end Papers.arxiv_2208_10578
