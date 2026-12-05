module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman and Alexandra Rodkina, "On Target-Oriented Control of Hénon and Lozi maps",
arXiv:2208.09092 (v1), https://arxiv.org/abs/2208.09092 (DOI: 10.1080/10236198.2022.2088286).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Stochastic Vector Modified Target-Oriented Control

Formalization of the general stochastic stabilization theory in Section 3.1 of Elena Braverman
and Alexandra Rodkina, *On Target-Oriented Control of Hénon and Lozi maps*
(`GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`,
`arXiv:2208.09092v1`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2208_09092`:

* **Stochastic control parameters and i.i.d. transfer**:
  * `stochControl`, `stochControl_def`, `stochControl_apply` — stochastically perturbed diagonal
    control entry $\alpha_i + \ell_i \chi_{i,n}(\omega)$.
  * `stochControl_mem_Icc`, `stochControl_mem_Ioo` — interval containment on
    $[\alpha_i - \ell_i, \alpha_i + \ell_i] \subset (0, 1)$.
  * `measurable_stochControl`, `indepFun_stochControl`, `identDistrib_stochControl`,
    `pairwise_indepFun_comp_stochControl`, `identDistrib_comp_stochControl` — measurability,
    pairwise independence, and identical distribution of the control slices and continuous images.
* **Kolmogorov's strong law and local stochastic stability**:
  * `kolmogorov_slln` — Kolmogorov's strong law of large numbers for $1$-indexed sequences of
    pairwise independent, identically distributed, integrable real random variables.
  * `stochastic_vmtoc_local_stability` — local stabilization in probability with arbitrary
    confidence $1 - \gamma$ under the negative log-expectation condition.
* **Canonical i.i.d. noise spaces and Lozi witness**:
  * `iidNoiseSpace`, `iidNoiseSpace_def`, `clampedNoise`, `clampedNoise_def`, `clampedNoise_apply`,
    `measurable_clampedNoise`, `abs_clampedNoise_le_one`, `iIndepFun_clampedNoise`,
    `identDistrib_clampedNoise`, `map_clampedNoise_eq`, `hasLaw_clampedNoise`.
  * `ae_abs_le_one_rademacherMeasure`, `ae_abs_le_one_uniformMeasure_neg_one_one`,
    `rademacherNoiseSpace`, `rademacherNoiseSpace_def`, `hasLaw_clampedNoise_rademacher`,
    `iIndepFun_clampedNoise_rademacher`, `identDistrib_clampedNoise_rademacher`,
    `uniformNoiseSpace`, `uniformNoiseSpace_def`, `hasLaw_clampedNoise_uniform`,
    `iIndepFun_clampedNoise_uniform`, `identDistrib_clampedNoise_uniform`.
  * `lozi_stochastic_vmtoc_rademacher_witness` — concrete intended-domain instantiation on the
    $2$-dimensional Lozi map with symmetric Rademacher noise where the one-step contraction bound
    exceeds $1$ with probability $1 / 2$ yet $\mathbb{E}[\ln \nu] < 0$.

## Source correspondence

* Assumption  and equation  (lines 758–771): `stochControl`,
  `stochControl_mem_Icc`, `stochControl_mem_Ioo`.
* I.i.d. transfer for  (lines 778–784): `measurable_stochControl`,
  `indepFun_stochControl`, `identDistrib_stochControl`, `pairwise_indepFun_comp_stochControl`,
  `identDistrib_comp_stochControl`.
* Lemma  (lines 794–798): `kolmogorov_slln`.
* Theorem  under , , and
   (lines 802–854): `stochastic_vmtoc_local_stability`.

## Formalization Notes

None for Section 3.1 ( through ).
-/

@[expose] public section

namespace Papers.arxiv_2208_09092

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable section

section StochasticControl

/-- Stochastically perturbed diagonal control parameters `d_{i,n} = α_i + ℓ_i χ_{i,n}`. -/
def stochControl {m : ℕ} {Ω : Type*} (α ℓ : Fin m → ℝ) (χ : Fin m → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : Fin m → ℝ :=
  fun i ↦ α i + ℓ i * χ i n ω

/-- Defining formula for `stochControl`. -/
theorem stochControl_def {m : ℕ} {Ω : Type*} (α ℓ : Fin m → ℝ) (χ : Fin m → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    stochControl α ℓ χ n ω = fun i ↦ α i + ℓ i * χ i n ω :=
  rfl

@[simp, grind =]
theorem stochControl_apply {m : ℕ} {Ω : Type*} (α ℓ : Fin m → ℝ) (χ : Fin m → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (i : Fin m) :
    stochControl α ℓ χ n ω i = α i + ℓ i * χ i n ω :=
  rfl

/-- Under nonnegative noise intensity and noise bounded in `[-1, 1]`, each stochastic control
entry stays inside `[α i - ℓ i, α i + ℓ i]`. -/
theorem stochControl_mem_Icc {m : ℕ} {Ω : Type*} {α ℓ : Fin m → ℝ}
    {χ : Fin m → ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {i : Fin m}
    (hℓ : 0 ≤ ℓ i) (hχ : |χ i n ω| ≤ 1) :
    stochControl α ℓ χ n ω i ∈ Set.Icc (α i - ℓ i) (α i + ℓ i) := by
  have hbd := abs_le.mp hχ
  refine ⟨?_, ?_⟩ <;> simp only [stochControl_apply] <;> nlinarith

/-- Under `α i ∈ (0, 1)`, `ℓ i ∈ [0, min (α i) (1 - α i))`, and `|χ i n ω| ≤ 1`, each
stochastic control entry lies strictly inside `(0, 1)`. -/
theorem stochControl_mem_Ioo {m : ℕ} {Ω : Type*} {α ℓ : Fin m → ℝ}
    {χ : Fin m → ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {i : Fin m}
    (hα : α i ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ : ℓ i ∈ Set.Ico (0 : ℝ) (min (α i) (1 - α i)))
    (hχ : |χ i n ω| ≤ 1) :
    stochControl α ℓ χ n ω i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmin : ℓ i < α i ∧ ℓ i < 1 - α i := lt_min_iff.mp hℓ.2
  by_cases h0 : ℓ i = 0
  · simp [stochControl_apply, h0, hα]
  · have hmem := stochControl_mem_Icc (α := α) hℓ.1 hχ
    exact ⟨by linarith [hmem.1, hmin.1], by linarith [hmem.2, hmin.2]⟩

/-- Measurability of the step-`n` stochastic control vector from coordinate measurability. -/
theorem measurable_stochControl {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (α ℓ : Fin m → ℝ) {χ : Fin m → ℕ → Ω → ℝ} (n : ℕ)
    (hmeas : ∀ i, Measurable (χ i n)) :
    Measurable (stochControl α ℓ χ n) :=
  measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_const.mul (hmeas i))

/-- Distinct time slices of the stochastic control vector are independent when the noise array is
jointly independent across `(Fin m × ℕ)`. -/
theorem indepFun_stochControl {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (α ℓ : Fin m → ℝ) {χ : Fin m → ℕ → Ω → ℝ}
    (hmeas : ∀ i n, Measurable (χ i n))
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × ℕ ↦ χ p.1 p.2) μ)
    {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) :
    ProbabilityTheory.IndepFun (stochControl α ℓ χ n₁) (stochControl α ℓ χ n₂) μ := by
  let S : Set (Fin m × ℕ) := Set.univ ×ˢ {n₁}
  let T : Set (Fin m × ℕ) := Set.univ ×ˢ {n₂}
  have hST : Disjoint S T := by
    refine Set.disjoint_left.mpr fun p hpS hpT ↦ hne ?_
    simp only [S, T, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at hpS hpT
    exact hpS.symm.trans hpT
  have hset := hindep.indepFun_set S T hST fun p ↦ hmeas p.1 p.2
  let g₁ : (S → ℝ) → (Fin m → ℝ) := fun f i ↦
    α i + ℓ i * f ⟨(i, n₁), ⟨Set.mem_univ i, Set.mem_singleton n₁⟩⟩
  let g₂ : (T → ℝ) → (Fin m → ℝ) := fun f i ↦
    α i + ℓ i * f ⟨(i, n₂), ⟨Set.mem_univ i, Set.mem_singleton n₂⟩⟩
  have hg₁ : Measurable g₁ := measurable_pi_iff.mpr fun i ↦
    measurable_const.add (measurable_const.mul (measurable_pi_apply _))
  have hg₂ : Measurable g₂ := measurable_pi_iff.mpr fun i ↦
    measurable_const.add (measurable_const.mul (measurable_pi_apply _))
  convert hset.comp hg₁ hg₂ <;> ext ω i <;> simp [g₁, g₂]

/-- All time slices of the stochastic control vector share the same joint distribution as step `0`
when the noise array is jointly independent and rowwise identically distributed. -/
theorem identDistrib_stochControl {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (α ℓ : Fin m → ℝ) {χ : Fin m → ℕ → Ω → ℝ}
    (hmeas : ∀ i n, Measurable (χ i n))
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × ℕ ↦ χ p.1 p.2) μ)
    (hident : ∀ i n, ProbabilityTheory.IdentDistrib (χ i n) (χ i 0) μ μ) (n : ℕ) :
    ProbabilityTheory.IdentDistrib (stochControl α ℓ χ n) (stochControl α ℓ χ 0) μ μ := by
  have hslice (k : ℕ) : ProbabilityTheory.iIndepFun (fun i : Fin m ↦ χ i k) μ :=
    hindep.precomp (g := fun i : Fin m ↦ (i, k)) fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hmap_eq : μ.map (fun ω i ↦ χ i n ω) = μ.map (fun ω i ↦ χ i 0 ω) := by
    rw [(hslice n).map_fun_eq_pi_map (fun i ↦ (hmeas i n).aemeasurable),
      (hslice 0).map_fun_eq_pi_map (fun i ↦ (hmeas i 0).aemeasurable)]
    congr 1
    ext1 i
    exact (hident i n).map_eq
  have hid_vec :
      ProbabilityTheory.IdentDistrib (fun ω i ↦ χ i n ω) (fun ω i ↦ χ i 0 ω) μ μ :=
    ⟨(measurable_pi_iff.mpr fun i ↦ hmeas i n).aemeasurable,
      (measurable_pi_iff.mpr fun i ↦ hmeas i 0).aemeasurable, hmap_eq⟩
  let u : (Fin m → ℝ) → (Fin m → ℝ) := fun y i ↦ α i + ℓ i * y i
  have hu : Measurable u :=
    measurable_pi_iff.mpr fun i ↦
      measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have hcomp := hid_vec.comp hu
  have hL : u ∘ (fun ω i ↦ χ i n ω) = stochControl α ℓ χ n := by
    ext ω i
    simp [u]
  have hR : u ∘ (fun ω i ↦ χ i 0 ω) = stochControl α ℓ χ 0 := by
    ext ω i
    simp [u]
  rwa [hL, hR] at hcomp

/-- Pairwise independence of `φ (stochControl α ℓ χ n ·)` for any continuous function `φ`. -/
theorem pairwise_indepFun_comp_stochControl {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (α ℓ : Fin m → ℝ) {χ : Fin m → ℕ → Ω → ℝ}
    (hmeas : ∀ i n, Measurable (χ i n))
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × ℕ ↦ χ p.1 p.2) μ)
    {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ) :
    Pairwise fun n₁ n₂ ↦
      ProbabilityTheory.IndepFun
        (fun ω ↦ φ (stochControl α ℓ χ n₁ ω))
        (fun ω ↦ φ (stochControl α ℓ χ n₂ ω)) μ :=
  fun _ _ hne ↦ (indepFun_stochControl α ℓ hmeas hindep hne).comp hφ.measurable hφ.measurable

/-- Identical distribution of `φ (stochControl α ℓ χ n ·)` for any continuous function `φ`. -/
theorem identDistrib_comp_stochControl {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (α ℓ : Fin m → ℝ) {χ : Fin m → ℕ → Ω → ℝ}
    (hmeas : ∀ i n, Measurable (χ i n))
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × ℕ ↦ χ p.1 p.2) μ)
    (hident : ∀ i n, ProbabilityTheory.IdentDistrib (χ i n) (χ i 0) μ μ)
    {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ) :
    ∀ n, ProbabilityTheory.IdentDistrib
      (fun ω ↦ φ (stochControl α ℓ χ n ω))
      (fun ω ↦ φ (stochControl α ℓ χ 0 ω)) μ μ :=
  fun n ↦ (identDistrib_stochControl α ℓ hmeas hindep hident n).comp hφ.measurable

end StochasticControl

section StrongLawAndStability

/-- Kolmogorov's strong law of large numbers for sequences indexed from `1`: if `v 1, v 2, ...`
are pairwise independent, identically distributed, and integrable, then their sample averages
`(∑ k ∈ Finset.Icc 1 n, v k ω) / n` converge almost surely to `∫ ω, v 1 ω ∂μ`. -/
theorem kolmogorov_slln {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (v : ℕ → Ω → ℝ) (hint : Integrable (v 1) μ)
    (hindep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (v (i + 1)) (v (j + 1)) μ)
    (hident : ∀ n, ProbabilityTheory.IdentDistrib (v (n + 1)) (v 1) μ μ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, v k ω) / n)
      Filter.atTop (nhds (∫ ω, v 1 ω ∂μ)) := by
  have hslln := ProbabilityTheory.strong_law_ae_real (fun k ω ↦ v (k + 1) ω) hint hindep hident
  filter_upwards [hslln] with ω hω
  refine hω.congr fun n ↦ ?_
  have hsum : ∑ i ∈ Finset.range n, v (i + 1) ω = ∑ k ∈ Finset.Icc 1 n, v k ω := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]
  rw [hsum]

private lemma toLin_vmtoc_sub_eq {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin m) ℝ E) (F : E → E) (xStar : E) (d : Fin m → ℝ) (x : E) :
    (Matrix.toLin b b (Matrix.diagonal d) xStar +
        Matrix.toLin b b (1 - Matrix.diagonal d) (F x)) - xStar =
      Matrix.toLin b b (1 - Matrix.diagonal d) (F x - xStar) := by
  have h1 : Matrix.toLin b b (1 - Matrix.diagonal d) =
      LinearMap.id - Matrix.toLin b b (Matrix.diagonal d) := by
    rw [map_sub, Matrix.toLin_one]
  rw [h1]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  abel

private lemma prod_stochControl_le_exp_sum {m : ℕ} {Ω : Type*} {α ℓ : Fin m → ℝ}
    {χ : Fin m → ℕ → Ω → ℝ} {φ : (Fin m → ℝ) → ℝ} (hφ_nonneg : ∀ y, 0 ≤ φ y)
    (k : ℕ) (ω : Ω) :
    ∏ i ∈ Finset.Icc 1 k, φ (stochControl α ℓ χ i ω) ≤
      Real.exp (∑ i ∈ Finset.Icc 1 k, Real.log (φ (stochControl α ℓ χ i ω))) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ hφ_nonneg _)
    fun i _ ↦ Real.le_exp_log (φ (stochControl α ℓ χ i ω))

/-- Local stabilization in probability for stochastic vector modified target-oriented control:
if the control parameters satisfy `α i ∈ (0, 1)` and `ℓ i ∈ [0, min (α i) (1 - α i))`, the
bounded noise `χ` is i.i.d. across time and jointly independent across coordinates, the one-step
error on `Metric.ball xStar R` is bounded by a continuous nonnegative function `φ` of the controls,
and `∫ ω, Real.log (φ (stochControl α ℓ χ 1 ω)) ∂μ < 0`, then for every confidence `γ ∈ (0, 1)`
there exist a measurable event `Ωγ` of probability strictly greater than `1 - γ` and a radius
`δ ∈ (0, R)` such that every controlled trajectory initialized within `δ` of `xStar` converges to
`xStar` at every `ω ∈ Ωγ`. -/
theorem stochastic_vmtoc_local_stability {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : Module.Basis (Fin m) ℝ E) (F : E → E) (xStar : E) {R : ℝ} (hR : 0 < R)
    (α ℓ : Fin m → ℝ) (hα : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1)
    (hℓ : ∀ i, ℓ i ∈ Set.Ico (0 : ℝ) (min (α i) (1 - α i)))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (χ : Fin m → ℕ → Ω → ℝ) (hmeas : ∀ i n, Measurable (χ i n))
    (hindep : ProbabilityTheory.iIndepFun (fun p : Fin m × ℕ ↦ χ p.1 p.2) μ)
    (hident : ∀ i n, ProbabilityTheory.IdentDistrib (χ i n) (χ i 0) μ μ)
    (hbdd : ∀ i n ω, |χ i n ω| ≤ 1)
    (φ : (Fin m → ℝ) → ℝ) (hφ_cont : Continuous φ) (hφ_nonneg : ∀ y, 0 ≤ φ y)
    (hcontr : ∀ n ≥ 1, ∀ ω, ∀ x ∈ Metric.ball xStar R,
      ‖Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ χ n ω)) (F x - xStar)‖ ≤
        φ (stochControl α ℓ χ n ω) * ‖x - xStar‖)
    (hmean : ∫ ω, Real.log (φ (stochControl α ℓ χ 1 ω)) ∂μ < 0) :
    ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ (Ωγ : Set Ω) (δ : ℝ),
      MeasurableSet Ωγ ∧ 1 - γ < μ.real Ωγ ∧ 0 < δ ∧ δ < R ∧
      ∀ (X₀ : E), ‖X₀ - xStar‖ ≤ δ → ∀ (X : ℕ → Ω → E), (∀ ω, X 0 ω = X₀) →
        (∀ n ω, X (n + 1) ω =
          Matrix.toLin b b (Matrix.diagonal (stochControl α ℓ χ (n + 1) ω)) xStar +
          Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ χ (n + 1) ω)) (F (X n ω))) →
        ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar) := by
  intro γ hγ
  let v : ℕ → Ω → ℝ := fun k ω ↦ Real.log (φ (stochControl α ℓ χ k ω))
  have hlogφ_meas : Measurable (fun y ↦ Real.log (φ y)) :=
    Real.measurable_log.comp hφ_cont.measurable
  have hv_meas (k : ℕ) : Measurable (v k) :=
    hlogφ_meas.comp (measurable_stochControl α ℓ k fun i ↦ hmeas i k)
  have hint : Integrable (v 1) μ := Integrable.of_integral_ne_zero hmean.ne
  have hv_indep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (v (i + 1)) (v (j + 1)) μ :=
    fun _ _ hij ↦
      (indepFun_stochControl α ℓ hmeas hindep (by omega)).comp hlogφ_meas hlogφ_meas
  have hv_ident (n : ℕ) : ProbabilityTheory.IdentDistrib (v (n + 1)) (v 1) μ μ :=
    ((identDistrib_stochControl α ℓ hmeas hindep hident (n + 1)).trans
      (identDistrib_stochControl α ℓ hmeas hindep hident 1).symm).comp hlogφ_meas
  have hslln := kolmogorov_slln v hint hv_indep hv_ident
  let lam : ℝ := -(∫ ω, v 1 ω ∂μ)
  have hlam : 0 < lam := neg_pos.mpr hmean
  let E : ℕ → Set Ω := fun N ↦
    {ω : Ω | ∀ n ≥ N + 1, ∑ k ∈ Finset.Icc 1 n, v k ω < -(lam / 2) * (n : ℝ)}
  have hE_meas (N : ℕ) : MeasurableSet (E N) := by
    have hEq : E N = ⋂ (n : ℕ) (_ : n ≥ N + 1),
        {ω : Ω | ∑ k ∈ Finset.Icc 1 n, v k ω < -(lam / 2) * (n : ℝ)} := by
      ext ω
      simp [E]
    rw [hEq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt (Finset.measurable_sum _ fun k _ ↦ hv_meas k) measurable_const
  have hE_mono : Monotone E := by
    intro N₁ N₂ hN ω hω n hn
    exact hω n (le_trans (Nat.succ_le_succ hN) hn)
  have hUnion_ae : ∀ᵐ ω ∂μ, ω ∈ ⋃ N, E N := by
    filter_upwards [hslln] with ω hω
    have hlt : ∫ ω, v 1 ω ∂μ < -(lam / 2) := by
      dsimp [lam]
      linarith [hlam]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω.eventually (Iio_mem_nhds hlt))
    refine Set.mem_iUnion.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : (∑ k ∈ Finset.Icc 1 n, v k ω) / (n : ℝ) < -(lam / 2) := hN n (by omega)
    exact (div_lt_iff₀ hn_pos).mp hdiv
  have hUnion_meas : μ (⋃ N, E N) = 1 :=
    (MeasureTheory.prob_compl_eq_zero_iff (MeasurableSet.iUnion hE_meas)).mp (ae_iff.mp hUnion_ae)
  have htend : Filter.Tendsto (fun N ↦ μ (E N)) Filter.atTop (nhds 1) :=
    hUnion_meas ▸ MeasureTheory.tendsto_measure_iUnion_atTop hE_mono
  have hofReal_lt : ENNReal.ofReal (1 - γ) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith [hγ.1])
  obtain ⟨N, hN_meas⟩ := Filter.eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hofReal_lt))
  have hμ_real : 1 - γ < μ.real (E N) := by
    have hlt := ENNReal.toReal_strict_mono (measure_ne_top μ (E N)) (hN_meas N le_rfl)
    rwa [ENNReal.toReal_ofReal (by linarith [hγ.2])] at hlt
  let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hK.bddAbove_image hφ_cont.continuousOn
  let M : ℝ := max C 1 + 1
  have hM_gt_one : 1 < M := by
    have h1 : (1 : ℝ) ≤ max C 1 := le_max_right C 1
    linarith
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt_one
  have hφ_le_M (n : ℕ) (ω : Ω) : φ (stochControl α ℓ χ n ω) ≤ M := by
    have hmem : stochControl α ℓ χ n ω ∈ K := fun i _ ↦
      Set.Ioo_subset_Icc_self (stochControl_mem_Ioo (hα i) (hℓ i) (hbdd i n ω))
    exact (hC (Set.mem_image_of_mem φ hmem)).trans ((le_max_left C 1).trans (by linarith))
  let N₁ : ℕ := N + 1
  let δ : ℝ := (R / 2) * M⁻¹ ^ N₁
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < R := by
    have hinv_le : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM_gt_one.le
    have hpow_le : M⁻¹ ^ N₁ ≤ 1 := pow_le_one₀ (by positivity) hinv_le
    have hmul : (R / 2) * M⁻¹ ^ N₁ ≤ R / 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact hmul.trans_lt (by linarith)
  have hcancel : M ^ N₁ * δ = R / 2 := by
    dsimp [δ]
    rw [← mul_assoc, mul_comm (M ^ N₁) (R / 2), mul_assoc, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero N₁ hM_pos.ne'), mul_one]
  refine ⟨E N, δ, hE_meas N, hμ_real, hδ_pos, hδ_lt, ?_⟩
  intro X₀ hX₀ X hX_zero hX_step ω hω
  have hinit_le (k : ℕ) (hk : k ≤ N₁) :
      ‖X k ω - xStar‖ ≤ (∏ i ∈ Finset.Icc 1 k, φ (stochControl α ℓ χ i ω)) * ‖X₀ - xStar‖ ∧
        ‖X k ω - xStar‖ ≤ M ^ k * ‖X₀ - xStar‖ := by
    induction k with
    | zero =>
      simp only [hX_zero, Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.prod_empty, pow_zero,
        one_mul, le_refl, and_self]
    | succ k ih =>
      obtain ⟨ih_prod, ih_pow⟩ := ih (Nat.le_of_succ_le hk)
      have hpow_le : M ^ k ≤ M ^ N₁ := pow_le_pow_right₀ hM_gt_one.le (Nat.le_of_succ_le hk)
      have hk_ball : X k ω ∈ Metric.ball xStar R := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc
          ‖X k ω - xStar‖ ≤ M ^ k * ‖X₀ - xStar‖ := ih_pow
          _ ≤ M ^ N₁ * δ := mul_le_mul hpow_le hX₀ (norm_nonneg _) (by positivity)
          _ = R / 2 := hcancel
          _ < R := by linarith
      have hstep_le :
          ‖X (k + 1) ω - xStar‖ ≤ φ (stochControl α ℓ χ (k + 1) ω) * ‖X k ω - xStar‖ := by
        rw [hX_step k ω, toLin_vmtoc_sub_eq]
        exact hcontr (k + 1) (by omega) ω (X k ω) hk_ball
      have hφ_nn := hφ_nonneg (stochControl α ℓ χ (k + 1) ω)
      refine ⟨?_, ?_⟩
      · calc
          ‖X (k + 1) ω - xStar‖
            ≤ φ (stochControl α ℓ χ (k + 1) ω) * ‖X k ω - xStar‖ := hstep_le
          _ ≤ φ (stochControl α ℓ χ (k + 1) ω) *
              ((∏ i ∈ Finset.Icc 1 k, φ (stochControl α ℓ χ i ω)) * ‖X₀ - xStar‖) :=
            mul_le_mul_of_nonneg_left ih_prod hφ_nn
          _ = (∏ i ∈ Finset.Icc 1 (k + 1), φ (stochControl α ℓ χ i ω)) * ‖X₀ - xStar‖ := by
            rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
            ring
      · calc
          ‖X (k + 1) ω - xStar‖
            ≤ φ (stochControl α ℓ χ (k + 1) ω) * ‖X k ω - xStar‖ := hstep_le
          _ ≤ M * (M ^ k * ‖X₀ - xStar‖) :=
            mul_le_mul (hφ_le_M (k + 1) ω) ih_pow (norm_nonneg _) hM_pos.le
          _ = M ^ (k + 1) * ‖X₀ - xStar‖ := by rw [pow_succ', mul_assoc]
  have htail_le : ∀ k ≥ N₁,
      ‖X k ω - xStar‖ ≤ (∏ i ∈ Finset.Icc 1 k, φ (stochControl α ℓ χ i ω)) * ‖X₀ - xStar‖ ∧
        ‖X k ω - xStar‖ < R := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨hprod, hpow⟩ := hinit_le N₁ le_rfl
      refine ⟨hprod, ?_⟩
      calc
        ‖X N₁ ω - xStar‖ ≤ M ^ N₁ * ‖X₀ - xStar‖ := hpow
        _ ≤ M ^ N₁ * δ := mul_le_mul_of_nonneg_left hX₀ (by positivity)
        _ = R / 2 := hcancel
        _ < R := by linarith
    | succ k hk ih =>
      obtain ⟨ih_prod, ih_lt⟩ := ih
      have hk_ball : X k ω ∈ Metric.ball xStar R := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact ih_lt
      have hstep_le :
          ‖X (k + 1) ω - xStar‖ ≤ φ (stochControl α ℓ χ (k + 1) ω) * ‖X k ω - xStar‖ := by
        rw [hX_step k ω, toLin_vmtoc_sub_eq]
        exact hcontr (k + 1) (by omega) ω (X k ω) hk_ball
      have hprod_succ :
          ‖X (k + 1) ω - xStar‖ ≤
            (∏ i ∈ Finset.Icc 1 (k + 1), φ (stochControl α ℓ χ i ω)) * ‖X₀ - xStar‖ := by
        calc
          ‖X (k + 1) ω - xStar‖
            ≤ φ (stochControl α ℓ χ (k + 1) ω) * ‖X k ω - xStar‖ := hstep_le
          _ ≤ φ (stochControl α ℓ χ (k + 1) ω) *
              ((∏ i ∈ Finset.Icc 1 k, φ (stochControl α ℓ χ i ω)) * ‖X₀ - xStar‖) :=
            mul_le_mul_of_nonneg_left ih_prod (hφ_nonneg _)
          _ = (∏ i ∈ Finset.Icc 1 (k + 1), φ (stochControl α ℓ χ i ω)) * ‖X₀ - xStar‖ := by
            rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
            ring
      have hexp_le :
          ∏ i ∈ Finset.Icc 1 (k + 1), φ (stochControl α ℓ χ i ω) ≤ 1 := by
        calc
          ∏ i ∈ Finset.Icc 1 (k + 1), φ (stochControl α ℓ χ i ω)
            ≤ Real.exp (∑ i ∈ Finset.Icc 1 (k + 1), v i ω) :=
              prod_stochControl_le_exp_sum hφ_nonneg (k + 1) ω
          _ ≤ Real.exp (-(lam / 2) * ((k + 1 : ℕ) : ℝ)) :=
              Real.exp_le_exp.mpr (hω (k + 1) (by omega)).le
          _ ≤ Real.exp 0 := by
              refine Real.exp_le_exp.mpr ?_
              have hnonneg : 0 ≤ (lam / 2) * ((k + 1 : ℕ) : ℝ) := by positivity
              linarith
          _ = 1 := Real.exp_zero
      refine ⟨hprod_succ, ?_⟩
      calc
        ‖X (k + 1) ω - xStar‖
          ≤ (∏ i ∈ Finset.Icc 1 (k + 1), φ (stochControl α ℓ χ i ω)) * ‖X₀ - xStar‖ := hprod_succ
        _ ≤ 1 * ‖X₀ - xStar‖ := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
        _ ≤ δ := by linarith
        _ < R := hδ_lt
  have hdecay : ∀ᶠ k in Filter.atTop,
      ‖X k ω - xStar‖ ≤ Real.exp (-(lam / 2) * (k : ℝ)) * ‖X₀ - xStar‖ := by
    refine Filter.eventually_atTop.mpr ⟨N₁, fun k hk ↦ ?_⟩
    have hexp :
        ∏ i ∈ Finset.Icc 1 k, φ (stochControl α ℓ χ i ω) ≤ Real.exp (-(lam / 2) * (k : ℝ)) :=
      (prod_stochControl_le_exp_sum hφ_nonneg k ω).trans (Real.exp_le_exp.mpr (hω k hk).le)
    exact (htail_le k hk).1.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
  have hneg : -(lam / 2) < 0 := by linarith
  have hexp_zero :
      Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(lam / 2) * (k : ℝ)) * ‖X₀ - xStar‖)
        Filter.atTop (nhds 0) := by
    have hmul := (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hneg)).mul_const ‖X₀ - xStar‖
    simpa only [Function.comp_apply, zero_mul] using hmul
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Filter.Eventually.of_forall fun k ↦ norm_nonneg _) hdecay)

end StrongLawAndStability

section ConcreteNoiseSpaces

/-- Canonical probability measure on `(Fin m × ℕ → ℝ)` realizing `m` independent i.i.d.
sequences of random variables, where sequence `i : Fin m` has coordinate law `Q i`. -/
def iidNoiseSpace (m : ℕ) (Q : Fin m → Measure ℝ) : Measure (Fin m × ℕ → ℝ) :=
  Measure.infinitePi fun p : Fin m × ℕ ↦ Q p.1

/-- Defining infinite product formula for `iidNoiseSpace`. -/
theorem iidNoiseSpace_def (m : ℕ) (Q : Fin m → Measure ℝ) :
    iidNoiseSpace m Q = Measure.infinitePi fun p : Fin m × ℕ ↦ Q p.1 :=
  rfl

/-- `iidNoiseSpace m Q` is a probability measure whenever each `Q i` is a probability measure. -/
instance instIsProbabilityMeasure_iidNoiseSpace (m : ℕ) (Q : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (Q i)] : IsProbabilityMeasure (iidNoiseSpace m Q) := by
  rw [iidNoiseSpace_def]
  infer_instance

/-- Clamped coordinate projection `max (-1) (min 1 (ω (i, n)))` on `Fin m × ℕ → ℝ`, bounded in
absolute value by `1` everywhere. -/
def clampedNoise {m : ℕ} (i : Fin m) (n : ℕ) (ω : Fin m × ℕ → ℝ) : ℝ :=
  max (-1) (min 1 (ω (i, n)))

/-- Defining formula for `clampedNoise`. -/
theorem clampedNoise_def {m : ℕ} (i : Fin m) (n : ℕ) (ω : Fin m × ℕ → ℝ) :
    clampedNoise i n ω = max (-1) (min 1 (ω (i, n))) :=
  rfl

@[simp, grind =]
theorem clampedNoise_apply {m : ℕ} (i : Fin m) (n : ℕ) (ω : Fin m × ℕ → ℝ) :
    clampedNoise i n ω = max (-1) (min 1 (ω (i, n))) :=
  rfl

/-- Every clamped coordinate map `clampedNoise i n` is measurable. -/
theorem measurable_clampedNoise {m : ℕ} (i : Fin m) (n : ℕ) :
    Measurable (clampedNoise (m := m) i n) :=
  measurable_const.max (measurable_const.min (measurable_pi_apply (i, n)))

/-- Every clamped coordinate map satisfies `|clampedNoise i n ω| ≤ 1` pointwise. -/
theorem abs_clampedNoise_le_one {m : ℕ} (i : Fin m) (n : ℕ) (ω : Fin m × ℕ → ℝ) :
    |clampedNoise i n ω| ≤ 1 := by
  rw [clampedNoise_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The clamped coordinate array `(i, n) ↦ clampedNoise i n` is jointly independent under
`iidNoiseSpace m Q`. -/
theorem iIndepFun_clampedNoise {m : ℕ} (Q : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)] :
    ProbabilityTheory.iIndepFun (fun p : Fin m × ℕ ↦ clampedNoise p.1 p.2)
      (iidNoiseSpace m Q) := by
  rw [iidNoiseSpace_def]
  exact ProbabilityTheory.iIndepFun_infinitePi
    (P := fun p : Fin m × ℕ ↦ Q p.1) (X := fun _ (x : ℝ) ↦ max (-1) (min 1 x))
    fun _ ↦ measurable_const.max (measurable_const.min measurable_id)

/-- For each coordinate `i : Fin m`, the clamped variables `clampedNoise i n` are identically
distributed across `n : ℕ` under `iidNoiseSpace m Q`. -/
theorem identDistrib_clampedNoise {m : ℕ} (Q : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (Q i)] (i : Fin m) (n : ℕ) :
    ProbabilityTheory.IdentDistrib (clampedNoise i n) (clampedNoise i 0)
      (iidNoiseSpace m Q) (iidNoiseSpace m Q) := by
  have hmp (k : ℕ) :
      MeasurePreserving (Function.eval (i, k)) (iidNoiseSpace m Q) (Q i) := by
    rw [iidNoiseSpace_def]
    exact measurePreserving_eval_infinitePi (fun p : Fin m × ℕ ↦ Q p.1) (i, k)
  have hraw : ProbabilityTheory.IdentDistrib (fun ω ↦ ω (i, n)) (fun ω ↦ ω (i, 0))
      (iidNoiseSpace m Q) (iidNoiseSpace m Q) :=
    ⟨(measurable_pi_apply (i, n)).aemeasurable, (measurable_pi_apply (i, 0)).aemeasurable, by
      rw [(hmp n).map_eq, (hmp 0).map_eq]⟩
  exact hraw.comp (measurable_const.max (measurable_const.min measurable_id))

/-- When `Q i` is supported in `[-1, 1]` almost everywhere, the pushforward of `iidNoiseSpace m Q`
under `clampedNoise i n` equals `Q i`. -/
theorem map_clampedNoise_eq {m : ℕ} (Q : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
    {i : Fin m} (hsupp : ∀ᵐ x ∂(Q i), |x| ≤ 1) (n : ℕ) :
    (iidNoiseSpace m Q).map (clampedNoise i n) = Q i := by
  have hmp : MeasurePreserving (Function.eval (i, n)) (iidNoiseSpace m Q) (Q i) := by
    rw [iidNoiseSpace_def]
    exact measurePreserving_eval_infinitePi (fun p : Fin m × ℕ ↦ Q p.1) (i, n)
  have hae : ∀ᵐ ω ∂(iidNoiseSpace m Q), clampedNoise i n ω = ω (i, n) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hsupp] with ω hω
    obtain ⟨h1, h2⟩ := abs_le.mp hω
    simp [clampedNoise_apply, min_eq_right h2, max_eq_right h1]
  rw [Measure.map_congr hae, hmp.map_eq]

/-- When `Q i` is supported in `[-1, 1]` almost everywhere, `clampedNoise i n` has law `Q i`
under `iidNoiseSpace m Q`. -/
theorem hasLaw_clampedNoise {m : ℕ} (Q : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
    {i : Fin m} (hsupp : ∀ᵐ x ∂(Q i), |x| ≤ 1) (n : ℕ) :
    ProbabilityTheory.HasLaw (clampedNoise i n) (Q i) (iidNoiseSpace m Q) :=
  ⟨(measurable_clampedNoise i n).aemeasurable, map_clampedNoise_eq Q hsupp n⟩

/-- The symmetric Rademacher measure is almost surely supported in `[-1, 1]`. -/
theorem ae_abs_le_one_rademacherMeasure :
    ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, |x| ≤ 1 := by
  rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq]
  simp

/-- The uniform measure on `(-1, 1]` is almost surely supported in `[-1, 1]`. -/
theorem ae_abs_le_one_uniformMeasure_neg_one_one :
    ∀ᵐ x ∂TauCeti.Probability.uniformMeasure (-1) 1, |x| ≤ 1 := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
  exact abs_le.mpr ⟨hx.1.le, hx.2⟩

/-- Canonical probability space carrying `m` independent i.i.d. symmetric Rademacher sequences. -/
def rademacherNoiseSpace (m : ℕ) : Measure (Fin m × ℕ → ℝ) :=
  iidNoiseSpace m fun _ ↦ TauCeti.Probability.rademacherMeasure

/-- Defining formula for `rademacherNoiseSpace`. -/
theorem rademacherNoiseSpace_def (m : ℕ) :
    rademacherNoiseSpace m = iidNoiseSpace m fun _ ↦ TauCeti.Probability.rademacherMeasure :=
  rfl

/-- `rademacherNoiseSpace m` is a probability measure. -/
instance instIsProbabilityMeasure_rademacherNoiseSpace (m : ℕ) :
    IsProbabilityMeasure (rademacherNoiseSpace m) := by
  rw [rademacherNoiseSpace_def]
  infer_instance

/-- Under `rademacherNoiseSpace m`, each clamped coordinate `clampedNoise i n` has the symmetric
Rademacher law. -/
theorem hasLaw_clampedNoise_rademacher (m : ℕ) (i : Fin m) (n : ℕ) :
    ProbabilityTheory.HasLaw (clampedNoise i n) TauCeti.Probability.rademacherMeasure
      (rademacherNoiseSpace m) :=
  hasLaw_clampedNoise (fun _ ↦ TauCeti.Probability.rademacherMeasure)
    ae_abs_le_one_rademacherMeasure n

/-- Under `rademacherNoiseSpace m`, the clamped noise array is jointly independent. -/
theorem iIndepFun_clampedNoise_rademacher (m : ℕ) :
    ProbabilityTheory.iIndepFun (fun p : Fin m × ℕ ↦ clampedNoise p.1 p.2)
      (rademacherNoiseSpace m) :=
  iIndepFun_clampedNoise fun _ ↦ TauCeti.Probability.rademacherMeasure

/-- Under `rademacherNoiseSpace m`, each row `n ↦ clampedNoise i n` is identically distributed. -/
theorem identDistrib_clampedNoise_rademacher (m : ℕ) (i : Fin m) (n : ℕ) :
    ProbabilityTheory.IdentDistrib (clampedNoise i n) (clampedNoise i 0)
      (rademacherNoiseSpace m) (rademacherNoiseSpace m) :=
  identDistrib_clampedNoise (fun _ ↦ TauCeti.Probability.rademacherMeasure) i n

/-- Canonical probability space carrying `m` independent i.i.d. uniform `[-1, 1]` sequences. -/
def uniformNoiseSpace (m : ℕ) : Measure (Fin m × ℕ → ℝ) :=
  iidNoiseSpace m fun _ ↦ TauCeti.Probability.uniformMeasure (-1) 1

/-- Defining formula for `uniformNoiseSpace`. -/
theorem uniformNoiseSpace_def (m : ℕ) :
    uniformNoiseSpace m = iidNoiseSpace m fun _ ↦ TauCeti.Probability.uniformMeasure (-1) 1 :=
  rfl

/-- `uniformNoiseSpace m` is a probability measure. -/
instance instIsProbabilityMeasure_uniformNoiseSpace (m : ℕ) :
    IsProbabilityMeasure (uniformNoiseSpace m) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [uniformNoiseSpace_def]
  infer_instance

/-- Under `uniformNoiseSpace m`, each clamped coordinate `clampedNoise i n` has the uniform law on
`[-1, 1]`. -/
theorem hasLaw_clampedNoise_uniform (m : ℕ) (i : Fin m) (n : ℕ) :
    ProbabilityTheory.HasLaw (clampedNoise i n) (TauCeti.Probability.uniformMeasure (-1) 1)
      (uniformNoiseSpace m) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  exact hasLaw_clampedNoise (fun _ ↦ TauCeti.Probability.uniformMeasure (-1) 1)
    ae_abs_le_one_uniformMeasure_neg_one_one n

/-- Under `uniformNoiseSpace m`, the clamped noise array is jointly independent. -/
theorem iIndepFun_clampedNoise_uniform (m : ℕ) :
    ProbabilityTheory.iIndepFun (fun p : Fin m × ℕ ↦ clampedNoise p.1 p.2)
      (uniformNoiseSpace m) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  exact iIndepFun_clampedNoise fun _ ↦ TauCeti.Probability.uniformMeasure (-1) 1

/-- Under `uniformNoiseSpace m`, each row `n ↦ clampedNoise i n` is identically distributed. -/
theorem identDistrib_clampedNoise_uniform (m : ℕ) (i : Fin m) (n : ℕ) :
    ProbabilityTheory.IdentDistrib (clampedNoise i n) (clampedNoise i 0)
      (uniformNoiseSpace m) (uniformNoiseSpace m) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  exact identDistrib_clampedNoise (fun _ ↦ TauCeti.Probability.uniformMeasure (-1) 1) i n

end ConcreteNoiseSpaces

section NonVacuityWitness

/-- Intended-domain non-vacuity witness for `stochastic_vmtoc_local_stability`: on the
$2$-dimensional Lozi map `(x, y) ↦ (y + 1 - 1.4 |x|, 0.3 x)` with positive equilibrium
`(10/21, 1/7)`, basis `Pi.basisFun ℝ (Fin 2)`, parameters `α = (0.45, 0.9)`, `ℓ = (0.42, 0)`,
and symmetric Rademacher noise `rademacherNoiseSpace 2`, the one-step Lipschitz bound equals
`2.328 > 1` with probability `1 / 2` yet its expected logarithm is strictly negative, yielding
local convergence in probability. -/
theorem lozi_stochastic_vmtoc_rademacher_witness :
    let b := Pi.basisFun ℝ (Fin 2)
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦
      if i = 0 then x 1 + 1 - (7 / 5 : ℝ) * |x 0| else (3 / 10 : ℝ) * x 0
    let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then (10 / 21 : ℝ) else (1 / 7 : ℝ)
    let α : Fin 2 → ℝ := fun i ↦ if i = 0 then (9 / 20 : ℝ) else (9 / 10 : ℝ)
    let ℓ : Fin 2 → ℝ := fun i ↦ if i = 0 then (21 / 50 : ℝ) else (0 : ℝ)
    let χ : Fin 2 → ℕ → (Fin 2 × ℕ → ℝ) → ℝ := clampedNoise
    ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (Ωγ : Set (Fin 2 × ℕ → ℝ)) (δ : ℝ),
        MeasurableSet Ωγ ∧ 1 - γ < (rademacherNoiseSpace 2).real Ωγ ∧ 0 < δ ∧ δ < (1 / 3 : ℝ) ∧
        ∀ (X₀ : Fin 2 → ℝ), ‖X₀ - xStar‖ ≤ δ → ∀ (X : ℕ → (Fin 2 × ℕ → ℝ) → (Fin 2 → ℝ)),
          (∀ ω, X 0 ω = X₀) →
          (∀ n ω, X (n + 1) ω =
            Matrix.toLin b b (Matrix.diagonal (stochControl α ℓ χ (n + 1) ω)) xStar +
            Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ χ (n + 1) ω)) (F (X n ω))) →
          ∀ ω ∈ Ωγ, Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds xStar) := by
  let b := Pi.basisFun ℝ (Fin 2)
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦
    if i = 0 then x 1 + 1 - (7 / 5 : ℝ) * |x 0| else (3 / 10 : ℝ) * x 0
  let xStar : Fin 2 → ℝ := fun i ↦ if i = 0 then (10 / 21 : ℝ) else (1 / 7 : ℝ)
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then (9 / 20 : ℝ) else (9 / 10 : ℝ)
  let ℓ : Fin 2 → ℝ := fun i ↦ if i = 0 then (21 / 50 : ℝ) else (0 : ℝ)
  let χ : Fin 2 → ℕ → (Fin 2 × ℕ → ℝ) → ℝ := clampedNoise
  let φ : (Fin 2 → ℝ) → ℝ := fun d ↦ max ((12 / 5 : ℝ) * |1 - d 0|) ((3 / 10 : ℝ) * |1 - d 1|)
  have hα : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> constructor <;> norm_num [α]
  have hℓ : ∀ i, ℓ i ∈ Set.Ico (0 : ℝ) (min (α i) (1 - α i)) := by
    intro i
    fin_cases i <;> constructor <;> norm_num [α, ℓ]
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y ↦ le_max_of_le_left (by positivity)
  have hcontr : ∀ n ≥ 1, ∀ ω, ∀ x ∈ Metric.ball xStar (1 / 3 : ℝ),
      ‖Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ χ n ω)) (F x - xStar)‖ ≤
        φ (stochControl α ℓ χ n ω) * ‖x - xStar‖ := by
    intro n _ ω x hx
    have hnorm_lt : ‖x - xStar‖ < 1 / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hx0_pos : 0 < x 0 := by
      have h0 : |x 0 - xStar 0| ≤ ‖x - xStar‖ := norm_le_pi_norm (x - xStar) 0
      have h0' : |x 0 - 10 / 21| < 1 / 3 := by simpa [xStar] using h0.trans_lt hnorm_lt
      linarith [(abs_lt.mp h0').1]
    have h0_bound : |x 0 - xStar 0| ≤ ‖x - xStar‖ := norm_le_pi_norm (x - xStar) 0
    have h1_bound : |x 1 - xStar 1| ≤ ‖x - xStar‖ := norm_le_pi_norm (x - xStar) 1
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (hφ_nonneg _) (norm_nonneg _))]
    have hlin (i : Fin 2) :
        (Matrix.toLin b b (1 - Matrix.diagonal (stochControl α ℓ χ n ω)) (F x - xStar)) i =
          (1 - stochControl α ℓ χ n ω i) * (F x i - xStar i) := by
      dsimp [b]
      rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
      simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, sub_mul]
    rw [Fin.forall_fin_two]
    constructor
    · rw [hlin 0, Real.norm_eq_abs, abs_mul]
      have hF0 : F x 0 - xStar 0 = -(7 / 5 : ℝ) * (x 0 - xStar 0) + (x 1 - xStar 1) := by
        dsimp [F, xStar]
        rw [abs_of_pos hx0_pos]
        ring
      have htri : |-(7 / 5 : ℝ) * (x 0 - xStar 0) + (x 1 - xStar 1)| ≤
          (12 / 5 : ℝ) * ‖x - xStar‖ := by
        calc
          |-(7 / 5 : ℝ) * (x 0 - xStar 0) + (x 1 - xStar 1)|
            ≤ |-(7 / 5 : ℝ) * (x 0 - xStar 0)| + |x 1 - xStar 1| := abs_add_le _ _
          _ = (7 / 5 : ℝ) * |x 0 - xStar 0| + |x 1 - xStar 1| := by
              rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
          _ ≤ (7 / 5 : ℝ) * ‖x - xStar‖ + ‖x - xStar‖ := add_le_add
              (mul_le_mul_of_nonneg_left h0_bound (by norm_num)) h1_bound
          _ = (12 / 5 : ℝ) * ‖x - xStar‖ := by ring
      rw [hF0]
      calc
        |1 - stochControl α ℓ χ n ω 0| * |-(7 / 5 : ℝ) * (x 0 - xStar 0) + (x 1 - xStar 1)|
          ≤ |1 - stochControl α ℓ χ n ω 0| * ((12 / 5 : ℝ) * ‖x - xStar‖) :=
            mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ = ((12 / 5 : ℝ) * |1 - stochControl α ℓ χ n ω 0|) * ‖x - xStar‖ := by ring
        _ ≤ φ (stochControl α ℓ χ n ω) * ‖x - xStar‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [hlin 1, Real.norm_eq_abs, abs_mul]
      have hF1 : F x 1 - xStar 1 = (3 / 10 : ℝ) * (x 0 - xStar 0) := by
        simp only [F, xStar, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hF1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
      calc
        |1 - stochControl α ℓ χ n ω 1| * ((3 / 10 : ℝ) * |x 0 - xStar 0|)
          ≤ |1 - stochControl α ℓ χ n ω 1| * ((3 / 10 : ℝ) * ‖x - xStar‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0_bound (by norm_num))
              (abs_nonneg _)
        _ = ((3 / 10 : ℝ) * |1 - stochControl α ℓ χ n ω 1|) * ‖x - xStar‖ := by ring
        _ ≤ φ (stochControl α ℓ χ n ω) * ‖x - xStar‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hmean : ∫ ω, Real.log (φ (stochControl α ℓ χ 1 ω)) ∂(rademacherNoiseSpace 2) < 0 := by
    let g : ℝ → ℝ := fun z ↦
      Real.log (max ((12 / 5 : ℝ) * |1 - ((9 / 20 : ℝ) + (21 / 50 : ℝ) * z)|)
        ((3 / 10 : ℝ) * |1 - (9 / 10 : ℝ)|))
    have hcomp :
        (fun ω ↦ Real.log (φ (stochControl α ℓ χ 1 ω))) = fun ω ↦ (g ∘ clampedNoise 0 1) ω := by
      ext ω
      simp [g, φ, α, ℓ, χ]
    have hg_meas : AEStronglyMeasurable g TauCeti.Probability.rademacherMeasure :=
      (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
    rw [hcomp, (hasLaw_clampedNoise_rademacher 2 0 1).integral_comp hg_meas,
      TauCeti.Probability.integral_rademacherMeasure]
    have hm1 : g (-1) = Real.log (291 / 125 : ℝ) := by
      dsimp [g]
      norm_num
    have hp1 : g 1 = Real.log (39 / 125 : ℝ) := by
      dsimp [g]
      norm_num
    rw [smul_eq_mul, smul_eq_mul, hm1, hp1, ← mul_add,
      ← Real.log_mul (by norm_num) (by norm_num)]
    have hlog_neg : Real.log ((291 / 125 : ℝ) * (39 / 125 : ℝ)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    linarith
  exact stochastic_vmtoc_local_stability b F xStar (by norm_num) α ℓ hα hℓ χ
    measurable_clampedNoise (iIndepFun_clampedNoise_rademacher 2)
    (identDistrib_clampedNoise_rademacher 2) abs_clampedNoise_le_one φ hφ_cont hφ_nonneg
    hcontr hmean

end NonVacuityWitness

end

end Papers.arxiv_2208_09092
