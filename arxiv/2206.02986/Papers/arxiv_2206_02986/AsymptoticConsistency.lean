module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyong Zhang, Boyu Chen, Jianfeng Feng,
   Wenlian Lu, "On a framework of data assimilation for neuronal networks", arXiv:2206.02986,
   https://arxiv.org/abs/2206.02986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2206_02986.HellingerStability

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Constructions

/-!
# Asymptotic Consistency of Hierarchical Maximum Likelihood Estimation

Formalization of the Bartlett identities, dominated parametric differentiation under `(R1)`–`(R2)`,
Hellinger score-bias transfer, sample-average convergence in probability (both $L^2$ Chebyshev and
truncated-$L^1$ under Hellinger convergence), second-order Taylor score expansion, and repaired
local MLE consistency in probability (`\label{Thm:1}`) from Zhang, Chen, Feng, and Lu
("On a framework of data assimilation for neuronal networks", `arXiv:2206.02986v1`), proved under
standard Lean axioms.

## Main declarations

- `integral_deriv_eq_zero_of_dominated`, `integral_secondDeriv_eq_zero_of_dominated`: Leibniz
  differentiation of $\int p(h, y)\,d\nu(y) = 1$ under `(R1)`–`(R2)` dominating envelopes.
- `integral_score_mul_density_eq_zero`, `integral_secondDeriv_log_mul_density_eq_neg_fisherInfo`:
  first- and second-order Bartlett identities (`\label{identical equation}`).
- `abs_integral_score_mul_true_density_le`, `abs_integral_secondDeriv_log_add_fisherInfo_le`:
  Hellinger score and Hessian bias bounds.
- `tendsto_measureReal_abs_avg_ge_of_moment_bound`, `tendsto_withDensity_avg_sub_ge`,
  `tendsto_withDensity_nonneg_avg_sub_ge`: weak laws of large numbers in probability for $L^2$ and
  nonnegative $L^1$ functionals under Hellinger-convergent pushforward laws.
- `abs_taylor_remainder_score_le`, `empiricalNegLogLik`, `mleHyperparam_tendstoInProbability`:
  Lagrange Taylor remainder (`\label{Taylor expansion}`), empirical negative log-likelihood
  (`\label{mle2}`), and repaired Theorem 1 consistency in probability (`\label{Thm:1}`).

## Source correspondence

- `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`:
  `\label{mle1}`–`\label{mle3}`, `\label{Taylor expansion}`, conditions `(R1)`–`(R4)`,
  `\label{Thm:1}`, `\label{S3_Appendix}`, and `\label{identical equation}`.

## Formalization notes

1. **Local root / identifiability condition (`\label{Thm:1}`, `\label{S3_Appendix}`)**: the source
   theorem states global consistency for any root of $\partial_h L_{n,m}(h) = 0$ without a local
   neighborhood bound (`Counterexamples.theorem_1_unlocalized_counterexample`). Restricting to a
   root sequence satisfying $|\hat{h}_{n,m} - \tilde{h}| \le \delta$ with probability tending to
   $1$ for $\delta < \min(r_0, K_\infty / (\mathbb{E}[H] + 1))$ keeps the secant slope bounded away
   from zero.
2. **Uniform $L^2$ bound on $\partial_h^2 \log p_m$ (`\label{S3_Appendix}`)**: transferring the
   expected second log-derivative across Hellinger distance requires a uniform $L^2$ bound on
   $\partial_h^2 \log p_m(\tilde{h}, \cdot)$ in addition to `(R3)`'s fourth-moment bound on
   $\partial_h \log p_m(\tilde{h}, \cdot)$
   (`GaussianLocationModel.s3_secondDeriv_log_not_memLp_two_counterexample`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_02986

/-! ### Section 1: Local Measurability, Leibniz Differentiation, and Bartlett Identities -/

section BartlettAndHellinger

private lemma log_deriv_mul_eq {f : ℝ → ℝ} {h : ℝ}
    (hf : DifferentiableAt ℝ f h) (hfh : f h ≠ 0) :
    deriv (fun t ↦ Real.log (f t)) h * f h = deriv f h := by
  rw [(hf.hasDerivAt.log hfh).deriv, div_mul_cancel₀ _ hfh]

private lemma log_iteratedDeriv_two_mul_eq {f : ℝ → ℝ} {h : ℝ}
    (hf : ContDiffAt ℝ 2 f h) (hfh : f h ≠ 0) :
    iteratedDeriv 2 (fun t ↦ Real.log (f t)) h * f h =
      iteratedDeriv 2 f h - (deriv (fun t ↦ Real.log (f t)) h) ^ 2 * f h := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := 2) (by norm_num) (by simp)
  obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hU_nhds
  have hne_nhds : ∀ᶠ t in 𝓝 h, f t ≠ 0 := hf.continuousAt.eventually_ne hfh
  have hV_nhds' : V ∈ 𝓝 h := hV_open.mem_nhds hV_mem
  have hev : deriv (fun t ↦ Real.log (f t)) =ᶠ[𝓝 h] fun t ↦ deriv f t / f t := by
    filter_upwards [hV_nhds', hne_nhds] with t htV hft
    exact (((hU_cd.mono hV_sub).differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds hV_open htV) |>.hasDerivAt.log hft).deriv
  have h_deriv_eq : iteratedDeriv 2 (fun t ↦ Real.log (f t)) h =
      deriv (fun t ↦ deriv f t / f t) h := by
    rw [congrFun iteratedDeriv_succ h, iteratedDeriv_one]
    exact hev.deriv_eq
  have hf1 : DifferentiableAt ℝ f h := hf.differentiableAt (by norm_num)
  have hf2 : DifferentiableAt ℝ (deriv f) h :=
    (((hU_cd.mono hV_sub).deriv_of_isOpen hV_open (m := (1 : ℕ∞))
      (by norm_num)).differentiableOn (by norm_num)).differentiableAt hV_nhds'
  have hquot : HasDerivAt (fun t ↦ deriv f t / f t)
      ((iteratedDeriv 2 f h * f h - deriv f h * deriv f h) / f h ^ 2) h := by
    rw [congrFun iteratedDeriv_succ h, iteratedDeriv_one]
    exact hf2.hasDerivAt.div hf1.hasDerivAt hfh
  rw [h_deriv_eq, hquot.deriv, (hf1.hasDerivAt.log hfh).deriv]
  field_simp [hfh]

/-- Pointwise derivative `y ↦ deriv (f · y) h` at a point `h` of an open set `s` is measurable
whenever `f t` is measurable for every `t ∈ s`. -/
lemma measurable_deriv_of_measurable_loc {Y : Type*} [MeasurableSpace Y]
    {f : ℝ → Y → ℝ} {s : Set ℝ} {h : ℝ} (hs : IsOpen s) (hh : h ∈ s)
    (hf_meas : ∀ t ∈ s, Measurable (f t))
    (hf_diff : ∀ y, DifferentiableAt ℝ (fun t ↦ f t y) h) :
    Measurable (fun y ↦ deriv (fun t ↦ f t y) h) := by
  have h_shift : Tendsto (fun k : ℕ ↦ h + ((k : ℝ) + 1)⁻¹) atTop (𝓝 h) := by
    have h_nat : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [add_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := h)).add (tendsto_inv_atTop_zero.comp h_nat)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (h_shift.eventually (hs.mem_nhds hh))
  let g : ℕ → Y → ℝ := fun k y ↦
    (((k + K₀ : ℕ) : ℝ) + 1) * (f (h + (((k + K₀ : ℕ) : ℝ) + 1)⁻¹) y - f h y)
  refine measurable_of_tendsto_metrizable (f := g) (g := fun y ↦ deriv (fun t ↦ f t y) h)
    (fun k ↦ ((hf_meas _ (hK₀ (k + K₀) (Nat.le_add_left K₀ k))).sub (hf_meas h hh)).const_mul _)
    (tendsto_pi_nhds.mpr fun y ↦ ?_)
  have h_lim : Tendsto (fun k : ℕ ↦ (((k + K₀ : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h_nat : Tendsto (fun k : ℕ ↦ (((k + K₀ : ℕ) : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K₀)).atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp h_nat
  have h_inv : Tendsto (fun k : ℕ ↦ (((k + K₀ : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h_lim, Eventually.of_forall fun k ↦ inv_ne_zero (by positivity)⟩
  refine ((hasDerivAt_deriv_iff.mpr (hf_diff y)).tendsto_slope_zero.comp h_inv).congr fun k ↦ ?_
  simp only [Function.comp_apply, g, smul_eq_mul, inv_inv]

private lemma measurable_iteratedDeriv_of_contDiffOn {Y : Type*} [MeasurableSpace Y]
    {s : Set ℝ} (hs : IsOpen s) :
    ∀ (k : ℕ) {n : ℕ}, k ≤ n → ∀ {f : ℝ → Y → ℝ},
      (∀ t ∈ s, Measurable (f t)) → (∀ y, ContDiffOn ℝ n (fun t ↦ f t y) s) →
      ∀ t ∈ s, Measurable (fun y ↦ iteratedDeriv k (fun u ↦ f u y) t)
  | 0, _, _, _, hf_meas, _, t, ht => by
      simpa only [iteratedDeriv_zero] using hf_meas t ht
  | k + 1, n, hk, f, hf_meas, hf_cd, t, ht => by
      let f' : ℝ → Y → ℝ := fun u y ↦ deriv (fun v ↦ f v y) u
      have h1n : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
        exact_mod_cast (Nat.one_le_of_lt (Nat.zero_lt_succ k) |>.trans hk)
      have hf'_diff : ∀ y, ∀ u ∈ s, DifferentiableAt ℝ (fun v ↦ f v y) u := fun y u hu ↦
        (((hf_cd y).of_le h1n).differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hu)
      have hf'_meas : ∀ u ∈ s, Measurable (f' u) := fun u hu ↦
        measurable_deriv_of_measurable_loc hs hu hf_meas fun y ↦ hf'_diff y u hu
      have hf'_cd : ∀ y, ContDiffOn ℝ k (fun u ↦ f' u y) s := fun y ↦
        (hf_cd y).deriv_of_isOpen hs (m := (k : ℕ∞)) (by exact_mod_cast hk)
      have heq : (fun y ↦ iteratedDeriv (k + 1) (fun u ↦ f u y) t) =
          fun y ↦ iteratedDeriv k (fun u ↦ f' u y) t :=
        funext fun y ↦ congrFun iteratedDeriv_succ' t
      rw [heq]
      exact measurable_iteratedDeriv_of_contDiffOn hs k le_rfl hf'_meas hf'_cd t ht

/-- Measurability of the score function `y ↦ ∂_h log p(h, y)` on an open parameter neighborhood. -/
lemma measurable_log_deriv_loc {Y : Type*} [MeasurableSpace Y] {s : Set ℝ} {h : ℝ}
    (hs : IsOpen s) (hh : h ∈ s) (p : ℝ → Y → ℝ)
    (hp_meas : ∀ t ∈ s, Measurable (p t))
    (hp_diff : ∀ y, DifferentiableAt ℝ (fun t ↦ p t y) h) (hp_ne : ∀ y, p h y ≠ 0) :
    Measurable (fun y ↦ deriv (fun t ↦ Real.log (p t y)) h) := by
  have heq : (fun y ↦ deriv (fun t ↦ Real.log (p t y)) h) =
      fun y ↦ deriv (fun t ↦ p t y) h / p h y :=
    funext fun y ↦ ((hp_diff y).hasDerivAt.log (hp_ne y)).deriv
  rw [heq]
  exact (measurable_deriv_of_measurable_loc hs hh hp_meas hp_diff).div (hp_meas h hh)

/-- Measurability of `y ↦ ∂_h^2 log p(h, y)` on an open parameter neighborhood. -/
lemma measurable_log_secondDeriv_loc {Y : Type*} [MeasurableSpace Y] {s : Set ℝ} {h : ℝ}
    (hs : IsOpen s) (hh : h ∈ s) (p : ℝ → Y → ℝ)
    (hp_meas : ∀ t ∈ s, Measurable (p t))
    (hp_cd : ∀ y, ContDiffOn ℝ 2 (fun t ↦ p t y) s) (hp_ne : ∀ y, p h y ≠ 0) :
    Measurable (fun y ↦ iteratedDeriv 2 (fun t ↦ Real.log (p t y)) h) := by
  have hp_cd_at : ∀ y, ContDiffAt ℝ 2 (fun t ↦ p t y) h :=
    fun y ↦ (hp_cd y).contDiffAt (hs.mem_nhds hh)
  have hp_diff : ∀ y, DifferentiableAt ℝ (fun t ↦ p t y) h :=
    fun y ↦ (hp_cd_at y).differentiableAt (by norm_num)
  have heq : (fun y ↦ iteratedDeriv 2 (fun t ↦ Real.log (p t y)) h) =
      fun y ↦ iteratedDeriv 2 (fun t ↦ p t y) h / p h y -
        (deriv (fun t ↦ Real.log (p t y)) h) ^ 2 := by
    ext y
    have hmul := log_iteratedDeriv_two_mul_eq (hp_cd_at y) (hp_ne y)
    field_simp [hp_ne y]; linarith
  rw [heq]
  exact ((measurable_iteratedDeriv_of_contDiffOn hs 2 le_rfl hp_meas hp_cd h hh).div
    (hp_meas h hh)).sub ((measurable_log_deriv_loc hs hh p hp_meas hp_diff hp_ne).pow_const 2)

/-- Integrability of `f * q` from integrability of `q` and `f^2 * q` for nonnegative `q`. -/
lemma integrable_mul_of_sq_mul {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f q : Y → ℝ} (hf_meas : Measurable f) (hq_meas : Measurable q)
    (hq_nn : ∀ y, 0 ≤ q y) (hq_int : Integrable q ν)
    (hf2q : Integrable (fun y ↦ f y ^ 2 * q y) ν) :
    Integrable (fun y ↦ f y * q y) ν := by
  refine (hq_int.add hf2q).mono' (hf_meas.mul hq_meas).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  have h1 : |f y| ≤ 1 + f y ^ 2 := by nlinarith [sq_nonneg (|f y| - 1), sq_abs (f y)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn y)]
  dsimp only [Pi.add_apply]; nlinarith [hq_nn y]

private lemma integrable_density_of_int_one {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → ℝ} (hf : ∫ y, f y ∂ν = 1) : Integrable f ν :=
  Integrable.of_integral_ne_zero (by rw [hf]; exact one_ne_zero)

/-- **Dominated first-derivative integral identity (`\label{S3_Appendix}`, conditions R1–R2)**:
if `p t` integrates to `1` for every `t` in an open interval `(hTrue - r₀, hTrue + r₀)` and
`|∂_h p(t, y)| ≤ fDom y` with `fDom` integrable, then `∂_h p(h, ·)` is integrable and integrates
to `0` for every `h ∈ (hTrue - r₀, hTrue + r₀)`. -/
theorem integral_deriv_eq_zero_of_dominated {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (p : ℝ → Y → ℝ) {hTrue r₀ : ℝ} {fDom : Y → ℝ}
    (hp_meas : ∀ t ∈ Ioo (hTrue - r₀) (hTrue + r₀), Measurable (p t))
    (hp_diff : ∀ y, ∀ t ∈ Ioo (hTrue - r₀) (hTrue + r₀), DifferentiableAt ℝ (fun s ↦ p s y) t)
    (hp_int_one : ∀ t ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∫ y, p t y ∂ν = 1)
    (hfDom_int : Integrable fDom ν)
    (hfDom_bound : ∀ t ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |deriv (fun s ↦ p s y) t| ≤ fDom y) :
    ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀),
      Integrable (fun y ↦ deriv (fun s ↦ p s y) h) ν ∧
        ∫ y, deriv (fun s ↦ p s y) h ∂ν = 0 := by
  intro h hh
  let s := Ioo (hTrue - r₀) (hTrue + r₀)
  have hs_nhds : s ∈ 𝓝 h := isOpen_Ioo.mem_nhds hh
  have hF_meas : ∀ᶠ x in 𝓝 h, AEStronglyMeasurable (p x) ν :=
    Filter.mem_of_superset hs_nhds fun x hx ↦ (hp_meas x hx).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun y ↦ deriv (fun u ↦ p u y) h) ν :=
    (measurable_deriv_of_measurable_loc isOpen_Ioo hh hp_meas
      (fun y ↦ hp_diff y h hh)).aestronglyMeasurable
  obtain ⟨hint, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas
    (integrable_density_of_int_one (hp_int_one h hh)) hF'_meas
    (Eventually.of_forall fun y x hx ↦ by
      simpa only [Real.norm_eq_abs] using hfDom_bound x hx y)
    hfDom_int (Eventually.of_forall fun y x hx ↦ (hp_diff y x hx).hasDerivAt)
  have hconst : (fun x ↦ ∫ y, p x y ∂ν) =ᶠ[𝓝 h] fun _ ↦ (1 : ℝ) :=
    Filter.mem_of_superset hs_nhds fun x hx ↦ hp_int_one x hx
  exact ⟨hint, hderiv.unique ((hasDerivAt_const h (1 : ℝ)).congr_of_eventuallyEq hconst)⟩

/-- **Dominated second-derivative integral identity (`\label{S3_Appendix}`, conditions R1–R2)**:
if `p` is $C^2$ in `h` on `(hTrue - r₀, hTrue + r₀)`, integrates to `1`, and has first and second
parameter derivatives dominated by integrable envelopes `fDom` and `gDom`, then
`∂_h^2 p(h, ·)` is integrable and integrates to `0` for every `h ∈ (hTrue - r₀, hTrue + r₀)`. -/
theorem integral_secondDeriv_eq_zero_of_dominated {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (p : ℝ → Y → ℝ) {hTrue r₀ : ℝ} {fDom gDom : Y → ℝ}
    (hp_meas : ∀ t ∈ Ioo (hTrue - r₀) (hTrue + r₀), Measurable (p t))
    (hp_cd : ∀ y, ContDiffOn ℝ 2 (fun s ↦ p s y) (Ioo (hTrue - r₀) (hTrue + r₀)))
    (hp_int_one : ∀ t ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∫ y, p t y ∂ν = 1)
    (hfDom_int : Integrable fDom ν) (hgDom_int : Integrable gDom ν)
    (hfDom_bound : ∀ t ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |deriv (fun s ↦ p s y) t| ≤ fDom y)
    (hgDom_bound : ∀ t ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |iteratedDeriv 2 (fun s ↦ p s y) t| ≤ gDom y) :
    ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀),
      Integrable (fun y ↦ iteratedDeriv 2 (fun s ↦ p s y) h) ν ∧
        ∫ y, iteratedDeriv 2 (fun s ↦ p s y) h ∂ν = 0 := by
  let s := Ioo (hTrue - r₀) (hTrue + r₀)
  have hp_diff : ∀ y, ∀ t ∈ s, DifferentiableAt ℝ (fun u ↦ p u y) t :=
    fun y t ht ↦ ((hp_cd y).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
  have h_first := integral_deriv_eq_zero_of_dominated p hp_meas hp_diff hp_int_one
    hfDom_int hfDom_bound
  intro h hh
  have hs_nhds : s ∈ 𝓝 h := isOpen_Ioo.mem_nhds hh
  let F₁ : ℝ → Y → ℝ := fun x y ↦ deriv (fun u ↦ p u y) x
  let F₂ : ℝ → Y → ℝ := fun x y ↦ iteratedDeriv 2 (fun u ↦ p u y) x
  have hF₁_meas : ∀ᶠ x in 𝓝 h, AEStronglyMeasurable (F₁ x) ν :=
    Filter.mem_of_superset hs_nhds fun x hx ↦ (measurable_deriv_of_measurable_loc isOpen_Ioo hx
      hp_meas (fun y ↦ hp_diff y x hx)).aestronglyMeasurable
  have hF₂_meas : AEStronglyMeasurable (F₂ h) ν :=
    (measurable_iteratedDeriv_of_contDiffOn isOpen_Ioo 2 le_rfl hp_meas hp_cd
      h hh).aestronglyMeasurable
  have h_diff₂ : ∀ y, ∀ x ∈ s, HasDerivAt (F₁ · y) (F₂ x y) x := fun y x hx ↦ by
    have hd : DifferentiableAt ℝ (deriv (fun u ↦ p u y)) x :=
      (((hp_cd y).deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞)) (by norm_num)).differentiableOn
        (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)
    have heq : F₂ x y = deriv (deriv (fun u ↦ p u y)) x := by
      dsimp only [F₂]
      rw [congrFun iteratedDeriv_succ x, iteratedDeriv_one]
    rw [heq]
    exact hd.hasDerivAt
  obtain ⟨hint, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF₁_meas
    (h_first h hh).1 hF₂_meas
    (Eventually.of_forall fun y x hx ↦ by
      simpa only [F₂, Real.norm_eq_abs] using hgDom_bound x hx y)
    hgDom_int (Eventually.of_forall fun y x hx ↦ h_diff₂ y x hx)
  have hconst : (fun x ↦ ∫ y, F₁ x y ∂ν) =ᶠ[𝓝 h] fun _ ↦ (0 : ℝ) :=
    Filter.mem_of_superset hs_nhds fun x hx ↦ (h_first x hx).2
  exact ⟨hint, hderiv.unique ((hasDerivAt_const h (0 : ℝ)).congr_of_eventuallyEq hconst)⟩

/-- Helper combining the `2 * √(A + B) * d` Hellinger-$L^2$ bound with `A, B ≤ K` and `d ≤ 2ε`. -/
lemma hellinger_transfer_ring {I A B K d ε : ℝ}
    (hA : 0 ≤ A) (hK_A : A ≤ K) (hK_B : B ≤ K)
    (hd_nn : 0 ≤ d) (hd_le : d ≤ 2 * ε) (hI : |I| ≤ 2 * √(A + B) * d) :
    |I| ≤ 4 * √(2 * K) * ε := by
  have hK_nn : 0 ≤ K := hA.trans hK_A
  have hε_nn : 0 ≤ ε := by linarith
  have hsqrt_le : √(A + B) ≤ √(2 * K) := Real.sqrt_le_sqrt (by linarith)
  calc |I| ≤ 2 * √(A + B) * d := hI
    _ ≤ 2 * √(2 * K) * (2 * ε) := by gcongr
    _ = 4 * √(2 * K) * ε := by ring

/-- **First-order Bartlett identity**: for a differentiable positive density family
$p : \mathbb{R} \to Y \to \mathbb{R}$ with respect to $\nu$, if
$\int \partial_h p(h, y)\,d\nu(y) = 0$ and $p(h, y) \ne 0$, then
$\int \partial_h \log p(h, y) \cdot p(h, y)\,d\nu(y) = 0$. -/
theorem integral_score_mul_density_eq_zero {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (p : ℝ → Y → ℝ) (h : ℝ)
    (hp_diff : ∀ y, DifferentiableAt ℝ (fun t ↦ p t y) h)
    (hp_ne : ∀ y, p h y ≠ 0)
    (hp_deriv_int : ∫ y, deriv (fun t ↦ p t y) h ∂ν = 0) :
    ∫ y, deriv (fun t ↦ Real.log (p t y)) h * p h y ∂ν = 0 := by
  rw [funext fun y ↦ log_deriv_mul_eq (hp_diff y) (hp_ne y), hp_deriv_int]

/-- **Second-order Bartlett / Fisher information identity (`\label{identical equation}`)**:
for a twice-differentiable positive density family $p : \mathbb{R} \to Y \to \mathbb{R}$ with
respect to $\nu$, if $\int \partial_h^2 p(h, y)\,d\nu(y) = 0$, then
$\int \partial_h^2 \log p(h, y) \cdot p(h, y)\,d\nu(y) =
-\int (\partial_h \log p(h, y))^2 p(h, y)\,d\nu(y)$. -/
theorem integral_secondDeriv_log_mul_density_eq_neg_fisherInfo {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (p : ℝ → Y → ℝ) (h : ℝ)
    (hp_cd : ∀ y, ContDiffAt ℝ 2 (fun t ↦ p t y) h)
    (hp_ne : ∀ y, p h y ≠ 0)
    (hp_d2_int : Integrable (fun y ↦ iteratedDeriv 2 (fun t ↦ p t y) h) ν)
    (hp_d2_zero : ∫ y, iteratedDeriv 2 (fun t ↦ p t y) h ∂ν = 0)
    (hp_score_sq_int : Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p t y)) h) ^ 2 * p h y) ν) :
    ∫ y, iteratedDeriv 2 (fun t ↦ Real.log (p t y)) h * p h y ∂ν =
      -∫ y, (deriv (fun t ↦ Real.log (p t y)) h) ^ 2 * p h y ∂ν := by
  rw [funext fun y ↦ log_iteratedDeriv_two_mul_eq (hp_cd y) (hp_ne y),
    integral_sub hp_d2_int hp_score_sq_int, hp_d2_zero, zero_sub]

/-- **First-order Hellinger score transfer bound**: if $p(\tilde{h}, \cdot)$ satisfies the
first-order Bartlett identity, both $p(\tilde{h}, \cdot)$ and $q_{\mathrm{true}}$ have Fisher
information bounded by $K$, and $d_{\mathrm{H}}(p(\tilde{h}, \cdot), q_{\mathrm{true}}) \le
2\varepsilon$, then
$\left|\int \partial_h \log p(\tilde{h}, y)\,q_{\mathrm{true}}(y)\,d\nu(y)\right| \le
4\sqrt{2K}\,\varepsilon$. -/
theorem abs_integral_score_mul_true_density_le {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (p : ℝ → Y → ℝ) (qTrue : Y → ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hTrue : ℝ) (hhTrue : hTrue ∈ s) (K ε : ℝ)
    (hp_meas : ∀ t ∈ s, Measurable (p t)) (hq_meas : Measurable qTrue)
    (hp_nn : ∀ y, 0 ≤ p hTrue y) (hq_nn : ∀ y, 0 ≤ qTrue y)
    (hp_int : Integrable (p hTrue) ν) (hq_int : Integrable qTrue ν)
    (hp_diff : ∀ y, DifferentiableAt ℝ (fun t ↦ p t y) hTrue)
    (hp_ne : ∀ y, p hTrue y ≠ 0)
    (hp_deriv_zero : ∫ y, deriv (fun t ↦ p t y) hTrue ∂ν = 0)
    (hp_sq_int : Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p t y)) hTrue) ^ 2 * p hTrue y) ν)
    (hq_sq_int : Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p t y)) hTrue) ^ 2 * qTrue y) ν)
    (hp_sq_le : ∫ y, (deriv (fun t ↦ Real.log (p t y)) hTrue) ^ 2 * p hTrue y ∂ν ≤ K)
    (hq_sq_le : ∫ y, (deriv (fun t ↦ Real.log (p t y)) hTrue) ^ 2 * qTrue y ∂ν ≤ K)
    (hHell : densityHellingerDist ν (p hTrue) qTrue ≤ 2 * ε) :
    |∫ y, deriv (fun t ↦ Real.log (p t y)) hTrue * qTrue y ∂ν| ≤
      4 * √(2 * K) * ε := by
  let f : Y → ℝ := fun y ↦ deriv (fun t ↦ Real.log (p t y)) hTrue
  have hf_meas : Measurable f := measurable_log_deriv_loc hs hhTrue p hp_meas hp_diff hp_ne
  have hfp_int := integrable_mul_of_sq_mul hf_meas (hp_meas hTrue hhTrue) hp_nn hp_int hp_sq_int
  have hfq_int := integrable_mul_of_sq_mul hf_meas hq_meas hq_nn hq_int hq_sq_int
  have h_sub_eq : ∫ y, f y * (p hTrue y - qTrue y) ∂ν = -∫ y, f y * qTrue y ∂ν := by
    rw [show (fun y ↦ f y * (p hTrue y - qTrue y)) = fun y ↦ f y * p hTrue y - f y * qTrue y from
        funext fun y ↦ by ring,
      integral_sub hfp_int hfq_int,
      integral_score_mul_density_eq_zero p hTrue hp_diff hp_ne hp_deriv_zero, zero_sub]
  have hbound := abs_integral_mul_sub_le_two_mul_hellingerDist
    (hp_meas hTrue hhTrue) hq_meas hp_nn hq_nn hp_int hq_int hf_meas hp_sq_int hq_sq_int
  rw [h_sub_eq, abs_neg] at hbound
  exact hellinger_transfer_ring
    (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hp_nn y)) hp_sq_le hq_sq_le
    (densityHellingerDist_nonneg ν (p hTrue) qTrue) hHell hbound

/-- **Second-order Hellinger score transfer bound**: if $p(\tilde{h}, \cdot)$ satisfies the
second-order Bartlett identity, the $L^2$ norm of $\partial_h^2 \log p(\tilde{h}, \cdot)$ is
bounded by $K_2$ under both $p(\tilde{h}, \cdot)$ and $q_{\mathrm{true}}$, and
$d_{\mathrm{H}}(p(\tilde{h}, \cdot), q_{\mathrm{true}}) \le 2\varepsilon$, then
$\left|\int \partial_h^2 \log p(\tilde{h}, y)\,q_{\mathrm{true}}(y)\,d\nu(y) +
\int (\partial_h \log p(\tilde{h}, y))^2 p(\tilde{h}, y)\,d\nu(y)\right| \le
4\sqrt{2K_2}\,\varepsilon$. -/
theorem abs_integral_secondDeriv_log_add_fisherInfo_le {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (p : ℝ → Y → ℝ) (qTrue : Y → ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hTrue : ℝ) (hhTrue : hTrue ∈ s) (K₂ ε : ℝ)
    (hp_meas : ∀ t ∈ s, Measurable (p t)) (hq_meas : Measurable qTrue)
    (hp_nn : ∀ y, 0 ≤ p hTrue y) (hq_nn : ∀ y, 0 ≤ qTrue y)
    (hp_int : Integrable (p hTrue) ν) (hq_int : Integrable qTrue ν)
    (hp_cd : ∀ y, ContDiffOn ℝ 2 (fun t ↦ p t y) s)
    (hp_ne : ∀ y, p hTrue y ≠ 0)
    (hp_d2_int : Integrable (fun y ↦ iteratedDeriv 2 (fun t ↦ p t y) hTrue) ν)
    (hp_d2_zero : ∫ y, iteratedDeriv 2 (fun t ↦ p t y) hTrue ∂ν = 0)
    (hp_score_sq_int : Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p t y)) hTrue) ^ 2 * p hTrue y) ν)
    (hp_d2log_sq_int : Integrable
      (fun y ↦ (iteratedDeriv 2 (fun t ↦ Real.log (p t y)) hTrue) ^ 2 * p hTrue y) ν)
    (hq_d2log_sq_int : Integrable
      (fun y ↦ (iteratedDeriv 2 (fun t ↦ Real.log (p t y)) hTrue) ^ 2 * qTrue y) ν)
    (hp_d2log_sq_le : ∫ y,
      (iteratedDeriv 2 (fun t ↦ Real.log (p t y)) hTrue) ^ 2 * p hTrue y ∂ν ≤ K₂)
    (hq_d2log_sq_le : ∫ y,
      (iteratedDeriv 2 (fun t ↦ Real.log (p t y)) hTrue) ^ 2 * qTrue y ∂ν ≤ K₂)
    (hHell : densityHellingerDist ν (p hTrue) qTrue ≤ 2 * ε) :
    |∫ y, iteratedDeriv 2 (fun t ↦ Real.log (p t y)) hTrue * qTrue y ∂ν +
      ∫ y, (deriv (fun t ↦ Real.log (p t y)) hTrue) ^ 2 * p hTrue y ∂ν| ≤
      4 * √(2 * K₂) * ε := by
  let g : Y → ℝ := fun y ↦ iteratedDeriv 2 (fun t ↦ Real.log (p t y)) hTrue
  have hg_meas : Measurable g := measurable_log_secondDeriv_loc hs hhTrue p hp_meas hp_cd hp_ne
  have hgp_int :=
    integrable_mul_of_sq_mul hg_meas (hp_meas hTrue hhTrue) hp_nn hp_int hp_d2log_sq_int
  have hgq_int := integrable_mul_of_sq_mul hg_meas hq_meas hq_nn hq_int hq_d2log_sq_int
  have h_bartlett := integral_secondDeriv_log_mul_density_eq_neg_fisherInfo p hTrue
    (fun y ↦ (hp_cd y).contDiffAt (hs.mem_nhds hhTrue)) hp_ne hp_d2_int hp_d2_zero hp_score_sq_int
  have h_sub_eq : ∫ y, g y * (qTrue y - p hTrue y) ∂ν =
      ∫ y, g y * qTrue y ∂ν +
        ∫ y, (deriv (fun t ↦ Real.log (p t y)) hTrue) ^ 2 * p hTrue y ∂ν := by
    rw [show (fun y ↦ g y * (qTrue y - p hTrue y)) = fun y ↦ g y * qTrue y - g y * p hTrue y from
        funext fun y ↦ by ring,
      integral_sub hgq_int hgp_int, h_bartlett, sub_neg_eq_add]
  have hbound := abs_integral_mul_sub_le_two_mul_hellingerDist
    hq_meas (hp_meas hTrue hhTrue) hq_nn hp_nn hq_int hp_int hg_meas hq_d2log_sq_int hp_d2log_sq_int
  rw [h_sub_eq, densityHellingerDist_comm] at hbound
  exact hellinger_transfer_ring
    (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hq_nn y)) hq_d2log_sq_le hp_d2log_sq_le
    (densityHellingerDist_nonneg ν (p hTrue) qTrue) hHell hbound

end BartlettAndHellinger

/-! ### Section 2: Sample-Average Convergence in Probability and Taylor Remainder -/

section SampleAveragesAndTaylor

private lemma tendsto_measureReal_abs_avg_ge_filter
    {Ω : ℕ → ℕ → Type*} [∀ n m, MeasurableSpace (Ω n m)]
    {P : (n m : ℕ) → Measure (Ω n m)} [∀ n m, IsProbabilityMeasure (P n m)]
    {mIdx : ℕ → ℕ → ℕ} (hmIdx : Tendsto (fun nm : ℕ × ℕ ↦ mIdx nm.1 nm.2) (atTop ×ˢ atTop) atTop)
    {Z : (n m : ℕ) → Fin n → Ω n m → ℝ} {ε : ℕ → ℝ} {K C : ℝ}
    (hZ_indep : ∀ n m, iIndepFun (Z n m) (P n m))
    (hZ_lp : ∀ n m i, MemLp (Z n m i) 2 (P n m))
    (hZ_var : ∀ n m i, Var[Z n m i; P n m] ≤ K)
    (hZ_mean : ∀ n m i, |∫ ω, Z n m i ω ∂(P n m)| ≤ C * ε (mIdx n m))
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ {η : ℝ}, 0 < η →
      Tendsto (fun nm : ℕ × ℕ ↦
        (P nm.1 nm.2).real {ω | η ≤ |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1, Z nm.1 nm.2 i ω|})
        (atTop ×ˢ atTop) (𝓝 0) := by
  intro η hη
  have hK_nn : 0 ≤ K :=
    (variance_nonneg (Z 1 0 ⟨0, Nat.one_pos⟩) (P 1 0)).trans (hZ_var 1 0 ⟨0, Nat.one_pos⟩)
  have hCε_tendsto : Tendsto (fun m ↦ C * ε m) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε.const_mul C
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hCε_tendsto (η / 2) (half_pos hη)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 * K / (η ^ 2 * δ))
  filter_upwards [tendsto_fst.eventually_ge_atTop (max 1 N₁),
    hmIdx.eventually_ge_atTop M₀] with ⟨n, m⟩ hn hm
  dsimp only at hn hm
  have hn1 : 1 ≤ n := (le_max_left 1 N₁).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hM_le : C * ε (mIdx n m) ≤ η / 2 := by
    have hd := hM₀ (mIdx n m) hm
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  let S : Ω n m → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z n m i ω
  let μ : ℝ := ∫ ω, S ω ∂(P n m)
  have hZ_int : ∀ i : Fin n, Integrable (Z n m i) (P n m) :=
    fun i ↦ (hZ_lp n m i).integrable one_le_two
  have hS_lp : MemLp S 2 (P n m) := by
    simpa only [S, Finset.sum_apply] using
      (memLp_finsetSum' Finset.univ fun i _ ↦ hZ_lp n m i).const_mul (n : ℝ)⁻¹
  have hμ_abs : |μ| ≤ C * ε (mIdx n m) := by
    have hμ_eq : μ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, Z n m i ω ∂(P n m) := by
      dsimp [μ, S]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hZ_int i]
    rw [hμ_eq, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    calc
      (n : ℝ)⁻¹ * |∑ i : Fin n, ∫ ω, Z n m i ω ∂(P n m)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |∫ ω, Z n m i ω ∂(P n m)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, C * ε (mIdx n m) := by
            gcongr with i _; exact hZ_mean n m i
      _ = C * ε (mIdx n m) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
  have h_sub_set : {ω | η ≤ |S ω|} ⊆ {ω | η / 2 ≤ |S ω - μ|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith [abs_sub_abs_le_abs_sub (S ω) μ]
  have h_var_le : Var[S; P n m] ≤ K / n := by
    have hS_fn : S = (n : ℝ)⁻¹ • ∑ i : Fin n, Z n m i := by
      ext ω; simp [S, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hS_fn, variance_smul, IndepFun.variance_sum (fun i _ ↦ hZ_lp n m i)
      (fun i _ j _ hij ↦ (hZ_indep n m).indepFun hij)]
    calc
      ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, Var[Z n m i; P n m]
        ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _i : Fin n, K := by gcongr with i _; exact hZ_var n m i
      _ = K / n := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
  have hcheb : (P n m).real {ω | η / 2 ≤ |S ω - μ|} ≤ Var[S; P n m] / (η / 2) ^ 2 := by
    have hη2 : 0 < (η / 2) ^ 2 := by positivity
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (meas_ge_le_variance_div_sq hS_lp (half_pos hη))
    rwa [← Measure.real_def,
      ENNReal.toReal_ofReal (div_nonneg (variance_nonneg S (P n m)) hη2.le)] at h2
  have hbound : (P n m).real {ω | η ≤ |S ω|} ≤ 4 * K / (η ^ 2 * n) := by
    calc
      (P n m).real {ω | η ≤ |S ω|}
        ≤ (P n m).real {ω | η / 2 ≤ |S ω - μ|} := measureReal_mono h_sub_set
      _ ≤ Var[S; P n m] / (η / 2) ^ 2 := hcheb
      _ ≤ (K / n) / (η / 2) ^ 2 := by gcongr
      _ = 4 * K / (η ^ 2 * n) := by ring
  have h_lt_δ : 4 * K / (η ^ 2 * n) < δ := by
    have hN₁_lt : 4 * K / (η ^ 2 * δ) < n :=
      hN₁.trans_le (Nat.cast_le.mpr ((le_max_right 1 N₁).trans hn))
    rw [div_lt_iff₀ (by positivity)] at hN₁_lt ⊢
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hbound.trans_lt h_lt_δ

/-- **Sample-average convergence in probability**: for independent random variables
$Z_{n,m,i}$ on probability spaces $(\Omega_{n,m}, P_{n,m})$ with uniformly bounded variances
$\mathrm{Var}(Z_{n,m,i}) \le K$ and vanishing bias $|\mathbb{E}[Z_{n,m,i}]| \le C \varepsilon_m$
where $\varepsilon_m \to 0$, the empirical average $n^{-1} \sum_{i=0}^{n-1} Z_{n,m,i}$ converges
to $0$ in probability as $(n, m) \to \infty \times \infty$. -/
theorem tendsto_measureReal_abs_avg_ge_of_moment_bound
    {Ω : ℕ → ℕ → Type*} [∀ n m, MeasurableSpace (Ω n m)]
    {P : (n m : ℕ) → Measure (Ω n m)} [∀ n m, IsProbabilityMeasure (P n m)]
    {Z : (n m : ℕ) → Fin n → Ω n m → ℝ} {ε : ℕ → ℝ} {K C : ℝ}
    (hZ_indep : ∀ n m, iIndepFun (Z n m) (P n m))
    (hZ_lp : ∀ n m i, MemLp (Z n m i) 2 (P n m))
    (hZ_var : ∀ n m i, Var[Z n m i; P n m] ≤ K)
    (hZ_mean : ∀ n m i, |∫ ω, Z n m i ω ∂(P n m)| ≤ C * ε m)
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ {η : ℝ}, 0 < η →
      Tendsto (fun nm : ℕ × ℕ ↦
        (P nm.1 nm.2).real {ω | η ≤ |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1, Z nm.1 nm.2 i ω|})
        (atTop ×ˢ atTop) (𝓝 0) :=
  tendsto_measureReal_abs_avg_ge_filter tendsto_snd hZ_indep hZ_lp hZ_var hZ_mean hε

/-- Integrability of `g ∘ Yobs` when `Yobs` has pushforward density `pTrue` with respect to `ν`. -/
lemma integrable_comp_withDensity {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {ν : Measure Y} {Yobs : Ω → Y} {pTrue g : Y → ℝ}
    (hY_meas : Measurable Yobs)
    (hY_law : P.map Yobs = ν.withDensity (fun y ↦ ENNReal.ofReal (pTrue y)))
    (hpTrue_meas : Measurable pTrue) (hpTrue_nn : ∀ y, 0 ≤ pTrue y)
    (hg_meas : Measurable g) (hg_int : Integrable (fun y ↦ g y * pTrue y) ν) :
    Integrable (fun ω ↦ g (Yobs ω)) P := by
  change Integrable (g ∘ Yobs) P
  rw [← integrable_map_measure hg_meas.aestronglyMeasurable hY_meas.aemeasurable, hY_law,
    integrable_withDensity_iff_integrable_smul' hpTrue_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hg_int.congr (Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hpTrue_nn y), mul_comm]

/-- Change-of-variables formula `∫ ω, f (Yobs ω) ∂P = ∫ y, f y * pTrue y ∂ν` under `withDensity`. -/
lemma integral_comp_withDensity {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {ν : Measure Y} {Yobs : Ω → Y} {pTrue f : Y → ℝ}
    (hY_meas : Measurable Yobs)
    (hY_law : P.map Yobs = ν.withDensity (fun y ↦ ENNReal.ofReal (pTrue y)))
    (hpTrue_meas : Measurable pTrue) (hpTrue_nn : ∀ y, 0 ≤ pTrue y)
    (hf_meas : Measurable f) :
    ∫ ω, f (Yobs ω) ∂P = ∫ y, f y * pTrue y ∂ν := by
  rw [← integral_map hY_meas.aemeasurable hf_meas.aestronglyMeasurable, hY_law,
    integral_withDensity_eq_integral_toReal_smul hpTrue_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hpTrue_nn y), mul_comm]

/-- `MemLp _ 2` and second-moment formula for `f ∘ Yobs` under a `withDensity` pushforward law. -/
lemma memLp_two_of_comp_withDensity {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {ν : Measure Y}
    {Yobs : Ω → Y} {pTrue f : Y → ℝ}
    (hY_meas : Measurable Yobs)
    (hY_law : P.map Yobs = ν.withDensity (fun y ↦ ENNReal.ofReal (pTrue y)))
    (hpTrue_meas : Measurable pTrue) (hpTrue_nn : ∀ y, 0 ≤ pTrue y)
    (hf_meas : Measurable f)
    (hf2_int : Integrable (fun y ↦ f y ^ 2 * pTrue y) ν) :
    MemLp (fun ω ↦ f (Yobs ω)) 2 P ∧
      ∫ ω, f (Yobs ω) ^ 2 ∂P = ∫ y, f y ^ 2 * pTrue y ∂ν :=
  ⟨(memLp_two_iff_integrable_sq (hf_meas.comp hY_meas).aestronglyMeasurable).mpr
    (integrable_comp_withDensity hY_meas hY_law hpTrue_meas hpTrue_nn
      (hf_meas.pow_const 2) hf2_int),
   integral_comp_withDensity hY_meas hY_law hpTrue_meas hpTrue_nn (hf_meas.pow_const 2)⟩

/-- Weak law of large numbers in probability for $L^2$ functionals `g m (Yobs n m i ω) - c m`
along `(n, m) ∈ atTop ×ˢ atTop`. -/
theorem tendsto_withDensity_avg_sub_ge
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {Ω : ℕ → ℕ → Type*} [∀ n m, MeasurableSpace (Ω n m)]
    {P : (n m : ℕ) → Measure (Ω n m)} [∀ n m, IsProbabilityMeasure (P n m)]
    (qTrue : ℕ → Y → ℝ) (hq_meas : ∀ m, Measurable (qTrue m)) (hq_nn : ∀ m y, 0 ≤ qTrue m y)
    (Yobs : (n m : ℕ) → Fin n → Ω n m → Y)
    (hY_meas : ∀ n m i, Measurable (Yobs n m i)) (hY_indep : ∀ n m, iIndepFun (Yobs n m) (P n m))
    (hY_law : ∀ n m i, Measure.map (Yobs n m i) (P n m) =
      ν.withDensity (fun y ↦ ENNReal.ofReal (qTrue m y)))
    (g : ℕ → Y → ℝ) (c : ℕ → ℝ) (hg_meas : ∀ m, Measurable (g m))
    (hg2_int : ∀ m, Integrable (fun y ↦ g m y ^ 2 * qTrue m y) ν)
    {ε : ℕ → ℝ} {K C : ℝ}
    (hg2_le : ∀ m, ∫ y, g m y ^ 2 * qTrue m y ∂ν ≤ K)
    (hg_mean : ∀ m, |(∫ y, g m y * qTrue m y ∂ν) - c m| ≤ C * ε m)
    (hε : Tendsto ε atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun nm : ℕ × ℕ ↦ (P nm.1 nm.2).real
      {ω | η ≤ |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1, (g nm.2 (Yobs nm.1 nm.2 i ω) - c nm.2)|})
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hmem : ∀ n m i, MemLp (fun ω ↦ g m (Yobs n m i ω)) 2 (P n m) ∧
      ∫ ω, g m (Yobs n m i ω) ^ 2 ∂(P n m) = ∫ y, g m y ^ 2 * qTrue m y ∂ν := fun n m i ↦
    memLp_two_of_comp_withDensity (hY_meas n m i) (hY_law n m i) (hq_meas m)
      (hq_nn m) (hg_meas m) (hg2_int m)
  refine tendsto_measureReal_abs_avg_ge_of_moment_bound
    (Z := fun n m i ω ↦ g m (Yobs n m i ω) - c m) (K := K) (C := C)
    (fun n m ↦ (hY_indep n m).comp (fun _ y ↦ g m y - c m) (fun _ ↦ (hg_meas m).sub_const _))
    (fun n m i ↦ (hmem n m i).1.sub (memLp_const _)) (fun n m i ↦ ?_) (fun n m i ↦ ?_) hε hη
  · rw [variance_sub_const (hmem n m i).1.aestronglyMeasurable (c m)]
    exact (variance_le_expectation_sq (hmem n m i).1.aestronglyMeasurable).trans
      (by simpa [Pi.pow_apply, (hmem n m i).2] using hg2_le m)
  · rw [integral_sub ((hmem n m i).1.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul,
      integral_comp_withDensity (hY_meas n m i) (hY_law n m i) (hq_meas m)
        (hq_nn m) (hg_meas m)]
    exact hg_mean m

/-- **Truncated-$L^1$ weak law of large numbers under Hellinger convergence**:
for a nonnegative measurable envelope `H : Y → ℝ` requiring *only* first-moment integrability
against `qTrue m` and `pLim` with `∫ H * qTrue m → ∫ H * pLim` and
`densityHellingerDist ν (qTrue m) pLim ≤ ε m → 0`, the empirical average
`n⁻¹ * ∑ i, H (Yobs n m i ω)` converges in probability to `∫ y, H y * pLim y ∂ν` as
`(n, m) → ∞ × ∞`. -/
theorem tendsto_withDensity_nonneg_avg_sub_ge
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {Ω : ℕ → ℕ → Type*} [∀ n m, MeasurableSpace (Ω n m)]
    {P : (n m : ℕ) → Measure (Ω n m)} [∀ n m, IsProbabilityMeasure (P n m)]
    (qTrue : ℕ → Y → ℝ) (pLim : Y → ℝ)
    (hq_meas : ∀ m, Measurable (qTrue m)) (hpLim_meas : Measurable pLim)
    (hq_nn : ∀ m y, 0 ≤ qTrue m y) (hpLim_nn : ∀ y, 0 ≤ pLim y)
    (hq_int_one : ∀ m, ∫ y, qTrue m y ∂ν = 1) (hpLim_int_one : ∫ y, pLim y ∂ν = 1)
    (Yobs : (n m : ℕ) → Fin n → Ω n m → Y)
    (hY_meas : ∀ n m i, Measurable (Yobs n m i)) (hY_indep : ∀ n m, iIndepFun (Yobs n m) (P n m))
    (hY_law : ∀ n m i, Measure.map (Yobs n m i) (P n m) =
      ν.withDensity (fun y ↦ ENNReal.ofReal (qTrue m y)))
    (H : Y → ℝ) (hH_meas : Measurable H) (hH_nn : ∀ y, 0 ≤ H y)
    (hH_int : ∀ m, Integrable (fun y ↦ H y * qTrue m y) ν)
    (hH_lim_int : Integrable (fun y ↦ H y * pLim y) ν)
    (hH_tendsto : Tendsto (fun m ↦ ∫ y, H y * qTrue m y ∂ν) atTop (𝓝 (∫ y, H y * pLim y ∂ν)))
    {ε : ℕ → ℝ} (hHell : ∀ m, densityHellingerDist ν (qTrue m) pLim ≤ ε m)
    (hε : Tendsto ε atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun nm : ℕ × ℕ ↦ (P nm.1 nm.2).real
      {ω | η ≤ |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1, H (Yobs nm.1 nm.2 i ω) -
        ∫ y, H y * pLim y ∂ν|}) (atTop ×ˢ atTop) (𝓝 0) := by
  let μH : ℝ := ∫ y, H y * pLim y ∂ν
  let Htr : ℕ → Y → ℝ := fun k y ↦ min (H y) (k : ℝ)
  let Rtr : ℕ → Y → ℝ := fun k y ↦ H y - min (H y) (k : ℝ)
  have hHtr_meas : ∀ k, Measurable (Htr k) := fun k ↦ hH_meas.min measurable_const
  have hRtr_meas : ∀ k, Measurable (Rtr k) := fun k ↦ hH_meas.sub (hHtr_meas k)
  have hHtr_nn : ∀ k y, 0 ≤ Htr k y := fun k y ↦ le_min (hH_nn y) (Nat.cast_nonneg k)
  have hRtr_nn : ∀ k y, 0 ≤ Rtr k y := fun k y ↦ sub_nonneg.mpr (min_le_left _ _)
  have hHtr_le_k : ∀ k y, Htr k y ≤ (k : ℝ) := fun k y ↦ min_le_right _ _
  have hRtr_lim_zero : Tendsto (fun k : ℕ ↦ ∫ y, Rtr k y * pLim y ∂ν) atTop (𝓝 0) := by
    have h0 : ∫ y : Y, (0 : ℝ) ∂ν = 0 := integral_zero Y ℝ
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ H y * pLim y)
      (fun k ↦ ((hRtr_meas k).mul hpLim_meas).aestronglyMeasurable) hH_lim_int
      (fun k ↦ Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hRtr_nn k y) (hpLim_nn y))]
      exact mul_le_mul_of_nonneg_right (sub_le_self (H y) (hHtr_nn k y)) (hpLim_nn y)
    · obtain ⟨K₁, hK₁⟩ := exists_nat_gt (H y)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K₁, fun k hk ↦ ?_⟩)
      have hmin : min (H y) (k : ℝ) = H y := min_eq_left (hK₁.le.trans (Nat.cast_le.mpr hk))
      simp [Rtr, hmin]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let τ : ℝ := min (η / 6) (η * δ / 12)
  have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
  obtain ⟨k, hk_tail⟩ := (hRtr_lim_zero.eventually (gt_mem_nhds hτ_pos)).exists
  have hq_int : ∀ m, Integrable (qTrue m) ν := fun m ↦ integrable_density_of_int_one (hq_int_one m)
  have hpLim_int : Integrable pLim ν := integrable_density_of_int_one hpLim_int_one
  have hHtr_sq_q : ∀ m, Integrable (fun y ↦ Htr k y ^ 2 * qTrue m y) ν ∧
      ∫ y, Htr k y ^ 2 * qTrue m y ∂ν ≤ (k : ℝ) ^ 2 := fun m ↦ by
    have hpt : ∀ y, Htr k y ^ 2 * qTrue m y ≤ (k : ℝ) ^ 2 * qTrue m y := fun y ↦
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hHtr_nn k y) (hHtr_le_k k y) 2) (hq_nn m y)
    have hint : Integrable (fun y ↦ Htr k y ^ 2 * qTrue m y) ν :=
      ((hq_int m).const_mul ((k : ℝ) ^ 2)).mono'
        (((hHtr_meas k).pow_const 2).mul (hq_meas m)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hq_nn m y))]
          exact hpt y)
    refine ⟨hint, (integral_mono hint ((hq_int m).const_mul _) hpt).trans_eq ?_⟩
    rw [integral_const_mul, hq_int_one m, mul_one]
  have hHtr_sq_lim : Integrable (fun y ↦ Htr k y ^ 2 * pLim y) ν ∧
      ∫ y, Htr k y ^ 2 * pLim y ∂ν ≤ (k : ℝ) ^ 2 := by
    have hpt : ∀ y, Htr k y ^ 2 * pLim y ≤ (k : ℝ) ^ 2 * pLim y := fun y ↦
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hHtr_nn k y) (hHtr_le_k k y) 2) (hpLim_nn y)
    have hint : Integrable (fun y ↦ Htr k y ^ 2 * pLim y) ν :=
      (hpLim_int.const_mul ((k : ℝ) ^ 2)).mono'
        (((hHtr_meas k).pow_const 2).mul hpLim_meas).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hpLim_nn y))]
          exact hpt y)
    refine ⟨hint, (integral_mono hint (hpLim_int.const_mul _) hpt).trans_eq ?_⟩
    rw [integral_const_mul, hpLim_int_one, mul_one]
  have hHtr_int_q : ∀ m, Integrable (fun y ↦ Htr k y * qTrue m y) ν := fun m ↦
    integrable_mul_of_sq_mul (hHtr_meas k) (hq_meas m) (hq_nn m) (hq_int m) (hHtr_sq_q m).1
  have hHtr_int_lim : Integrable (fun y ↦ Htr k y * pLim y) ν :=
    integrable_mul_of_sq_mul (hHtr_meas k) hpLim_meas hpLim_nn hpLim_int hHtr_sq_lim.1
  have hHtr_diff_lim : Tendsto
      (fun m ↦ ∫ y, Htr k y * qTrue m y ∂ν - ∫ y, Htr k y * pLim y ∂ν) atTop (𝓝 0) := by
    have h_up : Tendsto (fun m ↦ 2 * √(2 * (k : ℝ) ^ 2) * ε m) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε.const_mul (2 * √(2 * (k : ℝ) ^ 2))
    refine squeeze_zero_norm (fun m ↦ ?_) h_up
    rw [Real.norm_eq_abs, ← integral_sub (hHtr_int_q m) hHtr_int_lim,
      show (fun y ↦ Htr k y * qTrue m y - Htr k y * pLim y) =
        fun y ↦ Htr k y * (qTrue m y - pLim y) from funext fun y ↦ by ring]
    have hb := abs_integral_mul_sub_le_two_mul_hellingerDist
      (hq_meas m) hpLim_meas (hq_nn m) hpLim_nn (hq_int m) hpLim_int (hHtr_meas k)
      (hHtr_sq_q m).1 hHtr_sq_lim.1
    have hsqrt : √((∫ y, Htr k y ^ 2 * qTrue m y ∂ν) + ∫ y, Htr k y ^ 2 * pLim y ∂ν) ≤
        √(2 * (k : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [(hHtr_sq_q m).2, hHtr_sq_lim.2])
    have hd_nn := densityHellingerDist_nonneg ν (qTrue m) pLim
    have hε_nn : 0 ≤ ε m := hd_nn.trans (hHell m)
    calc |∫ y, Htr k y * (qTrue m y - pLim y) ∂ν|
        ≤ 2 * √((∫ y, Htr k y ^ 2 * qTrue m y ∂ν) + ∫ y, Htr k y ^ 2 * pLim y ∂ν) *
            densityHellingerDist ν (qTrue m) pLim := hb
      _ ≤ 2 * √(2 * (k : ℝ) ^ 2) * ε m := by gcongr; exact hHell m
  have hHtr_tendsto : Tendsto (fun m ↦ ∫ y, Htr k y * qTrue m y ∂ν) atTop
      (𝓝 (∫ y, Htr k y * pLim y ∂ν)) := by
    have h1 := hHtr_diff_lim.add (tendsto_const_nhds (x := ∫ y, Htr k y * pLim y ∂ν))
    rw [zero_add] at h1
    exact h1.congr fun m ↦ sub_add_cancel _ _
  have hRtr_eq_q : ∀ m, ∫ y, Rtr k y * qTrue m y ∂ν =
      ∫ y, H y * qTrue m y ∂ν - ∫ y, Htr k y * qTrue m y ∂ν := fun m ↦ by
    rw [← integral_sub (hH_int m) (hHtr_int_q m)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [Rtr, Htr]; ring)
  have hRtr_eq_lim : ∫ y, Rtr k y * pLim y ∂ν =
      μH - ∫ y, Htr k y * pLim y ∂ν := by
    rw [← integral_sub hH_lim_int hHtr_int_lim]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [Rtr, Htr]; ring)
  have hRtr_tendsto : Tendsto (fun m ↦ ∫ y, Rtr k y * qTrue m y ∂ν) atTop
      (𝓝 (∫ y, Rtr k y * pLim y ∂ν)) := by
    simp_rw [hRtr_eq_q, hRtr_eq_lim]
    exact hH_tendsto.sub hHtr_tendsto
  let μHtr : ℕ → ℝ := fun m ↦ ∫ y, Htr k y * qTrue m y ∂ν
  have hcheb_lim := tendsto_withDensity_avg_sub_ge qTrue hq_meas hq_nn Yobs hY_meas hY_indep
    hY_law (fun _ ↦ Htr k) μHtr (fun _ ↦ hHtr_meas k) (fun m ↦ (hHtr_sq_q m).1)
    (K := (k : ℝ) ^ 2) (C := 0) (fun m ↦ (hHtr_sq_q m).2) (fun m ↦ by simp [μHtr])
    tendsto_const_nhds (by positivity : 0 < η / 3)
  have h_cheb_ev := hcheb_lim.eventually (gt_mem_nhds (half_pos hδ))
  have h_tail_ev : ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop,
      ∫ y, Rtr k y * qTrue nm.2 y ∂ν < τ :=
    (hRtr_tendsto.comp tendsto_snd).eventually (gt_mem_nhds hk_tail)
  have h_diff_ev : ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop,
      |∫ y, Htr k y * qTrue nm.2 y ∂ν - ∫ y, Htr k y * pLim y ∂ν| < η / 6 :=
    (Metric.tendsto_nhds.mp (hHtr_diff_lim.comp tendsto_snd)
      (η / 6) (by positivity)).mono fun nm h ↦ by simpa [Real.dist_eq] using h
  filter_upwards [tendsto_fst.eventually_ge_atTop 1, h_cheb_ev, h_tail_ev, h_diff_ev]
    with ⟨n, m⟩ hn1 hcheb htail hdiff
  dsimp only at hn1 hcheb htail hdiff
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let Atr : Ω n m → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (Htr k (Yobs n m i ω) - μHtr m)
  let Btr : Ω n m → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Rtr k (Yobs n m i ω)
  have hBtr_nn : ∀ ω, 0 ≤ Btr ω := fun ω ↦
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ hRtr_nn k _)
  have hR_comp_int : ∀ i : Fin n, Integrable (fun ω ↦ Rtr k (Yobs n m i ω)) (P n m) := fun i ↦
    integrable_comp_withDensity (hY_meas n m i) (hY_law n m i) (hq_meas m) (hq_nn m)
      (hRtr_meas k) ((hH_int m).sub (hHtr_int_q m) |>.congr
        (Eventually.of_forall fun y ↦ by dsimp [Rtr, Htr]; ring))
  have hBtr_int : Integrable Btr (P n m) := by
    have hsum : Integrable (∑ i : Fin n, fun ω ↦ Rtr k (Yobs n m i ω)) (P n m) :=
      Finset.sum_induction _ (fun f ↦ Integrable f (P n m))
        (fun _ _ ha hb ↦ ha.add hb) (integrable_zero _ _ _) (fun i _ ↦ hR_comp_int i)
    simpa only [Btr, Finset.sum_apply] using hsum.const_mul (n : ℝ)⁻¹
  have hBtr_mean : ∫ ω, Btr ω ∂(P n m) = ∫ y, Rtr k y * qTrue m y ∂ν := by
    dsimp only [Btr]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hR_comp_int i]
    have hi : ∀ i : Fin n, ∫ ω, Rtr k (Yobs n m i ω) ∂(P n m) = ∫ y, Rtr k y * qTrue m y ∂ν :=
      fun i ↦ integral_comp_withDensity (hY_meas n m i) (hY_law n m i) (hq_meas m) (hq_nn m)
        (hRtr_meas k)
    simp_rw [hi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hmarkov : (P n m).real {ω | η / 3 ≤ Btr ω} < δ / 2 := by
    have hm_ineq := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall hBtr_nn) hBtr_int (η / 3)
    rw [hBtr_mean] at hm_ineq
    have hτ_le : τ ≤ η * δ / 12 := min_le_right _ _
    have hlt : (η / 3) * (P n m).real {ω | η / 3 ≤ Btr ω} < η * δ / 12 :=
      hm_ineq.trans_lt (htail.trans_le hτ_le)
    have h4 : (P n m).real {ω | η / 3 ≤ Btr ω} < δ / 4 := by
      have h1 : (η / 3) * (P n m).real {ω | η / 3 ≤ Btr ω} < (η / 3) * (δ / 4) := by linarith
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    linarith
  have hbias_lt : |μHtr m - μH| < η / 3 := by
    have h1 : μHtr m - μH = (μHtr m - ∫ y, Htr k y * pLim y ∂ν) - ∫ y, Rtr k y * pLim y ∂ν := by
      rw [hRtr_eq_lim]; ring
    have hR_nn : 0 ≤ ∫ y, Rtr k y * pLim y ∂ν :=
      integral_nonneg fun y ↦ mul_nonneg (hRtr_nn k y) (hpLim_nn y)
    have hR_lt : ∫ y, Rtr k y * pLim y ∂ν < η / 6 := hk_tail.trans_le (min_le_left _ _)
    rw [h1]
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hdiff).1], by linarith [(abs_lt.mp hdiff).2]⟩
  have hsub : {ω | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, H (Yobs n m i ω) - μH|} ⊆
      {ω | η / 3 ≤ |Atr ω|} ∪ {ω | η / 3 ≤ Btr ω} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω hnot
    rcases hnot with ⟨hA_lt, hB_lt⟩
    have hdecomp : (n : ℝ)⁻¹ * ∑ i : Fin n, H (Yobs n m i ω) - μH =
        Atr ω + Btr ω + (μHtr m - μH) := by
      have hH_add : ∀ i : Fin n, H (Yobs n m i ω) =
          (Htr k (Yobs n m i ω) - μHtr m) + Rtr k (Yobs n m i ω) + μHtr m := fun i ↦ by
        dsimp only [Htr, Rtr]; ring
      simp_rw [hH_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp only [Atr, Btr]
      field_simp [hn_pos.ne']; ring
    rw [hdecomp] at hω
    linarith [abs_add_le (Atr ω + Btr ω) (μHtr m - μH), abs_add_le (Atr ω) (Btr ω),
      abs_of_nonneg (hBtr_nn ω)]
  have hunion := (measureReal_mono (μ := P n m) hsub).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hunion.trans_lt (add_lt_add hcheb hmarkov |>.trans_eq (add_halves δ))

/-- **Second-order Taylor remainder bound for the empirical score (`\label{Taylor expansion}`)**:
if $L$ is $C^3$ on $(a, b)$, $\tilde{h}, \hat{h} \in (a, b)$ with $L'(\hat{h}) = 0$, and
$|L^{(3)}(x)| \le C$ on $(a, b)$, then
$|L'(\tilde{h}) + (\hat{h} - \tilde{h}) L''(\tilde{h})| \le
\frac{1}{2}|\hat{h} - \tilde{h}|^2 C$. -/
theorem abs_taylor_remainder_score_le {L : ℝ → ℝ} {a b hTrue hHat C : ℝ}
    (hL : ContDiffOn ℝ 3 L (Ioo a b))
    (hhTrue : hTrue ∈ Ioo a b) (hhHat : hHat ∈ Ioo a b)
    (hRoot : deriv L hHat = 0)
    (hBound : ∀ x ∈ Ioo a b, |iteratedDeriv 3 L x| ≤ C) :
    |deriv L hTrue + (hHat - hTrue) * iteratedDeriv 2 L hTrue| ≤
      (1 / 2) * |hHat - hTrue| ^ 2 * C := by
  rcases eq_or_ne hTrue hHat with rfl | hne
  · simp [hRoot]
  have hs_sub : uIcc hTrue hHat ⊆ Ioo a b :=
    (convex_Ioo a b).ordConnected.uIcc_subset hhTrue hhHat
  have hL'_cd : ContDiffOn ℝ 2 (deriv L) (Ioo a b) :=
    hL.deriv_of_isOpen isOpen_Ioo (m := (2 : ℕ∞)) (by norm_num)
  obtain ⟨x', hx', hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv hne (hL'_cd.mono hs_sub)
  have htaylor : taylorWithinEval (deriv L) 1 (uIcc hTrue hHat) hTrue hHat =
      deriv L hTrue + (hHat - hTrue) * iteratedDeriv 2 L hTrue := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, smul_eq_mul, Nat.factorial_one, pow_one, one_mul,
      iteratedDerivWithin_one]
    have hd_eq : derivWithin (deriv L) (uIcc hTrue hHat) hTrue = iteratedDeriv 2 L hTrue := by
      rw [congrFun iteratedDeriv_succ hTrue, iteratedDeriv_one]
      exact ((hL'_cd.differentiableOn (by norm_num)).differentiableAt
        (Ioo_mem_nhds hhTrue.1 hhTrue.2)).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_uIcc hne hTrue left_mem_uIcc)
    rw [hd_eq, mul_comm (hHat - hTrue)]
  rw [hRoot, htaylor, zero_sub, ← iteratedDeriv_succ', Nat.factorial_two, Nat.cast_ofNat] at hrem
  have hneg : -(deriv L hTrue + (hHat - hTrue) * iteratedDeriv 2 L hTrue) =
      iteratedDeriv 3 L x' * (hHat - hTrue) ^ 2 / 2 := hrem
  have habs_eq : |deriv L hTrue + (hHat - hTrue) * iteratedDeriv 2 L hTrue| =
      |iteratedDeriv 3 L x'| * |hHat - hTrue| ^ 2 / 2 := by
    rw [← abs_neg, hneg, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs_eq]
  have hC := hBound x' ((uIoo_subset_uIcc_self.trans hs_sub) hx')
  calc
    |iteratedDeriv 3 L x'| * |hHat - hTrue| ^ 2 / 2
      ≤ C * |hHat - hTrue| ^ 2 / 2 := by gcongr
    _ = (1 / 2) * |hHat - hTrue| ^ 2 * C := by ring

end SampleAveragesAndTaylor

/-! ### Section 3: Repaired Theorem 1 — Local MLE Consistency in Probability -/

section LocalMleConsistency

/-- Empirical negative log-likelihood
$L_{n,m}(\omega, h) = -\frac{1}{n} \sum_{i=0}^{n-1} \log p_m(h, Y_{n,m,i}(\omega))$
(`\label{mle2}`). -/
noncomputable def empiricalNegLogLik {Y : Type*} (p : ℕ → ℝ → Y → ℝ)
    {Ω : ℕ → ℕ → Type*} (Yobs : (n m : ℕ) → Fin n → Ω n m → Y)
    (n m : ℕ) (ω : Ω n m) (h : ℝ) : ℝ :=
  -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (p m h (Yobs n m i ω))

/-- Definitional unfolding of `empiricalNegLogLik`. -/
theorem empiricalNegLogLik_def {Y : Type*} (p : ℕ → ℝ → Y → ℝ)
    {Ω : ℕ → ℕ → Type*} (Yobs : (n m : ℕ) → Fin n → Ω n m → Y)
    (n m : ℕ) (ω : Ω n m) (h : ℝ) :
    empiricalNegLogLik p Yobs n m ω h =
      -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (p m h (Yobs n m i ω)) := by rfl

/-- Pointwise evaluation of `empiricalNegLogLik`. -/
@[simp, grind =]
theorem empiricalNegLogLik_apply {Y : Type*} (p : ℕ → ℝ → Y → ℝ)
    {Ω : ℕ → ℕ → Type*} (Yobs : (n m : ℕ) → Fin n → Ω n m → Y)
    (n m : ℕ) (ω : Ω n m) (h : ℝ) :
    empiricalNegLogLik p Yobs n m ω h =
      -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (p m h (Yobs n m i ω)) := by rfl

/-- Second-order Taylor remainder bound for the empirical negative log-likelihood on an open ball
`(hTrue - r₀, hTrue + r₀)` at a score root `hHat` satisfying `|hHat - hTrue| ≤ δ < r₀`. -/
lemma empirical_score_taylor_bound {Y : Type*}
    (p : ℝ → Y → ℝ) {hTrue r₀ : ℝ}
    (hp_smooth : ∀ y, ContDiffOn ℝ 3 (fun h ↦ p h y) (Ioo (hTrue - r₀) (hTrue + r₀)))
    (hp_pos : ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y, 0 < p h y)
    (H : Y → ℝ)
    (hH_bound : ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |iteratedDeriv 3 (fun t ↦ Real.log (p t y)) h| ≤ H y)
    {n : ℕ} (Yrow : Fin n → Y) {hHat δ : ℝ} (hδ_r₀ : δ < r₀)
    (hroot : deriv (fun h ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (p h (Yrow i))) hHat = 0)
    (hδ_le : |hHat - hTrue| ≤ δ) :
    |(-(n : ℝ)⁻¹ * ∑ i : Fin n, deriv (fun t ↦ Real.log (p t (Yrow i))) hTrue) +
      (hHat - hTrue) * (-(n : ℝ)⁻¹ * ∑ i : Fin n,
        iteratedDeriv 2 (fun t ↦ Real.log (p t (Yrow i))) hTrue)| ≤
      (1 / 2) * |hHat - hTrue| ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, H (Yrow i)) := by
  let s := Ioo (hTrue - r₀) (hTrue + r₀)
  let L : ℝ → ℝ := fun h ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (p h (Yrow i))
  have hlog_cd : ∀ i : Fin n, ContDiffOn ℝ 3 (fun h ↦ Real.log (p h (Yrow i))) s :=
    fun i ↦ (hp_smooth (Yrow i)).log fun h hh ↦ (hp_pos h hh (Yrow i)).ne'
  have hL_cd : ContDiffOn ℝ 3 L s :=
    contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ hlog_cd i)
  have hr₀_pos : 0 < r₀ := (abs_nonneg (hHat - hTrue)).trans_lt (hδ_le.trans_lt hδ_r₀)
  have hhTrue_mem : hTrue ∈ s := ⟨by linarith, by linarith⟩
  have hhHat_mem : hHat ∈ s := by
    have habs := abs_lt.mp (hδ_le.trans_lt hδ_r₀)
    exact ⟨by linarith, by linarith⟩
  have hL_deriv : ∀ k ≤ 3, ∀ h ∈ s, iteratedDeriv k L h =
      -(n : ℝ)⁻¹ * ∑ i : Fin n, iteratedDeriv k (fun t ↦ Real.log (p t (Yrow i))) h := by
    intro k hk h hh
    dsimp only [L]
    rw [iteratedDeriv_const_mul_field]
    congr 1
    exact iteratedDeriv_fun_sum fun i _ ↦
      ((hlog_cd i).contDiffAt (isOpen_Ioo.mem_nhds hh)).of_le (by exact_mod_cast hk)
  have hC_bound : ∀ x ∈ s, |iteratedDeriv 3 L x| ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, H (Yrow i) := by
    intro x hx
    rw [hL_deriv 3 le_rfl x hx, abs_mul, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc
      (n : ℝ)⁻¹ * |∑ i : Fin n, iteratedDeriv 3 (fun t ↦ Real.log (p t (Yrow i))) x|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |iteratedDeriv 3 (fun t ↦ Real.log (p t (Yrow i))) x| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, H (Yrow i) := by
            gcongr with i _; exact hH_bound x hx (Yrow i)
  have htay := abs_taylor_remainder_score_le hL_cd hhTrue_mem hhHat_mem hroot hC_bound
  have h1 : deriv L hTrue = -(n : ℝ)⁻¹ * ∑ i : Fin n,
      deriv (fun t ↦ Real.log (p t (Yrow i))) hTrue := by
    simpa only [iteratedDeriv_one] using hL_deriv 1 (by norm_num) hTrue hhTrue_mem
  have h2 := hL_deriv 2 (by norm_num) hTrue hhTrue_mem
  rwa [h1, h2] at htay

/-- **Repaired Theorem 1 (Local MLE consistency in probability, `\label{Thm:1}`)**:
under regularity conditions `(R1)`–`(R4)` (deriving $\int \partial_h p_m(\tilde{h}, y)\,d\nu = 0$
and $\int \partial_h^2 p_m(\tilde{h}, y)\,d\nu = 0$ from `(R2)`'s integrable dominating envelopes
`fDom`, `gDom`, requiring only first-moment integrability of `H`, and deriving
$d_{\mathrm{H}}(p_m(\tilde{h}), p_m^{\mathrm{true}}) \le 2\varepsilon_m$ from `(R4)`'s limiting
density `pLim`) together with a uniform $L^2$ bound on $\partial_h^2 \log p_m(\tilde{h}, \cdot)$
and local root identifiability ($|\hat{h}_{n,m} - \tilde{h}| \le \delta <
\min(r_0, K_\infty / (\mathbb{E}_{p_{\lim}}[H] + 1))$ with probability tending to $1$), the
hyperparameter estimator $\hat{h}_{n,m}$ converges in probability to $\tilde{h}$ as
$(n, m) \to \infty \times \infty$. -/
theorem mleHyperparam_tendstoInProbability
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {Ω : ℕ → ℕ → Type*} [∀ n m, MeasurableSpace (Ω n m)]
    {P : (n m : ℕ) → Measure (Ω n m)} [∀ n m, IsProbabilityMeasure (P n m)]
    (p : ℕ → ℝ → Y → ℝ) (pTrue : ℕ → Y → ℝ) (pLim : Y → ℝ)
    (Yobs : (n m : ℕ) → Fin n → Ω n m → Y)
    (hY_meas : ∀ n m i, Measurable (Yobs n m i)) (hY_indep : ∀ n m, iIndepFun (Yobs n m) (P n m))
    (hY_law : ∀ n m i,
      Measure.map (Yobs n m i) (P n m) = ν.withDensity (fun y ↦ ENNReal.ofReal (pTrue m y)))
    -- (R1) Smoothness, positivity, and unit normalization on `(hTrue - r₀, hTrue + r₀)`
    (hTrue r₀ : ℝ)
    (hp_meas : ∀ m, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), Measurable (p m h))
    (hpTrue_meas : ∀ m, Measurable (pTrue m)) (hpLim_meas : Measurable pLim)
    (hp_smooth : ∀ m y, ContDiffOn ℝ 3 (fun h ↦ p m h y) (Ioo (hTrue - r₀) (hTrue + r₀)))
    (hp_pos : ∀ m, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y, 0 < p m h y)
    (hpTrue_pos : ∀ m y, 0 < pTrue m y) (hpLim_nn : ∀ y, 0 ≤ pLim y)
    (hp_int_one : ∀ m, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∫ y, p m h y ∂ν = 1)
    (hpTrue_int_one : ∀ m, ∫ y, pTrue m y ∂ν = 1) (hpLim_int_one : ∫ y, pLim y ∂ν = 1)
    -- (R2) Integrable dominating envelopes `fDom`, `gDom` and first-moment envelope `H`
    (fDom gDom : ℕ → Y → ℝ)
    (hfDom_int : ∀ m, Integrable (fDom m) ν) (hgDom_int : ∀ m, Integrable (gDom m) ν)
    (hfDom_bound : ∀ m, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |deriv (fun t ↦ p m t y) h| ≤ fDom m y)
    (hgDom_bound : ∀ m, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |iteratedDeriv 2 (fun t ↦ p m t y) h| ≤ gDom m y)
    (H : Y → ℝ) (hH_meas : Measurable H)
    (hH_bound : ∀ m, ∀ h ∈ Ioo (hTrue - r₀) (hTrue + r₀), ∀ y,
      |iteratedDeriv 3 (fun t ↦ Real.log (p m t y)) h| ≤ H y)
    (hH_int : ∀ m, Integrable (fun y ↦ H y * pTrue m y) ν)
    (hH_lim_int : Integrable (fun y ↦ H y * pLim y) ν)
    (hH_tendsto : Tendsto (fun m ↦ ∫ y, H y * pTrue m y ∂ν) atTop (𝓝 (∫ y, H y * pLim y ∂ν)))
    -- (R3) Uniform Fisher information and second log-derivative $L^2$ bounds
    (k K KInf : ℝ) (hk : 0 < k)
    (hp_score_sq_int : ∀ m, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p m t y)) hTrue) ^ 2 * p m hTrue y) ν)
    (hq_score_sq_int : ∀ m, Integrable
      (fun y ↦ (deriv (fun t ↦ Real.log (p m t y)) hTrue) ^ 2 * pTrue m y) ν)
    (hp_score_sq_mem : ∀ m,
      (∫ y, (deriv (fun t ↦ Real.log (p m t y)) hTrue) ^ 2 * p m hTrue y ∂ν) ∈ Icc k K)
    (hq_score_sq_mem : ∀ m,
      (∫ y, (deriv (fun t ↦ Real.log (p m t y)) hTrue) ^ 2 * pTrue m y ∂ν) ∈ Icc k K)
    (hp_d2log_sq_int : ∀ m, Integrable
      (fun y ↦ (iteratedDeriv 2 (fun t ↦ Real.log (p m t y)) hTrue) ^ 2 * p m hTrue y) ν)
    (hq_d2log_sq_int : ∀ m, Integrable
      (fun y ↦ (iteratedDeriv 2 (fun t ↦ Real.log (p m t y)) hTrue) ^ 2 * pTrue m y) ν)
    (hp_d2log_sq_le : ∀ m,
      ∫ y, (iteratedDeriv 2 (fun t ↦ Real.log (p m t y)) hTrue) ^ 2 * p m hTrue y ∂ν ≤ K)
    (hq_d2log_sq_le : ∀ m,
      ∫ y, (iteratedDeriv 2 (fun t ↦ Real.log (p m t y)) hTrue) ^ 2 * pTrue m y ∂ν ≤ K)
    (hFisher_tendsto : Tendsto
      (fun m ↦ ∫ y, (deriv (fun t ↦ Real.log (p m t y)) hTrue) ^ 2 * p m hTrue y ∂ν)
      atTop (𝓝 KInf))
    -- (R4) Hellinger convergence of `p m hTrue` and `pTrue m` to `pLim`
    (ε : ℕ → ℝ)
    (hHell_model : ∀ m, densityHellingerDist ν (p m hTrue) pLim ≤ ε m)
    (hHell_true : ∀ m, densityHellingerDist ν (pTrue m) pLim ≤ ε m)
    (hHell_tendsto : Tendsto ε atTop (𝓝 0))
    -- Local root / identifiability condition
    (hHat : (n m : ℕ) → Ω n m → ℝ)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_r₀ : δ < r₀)
    (hδ_KInf : δ < KInf / ((∫ y, H y * pLim y ∂ν) + 1))
    (hLocalRoot : Tendsto (fun nm : ℕ × ℕ ↦ (P nm.1 nm.2).real
      {ω | ¬ (deriv (empiricalNegLogLik p Yobs nm.1 nm.2 ω) (hHat nm.1 nm.2 ω) = 0 ∧
        |hHat nm.1 nm.2 ω - hTrue| ≤ δ)}) (atTop ×ˢ atTop) (𝓝 0)) :
    ∀ {η : ℝ}, 0 < η → Tendsto (fun nm : ℕ × ℕ ↦
      (P nm.1 nm.2).real {ω | η ≤ |hHat nm.1 nm.2 ω - hTrue|}) (atTop ×ˢ atTop) (𝓝 0) := by
  intro η hη
  have hr₀ : 0 < r₀ := hδ_pos.trans hδ_r₀
  let s := Ioo (hTrue - r₀) (hTrue + r₀)
  have hhTrue : hTrue ∈ s := ⟨by linarith, by linarith⟩
  let score : ℕ → Y → ℝ := fun m y ↦ deriv (fun t ↦ Real.log (p m t y)) hTrue
  let d2log : ℕ → Y → ℝ := fun m y ↦ iteratedDeriv 2 (fun t ↦ Real.log (p m t y)) hTrue
  let fisherM : ℕ → ℝ := fun m ↦ ∫ y, score m y ^ 2 * p m hTrue y ∂ν
  let μH : ℝ := ∫ y, H y * pLim y ∂ν
  have hH_nn : ∀ y, 0 ≤ H y :=
    fun y ↦ (abs_nonneg _).trans (hH_bound 0 hTrue hhTrue y)
  have hμH_nn : 0 ≤ μH := integral_nonneg fun y ↦ mul_nonneg (hH_nn y) (hpLim_nn y)
  have hp_int : ∀ m, Integrable (p m hTrue) ν :=
    fun m ↦ integrable_density_of_int_one (hp_int_one m hTrue hhTrue)
  have hq_int : ∀ m, Integrable (pTrue m) ν :=
    fun m ↦ integrable_density_of_int_one (hpTrue_int_one m)
  have hKInf : 0 < KInf :=
    hk.trans_le (ge_of_tendsto hFisher_tendsto (Eventually.of_forall fun m ↦ (hp_score_sq_mem m).1))
  have hp_cd2 : ∀ m y, ContDiffOn ℝ 2 (fun h ↦ p m h y) s :=
    fun m y ↦ (hp_smooth m y).of_le (by norm_num)
  have hp_diff : ∀ m y, ∀ t ∈ s, DifferentiableAt ℝ (fun u ↦ p m u y) t :=
    fun m y t ht ↦ ((hp_cd2 m y).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
  have hp_deriv_zero : ∀ m, ∫ y, deriv (fun t ↦ p m t y) hTrue ∂ν = 0 := fun m ↦
    (integral_deriv_eq_zero_of_dominated (p m) (hp_meas m) (hp_diff m) (hp_int_one m)
      (hfDom_int m) (hfDom_bound m) hTrue hhTrue).2
  have hp_d2_both : ∀ m, Integrable (fun y ↦ iteratedDeriv 2 (fun t ↦ p m t y) hTrue) ν ∧
      ∫ y, iteratedDeriv 2 (fun t ↦ p m t y) hTrue ∂ν = 0 := fun m ↦
    integral_secondDeriv_eq_zero_of_dominated (p m) (hp_meas m) (hp_cd2 m) (hp_int_one m)
      (hfDom_int m) (hgDom_int m) (hfDom_bound m) (hgDom_bound m) hTrue hhTrue
  have hpLim_int : Integrable pLim ν := integrable_density_of_int_one hpLim_int_one
  have hHell_le : ∀ m, densityHellingerDist ν (p m hTrue) (pTrue m) ≤ 2 * ε m := fun m ↦
    densityHellingerDist_le_two_mul ν (fun y ↦ (hp_pos m hTrue hhTrue y).le)
      (fun y ↦ (hpTrue_pos m y).le) hpLim_nn (hp_int m) (hq_int m) hpLim_int
      (hHell_model m) (hHell_true m)
  have hscore_meas : ∀ m, Measurable (score m) := fun m ↦
    measurable_log_deriv_loc isOpen_Ioo hhTrue (p m) (hp_meas m)
      (fun y ↦ hp_diff m y hTrue hhTrue) (fun y ↦ (hp_pos m hTrue hhTrue y).ne')
  have hd2log_meas : ∀ m, Measurable (d2log m) := fun m ↦
    measurable_log_secondDeriv_loc isOpen_Ioo hhTrue (p m) (hp_meas m) (hp_cd2 m)
      (fun y ↦ (hp_pos m hTrue hhTrue y).ne')
  have hδ_mul : δ * (μH + 1) < KInf := (lt_div_iff₀ (by linarith)).mp hδ_KInf
  let κ₀ : ℝ := (KInf - δ * (μH + 1)) / 2
  have hκ₀_pos : 0 < κ₀ := by dsimp [κ₀]; linarith
  have hZA_tendsto : Tendsto (fun nm : ℕ × ℕ ↦ (P nm.1 nm.2).real
      {ω | (KInf / 2) * η ≤ |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1, (-score nm.2 (Yobs nm.1 nm.2 i ω))|})
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [sub_zero] using
      tendsto_withDensity_avg_sub_ge pTrue hpTrue_meas (fun m y ↦ (hpTrue_pos m y).le) Yobs
        hY_meas hY_indep hY_law (fun m y ↦ -score m y) (fun _ ↦ 0) (fun m ↦ (hscore_meas m).neg)
        (fun m ↦ by simpa [score] using hq_score_sq_int m)
        (fun m ↦ by simpa [score] using (hq_score_sq_mem m).2)
        (fun m ↦ by
          simp_rw [neg_mul, integral_neg, sub_zero, abs_neg]
          exact abs_integral_score_mul_true_density_le (p m) (pTrue m) isOpen_Ioo hTrue hhTrue
            K (ε m) (hp_meas m) (hpTrue_meas m) (fun y ↦ (hp_pos m hTrue hhTrue y).le)
            (fun y ↦ (hpTrue_pos m y).le) (hp_int m) (hq_int m)
            (fun y ↦ hp_diff m y hTrue hhTrue) (fun y ↦ (hp_pos m hTrue hhTrue y).ne')
            (hp_deriv_zero m) (hp_score_sq_int m) (hq_score_sq_int m)
            (hp_score_sq_mem m).2 (hq_score_sq_mem m).2 (hHell_le m))
        hHell_tendsto (mul_pos (half_pos hKInf) hη)
  have hZB_tendsto : Tendsto (fun nm : ℕ × ℕ ↦ (P nm.1 nm.2).real
      {ω | κ₀ / 2 ≤ |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1,
        (-d2log nm.2 (Yobs nm.1 nm.2 i ω) - fisherM nm.2)|}) (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_withDensity_avg_sub_ge pTrue hpTrue_meas (fun m y ↦ (hpTrue_pos m y).le) Yobs
      hY_meas hY_indep hY_law (fun m y ↦ -d2log m y) fisherM (fun m ↦ (hd2log_meas m).neg)
      (fun m ↦ by simpa [d2log] using hq_d2log_sq_int m)
      (fun m ↦ by simpa [d2log] using hq_d2log_sq_le m)
      (fun m ↦ by
        simp_rw [neg_mul, integral_neg, ← neg_add', abs_neg]
        exact abs_integral_secondDeriv_log_add_fisherInfo_le (p m) (pTrue m) isOpen_Ioo hTrue
          hhTrue K (ε m) (hp_meas m) (hpTrue_meas m) (fun y ↦ (hp_pos m hTrue hhTrue y).le)
          (fun y ↦ (hpTrue_pos m y).le) (hp_int m) (hq_int m) (hp_cd2 m)
          (fun y ↦ (hp_pos m hTrue hhTrue y).ne') (hp_d2_both m).1 (hp_d2_both m).2
          (hp_score_sq_int m) (hp_d2log_sq_int m) (hq_d2log_sq_int m)
          (hp_d2log_sq_le m) (hq_d2log_sq_le m) (hHell_le m))
      hHell_tendsto (half_pos hκ₀_pos)
  have hZC_tendsto : Tendsto (fun nm : ℕ × ℕ ↦ (P nm.1 nm.2).real
      {ω | 1 ≤ |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1, H (Yobs nm.1 nm.2 i ω) - μH|})
      (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_withDensity_nonneg_avg_sub_ge pTrue pLim hpTrue_meas hpLim_meas
      (fun m y ↦ (hpTrue_pos m y).le) hpLim_nn hpTrue_int_one hpLim_int_one Yobs
      hY_meas hY_indep hY_law H hH_meas hH_nn hH_int hH_lim_int hH_tendsto
      hHell_true hHell_tendsto zero_lt_one
  have hF_ev : ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop, |fisherM nm.2 - KInf| ≤ κ₀ / 2 :=
    (Metric.tendsto_nhds.mp (hFisher_tendsto.comp tendsto_snd) (κ₀ / 2) (half_pos hκ₀_pos)).mono
      fun _ h ↦ (Real.dist_eq _ _ ▸ h).le
  have hsum_tendsto : Tendsto (fun nm : ℕ × ℕ ↦
      (P nm.1 nm.2).real {ω | ¬ (deriv (empiricalNegLogLik p Yobs nm.1 nm.2 ω)
        (hHat nm.1 nm.2 ω) = 0 ∧ |hHat nm.1 nm.2 ω - hTrue| ≤ δ)} +
      ((P nm.1 nm.2).real {ω | (KInf / 2) * η ≤
        |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1, (-score nm.2 (Yobs nm.1 nm.2 i ω))|} +
      ((P nm.1 nm.2).real {ω | κ₀ / 2 ≤
        |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1, (-d2log nm.2 (Yobs nm.1 nm.2 i ω) - fisherM nm.2)|} +
       (P nm.1 nm.2).real {ω | 1 ≤
        |(nm.1 : ℝ)⁻¹ * ∑ i : Fin nm.1, H (Yobs nm.1 nm.2 i ω) - μH|})))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [add_zero] using hLocalRoot.add (hZA_tendsto.add (hZB_tendsto.add hZC_tendsto))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_tendsto
  filter_upwards [hF_ev, tendsto_fst (eventually_ge_atTop 1)] with ⟨n, m⟩ hF hn1
  dsimp only at hF hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let E₀ : Set (Ω n m) := {ω | ¬ (deriv (empiricalNegLogLik p Yobs n m ω)
    (hHat n m ω) = 0 ∧ |hHat n m ω - hTrue| ≤ δ)}
  let E₁ : Set (Ω n m) :=
    {ω | (KInf / 2) * η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (-score m (Yobs n m i ω))|}
  let E₂ : Set (Ω n m) :=
    {ω | κ₀ / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (-d2log m (Yobs n m i ω) - fisherM m)|}
  let E₃ : Set (Ω n m) :=
    {ω | 1 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, H (Yobs n m i ω) - μH|}
  have hsub : {ω | η ≤ |hHat n m ω - hTrue|} ⊆ E₀ ∪ (E₁ ∪ (E₂ ∪ E₃)) := by
    intro ω hω
    by_cases hE₀ : ω ∈ E₀
    · exact Or.inl hE₀
    refine Or.inr ?_
    by_contra hnot
    simp only [E₀, E₁, E₂, E₃, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le]
      at hE₀ hω hnot
    rcases hE₀ with ⟨hroot, hδ_le⟩
    rcases hnot with ⟨hA_lt, hB_lt, hC_lt⟩
    have hroot' : deriv (fun h ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n,
        Real.log (p m h (Yobs n m i ω))) (hHat n m ω) = 0 := by
      rwa [funext (empiricalNegLogLik_def p Yobs n m ω)] at hroot
    have htay := empirical_score_taylor_bound (p m) (hp_smooth m) (hp_pos m) H
      (hH_bound m) (fun i ↦ Yobs n m i ω) hδ_r₀ hroot' hδ_le
    set A := (n : ℝ)⁻¹ * ∑ i : Fin n, (-score m (Yobs n m i ω))
    set B := -(n : ℝ)⁻¹ * ∑ i : Fin n, d2log m (Yobs n m i ω)
    set C := (n : ℝ)⁻¹ * ∑ i : Fin n, H (Yobs n m i ω)
    have hA_eq : -(n : ℝ)⁻¹ * ∑ i : Fin n,
        deriv (fun t ↦ Real.log (p m t (Yobs n m i ω))) hTrue = A := by
      simp only [A, score, Finset.sum_neg_distrib, mul_neg, neg_mul]
    rw [hA_eq] at htay
    have hB_eq : B = ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (-d2log m (Yobs n m i ω) - fisherM m)) + fisherM m := by
      simp only [B, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    have hB_ge : KInf - κ₀ ≤ B := by linarith [(abs_lt.mp hB_lt).1, (abs_le.mp hF).1]
    have hC_le : C ≤ μH + 1 := by linarith [(abs_lt.mp hC_lt).2]
    have hC_nn : 0 ≤ C := mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun i _ ↦ hH_nn _)
    have h_slope_ge : KInf / 2 ≤ B - (1 / 2) * δ * C := by
      have h1 : (1 / 2) * δ * C ≤ (1 / 2) * δ * (μH + 1) := by gcongr
      dsimp [κ₀] at hB_ge; linarith
    have h_tri : |hHat n m ω - hTrue| * B - |A| ≤ |A + (hHat n m ω - hTrue) * B| := by
      have hB_pos : 0 ≤ B := by
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hδ_pos.le) hC_nn]
      have h1 := abs_sub_abs_le_abs_sub ((hHat n m ω - hTrue) * B) (-A)
      rwa [abs_mul, abs_of_nonneg hB_pos, abs_neg, sub_neg_eq_add, add_comm] at h1
    have h_rem_le : (1 / 2) * |hHat n m ω - hTrue| ^ 2 * C ≤
        (1 / 2) * δ * C * |hHat n m ω - hTrue| := by
      calc (1 / 2) * |hHat n m ω - hTrue| ^ 2 * C
          = (1 / 2) * |hHat n m ω - hTrue| * |hHat n m ω - hTrue| * C := by ring
        _ ≤ (1 / 2) * δ * |hHat n m ω - hTrue| * C := by gcongr
        _ = (1 / 2) * δ * C * |hHat n m ω - hTrue| := by ring
    have h_low : (KInf / 2) * |hHat n m ω - hTrue| ≤ |A| := by
      have h1 : (KInf / 2) * |hHat n m ω - hTrue| ≤
          |hHat n m ω - hTrue| * B - (1 / 2) * δ * C * |hHat n m ω - hTrue| := by
        nlinarith [abs_nonneg (hHat n m ω - hTrue)]
      linarith
    have h_eta : (KInf / 2) * η ≤ |A| :=
      (mul_le_mul_of_nonneg_left hω (half_pos hKInf).le).trans h_low
    linarith
  dsimp only
  linarith [measureReal_mono (μ := P n m) hsub,
    measureReal_union_le (μ := P n m) E₀ (E₁ ∪ (E₂ ∪ E₃)),
    measureReal_union_le (μ := P n m) E₁ (E₂ ∪ E₃),
    measureReal_union_le (μ := P n m) E₂ E₃]

end LocalMleConsistency

end Papers.arxiv_2206_02986

end
