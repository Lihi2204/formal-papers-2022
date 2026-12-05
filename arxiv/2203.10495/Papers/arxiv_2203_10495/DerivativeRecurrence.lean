module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rastegar, Alex Roitershtein, "On a
   characterization of exponential and double exponential distributions", arXiv:2203.10495,
   https://arxiv.org/abs/2203.10495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher-Derivative Recurrence for Functional Equations of Characteristic Functions

This module formalizes Section 2 (`\eqref{ida}`, lines 341–352) of `arXiv:2203.10495`:
differentiating the functional equation
`∏_{k=1}^n φ(μ_k t) = ∑_{k=1}^n θ_k φ(μ_k t)`
`m` times at `t = 0` isolates `(∑_{k=1}^n θ_k μ_k^m - ∑_{k=1}^n μ_k^m) φ^{(m)}(0)` in terms of
lower-order derivatives `φ^{(j)}(0)` (`j < m`). Consequently:

* When `∑_k θ_k μ_k^m ≠ ∑_k μ_k^m` for all `m ≥ 2` (the exponential setup), every `φ^{(m)}(0)`
  (`m ≥ 2`) is uniquely determined by `φ(0) = 1` and `φ'(0)`.
* When `∑_k θ_k μ_k^{2r+1} ≠ ∑_k μ_k^{2r+1}` for all `r ≥ 0` and `∑_k θ_k μ_k^{2r} ≠ ∑_k μ_k^{2r}`
  for all `r ≥ 2` (the Laplace setup), all odd derivatives `φ^{(2r+1)}(0)` vanish and every even
  derivative `φ^{(2r)}(0)` is uniquely determined by `φ(0) = 1` and `φ''(0)`.

## Main declarations

* `Papers.arxiv_2203_10495.iteratedDeriv_comp_const_mul_zero`.
* `Papers.arxiv_2203_10495.iteratedDeriv_finset_prod_sub_sum_pow_eq`.
* `Papers.arxiv_2203_10495.iteratedDeriv_eq_of_functional_eq_step`.
* `Papers.arxiv_2203_10495.forall_iteratedDeriv_eq_of_first_deriv_eq`.
* `Papers.arxiv_2203_10495.forall_iteratedDeriv_eq_of_second_deriv_eq`.

## Source correspondence

* `main.tex`:
  * Section 2 (`\eqref{ida}`, lines 341–352): `iteratedDeriv_comp_const_mul_zero`,
    `iteratedDeriv_finset_prod_sub_sum_pow_eq`, `iteratedDeriv_eq_of_functional_eq_step`,
    `forall_iteratedDeriv_eq_of_first_deriv_eq`.
  * Section 1 (line 298, analogue for Laplace distributions):
    `forall_iteratedDeriv_eq_of_second_deriv_eq`.

## Formalization Notes

None.
-/

public section

open Complex Filter Finset Topology

namespace Papers.arxiv_2203_10495

/-- Chain rule at `0` for precomposing a `C^m`-at-`0` function `f : ℝ → ℂ` with real scaling
`t ↦ c * t`. -/
theorem iteratedDeriv_comp_const_mul_zero {f : ℝ → ℂ} {m : ℕ}
    (hf : ContDiffAt ℝ (m : WithTop ℕ∞) f 0) (c : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ f (c * t)) 0 = (c : ℂ) ^ m * iteratedDeriv m f 0 := by
  induction m generalizing f with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ m ih =>
    have hf1 : ContDiffAt ℝ (1 : WithTop ℕ∞) f 0 :=
      hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hderiv_ev : (deriv (fun t : ℝ ↦ f (c * t))) =ᶠ[𝓝 0]
        fun t : ℝ ↦ (c : ℂ) * deriv f (c * t) := by
      have hcont_mul : Tendsto (fun t : ℝ ↦ c * t) (𝓝 0) (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ ↦ c * t) (𝓝 0) (𝓝 (c * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        simpa only [mul_zero] using h0
      have hev_diff : ∀ᶠ y in 𝓝 (0 : ℝ), DifferentiableAt ℝ f y :=
        (hf1.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt one_ne_zero
      filter_upwards [hcont_mul.eventually hev_diff] with t ht
      have hd : HasDerivAt (fun u : ℝ ↦ f (c * u)) ((c : ℂ) * deriv f (c * t)) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        have hcomp := ht.hasDerivAt.scomp t hlin
        exact hcomp
      exact hd.deriv
    have hderiv_f : ContDiffAt ℝ (m : WithTop ℕ∞) (deriv f) 0 :=
      hf.derivWithin (by exact_mod_cast le_rfl)
    rw [iteratedDeriv_succ', iteratedDeriv_succ', (hderiv_ev.iteratedDeriv m).eq_of_nhds]
    have hconst : (fun t : ℝ ↦ (c : ℂ) * deriv f (c * t)) =
        (c : ℂ) • (fun t : ℝ ↦ deriv f (c * t)) := rfl
    rw [hconst, iteratedDeriv_const_smul_field, ih hderiv_f]
    ring

private lemma contDiffAt_prod_comp_const_mul {ι : Type*} (s : Finset ι) (μ : ι → ℝ)
    {φ : ℝ → ℂ} (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ ∏ k ∈ s, φ (μ k * t)) 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using contDiffAt_const
  | @insert a s ha ih =>
    have hmul : (fun t : ℝ ↦ ∏ k ∈ insert a s, φ (μ k * t)) =
        fun t : ℝ ↦ φ (μ a * t) * ∏ k ∈ s, φ (μ k * t) := by
      ext t
      exact Finset.prod_insert ha
    rw [hmul]
    have ha_cont : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ φ (μ a * t)) 0 := by
      have hlin : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ μ a * t) 0 :=
        contDiffAt_const.mul contDiffAt_id
      have hφ0' : ContDiffAt ℝ (⊤ : ℕ∞) φ (μ a * 0) := by simpa using hφ
      exact hφ0'.comp 0 hlin
    exact ha_cont.mul ih

private lemma iteratedDeriv_finset_prod_eq_of_forall_le {ι : Type*} (s : Finset ι) (μ : ι → ℝ)
    {φ ψ : ℝ → ℂ} (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ 0) (hψ : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0)
    {k : ℕ} (hk : ∀ j : ℕ, j ≤ k → iteratedDeriv j φ 0 = iteratedDeriv j ψ 0) :
    iteratedDeriv k (fun t : ℝ ↦ ∏ i ∈ s, φ (μ i * t)) 0 =
      iteratedDeriv k (fun t : ℝ ↦ ∏ i ∈ s, ψ (μ i * t)) 0 := by
  classical
  have hle_m : ∀ j : ℕ, ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := fun _ ↦
    WithTop.coe_le_coe.mpr le_top
  induction s using Finset.induction generalizing k with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hmul_φ : (fun t : ℝ ↦ ∏ i ∈ insert a s, φ (μ i * t)) =
        (fun t : ℝ ↦ φ (μ a * t)) * (fun t : ℝ ↦ ∏ i ∈ s, φ (μ i * t)) := by
      ext t
      exact Finset.prod_insert ha
    have hmul_ψ : (fun t : ℝ ↦ ∏ i ∈ insert a s, ψ (μ i * t)) =
        (fun t : ℝ ↦ ψ (μ a * t)) * (fun t : ℝ ↦ ∏ i ∈ s, ψ (μ i * t)) := by
      ext t
      exact Finset.prod_insert ha
    have hφa : ContDiffAt ℝ (k : WithTop ℕ∞) (fun t : ℝ ↦ φ (μ a * t)) 0 :=
      (contDiffAt_prod_comp_const_mul {a} μ hφ |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp)).of_le (hle_m k)
    have hψa : ContDiffAt ℝ (k : WithTop ℕ∞) (fun t : ℝ ↦ ψ (μ a * t)) 0 :=
      (contDiffAt_prod_comp_const_mul {a} μ hψ |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp)).of_le (hle_m k)
    have hφs : ContDiffAt ℝ (k : WithTop ℕ∞) (fun t : ℝ ↦ ∏ i ∈ s, φ (μ i * t)) 0 :=
      (contDiffAt_prod_comp_const_mul s μ hφ).of_le (hle_m k)
    have hψs : ContDiffAt ℝ (k : WithTop ℕ∞) (fun t : ℝ ↦ ∏ i ∈ s, ψ (μ i * t)) 0 :=
      (contDiffAt_prod_comp_const_mul s μ hψ).of_le (hle_m k)
    rw [hmul_φ, hmul_ψ, iteratedDeriv_mul hφa hφs, iteratedDeriv_mul hψa hψs]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 : iteratedDeriv r (fun t : ℝ ↦ φ (μ a * t)) 0 =
        iteratedDeriv r (fun t : ℝ ↦ ψ (μ a * t)) 0 := by
      rw [iteratedDeriv_comp_const_mul_zero (hφ.of_le (hle_m r)),
        iteratedDeriv_comp_const_mul_zero (hψ.of_le (hle_m r)), hk r hr_le]
    rw [h1, ih (fun j hj ↦ hk j (by omega))]

/-- Lower-order invariance of
`iteratedDeriv m (∏ k ∈ s, φ (μ k * t)) 0 - (∑ k ∈ s, μ_k^m) φ^{(m)}(0)`:
whenever `φ` and `ψ` are `C^∞` at `0` with `φ 0 = 1`, `ψ 0 = 1`, and matching derivatives at `0` of
all orders `< m`, the remainder after subtracting `(∑ k ∈ s, μ_k^m) f^{(m)}(0)` is identical for
`φ` and `ψ`. -/
theorem iteratedDeriv_finset_prod_sub_sum_pow_eq {ι : Type*} (s : Finset ι) (μ : ι → ℝ)
    {φ ψ : ℝ → ℂ} (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ 0) (hψ : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0)
    (hφ0 : φ 0 = 1) (hψ0 : ψ 0 = 1) {m : ℕ}
    (hprev : ∀ j : ℕ, j < m → iteratedDeriv j φ 0 = iteratedDeriv j ψ 0) :
    iteratedDeriv m (fun t : ℝ ↦ ∏ k ∈ s, φ (μ k * t)) 0 -
        (∑ k ∈ s, (μ k : ℂ) ^ m) * iteratedDeriv m φ 0 =
      iteratedDeriv m (fun t : ℝ ↦ ∏ k ∈ s, ψ (μ k * t)) 0 -
        (∑ k ∈ s, (μ k : ℂ) ^ m) * iteratedDeriv m ψ 0 := by
  classical
  have hle_m : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := fun _ ↦
    WithTop.coe_le_coe.mpr le_top
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hmul_φ : (fun t : ℝ ↦ ∏ k ∈ insert a s, φ (μ k * t)) =
        (fun t : ℝ ↦ φ (μ a * t)) * (fun t : ℝ ↦ ∏ k ∈ s, φ (μ k * t)) := by
      ext t
      exact Finset.prod_insert ha
    have hmul_ψ : (fun t : ℝ ↦ ∏ k ∈ insert a s, ψ (μ k * t)) =
        (fun t : ℝ ↦ ψ (μ a * t)) * (fun t : ℝ ↦ ∏ k ∈ s, ψ (μ k * t)) := by
      ext t
      exact Finset.prod_insert ha
    have hφa : ContDiffAt ℝ (m : WithTop ℕ∞) (fun t : ℝ ↦ φ (μ a * t)) 0 :=
      (contDiffAt_prod_comp_const_mul {a} μ hφ |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp)).of_le (hle_m m)
    have hψa : ContDiffAt ℝ (m : WithTop ℕ∞) (fun t : ℝ ↦ ψ (μ a * t)) 0 :=
      (contDiffAt_prod_comp_const_mul {a} μ hψ |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp)).of_le (hle_m m)
    have hφs : ContDiffAt ℝ (m : WithTop ℕ∞) (fun t : ℝ ↦ ∏ k ∈ s, φ (μ k * t)) 0 :=
      (contDiffAt_prod_comp_const_mul s μ hφ).of_le (hle_m m)
    have hψs : ContDiffAt ℝ (m : WithTop ℕ∞) (fun t : ℝ ↦ ∏ k ∈ s, ψ (μ k * t)) 0 :=
      (contDiffAt_prod_comp_const_mul s μ hψ).of_le (hle_m m)
    rw [hmul_φ, hmul_ψ, iteratedDeriv_mul hφa hφs, iteratedDeriv_mul hψa hψs,
      Finset.sum_insert ha]
    rcases m with _ | m'
    · simp [hφ0, hψ0]
    · have hsplit_sum : ∀ F G : ℕ → ℂ,
          ∑ i ∈ Finset.range (m' + 2), F i * G (m' + 1 - i) =
            F 0 * G (m' + 1) +
              (∑ i ∈ Finset.Ico 1 (m' + 1), F i * G (m' + 1 - i)) +
              F (m' + 1) * G 0 := by
        intro F G
        rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega)]
        simp only [Nat.sub_zero, Nat.sub_self]
      rw [hsplit_sum (fun i ↦ ((m' + 1).choose i : ℂ) *
            iteratedDeriv i (fun t : ℝ ↦ φ (μ a * t)) 0)
          (fun j ↦ iteratedDeriv j (fun t : ℝ ↦ ∏ k ∈ s, φ (μ k * t)) 0),
        hsplit_sum (fun i ↦ ((m' + 1).choose i : ℂ) *
            iteratedDeriv i (fun t : ℝ ↦ ψ (μ a * t)) 0)
          (fun j ↦ iteratedDeriv j (fun t : ℝ ↦ ∏ k ∈ s, ψ (μ k * t)) 0)]
      have hmid : ∑ i ∈ Finset.Ico 1 (m' + 1),
          ((m' + 1).choose i : ℂ) * iteratedDeriv i (fun t : ℝ ↦ φ (μ a * t)) 0 *
            iteratedDeriv (m' + 1 - i) (fun t : ℝ ↦ ∏ k ∈ s, φ (μ k * t)) 0 =
          ∑ i ∈ Finset.Ico 1 (m' + 1),
          ((m' + 1).choose i : ℂ) * iteratedDeriv i (fun t : ℝ ↦ ψ (μ a * t)) 0 *
            iteratedDeriv (m' + 1 - i) (fun t : ℝ ↦ ∏ k ∈ s, ψ (μ k * t)) 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases Finset.mem_Ico.mp hi with ⟨hi1, him⟩
        have h1 : iteratedDeriv i (fun t : ℝ ↦ φ (μ a * t)) 0 =
            iteratedDeriv i (fun t : ℝ ↦ ψ (μ a * t)) 0 := by
          rw [iteratedDeriv_comp_const_mul_zero (hφ.of_le (hle_m i)),
            iteratedDeriv_comp_const_mul_zero (hψ.of_le (hle_m i)), hprev i him]
        have h2 : iteratedDeriv (m' + 1 - i) (fun t : ℝ ↦ ∏ k ∈ s, φ (μ k * t)) 0 =
            iteratedDeriv (m' + 1 - i) (fun t : ℝ ↦ ∏ k ∈ s, ψ (μ k * t)) 0 :=
          iteratedDeriv_finset_prod_eq_of_forall_le s μ hφ hψ fun j hj ↦ hprev j (by omega)
        rw [h1, h2]
      have h0_φ : ((m' + 1).choose 0 : ℂ) * iteratedDeriv 0 (fun t : ℝ ↦ φ (μ a * t)) 0 = 1 := by
        simp [hφ0]
      have h0_ψ : ((m' + 1).choose 0 : ℂ) * iteratedDeriv 0 (fun t : ℝ ↦ ψ (μ a * t)) 0 = 1 := by
        simp [hψ0]
      have hm_φ : ((m' + 1).choose (m' + 1) : ℂ) *
          iteratedDeriv (m' + 1) (fun t : ℝ ↦ φ (μ a * t)) 0 *
          iteratedDeriv 0 (fun t : ℝ ↦ ∏ k ∈ s, φ (μ k * t)) 0 =
          (μ a : ℂ) ^ (m' + 1) * iteratedDeriv (m' + 1) φ 0 := by
        simp [iteratedDeriv_comp_const_mul_zero (hφ.of_le (hle_m (m' + 1))), hφ0]
      have hm_ψ : ((m' + 1).choose (m' + 1) : ℂ) *
          iteratedDeriv (m' + 1) (fun t : ℝ ↦ ψ (μ a * t)) 0 *
          iteratedDeriv 0 (fun t : ℝ ↦ ∏ k ∈ s, ψ (μ k * t)) 0 =
          (μ a : ℂ) ^ (m' + 1) * iteratedDeriv (m' + 1) ψ 0 := by
        simp [iteratedDeriv_comp_const_mul_zero (hψ.of_le (hle_m (m' + 1))), hψ0]
      rw [h0_φ, h0_ψ, hm_φ, hm_ψ, hmid]
      linear_combination ih

/-- Single-step derivative uniqueness: if `φ` and `ψ` both solve
`∏ k, f (μ k * t) = ∑ k, θ k * f (μ k * t)`, agree at `0` with value `1`, have matching derivatives
at `0` of all orders `< m`, and `∑ k, θ k * μ k ^ m ≠ ∑ k, μ k ^ m`, then
`iteratedDeriv m φ 0 = iteratedDeriv m ψ 0`. -/
theorem iteratedDeriv_eq_of_functional_eq_step {n : ℕ} (μ θ : Fin n → ℝ)
    {φ ψ : ℝ → ℂ} (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ 0) (hψ : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0)
    (hφ0 : φ 0 = 1) (hψ0 : ψ 0 = 1)
    (heq_φ : ∀ t : ℝ, ∏ k : Fin n, φ (μ k * t) = ∑ k : Fin n, (θ k : ℂ) * φ (μ k * t))
    (heq_ψ : ∀ t : ℝ, ∏ k : Fin n, ψ (μ k * t) = ∑ k : Fin n, (θ k : ℂ) * ψ (μ k * t))
    {m : ℕ} (hprev : ∀ j : ℕ, j < m → iteratedDeriv j φ 0 = iteratedDeriv j ψ 0)
    (hne : ∑ k : Fin n, θ k * μ k ^ m ≠ ∑ k : Fin n, μ k ^ m) :
    iteratedDeriv m φ 0 = iteratedDeriv m ψ 0 := by
  have hle_m : ((m : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hrhs : ∀ f : ℝ → ℂ, ContDiffAt ℝ (⊤ : ℕ∞) f 0 →
      iteratedDeriv m (fun t : ℝ ↦ ∑ k : Fin n, (θ k : ℂ) * f (μ k * t)) 0 =
        (∑ k : Fin n, (θ k : ℂ) * (μ k : ℂ) ^ m) * iteratedDeriv m f 0 := by
    intro f hf
    have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt ℝ (m : WithTop ℕ∞) (fun t : ℝ ↦ (θ k : ℂ) * f (μ k * t)) 0 := by
      intro k _
      have hfk : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ f (μ k * t)) 0 :=
        contDiffAt_prod_comp_const_mul {k} μ hf |>.congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp)
      exact (contDiffAt_const.mul hfk).of_le hle_m
    have hsum_fn : (fun t : ℝ ↦ ∑ k : Fin n, (θ k : ℂ) * f (μ k * t)) =
        ∑ k : Fin n, fun t : ℝ ↦ (θ k : ℂ) * f (μ k * t) := by
      ext t
      simp
    rw [hsum_fn, iteratedDeriv_sum hdiff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul_zero (hf.of_le hle_m)]
    ring
  have hlhs_φ : iteratedDeriv m (fun t : ℝ ↦ ∏ k : Fin n, φ (μ k * t)) 0 =
      (∑ k : Fin n, (θ k : ℂ) * (μ k : ℂ) ^ m) * iteratedDeriv m φ 0 := by
    have hfun : (fun t : ℝ ↦ ∏ k : Fin n, φ (μ k * t)) =
        fun t : ℝ ↦ ∑ k : Fin n, (θ k : ℂ) * φ (μ k * t) := funext heq_φ
    rw [hfun, hrhs φ hφ]
  have hlhs_ψ : iteratedDeriv m (fun t : ℝ ↦ ∏ k : Fin n, ψ (μ k * t)) 0 =
      (∑ k : Fin n, (θ k : ℂ) * (μ k : ℂ) ^ m) * iteratedDeriv m ψ 0 := by
    have hfun : (fun t : ℝ ↦ ∏ k : Fin n, ψ (μ k * t)) =
        fun t : ℝ ↦ ∑ k : Fin n, (θ k : ℂ) * ψ (μ k * t) := funext heq_ψ
    rw [hfun, hrhs ψ hψ]
  have hrem := iteratedDeriv_finset_prod_sub_sum_pow_eq Finset.univ μ hφ hψ hφ0 hψ0 hprev
  rw [hlhs_φ, hlhs_ψ] at hrem
  have hcoeff : ((∑ k : Fin n, (θ k : ℂ) * (μ k : ℂ) ^ m) - ∑ k : Fin n, (μ k : ℂ) ^ m) ≠ 0 := by
    intro h0
    apply hne
    have hc : (((∑ k : Fin n, θ k * μ k ^ m) - ∑ k : Fin n, μ k ^ m : ℝ) : ℂ) = 0 := by
      push_cast
      exact h0
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hc)
  have hfac : ((∑ k : Fin n, (θ k : ℂ) * (μ k : ℂ) ^ m) - ∑ k : Fin n, (μ k : ℂ) ^ m) *
      (iteratedDeriv m φ 0 - iteratedDeriv m ψ 0) = 0 := by
    linear_combination hrem
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoeff)

/-- Exponential-case derivative uniqueness: when `∑ k, θ k * μ k ^ m ≠ ∑ k, μ k ^ m` for all
`m ≥ 2`, two solutions with `φ 0 = ψ 0 = 1` and `iteratedDeriv 1 φ 0 = iteratedDeriv 1 ψ 0` have
identical derivatives of all orders at `0`. -/
theorem forall_iteratedDeriv_eq_of_first_deriv_eq {n : ℕ} (μ θ : Fin n → ℝ)
    {φ ψ : ℝ → ℂ} (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ 0) (hψ : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0)
    (hφ0 : φ 0 = 1) (hψ0 : ψ 0 = 1) (h1 : iteratedDeriv 1 φ 0 = iteratedDeriv 1 ψ 0)
    (heq_φ : ∀ t : ℝ, ∏ k : Fin n, φ (μ k * t) = ∑ k : Fin n, (θ k : ℂ) * φ (μ k * t))
    (heq_ψ : ∀ t : ℝ, ∏ k : Fin n, ψ (μ k * t) = ∑ k : Fin n, (θ k : ℂ) * ψ (μ k * t))
    (hne : ∀ m : ℕ, 2 ≤ m → ∑ k : Fin n, θ k * μ k ^ m ≠ ∑ k : Fin n, μ k ^ m) :
    ∀ m : ℕ, iteratedDeriv m φ 0 = iteratedDeriv m ψ 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m'
    · simp [hφ0, hψ0]
    · exact h1
    · exact iteratedDeriv_eq_of_functional_eq_step μ θ hφ hψ hφ0 hψ0 heq_φ heq_ψ ih
        (hne (m' + 2) (by omega))

/-- Laplace-case derivative uniqueness: when `∑ k, θ k * μ k ^ (2 * r + 1) ≠ ∑ k, μ k ^ (2 * r + 1)`
for all `r ≥ 0` and `∑ k, θ k * μ k ^ (2 * r) ≠ ∑ k, μ k ^ (2 * r)` for all `r ≥ 2`, two solutions
with `φ 0 = ψ 0 = 1` and `iteratedDeriv 2 φ 0 = iteratedDeriv 2 ψ 0` have identical derivatives of
all orders at `0`. -/
theorem forall_iteratedDeriv_eq_of_second_deriv_eq {n : ℕ} (μ θ : Fin n → ℝ)
    {φ ψ : ℝ → ℂ} (hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ 0) (hψ : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0)
    (hφ0 : φ 0 = 1) (hψ0 : ψ 0 = 1) (h2 : iteratedDeriv 2 φ 0 = iteratedDeriv 2 ψ 0)
    (heq_φ : ∀ t : ℝ, ∏ k : Fin n, φ (μ k * t) = ∑ k : Fin n, (θ k : ℂ) * φ (μ k * t))
    (heq_ψ : ∀ t : ℝ, ∏ k : Fin n, ψ (μ k * t) = ∑ k : Fin n, (θ k : ℂ) * ψ (μ k * t))
    (hne_odd : ∀ r : ℕ, ∑ k : Fin n, θ k * μ k ^ (2 * r + 1) ≠ ∑ k : Fin n, μ k ^ (2 * r + 1))
    (hne_even : ∀ r : ℕ, 2 ≤ r → ∑ k : Fin n, θ k * μ k ^ (2 * r) ≠ ∑ k : Fin n, μ k ^ (2 * r)) :
    ∀ m : ℕ, iteratedDeriv m φ 0 = iteratedDeriv m ψ 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h2r : r + r = 2 * r := by ring
      rw [h2r]
      rcases r with _ | _ | r'
      · simp [hφ0, hψ0]
      · exact h2
      · exact iteratedDeriv_eq_of_functional_eq_step μ θ hφ hψ hφ0 hψ0 heq_φ heq_ψ
          (fun j hj ↦ ih j (by omega)) (hne_even (r' + 2) (by omega))
    · exact iteratedDeriv_eq_of_functional_eq_step μ θ hφ hψ hφ0 hψ0 heq_φ heq_ψ ih
        (hne_odd r)

end Papers.arxiv_2203_10495
