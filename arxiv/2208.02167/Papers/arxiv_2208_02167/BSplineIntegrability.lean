module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02167.PoissonDividedDiff

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrability of the Torus B-Spline with Respect to Its Knots

This module proves Proposition 3.1 of Buhmann--Jäger--Xu (`arXiv:2208.02167v1`): for every
$d \ge 2$ and every $u \in \mathbb{R}$, the torus B-spline
$\theta \mapsto M_{d-1}(u \mid \cos\theta_1, \ldots, \cos\theta_d)$ belongs to $L^1(\mathbb{T}^d)$.
We also establish almost-everywhere knot separation on $\mathbb{T}^d$, joint integrability on
$(-1, 1] \times \mathbb{T}^d$ (for Tonelli/Fubini in Theorem 3.3), the coordinate-projection
recurrence bound
$M_{m+1}(u \mid \cos\theta) \le \sum_j M_m(u \mid \cos(\theta \circ j.\mathrm{succAbove}))$,
and the cosine-parametrized torus B-spline
$\mathcal{M}_d(\alpha; \theta) := M_{d-1}(\cos\alpha \mid \cos\theta_1, \dots, \cos\theta_d)$.

## Main declarations

* `measurePreserving_proj_succAbove`, `measurePreserving_mkPi_box`,
  `integrable_torusMeasure_of_box`: Haar measure-preservation and box-integrability
  helpers on `Torus d`.
* `ae_injective_cosCircle`, `ae_exists_cosCircle_ne`,
  `ae_cosCircle_gt_neg_one`: almost-everywhere knot separation on $\mathbb{T}^d$.
* `integrable_uncurry_torusBSpline`: joint integrability of
  $(u, \theta) \mapsto M_{d-1}(u \mid \cos\theta)$ on $(-1, 1] \times \mathbb{T}^d$ for $d \ge 2$.
* `torusBSpline_succ_le_sum`: coordinate-projection recurrence bound.
* `integrable_torusBSpline`, `torusBSpline_ae_eq_zero_of_notMem_Ioo`,
  `integrable_torusBSpline_all`: Proposition 3.1
  ($M_{d-1}(u \mid \cos\cdot) \in L^1(\mathbb{T}^d)$).
* `cosTorBSpline`, `cosTorBSpline_def`,
  `cosTorBSpline_apply`, `cosTorBSpline_nonneg`,
  `cosTorBSpline_comp_perm`, `cosTorBSpline_comp_neg`,
  `integrable_cosTorBSpline`: cosine-parametrized torus B-spline
  $\mathcal{M}_d(\alpha; \theta)$ and its integrability.

## Source correspondence

* `main.tex` (Section 3, lines 502–559):
  - Definition of $\mathcal{M}_d(\alpha; \theta)$ (line 508): `cosTorBSpline`,
    `cosTorBSpline_def`, `cosTorBSpline_apply`,
    `cosTorBSpline_nonneg`, `cosTorBSpline_comp_perm`,
    `cosTorBSpline_comp_neg`.
  - Proposition 3.1 (lines 513–558): `integrable_torusBSpline`,
    `integrable_torusBSpline_all`, `integrable_cosTorBSpline`.

-/

public section

noncomputable section

open Finset Filter MeasureTheory Set Topology
open scoped ENNReal Nat Pointwise Real

namespace Papers.arxiv_2208_02167

private local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma haarAddCircle_singleton_eq_zero (x : AddCircle (2 * Real.pi)) :
    (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) {x} = 0 := by
  have hv := AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi)
  have h0 : (volume : Measure (AddCircle (2 * Real.pi))) {x} = 0 := by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall, mul_zero,
      min_eq_right Real.two_pi_pos.le, ENNReal.ofReal_zero]
  rw [hv, smul_apply, smul_eq_mul, mul_eq_zero] at h0
  exact h0.resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'

/-- Coordinate projection `θ ↦ θ ∘ j.succAbove` preserves `torusMeasure`. -/
theorem measurePreserving_proj_succAbove (d : ℕ) (j : Fin (d + 1)) :
    MeasurePreserving (fun θ : Torus (d + 1) ↦ θ ∘ j.succAbove)
      (torusMeasure (d + 1)) (torusMeasure d) := by
  rw [torusMeasure_def, torusMeasure_def]
  have h1 := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) j
  have h2 := MeasureTheory.measurePreserving_snd
    (μ := @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
    (ν := Measure.pi fun _ : Fin d ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
  exact h2.comp h1

private lemma measurePreserving_eval (d : ℕ) (i : Fin d) :
    MeasurePreserving (fun θ : Torus d ↦ θ i) (torusMeasure d)
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [torusMeasure_def]
    have h1 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) i
    have h2 := MeasureTheory.measurePreserving_fst
      (μ := @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
      (ν := Measure.pi fun _ : Fin m ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
    exact h2.comp h1

private lemma cosCircle_eq_cosCircle_iff (x y : AddCircle (2 * Real.pi)) :
    cosCircle x = cosCircle y ↔ x = y ∨ x = -y := by
  induction x using QuotientAddGroup.induction_on with
  | H s =>
    induction y using QuotientAddGroup.induction_on with
    | H t =>
      rw [cosCircle_coe, cosCircle_coe, ← QuotientAddGroup.mk_neg, QuotientAddGroup.eq,
        QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff]
      constructor
      · intro h
        rw [Real.cos_eq_cos_iff] at h
        rcases h with ⟨k, hk | hk⟩
        · left; refine ⟨k, ?_⟩
          rw [zsmul_eq_mul]; linarith
        · right; refine ⟨-k, ?_⟩
          rw [zsmul_eq_mul]; push_cast; linarith
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · rw [zsmul_eq_mul] at hk
          have ht : t = s + (k : ℝ) * (2 * Real.pi) := by linarith
          rw [ht, Real.cos_add_int_mul_two_pi]
        · rw [zsmul_eq_mul] at hk
          have ht : t = -s - (k : ℝ) * (2 * Real.pi) := by linarith
          rw [ht, sub_eq_add_neg, show -((k : ℝ) * (2 * Real.pi)) = ((-k : ℤ) : ℝ) * (2 * Real.pi)
            by push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]

private lemma ae_cosCircle_ne_pair {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∀ᵐ θ ∂torusMeasure d, cosCircle (θ i) ≠ cosCircle (θ j) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) i
    obtain ⟨k, hk⟩ : ∃ k : Fin m, i.succAbove k = j := Fin.exists_succAbove_eq hij.symm
    let S : Set (Torus (m + 1)) := {θ | cosCircle (θ i) = cosCircle (θ j)}
    have hS_meas : MeasurableSet S :=
      isClosed_eq (continuous_cosCircle.comp (continuous_apply i))
        (continuous_cosCircle.comp (continuous_apply j)) |>.measurableSet
    rw [ae_iff]
    change torusMeasure (m + 1) {θ | ¬cosCircle (θ i) ≠ cosCircle (θ j)} = 0
    have hset : {θ : Torus (m + 1) | ¬cosCircle (θ i) ≠ cosCircle (θ j)} = S := by
      ext θ; simp [S]
    rw [hset, torusMeasure_def]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ AddCircle (2 * Real.pi)) i
    let T : Set (AddCircle (2 * Real.pi) × Torus m) :=
      {p | p.1 = p.2 k ∨ p.1 = -(p.2 k)}
    have hpre : e ⁻¹' T = S := by
      ext θ
      have he1 : (e θ).1 = θ i := rfl
      have he2 : (e θ).2 k = θ j := by
        change θ (i.succAbove k) = θ j
        rw [hk]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, S, he1, he2,
        cosCircle_eq_cosCircle_iff]
    have hT_eq : T = {p : AddCircle (2 * Real.pi) × Torus m | p.1 = p.2 k} ∪
        {p : AddCircle (2 * Real.pi) × Torus m | p.1 = -(p.2 k)} := rfl
    have hT_meas : MeasurableSet T := by
      rw [hT_eq]
      have hf1 : Continuous fun p : AddCircle (2 * Real.pi) × Torus m ↦ p.1 := continuous_fst
      exact (isClosed_eq hf1 ((continuous_apply k).comp continuous_snd) |>.union
        (isClosed_eq hf1 (((continuous_apply k).comp continuous_snd).neg))).measurableSet
    rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet, Measure.prod_apply_symm hT_meas]
    have hfib (ψ : Torus m) :
        (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)
          ((Prod.mk · ψ) ⁻¹' T) = 0 := by
      have heq : (Prod.mk · ψ) ⁻¹' T = {ψ k} ∪ {-(ψ k)} := by ext x; simp [T, or_comm]
      rw [heq]
      exact le_antisymm ((measure_union_le _ _).trans (by
        rw [haarAddCircle_singleton_eq_zero, haarAddCircle_singleton_eq_zero, add_zero]))
        zero_le
    simp [hfib]

/-! ### 1. Almost-everywhere knot separation and joint integrability -/

/-- Almost every `θ : Torus d` has pairwise distinct cosine knots `cosCircle (θ i)`. -/
theorem ae_injective_cosCircle (d : ℕ) :
    ∀ᵐ θ ∂torusMeasure d, Function.Injective (fun i : Fin d ↦ cosCircle (θ i)) := by
  have hall : ∀ᵐ θ ∂torusMeasure d, ∀ p : Fin d × Fin d,
      p.1 ≠ p.2 → cosCircle (θ p.1) ≠ cosCircle (θ p.2) :=
    ae_all_iff.mpr fun p ↦ by
      by_cases hp : p.1 = p.2
      · exact .of_forall fun _ h ↦ absurd hp h
      · exact (ae_cosCircle_ne_pair hp).mono fun _ h _ ↦ h
  exact hall.mono fun θ h i j hij ↦ by_contra fun hne ↦ h (i, j) hne hij

/-- For `2 ≤ d`, almost every `θ : Torus d` has at least two distinct cosine knots. -/
theorem ae_exists_cosCircle_ne {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ θ ∂torusMeasure d, ∃ i j : Fin d, cosCircle (θ i) ≠ cosCircle (θ j) :=
  (ae_injective_cosCircle d).mono fun θ hinj ↦
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hinj.ne (by simp [Fin.ext_iff])⟩

/-- Almost every `θ : Torus d` avoids `-1` in every cosine coordinate. -/
theorem ae_cosCircle_gt_neg_one (d : ℕ) :
    ∀ᵐ θ ∂torusMeasure d, ∀ i : Fin d, -1 < cosCircle (θ i) := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hmp := measurePreserving_eval d i
  rw [ae_iff]
  have hpre : {θ : Torus d | ¬(-1 < cosCircle (θ i))} =
      (fun θ : Torus d ↦ θ i) ⁻¹' {(Real.pi : AddCircle (2 * Real.pi))} := by
    ext θ
    simp only [Set.mem_ofPred_eq, not_lt, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hle
      have heq : cosCircle (θ i) = -1 := le_antisymm hle (cosCircle_mem_Icc (θ i)).1
      rw [show (-1 : ℝ) = cosCircle (Real.pi : AddCircle (2 * Real.pi)) by
        rw [cosCircle_coe, Real.cos_pi], cosCircle_eq_cosCircle_iff] at heq
      rcases heq with h | h
      · exact h
      · rw [h, ← QuotientAddGroup.mk_neg]; symm
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        exact ⟨-1, by rw [zsmul_eq_mul]; push_cast; ring⟩
    · intro h; rw [h, cosCircle_coe, Real.cos_pi]
  rw [hpre, hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    haarAddCircle_singleton_eq_zero]

/-- **Joint integrability of `torusBSpline d` on `(-1, 1] × Torus d`:** for `2 ≤ d`,
`(u, θ) ↦ torusBSpline d u θ` is integrable on `Ioc (-1) 1 × Torus d`. -/
theorem integrable_uncurry_torusBSpline {d : ℕ} (hd : 2 ≤ d) :
    Integrable (Function.uncurry (torusBSpline d))
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (torusMeasure d)) := by
  have hmeas : Measurable (Function.uncurry (torusBSpline d)) := measurable_torusBSpline d
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := Function.uncurry (torusBSpline d))
    (.of_forall fun p ↦ torusBSpline_nonneg d p.1 p.2)]
  rw [MeasureTheory.lintegral_prod_symm _ hmeas.ennreal_ofReal.aemeasurable]
  have hae_int : ∀ᵐ θ ∂torusMeasure d,
      ∫⁻ u in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal (Function.uncurry (torusBSpline d) (u, θ)) =
        ENNReal.ofReal ((((d - 1)! : ℕ) : ℝ)⁻¹) := by
    filter_upwards [ae_exists_cosCircle_ne hd] with θ hne
    have hi : IntegrableOn (fun u : ℝ ↦ torusBSpline d u θ) (Set.Ioc (-1 : ℝ) 1) volume :=
      (integrable_torusBSpline_left d θ).integrableOn
    simp only [Function.uncurry_apply_pair]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun u ↦ torusBSpline_nonneg d u θ),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral_torusBSpline_eq_inv_factorial hd hne]
  rw [lintegral_congr_ae hae_int, lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

/-! ### 2. Coordinate-projection recurrence bound and integrability -/

private lemma exists_perm_init_comp_sort {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) :
    ∃ τ : Equiv.Perm (Fin (m + 1)),
      (fun i : Fin (m + 1) ↦ σ i.castSucc) = (σ (Fin.last (m + 1))).succAbove ∘ τ := by
  let j₁ : Fin (m + 2) := σ (Fin.last (m + 1))
  have hne : ∀ i : Fin (m + 1), σ i.castSucc ≠ j₁ := fun i h ↦
    (Fin.castSucc_lt_last i).ne (σ.injective h)
  let f : Fin (m + 1) → Fin (m + 1) := fun i ↦ (Fin.exists_succAbove_eq (hne i)).choose
  have hf_spec : ∀ i : Fin (m + 1), j₁.succAbove (f i) = σ i.castSucc := fun i ↦
    (Fin.exists_succAbove_eq (hne i)).choose_spec
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have h := congrArg j₁.succAbove hab
    rw [hf_spec a, hf_spec b] at h
    exact Fin.castSucc_injective _ (σ.injective h)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
    funext fun i ↦ (hf_spec i).symm⟩

private lemma exists_perm_tail_comp_sort {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) :
    ∃ τ : Equiv.Perm (Fin (m + 1)),
      (fun i : Fin (m + 1) ↦ σ i.succ) = (σ 0).succAbove ∘ τ := by
  let j₀ : Fin (m + 2) := σ 0
  have hne : ∀ i : Fin (m + 1), σ i.succ ≠ j₀ := fun i h ↦
    Fin.succ_ne_zero i (σ.injective h)
  let f : Fin (m + 1) → Fin (m + 1) := fun i ↦ (Fin.exists_succAbove_eq (hne i)).choose
  have hf_spec : ∀ i : Fin (m + 1), j₀.succAbove (f i) = σ i.succ := fun i ↦
    (Fin.exists_succAbove_eq (hne i)).choose_spec
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have h := congrArg j₀.succAbove hab
    rw [hf_spec a, hf_spec b] at h
    exact Fin.succ_injective _ (σ.injective h)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
    funext fun i ↦ (hf_spec i).symm⟩

/-- **Coordinate-projection recurrence bound for `torusBSpline`:** for `1 ≤ m`, `u : ℝ`, and
`θ : Torus (m + 2)`,
`torusBSpline (m + 2) u θ ≤ ∑ j : Fin (m + 2), torusBSpline (m + 1) u (θ ∘ j.succAbove)`. -/
theorem torusBSpline_succ_le_sum {m : ℕ} (hm : 1 ≤ m) (u : ℝ) (θ : Torus (m + 2)) :
    torusBSpline (m + 2) u θ ≤
      ∑ j : Fin (m + 2), torusBSpline (m + 1) u (θ ∘ j.succAbove) := by
  let x : Fin (m + 2) → ℝ := fun i ↦ cosCircle (θ i)
  let σ : Equiv.Perm (Fin (m + 2)) := Tuple.sort x
  let y : Fin (m + 2) → ℝ := x ∘ σ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  rw [torusBSpline_succ, ← peanoBSpline_comp_equiv (m + 1) u x σ]
  by_cases heq : y 0 = y (Fin.last (m + 1))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [peanoBSpline_eq_sortedPeanoBSpline_of_monotone hy_mono, sortedPeanoBSpline_succ_succ]
    simp only [heq.symm, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ ↦ torusBSpline_nonneg (k + 2) u _
  · have hlt : y 0 < y (Fin.last (m + 1)) := lt_of_le_of_ne (hy_mono (Fin.zero_le _)) heq
    have hstep := peanoBSpline_succ_le_add_of_monotone' hm hy_mono hlt u
    obtain ⟨τ₁, hτ₁⟩ := exists_perm_init_comp_sort σ
    obtain ⟨τ₀, hτ₀⟩ := exists_perm_tail_comp_sort σ
    have hinit_eq : peanoBSpline m u (Fin.init y) =
        torusBSpline (m + 1) u (θ ∘ (σ (Fin.last (m + 1))).succAbove) := by
      have hfun : Fin.init y =
          (fun i ↦ cosCircle ((θ ∘ (σ (Fin.last (m + 1))).succAbove) i)) ∘ τ₁ :=
        funext fun i ↦ by
          simp only [Fin.init, y, x, Function.comp_apply]
          exact congrArg (fun k ↦ cosCircle (θ k)) (congrFun hτ₁ i)
      rw [hfun, peanoBSpline_comp_equiv, torusBSpline_succ]
    have htail_eq : peanoBSpline m u (Fin.tail y) =
        torusBSpline (m + 1) u (θ ∘ (σ 0).succAbove) := by
      have hfun : Fin.tail y = (fun i ↦ cosCircle ((θ ∘ (σ 0).succAbove) i)) ∘ τ₀ :=
        funext fun i ↦ by
          simp only [Fin.tail, y, x, Function.comp_apply]
          exact congrArg (fun k ↦ cosCircle (θ k)) (congrFun hτ₀ i)
      rw [hfun, peanoBSpline_comp_equiv, torusBSpline_succ]
    have hjne : σ (Fin.last (m + 1)) ≠ σ 0 := σ.injective.ne Fin.last_pos.ne'
    calc peanoBSpline (m + 1) u y
        ≤ peanoBSpline m u (Fin.init y) + peanoBSpline m u (Fin.tail y) := hstep
      _ = torusBSpline (m + 1) u (θ ∘ (σ (Fin.last (m + 1))).succAbove) +
            torusBSpline (m + 1) u (θ ∘ (σ 0).succAbove) := by rw [hinit_eq, htail_eq]
      _ = ∑ j ∈ ({σ (Fin.last (m + 1)), σ 0} : Finset (Fin (m + 2))),
            torusBSpline (m + 1) u (θ ∘ j.succAbove) :=
          (Finset.sum_pair (f := fun j : Fin (m + 2) ↦
            torusBSpline (m + 1) u (θ ∘ j.succAbove)) hjne).symm
      _ ≤ ∑ j : Fin (m + 2), torusBSpline (m + 1) u (θ ∘ j.succAbove) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ torusBSpline_nonneg (m + 1) u _

/-- Quotient projection from `(-π, π]^d` onto `Torus d` pushes Lebesgue measure to
`(2π)^d • torusMeasure d`. -/
theorem measurePreserving_mkPi_box (d : ℕ) :
    MeasurePreserving
      (fun x : Fin d → ℝ ↦ (fun i ↦ (x i : AddCircle (2 * Real.pi)) : Torus d))
      ((volume : Measure (Fin d → ℝ)).restrict
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi))
      ((ENNReal.ofReal (2 * Real.pi) ^ d) • torusMeasure d) := by
  have hvol : (Measure.pi fun _ : Fin d ↦ (volume : Measure (AddCircle (2 * Real.pi)))) =
      (ENNReal.ofReal (2 * Real.pi) ^ d) • torusMeasure d := by
    rw [torusMeasure_def]
    refine Measure.pi_eq fun s _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.pi_pi,
      AddCircle.volume_eq_smul_haarAddCircle, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have h1d : MeasurePreserving (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi)))
      ((volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi))
      (volume : Measure (AddCircle (2 * Real.pi))) := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  have hpi := MeasureTheory.measurePreserving_pi
    (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi))
    (fun _ : Fin d ↦ (volume : Measure (AddCircle (2 * Real.pi))))
    (fun _ ↦ h1d)
  rw [← Measure.restrict_pi_pi, hvol] at hpi
  exact hpi

/-- Box-integrability criterion on `(-π, π]^d` for `Integrable f (torusMeasure d)`. -/
theorem integrable_torusMeasure_of_box {d : ℕ} {f : Torus d → ℝ}
    (hf_meas : Measurable f)
    (hbox : IntegrableOn (fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : AddCircle (2 * Real.pi))))
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi) volume) :
    Integrable f (torusMeasure d) := by
  have hmp := measurePreserving_mkPi_box d
  have hsmul : Integrable f ((ENNReal.ofReal (2 * Real.pi) ^ d) • torusMeasure d) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← hmp.lintegral_comp hf_meas.eNorm]
    exact hbox.2
  have hc_ne0 : ENNReal.ofReal (2 * Real.pi) ^ d ≠ 0 :=
    pow_ne_zero d (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hc_neTop : ENNReal.ofReal (2 * Real.pi) ^ d ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  exact (integrable_smul_measure hc_ne0 hc_neTop).mp hsmul

private lemma sin_ge_two_div_pi_min {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    2 / Real.pi * min x (Real.pi - x) ≤ Real.sin x := by
  by_cases hhalf : x ≤ Real.pi / 2
  · rw [min_eq_left (by linarith)]
    exact Real.mul_le_sin hx0 hhalf
  · rw [min_eq_right (by linarith), ← Real.sin_pi_sub x]
    exact Real.mul_le_sin (by linarith) (by linarith)

private lemma cos_sub_cos_ge {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (hlt : t₁ ≤ t₂) (ht₂pi : t₂ ≤ Real.pi) :
    (4 / Real.pi ^ 2) * (t₂ - t₁) * min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) ≤
      Real.cos t₁ - Real.cos t₂ := by
  have htrig : Real.cos t₁ - Real.cos t₂ =
      2 * Real.sin ((t₂ - t₁) / 2) * Real.sin ((t₂ + t₁) / 2) := by
    have h := Real.cos_sub_cos t₁ t₂
    rw [show (t₁ - t₂) / 2 = -((t₂ - t₁) / 2) by ring, show (t₁ + t₂) / 2 = (t₂ + t₁) / 2 by ring,
      Real.sin_neg] at h
    linarith
  have hs1 : 2 / Real.pi * ((t₂ - t₁) / 2) ≤ Real.sin ((t₂ - t₁) / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hs2 : 2 / Real.pi * min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) ≤
      Real.sin ((t₂ + t₁) / 2) :=
    sin_ge_two_div_pi_min (by linarith) (by linarith)
  have hmin_nn : 0 ≤ min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) :=
    le_min (by linarith) (by linarith)
  rw [htrig]
  calc (4 / Real.pi ^ 2) * (t₂ - t₁) * min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2)
      = 2 * (2 / Real.pi * ((t₂ - t₁) / 2)) *
          (2 / Real.pi * min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2)) := by ring
    _ ≤ 2 * Real.sin ((t₂ - t₁) / 2) * Real.sin ((t₂ + t₁) / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 zero_le_two) hs2 (by positivity)
          (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))

private lemma integrableOn_rpow_neg_half_abs_sub {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) :
    IntegrableOn (fun t : ℝ ↦ |(α - |t|)| ^ (-(1 / 2 : ℝ)))
      (Set.Ioc (-Real.pi) Real.pi) volume := by
  have hsplit : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
    (Set.Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le).symm
  rw [hsplit]
  have hpos_half : IntegrableOn (fun t : ℝ ↦ |α - t| ^ (-(1 / 2 : ℝ)))
      (Set.Ioc 0 Real.pi) volume := by
    have hsplit2 : Set.Ioc 0 Real.pi = Set.Ioc 0 α ∪ Set.Ioc α Real.pi :=
      (Set.Ioc_union_Ioc_eq_Ioc hα0.le hαpi.le).symm
    rw [hsplit2]
    refine IntegrableOn.union ?_ ?_
    · have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 0 α :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 := h1.comp_sub_left α
      rw [sub_zero, sub_self] at h2
      have h3 : IntegrableOn (fun t : ℝ ↦ (α - t) ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 α) volume :=
        h2.symm.1
      refine h3.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    · have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 0 (Real.pi - α) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 := h1.comp_sub_right α
      rw [zero_add, sub_add_cancel] at h2
      have h3 : IntegrableOn (fun t : ℝ ↦ (t - α) ^ (-(1 / 2 : ℝ))) (Set.Ioc α Real.pi) volume :=
        h2.1
      refine h3.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
  refine IntegrableOn.union ?_ ?_
  · have hneg := (IntegrableOn.comp_neg (f := fun t : ℝ ↦ |α - t| ^ (-(1 / 2 : ℝ))) hpos_half)
    have hset : -Set.Ioc 0 Real.pi = Set.Ico (-Real.pi) 0 := by
      ext t; simp
    rw [hset] at hneg
    have hneg_ioc : IntegrableOn (fun t : ℝ ↦ |α - -t| ^ (-(1 / 2 : ℝ)))
        (Set.Ioc (-Real.pi) 0) volume :=
      hneg.congr_set_ae Ico_ae_eq_Ioc.symm
    refine hneg_ioc.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    rw [abs_of_nonpos ht.2]
  · refine hpos_half.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    rw [abs_of_nonneg ht.1.le]

private lemma integrable_torusBSpline_two {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable (torusBSpline 2 u) (torusMeasure 2) := by
  have hmeas : Measurable (torusBSpline 2 u) :=
    (measurable_torusBSpline 2).comp (measurable_const.prodMk measurable_id)
  refine integrable_torusMeasure_of_box hmeas ?_
  set α : ℝ := Real.arccos u
  have hα0 : 0 < α := Real.arccos_pos.mpr hu.2
  have hαpi : α < Real.pi := Real.arccos_lt_pi.mpr hu.1
  have hu_eq : u = Real.cos α := (Real.cos_arccos hu.1.le hu.2.le).symm
  let c : ℝ := min (α / 2) ((Real.pi - α) / 2)
  have hc_pos : 0 < c := lt_min (half_pos hα0) (half_pos (sub_pos.mpr hαpi))
  let C : ℝ := Real.pi ^ 2 / (8 * c)
  have hC_pos : 0 < C := by positivity
  let g : ℝ → ℝ := fun t ↦ |(α - |t|)| ^ (-(1 / 2 : ℝ))
  have hg_int : IntegrableOn g (Set.Ioc (-Real.pi) Real.pi) volume :=
    integrableOn_rpow_neg_half_abs_sub hα0 hαpi
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp_e : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hbox_eq : Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioc (-Real.pi) Real.pi) =
      e ⁻¹' (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) := by
    ext x
    simp only [Set.mem_univ_pi, Set.mem_preimage, Set.mem_prod, e,
      MeasurableEquiv.finTwoArrow_apply]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ C * (g p.1 * g p.2))
      (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact (hg_int.mul_prod hg_int).const_mul C
  have hdom_int : IntegrableOn (fun x : Fin 2 → ℝ ↦ C * (g (x 0) * g (x 1)))
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (-Real.pi) Real.pi) volume := by
    rw [hbox_eq]
    have h := hmp_e.integrableOn_comp_preimage (s := Set.Ioc (-Real.pi) Real.pi ×ˢ
        Set.Ioc (-Real.pi) Real.pi) (f := fun p : ℝ × ℝ ↦ C * (g p.1 * g p.2))
        e.measurableEmbedding
    exact h.mpr hprod_int
  have hmeas_box : AEStronglyMeasurable
      (fun x : Fin 2 → ℝ ↦ torusBSpline 2 u (fun i ↦ (x i : AddCircle (2 * Real.pi))))
      (volume.restrict (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (-Real.pi) Real.pi)) := by
    have hmk : Measurable fun x : Fin 2 → ℝ ↦
        (fun i : Fin 2 ↦ (x i : AddCircle (2 * Real.pi))) :=
      Measurable.of_eval fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)
    exact (hmeas.comp hmk).aestronglyMeasurable
  refine hdom_int.mono' hmeas_box ?_
  have hae_ne : ∀ᵐ x : Fin 2 → ℝ ∂volume, |x 0| ≠ α ∧ |x 1| ≠ α := by
    have h1 (i : Fin 2) : ∀ᵐ x : Fin 2 → ℝ ∂volume, |x i| ≠ α := by
      have ha1 : ∀ᵐ x : Fin 2 → ℝ ∂volume, x i ≠ α :=
        MeasureTheory.Measure.ae_eval_ne (fun _ : Fin 2 ↦ (volume : Measure ℝ)) i α
      have ha2 : ∀ᵐ x : Fin 2 → ℝ ∂volume, x i ≠ -α :=
        MeasureTheory.Measure.ae_eval_ne (fun _ : Fin 2 ↦ (volume : Measure ℝ)) i (-α)
      filter_upwards [ha1, ha2] with x hx1 hx2
      intro habs
      rcases abs_eq hα0.le |>.mp habs with h | h <;> contradiction
    exact (h1 0).and (h1 1)
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc),
    ae_restrict_of_ae hae_ne] with x hx ⟨hne0, hne1⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (torusBSpline_nonneg 2 u _)]
  have hpair (t₁ t₂ : ℝ) (ht₁ : t₁ ∈ Set.Icc 0 Real.pi) (ht₂ : t₂ ∈ Set.Icc 0 Real.pi)
      (h1 : t₁ < α) (h2 : α < t₂) :
      (Real.cos t₁ - Real.cos t₂)⁻¹ ≤
        C * (|α - t₁| ^ (-(1 / 2 : ℝ)) * |α - t₂| ^ (-(1 / 2 : ℝ))) := by
    have hcos_gt : Real.cos t₂ < Real.cos t₁ :=
      Real.strictAntiOn_cos ht₁ ht₂ (h1.trans h2)
    have hmin_ge : c ≤ min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) :=
      le_min ((min_le_left _ _).trans (by linarith [ht₁.1]))
        ((min_le_right _ _).trans (by linarith [ht₂.2]))
    have hcos_lb := cos_sub_cos_ge ht₁.1 (h1.trans h2).le ht₂.2
    have hdiff_lb : 2 * Real.sqrt ((α - t₁) * (t₂ - α)) ≤ t₂ - t₁ := by
      have hsq : 0 ≤ (Real.sqrt (α - t₁) - Real.sqrt (t₂ - α)) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt (sub_nonneg.mpr h1.le), Real.sq_sqrt (sub_nonneg.mpr h2.le),
        mul_assoc, ← Real.sqrt_mul (sub_nonneg.mpr h1.le)] at hsq
      linarith
    have hsqrt_pos : 0 < Real.sqrt ((α - t₁) * (t₂ - α)) :=
      Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2))
    have hprod_lb : (8 * c / Real.pi ^ 2) * Real.sqrt ((α - t₁) * (t₂ - α)) ≤
        Real.cos t₁ - Real.cos t₂ := by
      have h1' : (4 / Real.pi ^ 2) * (2 * Real.sqrt ((α - t₁) * (t₂ - α))) * c ≤
          (4 / Real.pi ^ 2) * (t₂ - t₁) * min ((t₂ + t₁) / 2) (Real.pi - (t₂ + t₁) / 2) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hdiff_lb (div_nonneg (by norm_num) (sq_nonneg Real.pi)))
          hmin_ge hc_pos.le
          (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg Real.pi))
            (sub_nonneg.mpr (h1.trans h2).le))
      have h2' : (8 * c / Real.pi ^ 2) * Real.sqrt ((α - t₁) * (t₂ - α)) =
          (4 / Real.pi ^ 2) * (2 * Real.sqrt ((α - t₁) * (t₂ - α))) * c := by ring
      rw [h2']
      exact h1'.trans hcos_lb
    have hinv_le : (Real.cos t₁ - Real.cos t₂)⁻¹ ≤
        ((8 * c / Real.pi ^ 2) * Real.sqrt ((α - t₁) * (t₂ - α)))⁻¹ :=
      inv_anti₀ (mul_pos (div_pos (mul_pos (by norm_num) hc_pos) (sq_pos_of_pos Real.pi_pos))
        hsqrt_pos) hprod_lb
    refine hinv_le.trans_eq ?_
    rw [abs_of_pos (sub_pos.mpr h1), abs_sub_comm α t₂, abs_of_pos (sub_pos.mpr h2),
      Real.rpow_neg (sub_nonneg.mpr h1.le), Real.rpow_neg (sub_nonneg.mpr h2.le),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← mul_inv,
      ← Real.sqrt_mul (sub_nonneg.mpr h1.le), mul_inv, inv_div]
  set t₀ : ℝ := |x 0|
  set t₁ : ℝ := |x 1|
  have ht₀ : t₀ ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg _, abs_le.mpr ⟨(hx 0 (Set.mem_univ 0)).1.le, (hx 0 (Set.mem_univ 0)).2⟩⟩
  have ht₁ : t₁ ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg _, abs_le.mpr ⟨(hx 1 (Set.mem_univ 1)).1.le, (hx 1 (Set.mem_univ 1)).2⟩⟩
  have hcos_eq (i : Fin 2) : cosCircle (x i : AddCircle (2 * Real.pi)) = Real.cos |x i| := by
    rw [cosCircle_coe, Real.cos_abs]
  have hbs_eq : torusBSpline 2 u (fun i ↦ (x i : AddCircle (2 * Real.pi))) =
      peanoBSpline 1 (Real.cos α) ![Real.cos t₀, Real.cos t₁] := by
    rw [torusBSpline_succ, hu_eq]; congr 1; ext i; fin_cases i <;> simp [hcos_eq, t₀, t₁]
  rw [hbs_eq]
  have hrhs_nn : 0 ≤ C * (g (x 0) * g (x 1)) := by
    dsimp only [g]; exact mul_nonneg hC_pos.le (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _))
  rcases lt_or_gt_of_ne hne0 with h0lt | h0gt <;> rcases lt_or_gt_of_ne hne1 with h1lt | h1gt
  · have hc0 : Real.cos α < Real.cos t₀ := Real.strictAntiOn_cos ht₀ ⟨hα0.le, hαpi.le⟩ h0lt
    have hc1 : Real.cos α < Real.cos t₁ := Real.strictAntiOn_cos ht₁ ⟨hα0.le, hαpi.le⟩ h1lt
    have h0 : peanoBSpline 1 (Real.cos α) ![Real.cos t₀, Real.cos t₁] = 0 :=
      peanoBSpline_eq_zero_of_notMem_Icc le_rfl (a := min (Real.cos t₀) (Real.cos t₁))
        (b := max (Real.cos t₀) (Real.cos t₁))
        (fun i ↦ by fin_cases i <;> simp)
        (Or.inl (lt_min hc0 hc1))
    rw [h0]; exact hrhs_nn
  · have hc0 : Real.cos α < Real.cos t₀ := Real.strictAntiOn_cos ht₀ ⟨hα0.le, hαpi.le⟩ h0lt
    have hc1 : Real.cos t₁ < Real.cos α := Real.strictAntiOn_cos ⟨hα0.le, hαpi.le⟩ ht₁ h1gt
    rw [peanoBSpline_one_of_ne (by simp; linarith : (![Real.cos t₀, Real.cos t₁] : Fin 2 → ℝ) 0 ≠
      ![Real.cos t₀, Real.cos t₁] 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_eq_right (hc1.trans hc0).le,
      max_eq_left (hc1.trans hc0).le, hc1.le, hc0, and_self, ↓reduceIte,
      abs_of_neg (sub_neg.mpr (hc1.trans hc0)), neg_sub]
    exact hpair t₀ t₁ ht₀ ht₁ h0lt h1gt
  · have hc0 : Real.cos t₀ < Real.cos α := Real.strictAntiOn_cos ⟨hα0.le, hαpi.le⟩ ht₀ h0gt
    have hc1 : Real.cos α < Real.cos t₁ := Real.strictAntiOn_cos ht₁ ⟨hα0.le, hαpi.le⟩ h1lt
    rw [peanoBSpline_one_of_ne (by simp; linarith : (![Real.cos t₀, Real.cos t₁] : Fin 2 → ℝ) 0 ≠
      ![Real.cos t₀, Real.cos t₁] 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_eq_left (hc0.trans hc1).le,
      max_eq_right (hc0.trans hc1).le, hc0.le, hc1, and_self, ↓reduceIte,
      abs_of_pos (sub_pos.mpr (hc0.trans hc1))]
    simpa only [g, t₀, t₁, mul_comm] using hpair t₁ t₀ ht₁ ht₀ h1lt h0gt
  · have hc0 : Real.cos t₀ < Real.cos α := Real.strictAntiOn_cos ⟨hα0.le, hαpi.le⟩ ht₀ h0gt
    have hc1 : Real.cos t₁ < Real.cos α := Real.strictAntiOn_cos ⟨hα0.le, hαpi.le⟩ ht₁ h1gt
    have h0 : peanoBSpline 1 (Real.cos α) ![Real.cos t₀, Real.cos t₁] = 0 :=
      peanoBSpline_eq_zero_of_notMem_Icc le_rfl (a := min (Real.cos t₀) (Real.cos t₁))
        (b := max (Real.cos t₀) (Real.cos t₁))
        (fun i ↦ by fin_cases i <;> simp)
        (Or.inr (max_le hc0.le hc1.le))
    rw [h0]; exact hrhs_nn

/-- **Integrability of the torus B-spline on `(-1, 1)`:** for `2 ≤ d` and `u ∈ (-1, 1)`, the
torus B-spline `θ ↦ M_{d-1}(u | cos θ₁, ..., cos θ_d)` belongs to $L^1(\mathbb{T}^d)$. -/
theorem integrable_torusBSpline {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable (torusBSpline d u) (torusMeasure d) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  induction k with
  | zero => exact integrable_torusBSpline_two hu
  | succ k ih =>
    have hmeas : Measurable (torusBSpline (k + 3) u) :=
      (measurable_torusBSpline (k + 3)).comp (measurable_const.prodMk measurable_id)
    have hsum_int : Integrable
        (fun θ : Torus (k + 3) ↦ ∑ j : Fin (k + 3), torusBSpline (k + 2) u (θ ∘ j.succAbove))
        (torusMeasure (k + 3)) := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      have hmp := measurePreserving_proj_succAbove (k + 2) j
      exact hmp.integrable_comp_of_integrable (ih (by omega))
    refine hsum_int.mono' hmeas.aestronglyMeasurable (.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (torusBSpline_nonneg (k + 3) u θ)]
    exact torusBSpline_succ_le_sum (by omega : 1 ≤ k + 1) u θ

/-- For `2 ≤ d` and `u ∉ (-1, 1)`, `torusBSpline d u` vanishes almost everywhere on `Torus d`. -/
theorem torusBSpline_ae_eq_zero_of_notMem_Ioo {d : ℕ} (hd : 2 ≤ d) {u : ℝ}
    (hu : u ∉ Set.Ioo (-1 : ℝ) 1) :
    torusBSpline d u =ᵐ[torusMeasure d] 0 := by
  rcases not_and_or.mp hu with hle | hge
  · rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | rfl
    · exact .of_forall fun θ ↦ torusBSpline_eq_zero_of_lt_or_le hd (Or.inl hlt) θ
    · filter_upwards [ae_cosCircle_gt_neg_one d] with θ hθ
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      let x : Fin (m + 1) → ℝ := fun i ↦ cosCircle (θ i)
      let σ := Tuple.sort x
      rw [torusBSpline_succ, ← peanoBSpline_comp_equiv m (-1) x σ]
      exact peanoBSpline_eq_zero_of_lt_of_monotone (by omega) (Tuple.monotone_sort x) (hθ (σ 0))
  · exact .of_forall fun θ ↦ torusBSpline_eq_zero_of_lt_or_le hd (Or.inr (not_lt.mp hge)) θ

/-- Global integrability of `torusBSpline d u` on `Torus d` for all `2 ≤ d` and all `u : ℝ`. -/
theorem integrable_torusBSpline_all {d : ℕ} (hd : 2 ≤ d) (u : ℝ) :
    Integrable (torusBSpline d u) (torusMeasure d) := by
  by_cases hu : u ∈ Set.Ioo (-1 : ℝ) 1
  · exact integrable_torusBSpline hd hu
  · exact (integrable_zero _ _ _).congr (torusBSpline_ae_eq_zero_of_notMem_Ioo hd hu).symm

/-! ### 3. Cosine-parametrized torus B-spline $\mathcal{M}_d(\alpha; \theta)$ -/

/-- The cosine-parametrized torus B-spline
$\mathcal{M}_d(\alpha; \theta) = M_{d-1}(\cos\alpha \mid \cos\theta_1, \ldots, \cos\theta_d)$. -/
@[expose]
def cosTorBSpline (d : ℕ) (α : ℝ) (θ : Torus d) : ℝ :=
  torusBSpline d (Real.cos α) θ

/-- Unapplied definitional unfolding of `cosTorBSpline`. -/
theorem cosTorBSpline_def (d : ℕ) :
    cosTorBSpline d = fun α θ ↦ torusBSpline d (Real.cos α) θ := rfl

/-- Pointwise evaluation of `cosTorBSpline`. -/
@[simp, grind =]
theorem cosTorBSpline_apply (d : ℕ) (α : ℝ) (θ : Torus d) :
    cosTorBSpline d α θ = torusBSpline d (Real.cos α) θ := rfl

/-- Nonnegativity of `cosTorBSpline`. -/
theorem cosTorBSpline_nonneg (d : ℕ) (α : ℝ) (θ : Torus d) :
    0 ≤ cosTorBSpline d α θ :=
  torusBSpline_nonneg d (Real.cos α) θ

/-- Permutation invariance of `cosTorBSpline d α` under coordinate permutations on `Torus d`. -/
theorem cosTorBSpline_comp_perm {d : ℕ} (α : ℝ) (θ : Torus d) (σ : Equiv.Perm (Fin d)) :
    cosTorBSpline d α (θ ∘ σ) = cosTorBSpline d α θ :=
  torusBSpline_comp_perm (Real.cos α) θ σ

/-- Coordinate sign-flip invariance of `cosTorBSpline d α` on `Torus d`. -/
theorem cosTorBSpline_comp_neg {d : ℕ} (α : ℝ) (θ : Torus d) (s : Fin d → Bool) :
    cosTorBSpline d α (fun i ↦ if s i then -θ i else θ i) = cosTorBSpline d α θ :=
  torusBSpline_comp_neg (Real.cos α) θ s

/-- Integrability of `cosTorBSpline d α` on `Torus d` for all `2 ≤ d` and `α : ℝ`. -/
theorem integrable_cosTorBSpline {d : ℕ} (hd : 2 ≤ d) (α : ℝ) :
    Integrable (cosTorBSpline d α) (torusMeasure d) := by
  simpa only [cosTorBSpline_def] using integrable_torusBSpline_all hd (Real.cos α)

end Papers.arxiv_2208_02167

end
