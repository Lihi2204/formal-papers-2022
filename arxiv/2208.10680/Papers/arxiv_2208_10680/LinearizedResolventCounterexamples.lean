module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Projective splitting
   with backward, half-forward and proximal-Newton steps", arXiv:2208.10680v1,
   https://arxiv.org/abs/2208.10680. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2208_10680.SmoothPerturbation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Sharpness Counterexamples for Boundedness of Linearized Resolvent Sequences

Genuine-carrier counterexamples on $\mathbb{R}$ and $\ell^2(\mathbb{N}; \mathbb{R})$ under standard
Lean axioms showing that the two smooth-operator conditions introduced later in Section
3—monotonicity of $D$ and Lipschitz continuity of $D'$—cannot be omitted
from the standalone statement of  in Section 2:

1. `lemma_bound_counterexample_nonmonotone`: on $\mathbb{R}$ with $T = 0$, $D(x) = -x$ ($C^1$ with
   $0$-Lipschitz derivative), $s^k = 1$, $u^k = 0$, and $\rho^k = 1 - (k + 2)^{-1} \in (0, 1)$,
   every set-valued resolvent $J_{\rho^k(T + D_{(u^k)})}(s^k) = \{k + 2\}$ is single-valued yet
   unbounded.
2. `lemma_bound_counterexample_nonlipschitz_fderiv`: on $\ell^2(\mathbb{N}; \mathbb{R})$ with
   $T = 0$, $s^k = 0$, $\rho^k = 1$, and unit-norm basepoints $u^k = e_k$, a $C^1$ monotone
   coordinatewise operator $D$ satisfies $D(u^k) = (k + 1) e_k$ and $D'(u^k) = 0$, so
   $J_{\rho^k(T + D_{(u^k)})}(s^k) = -(k + 1) e_k$ is unbounded.

## Main declarations

- `lemma_bound_counterexample_nonmonotone`
- `lemma_bound_counterexample_nonlipschitz_fderiv`

## Source correspondence

Anchored to M. Marques Alves, *Projective splitting with backward, half-forward and proximal-Newton
steps*, `arXiv:2208.10680v1` (`main.tex`):
- , : `lemma_bound_counterexample_nonmonotone`,
  `lemma_bound_counterexample_nonlipschitz_fderiv`.

## Formalization Notes

-  states boundedness of $x^k = J_{\rho^k(T + D_{(u^k)})}(s^k)$ in Section 2
  before the standing conditions on $D$ in Section 3 are introduced; see
  `Papers.arxiv_2208_10680.SmoothPerturbation.isBounded_range_resolvent_opAdd_linearization` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_10680

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

section Counterexamples

/-- Counterexample showing that omitting monotonicity of $D$ breaks boundedness of the linearized
resolvent sequence even on $\mathbb{R}$ when $T = 0$, $D(x) = -x$ ($C^1$ with $0$-Lipschitz
derivative), $s^k = 1$, $u^k = 0$, and $\rho^k = 1 - (k + 2)^{-1} \in (0, 1)$, while every
set-valued resolvent $J_{\rho^k(T + D_{(u^k)})}(s^k) = \{k + 2\}$ remains genuinely single-valued.
-/
theorem lemma_bound_counterexample_nonmonotone :
    let T : ℝ → Set ℝ := MonotoneOperator.ofFun (0 : ℝ → ℝ)
    let D : ℝ → ℝ := fun x ↦ -x
    let s : ℕ → ℝ := fun _ ↦ 1
    let u : ℕ → ℝ := fun _ ↦ 0
    let ρ : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
    MonotoneOperator.IsMaximalMonotone T ∧
    ContDiff ℝ 1 D ∧
    LipschitzWith 0 (fderiv ℝ D) ∧
    IsBounded (Set.range s) ∧
    IsBounded (Set.range u) ∧
    (∀ k, 0 < ρ k) ∧
    IsBounded (Set.range ρ) ∧
    (∀ k, MonotoneOperator.setResolvent
      (MonotoneOperator.opAdd T
        (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (u k))))
      (ρ k) (s k) = {(k : ℝ) + 2}) ∧
    ¬ IsBounded (Set.range fun k ↦
      MonotoneOperator.resolvent
        (MonotoneOperator.opAdd T
          (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (u k))))
        (ρ k) (s k)) := by
  dsimp only
  have hfderiv : fderiv ℝ (fun x : ℝ ↦ -x) = fun _ ↦ -ContinuousLinearMap.id ℝ ℝ := by
    funext x
    exact (hasFDerivAt_id x).neg.fderiv
  have hlin : ∀ z : ℝ,
      MonotoneOperator.linearization (fun x : ℝ ↦ -x) (fderiv ℝ fun x : ℝ ↦ -x) 0 z = -z := by
    intro z
    rw [MonotoneOperator.linearization_def, hfderiv]
    simp
  have hset : ∀ k : ℕ,
      MonotoneOperator.setResolvent
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun (0 : ℝ → ℝ))
          (MonotoneOperator.ofFun
            (MonotoneOperator.linearization (fun x : ℝ ↦ -x) (fderiv ℝ fun x : ℝ ↦ -x) 0)))
        (1 - ((k : ℝ) + 2)⁻¹) 1 = {(k : ℝ) + 2} := by
    intro k
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    ext x
    rw [MonotoneOperator.mem_setResolvent_iff, Set.mem_singleton_iff]
    simp only [MonotoneOperator.opAdd_ofFun, Pi.zero_apply, zero_add,
      MonotoneOperator.mem_ofFun_iff, smul_eq_mul]
    rw [hlin x]
    constructor
    · rintro ⟨w, rfl, hxw⟩
      have h1 : x * ((k : ℝ) + 2)⁻¹ = 1 := by linarith
      have h2 : x * ((k : ℝ) + 2)⁻¹ * ((k : ℝ) + 2) = 1 * ((k : ℝ) + 2) :=
        congrArg (· * ((k : ℝ) + 2)) h1
      rw [mul_assoc, inv_mul_cancel₀ hk2.ne', mul_one, one_mul] at h2
      exact h2
    · rintro rfl
      refine ⟨-((k : ℝ) + 2), rfl, ?_⟩
      field_simp [hk2.ne']
      ring
  refine ⟨MonotoneOperator.isMaximalMonotone_zero, contDiff_id.neg,
    by rw [hfderiv]; exact LipschitzWith.const _,
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩,
    isBounded_iff_forall_norm_le.mpr ⟨0, by rintro _ ⟨_, rfl⟩; norm_num⟩,
    fun k ↦ ?_,
    isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩,
    hset, ?_⟩
  · have hk : ((k : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    linarith
  · rintro _ ⟨k, rfl⟩
    have hk0 : 0 ≤ ((k : ℝ) + 2)⁻¹ := inv_nonneg.mpr (by positivity)
    have hk1 : ((k : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · intro hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hres_eq : ∀ n : ℕ,
        MonotoneOperator.resolvent
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun (0 : ℝ → ℝ))
            (MonotoneOperator.ofFun
              (MonotoneOperator.linearization (fun x : ℝ ↦ -x) (fderiv ℝ fun x : ℝ ↦ -x) 0)))
          (1 - ((n : ℝ) + 2)⁻¹) 1 = (n : ℝ) + 2 := fun n ↦ by
      let A := MonotoneOperator.opAdd (MonotoneOperator.ofFun (0 : ℝ → ℝ))
        (MonotoneOperator.ofFun
          (MonotoneOperator.linearization (fun x : ℝ ↦ -x) (fderiv ℝ fun x : ℝ ↦ -x) 0))
      have hin : (n : ℝ) + 2 ∈ MonotoneOperator.setResolvent A (1 - ((n : ℝ) + 2)⁻¹) 1 := by
        dsimp only [A]
        rw [hset n]
        exact rfl
      have hex : ∃ x : ℝ, ∃ u ∈ A x, x + (1 - ((n : ℝ) + 2)⁻¹) • u = 1 :=
        ⟨(n : ℝ) + 2, MonotoneOperator.mem_setResolvent_iff.mp hin⟩
      have hmem : MonotoneOperator.resolvent A (1 - ((n : ℝ) + 2)⁻¹) 1 ∈
          MonotoneOperator.setResolvent A (1 - ((n : ℝ) + 2)⁻¹) 1 :=
        MonotoneOperator.mem_setResolvent_iff.mpr (MonotoneOperator.resolvent_spec_of_exists hex)
      dsimp only [A] at hmem
      rwa [hset n, Set.mem_singleton_iff] at hmem
    have hle := hC _ ⟨k, rfl⟩
    dsimp only at hle
    rw [hres_eq k, Real.norm_of_nonneg (by positivity)] at hle
    linarith

private noncomputable def smoothStepEta (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 0
  else if t < 1 then 3 * (2 * t - 1) ^ 2 - 2 * (2 * t - 1) ^ 3
  else 1

private noncomputable def smoothStepEtaDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 0
  else if t < 1 then 12 * (2 * t - 1) * (2 - 2 * t)
  else 0

private lemma smoothStepEta_of_le {t : ℝ} (ht : t ≤ 1 / 2) : smoothStepEta t = 0 :=
  ite_eq_left ht

private lemma smoothStepEta_of_ge {t : ℝ} (ht : 1 ≤ t) : smoothStepEta t = 1 := by
  have h1 : ¬ t ≤ 1 / 2 := not_le.mpr (by linarith)
  have h2 : ¬ t < 1 := not_lt.mpr ht
  dsimp only [smoothStepEta]
  rw [ite_eq_right h1, ite_eq_right h2]

private lemma smoothStepEta_on_Icc {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) :
    smoothStepEta t = 3 * (2 * t - 1) ^ 2 - 2 * (2 * t - 1) ^ 3 := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · norm_num [smoothStepEta]
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · norm_num [smoothStepEta]
    · dsimp only [smoothStepEta]
      rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hlt]

private lemma hasDerivAt_cubic_core (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 3 * (2 * s - 1) ^ 2 - 2 * (2 * s - 1) ^ 3)
      (12 * (2 * t - 1) * (2 - 2 * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  have hp2 := ((hasDerivAt_pow 2 (2 * t - 1)).comp t hlin).const_mul 3
  have hp3 := ((hasDerivAt_pow 3 (2 * t - 1)).comp t hlin).const_mul 2
  convert hp2.sub hp3 using 1
  · ext s; rfl
  · norm_num; ring

private lemma hasDerivAt_smoothStepEta (t : ℝ) :
    HasDerivAt smoothStepEta (smoothStepEtaDeriv t) t := by
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · have hval : smoothStepEtaDeriv t = 0 := ite_eq_left hlt.le
    rw [hval]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact smoothStepEta_of_le (le_of_lt hs)
  · have hval : smoothStepEtaDeriv (1 / 2) = 0 := by norm_num [smoothStepEtaDeriv]
    rw [hval]
    have hleft : HasDerivWithinAt smoothStepEta 0 (Set.Iic (1 / 2)) (1 / 2) :=
      (hasDerivWithinAt_const (1 / 2 : ℝ) (Set.Iic (1 / 2)) (0 : ℝ)).congr
        (fun s hs ↦ smoothStepEta_of_le hs) (smoothStepEta_of_le le_rfl)
    have hright : HasDerivWithinAt smoothStepEta 0 (Set.Ici (1 / 2)) (1 / 2) := by
      have hcore : HasDerivWithinAt (fun s : ℝ ↦ 3 * (2 * s - 1) ^ 2 - 2 * (2 * s - 1) ^ 3)
          0 (Set.Ici (1 / 2)) (1 / 2) := by
        convert (hasDerivAt_cubic_core (1 / 2)).hasDerivWithinAt using 1
        norm_num
      have hcongr : smoothStepEta =ᶠ[𝓝[Set.Ici (1 / 2)] (1 / 2)]
          fun s : ℝ ↦ 3 * (2 * s - 1) ^ 2 - 2 * (2 * s - 1) ^ 3 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
          self_mem_nhdsWithin] with s hs1 hs2
        exact smoothStepEta_on_Icc ⟨hs2, le_of_lt hs1⟩
      exact hcore.congr_of_eventuallyEq hcongr (by norm_num [smoothStepEta])
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · have hval : smoothStepEtaDeriv t = 12 * (2 * t - 1) * (2 - 2 * t) := by
        dsimp only [smoothStepEtaDeriv]
        rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hlt1]
      rw [hval]
      refine (hasDerivAt_cubic_core t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt1] with s hs
      exact smoothStepEta_on_Icc ⟨hs.1.le, hs.2.le⟩
    · have hval : smoothStepEtaDeriv 1 = 0 := by norm_num [smoothStepEtaDeriv]
      rw [hval]
      have hleft : HasDerivWithinAt smoothStepEta 0 (Set.Iic 1) 1 := by
        have hcore : HasDerivWithinAt (fun s : ℝ ↦ 3 * (2 * s - 1) ^ 2 - 2 * (2 * s - 1) ^ 3)
            0 (Set.Iic 1) 1 := by
          convert (hasDerivAt_cubic_core 1).hasDerivWithinAt using 1
          norm_num
        have hcongr : smoothStepEta =ᶠ[𝓝[Set.Iic 1] 1]
            fun s : ℝ ↦ 3 * (2 * s - 1) ^ 2 - 2 * (2 * s - 1) ^ 3 := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
            self_mem_nhdsWithin] with s hs1 hs2
          exact smoothStepEta_on_Icc ⟨le_of_lt hs1, hs2⟩
        exact hcore.congr_of_eventuallyEq hcongr (by norm_num [smoothStepEta])
      have hright : HasDerivWithinAt smoothStepEta 0 (Set.Ici 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (1 : ℝ)).congr
          (fun s hs ↦ smoothStepEta_of_ge hs) (smoothStepEta_of_ge le_rfl)
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · have hval : smoothStepEtaDeriv t = 0 := by
        have hn1 : ¬ t ≤ 1 / 2 := not_le.mpr (by linarith)
        have hn2 : ¬ t < 1 := not_lt.mpr hgt1.le
        dsimp only [smoothStepEtaDeriv]
        rw [ite_eq_right hn1, ite_eq_right hn2]
      rw [hval]
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt1] with s hs
      exact smoothStepEta_of_ge (le_of_lt hs)

private lemma continuous_smoothStepEtaDeriv : Continuous smoothStepEtaDeriv := by
  have h1 : ContinuousOn smoothStepEtaDeriv (Set.Iic (1 / 2)) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ ite_eq_left ht
  have h2 : ContinuousOn smoothStepEtaDeriv (Set.Icc (1 / 2) 1) := by
    have hpoly : ContinuousOn (fun t : ℝ ↦ 12 * (2 * t - 1) * (2 - 2 * t))
        (Set.Icc (1 / 2) 1) := by fun_prop
    refine hpoly.congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · norm_num [smoothStepEtaDeriv]
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · norm_num [smoothStepEtaDeriv]
      · dsimp only [smoothStepEtaDeriv]
        rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hlt]
  have h3 : ContinuousOn smoothStepEtaDeriv (Set.Ici 1) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ ?_
    have hn1 : ¬ t ≤ 1 / 2 := not_le.mpr (by linarith [Set.mem_Ici.mp ht])
    have hn2 : ¬ t < 1 := not_lt.mpr ht
    dsimp only [smoothStepEtaDeriv]
    rw [ite_eq_right hn1, ite_eq_right hn2]
  have h12 : ContinuousOn smoothStepEtaDeriv (Set.Iic 1) := by
    have hunion : Set.Iic (1 : ℝ) = Set.Iic (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
      ext t
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
      exact ⟨fun ht ↦ le_total t (1 / 2) |>.imp id fun h ↦ ⟨h, ht⟩,
        fun h ↦ h.elim (fun hle ↦ by linarith) And.right⟩
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (1 : ℝ))]
  exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici

private lemma contDiff_smoothStepEta : ContDiff ℝ 1 smoothStepEta := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothStepEta t).differentiableAt, ?_⟩
  rw [deriv_eq hasDerivAt_smoothStepEta]
  exact continuous_smoothStepEtaDeriv

private lemma smoothStepEtaDeriv_nonneg (t : ℝ) : 0 ≤ smoothStepEtaDeriv t := by
  dsimp only [smoothStepEtaDeriv]
  split_ifs with h1 h2
  · exact le_rfl
  · have hpos1 : 0 ≤ 2 * t - 1 := by linarith
    have hpos2 : 0 ≤ 2 - 2 * t := by linarith
    positivity
  · exact le_rfl

private lemma monotone_smoothStepEta : Monotone smoothStepEta :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_smoothStepEta t).differentiableAt)
    (fun t ↦ by rw [(hasDerivAt_smoothStepEta t).deriv]; exact smoothStepEtaDeriv_nonneg t)

private lemma exists_tail_lt_quarter (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ∃ N : ℕ, ∀ n ≥ N, |x n| < 1 / 4 := by
  have hp : 0 < ENNReal.toReal 2 := by norm_num
  have hsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ ENNReal.toReal 2) := x.2.summable hp
  have htend := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 16) (by norm_num)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  have hrpow : ‖x n‖ ^ ENNReal.toReal 2 = |x n| ^ 2 := by
    norm_num [Real.rpow_two, Real.norm_eq_abs]
  rw [dist_zero_right, hrpow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hlt
  nlinarith [abs_nonneg (x n)]

private noncomputable def coordBumpOp (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 := by
  refine ⟨fun n : ℕ ↦ ((n : ℝ) + 1) * smoothStepEta (x n), ?_⟩
  obtain ⟨N, hN⟩ := exists_tail_lt_quarter x
  refine (memℓp_zero ?_).of_exponent_ge zero_le
  refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq] at hn
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hlt : x n ≤ 1 / 2 := by linarith [(abs_lt.mp (hN n (Nat.le_of_not_lt hge))).2]
  exact hn (by simp [smoothStepEta_of_le hlt])

private lemma coordBumpOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    coordBumpOp x n = ((n : ℝ) + 1) * smoothStepEta (x n) :=
  rfl

private lemma coordBumpOp_eventuallyEq_finSum (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ∃ N : ℕ, coordBumpOp =ᶠ[𝓝 x] fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      ∑ n ∈ Finset.range N, lp.single 2 n (((n : ℝ) + 1) * smoothStepEta (y n)) := by
  obtain ⟨N, hN⟩ := exists_tail_lt_quarter x
  refine ⟨N, Filter.Eventually.mono (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4))
    fun y hy ↦ ?_⟩
  have hy_norm : ‖y - x‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  ext m
  rw [coordBumpOp_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply, Finset.sum_pi_single]
  by_cases hm : m ∈ Finset.range N
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have hge : N ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm)
    have hdiff : |y m - x m| ≤ ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) (y - x) m
    have hym : y m ≤ 1 / 2 := by
      linarith [(abs_le.mp hdiff).2, (abs_lt.mp (hN m hge)).2]
    rw [smoothStepEta_of_le hym, mul_zero]

private lemma contDiff_coordBumpOp : ContDiff ℝ 1 coordBumpOp := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨N, hEq⟩ := coordBumpOp_eventuallyEq_finSum x
  have hfin : ContDiff ℝ 1 (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      ∑ n ∈ Finset.range N, lp.single 2 n (((n : ℝ) + 1) * smoothStepEta (y n))) := by
    refine ContDiff.sum fun n _ ↦ ?_
    let sCLM := lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 n
    let eCLM := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n
    have hcomp : (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        lp.single 2 n (((n : ℝ) + 1) * smoothStepEta (y n))) =
        fun y ↦ sCLM (((n : ℝ) + 1) * smoothStepEta (eCLM y)) := rfl
    rw [hcomp]
    exact sCLM.contDiff.comp (contDiff_const.mul (contDiff_smoothStepEta.comp eCLM.contDiff))
  exact hfin.contDiffAt.congr_of_eventuallyEq hEq

private lemma isMonotoneOperator_coordBumpOp : IsMonotoneOperator coordBumpOp := by
  rw [isMonotoneOperator_iff]
  intro x y
  rw [lp.inner_eq_tsum]
  refine tsum_nonneg fun n ↦ ?_
  simp only [lp.coeFn_sub, Pi.sub_apply, Real.inner_apply]
  rw [coordBumpOp_apply, coordBumpOp_apply, ← mul_sub]
  have h1 : 0 ≤ (x n - y n) * (smoothStepEta (x n) - smoothStepEta (y n)) := by
    rcases le_total (y n) (x n) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (monotone_smoothStepEta hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (monotone_smoothStepEta hle))
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  linarith [mul_nonneg hn h1]

private lemma coordBumpOp_single_one (k : ℕ) :
    coordBumpOp (lp.single 2 k (1 : ℝ)) = lp.single 2 k ((k : ℝ) + 1) := by
  ext n
  rw [coordBumpOp_apply, lp.single_apply, lp.single_apply]
  by_cases hnk : n = k
  · subst hnk
    simp [smoothStepEta_of_ge le_rfl]
  · simp [Pi.single_eq_of_ne hnk, smoothStepEta_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma fderiv_coordBumpOp_single_one (k : ℕ) :
    fderiv ℝ coordBumpOp (lp.single 2 k (1 : ℝ)) = 0 := by
  let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1
  have hterm : ∀ n ∈ Finset.range (k + 1),
      HasFDerivAt (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (((n : ℝ) + 1) * smoothStepEta (y n)))
        (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) x₀ := fun n _ ↦ by
    let sCLM := lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 n
    let eCLM := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n
    have hd0 : smoothStepEtaDeriv (x₀ n) = 0 := by
      have hx0n : x₀ n = Pi.single (M := fun _ : ℕ ↦ ℝ) k 1 n := rfl
      rw [hx0n]
      by_cases hnk : n = k
      · subst hnk; rw [Pi.single_eq_same]; norm_num [smoothStepEtaDeriv]
      · rw [Pi.single_eq_of_ne hnk]; norm_num [smoothStepEtaDeriv]
    have heta : HasDerivAt smoothStepEta 0 (eCLM x₀) := by
      change HasDerivAt smoothStepEta 0 (x₀ n)
      rw [← hd0]
      exact hasDerivAt_smoothStepEta _
    have hmul : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + 1) * smoothStepEta t)
        (((n : ℝ) + 1) * 0) (eCLM x₀) :=
      heta.const_mul ((n : ℝ) + 1)
    rw [mul_zero] at hmul
    have hcomp1 : HasFDerivAt (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ((n : ℝ) + 1) * smoothStepEta (eCLM y))
        (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ) x₀ :=
      (hmul.hasFDerivAt.comp x₀ eCLM.hasFDerivAt).congr_fderiv (by ext; simp)
    exact (sCLM.hasFDerivAt.comp x₀ hcomp1).congr_fderiv (by ext; simp)
  have h0 : HasFDerivAt
      (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ∑ n ∈ Finset.range (k + 1),
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (((n : ℝ) + 1) * smoothStepEta (y n)))
      (0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) x₀ := by
    have hsum := HasFDerivAt.sum hterm
    rw [Finset.sum_const_zero] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  have hev : coordBumpOp =ᶠ[𝓝 x₀]
      fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ∑ n ∈ Finset.range (k + 1),
          lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (((n : ℝ) + 1) * smoothStepEta (y n)) := by
    filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 4)]
      with y hy
    have hy_norm : ‖y - x₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    ext m
    rw [coordBumpOp_apply, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.single_apply, Finset.sum_pi_single]
    by_cases hm : m ∈ Finset.range (k + 1)
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hne : m ≠ k := fun h ↦ hm (Finset.mem_range.mpr (by omega))
      have hdiff : |y m - x₀ m| ≤ ‖y - x₀‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) (y - x₀) m
      have hx0m : x₀ m = 0 := by
        have hx0p : x₀ m = Pi.single (M := fun _ : ℕ ↦ ℝ) k 1 m := rfl
        rw [hx0p, Pi.single_eq_of_ne hne]
      rw [hx0m, sub_zero] at hdiff
      have hym : y m ≤ 1 / 2 := by linarith [(abs_le.mp hdiff).2]
      rw [smoothStepEta_of_le hym, mul_zero]
  exact (h0.congr_of_eventuallyEq hev).fderiv

/-- Counterexample on $\ell^2(\mathbb{N}; \mathbb{R})$ showing that omitting Lipschitz continuity
of $D'$ breaks boundedness of the linearized resolvent sequence even when $D$ is $C^1$ and
monotone: with $T = 0$, $s^k = 0$, $\rho^k = 1$, and unit-norm basepoints $u^k = e_k$, the
coordinatewise operator $(D x)_n = (n + 1)\eta(x_n)$ satisfies $D(u^k) = (k + 1) e_k$ and
$D'(u^k) = 0$, so $J_{\rho^k(T + D_{(u^k)})}(s^k) = -(k + 1) e_k$ is unbounded. -/
theorem lemma_bound_counterexample_nonlipschitz_fderiv :
    ∃ D : lp (fun _ ↦ ℝ : ℕ → Type) 2 → lp (fun _ ↦ ℝ : ℕ → Type) 2,
      let T : lp (fun _ ↦ ℝ : ℕ → Type) 2 → Set (lp (fun _ ↦ ℝ : ℕ → Type) 2) :=
        MonotoneOperator.ofFun 0
      let s : ℕ → lp (fun _ ↦ ℝ : ℕ → Type) 2 := fun _ ↦ 0
      let u : ℕ → lp (fun _ ↦ ℝ : ℕ → Type) 2 := fun k ↦ lp.single 2 k (1 : ℝ)
      let ρ : ℕ → ℝ := fun _ ↦ 1
      MonotoneOperator.IsMaximalMonotone T ∧
      ContDiff ℝ 1 D ∧
      IsMonotoneOperator D ∧
      IsBounded (Set.range s) ∧
      IsBounded (Set.range u) ∧
      (∀ k, 0 < ρ k) ∧
      IsBounded (Set.range ρ) ∧
      (∀ k, MonotoneOperator.resolvent
        (MonotoneOperator.opAdd T
          (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (u k))))
        (ρ k) (s k) = -lp.single 2 k ((k : ℝ) + 1)) ∧
      ¬ IsBounded (Set.range fun k ↦
        MonotoneOperator.resolvent
          (MonotoneOperator.opAdd T
            (MonotoneOperator.ofFun (MonotoneOperator.linearization D (fderiv ℝ D) (u k))))
          (ρ k) (s k)) := by
  refine ⟨coordBumpOp, ?_⟩
  dsimp only
  have hres : ∀ k : ℕ,
      MonotoneOperator.resolvent
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun 0)
          (MonotoneOperator.ofFun
            (MonotoneOperator.linearization coordBumpOp (fderiv ℝ coordBumpOp)
              (lp.single 2 k (1 : ℝ)))))
        1 0 = -lp.single 2 k ((k : ℝ) + 1) := fun k ↦ by
    have hmax := isMaximalMonotone_opAdd_linearization
      (H := lp (fun _ : ℕ ↦ ℝ) 2) MonotoneOperator.isMaximalMonotone_zero
      contDiff_coordBumpOp isMonotoneOperator_coordBumpOp (lp.single 2 k (1 : ℝ))
    symm
    rw [hmax.eq_resolvent_iff zero_lt_one]
    refine ⟨lp.single 2 k ((k : ℝ) + 1), ⟨0, rfl, lp.single 2 k ((k : ℝ) + 1), ?_, zero_add _⟩,
      by simp⟩
    rw [MonotoneOperator.mem_ofFun_iff, MonotoneOperator.linearization_def,
      coordBumpOp_single_one, fderiv_coordBumpOp_single_one]
    simp
  refine ⟨MonotoneOperator.isMaximalMonotone_zero, contDiff_coordBumpOp,
    isMonotoneOperator_coordBumpOp,
    isBounded_iff_forall_norm_le.mpr ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩,
    isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩,
    fun _ ↦ zero_lt_one,
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩,
    hres, ?_⟩
  · rintro _ ⟨k, rfl⟩
    dsimp only
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) zero_lt_two k 1]
    norm_num
  · intro hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hle := hC _ ⟨k, rfl⟩
    dsimp only at hle
    rw [hres k, norm_neg, lp.norm_single (E := fun _ : ℕ ↦ ℝ) zero_lt_two k ((k : ℝ) + 1),
      Real.norm_of_nonneg (by positivity)] at hle
    linarith

end Counterexamples

end Papers.arxiv_2208_10680
