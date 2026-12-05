module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot, "On the gain of entrainment in
the n-dimensional ribosome flow model", arXiv:2210.10404, https://arxiv.org/abs/2210.10404
(J. R. Soc. Interface 20 (2023), DOI: 10.1098/rsif.2022.0763). Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Papers.arxiv_2210_10404.Defs

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Entrainment, Unique Periodic Solution, and Gain of Entrainment in the RFM

This module proves global forward invariance of `[0, 1]^n`, `ℓ¹` non-expansiveness, existence,
strict interiority in `(0, 1)^n`, and uniqueness of the `T`-periodic solution of the
$n$-dimensional Ribosome Flow Model (RFM) under continuous, strictly positive, $T$-periodic
transition rates, and defines the constant and periodic production rates and the Gain of
Entrainment (GOE) predicate:

1. **Forward invariance of the unit hypercube**: using the `C¹` box-violation energy
   $E(t) = \sum_{k} ((\min(x_k(t), 0))^2 + (\max(x_k(t) - 1, 0))^2)$,
   `Papers.«arxiv-2210.10404».rfm_mem_boxCube_of_sol`
   shows that every solution of the clamped RFM ODE `Papers.«arxiv-2210.10404».rfmClampedField u`
   starting in
   `ODE.boxCube (Fin n) 0 1` stays in `ODE.boxCube (Fin n) 0 1` on `[a, b]`.
2. **`ℓ¹` non-expansiveness and strict interiority**: using the smooth `ℓ¹` Lyapunov function
   $V_\varepsilon(t) = \sum_k \sqrt{(x_k(t) - y_k(t))^2 + \varepsilon^2}$ and summation by parts,
   `Papers.«arxiv-2210.10404».rfm_l1_nonexpansive` proves $\sum_k |x_k(t) - y_k(t)| \le \sum_k
   |x_k(a) - y_k(a)|$ for
   any two solutions in `[0, 1]^n`. By Fermat's theorem and forward/backward site induction,
   `Papers.«arxiv-2210.10404».rfmPeriodicSol_mem_openCube` proves that every `T`-periodic solution
   in `[0, 1]^n` lies in
   the open cube `Papers.«arxiv-2210.10404».rfmOpenCube n` for all `t : ℝ`.
3. **Existence and uniqueness of the `T`-periodic solution**: combining Brouwer's fixed-point
   theorem (`ODE.exists_isNonautPeriodicODESol_of_compactConvex`) on `[0, 1]^n` with the boundary
   dissipation of $V_\varepsilon$ and ODE propagation along the chain,
   `Papers.«arxiv-2210.10404».existsUnique_rfmPeriodicSol` establishes existence and uniqueness of
   the `T`-periodic
   solution `Papers.«arxiv-2210.10404».rfmPeriodicSol T u` in `[0, 1]^n` (and automatically in `(0,
   1)^n`), reducing to
   `Papers.«arxiv-2210.10404».rfmEquilibrium uBar` for constant positive rates.
4. **Production rates and Gain of Entrainment**: `Papers.«arxiv-2210.10404».rfmRateAverage`,
   `Papers.«arxiv-2210.10404».rfmConstantProductionRate`,
   `Papers.«arxiv-2210.10404».rfmPeriodicProductionRate`, and
   `Papers.«arxiv-2210.10404».HasRFMGainOfEntrainment` formalize the rate averages $\bar{u}_i$,
   constant production rate
   $R_C = \bar{u}_n e_n$, periodic average production rate
   $R_P = T^{-1} \int_0^T u_n(t) \gamma_n(t)\,dt$, and the GOE condition $R_P > R_C$.

## Main declarations

- `Papers.«arxiv-2210.10404».rfm_mem_boxCube_of_sol`: forward invariance of `ODE.boxCube (Fin n) 0
  1` for
  `Papers.«arxiv-2210.10404».rfmClampedField u`.
- `Papers.«arxiv-2210.10404».rfm_l1_nonexpansive`: `ℓ¹` non-expansiveness for solutions of
  `Papers.«arxiv-2210.10404».rfmField u` in
  `ODE.boxCube (Fin n) 0 1`.
- `Papers.«arxiv-2210.10404».rfmPeriodicSol_mem_openCube`: strict interiority `(0, 1)^n` for every
  `T`-periodic solution
  of `Papers.«arxiv-2210.10404».rfmField u` in `[0, 1]^n`.
- `Papers.«arxiv-2210.10404».existsUnique_rfmPeriodicSol`,
  `Papers.«arxiv-2210.10404».rfmPeriodicSol`: existence, uniqueness, and canonical
  selector for the `T`-periodic RFM solution, together with
  `Papers.«arxiv-2210.10404».isNonautPeriodicODESol_rfmPeriodicSol`,
  `Papers.«arxiv-2210.10404».rfmPeriodicSol_mem_openCube_of_periodic`,
  `Papers.«arxiv-2210.10404».rfmPeriodicSol_mem_boxCube`,
  `Papers.«arxiv-2210.10404».rfmPeriodicSol_periodic`,
  `Papers.«arxiv-2210.10404».rfmPeriodicSol_hasDerivAt`,
  `Papers.«arxiv-2210.10404».rfmPeriodicSol_continuous`,
  `Papers.«arxiv-2210.10404».eq_rfmPeriodicSol_of_isNonautPeriodicODESol`, and
  `Papers.«arxiv-2210.10404».rfmPeriodicSol_const_eq_rfmEquilibrium`.
- `Papers.«arxiv-2210.10404».rfmRateAverage`, `Papers.«arxiv-2210.10404».rfmConstantProductionRate`,
  `Papers.«arxiv-2210.10404».rfmPeriodicProductionRate`,
  `Papers.«arxiv-2210.10404».HasRFMGainOfEntrainment`: averaged rates, constant and periodic
  production rates $R_C, R_P$,
  and the Gain of Entrainment predicate, with
  `Papers.«arxiv-2210.10404».hasRFMGainOfEntrainment_iff`,
  `Papers.«arxiv-2210.10404».not_hasRFMGainOfEntrainment_iff`, and
  `Papers.«arxiv-2210.10404».rfmPeriodicProductionRate_const`.

## Source correspondence

Source: `arXiv:2210.10404`, Section 2 (Preliminaries) and Subsection "Gain of Entrainment in the
RFM":
- Existence, uniqueness, and strict interiority of the $T$-periodic RFM solution $\gamma$:
  `Papers.«arxiv-2210.10404».rfm_mem_boxCube_of_sol`,
  `Papers.«arxiv-2210.10404».rfm_l1_nonexpansive`,
  `Papers.«arxiv-2210.10404».rfmPeriodicSol_mem_openCube`,
  `Papers.«arxiv-2210.10404».existsUnique_rfmPeriodicSol`,
  `Papers.«arxiv-2210.10404».rfmPeriodicSol`.
- Constant and periodic production rates $R_C$, $R_P$, and GOE condition $R_P > R_C$:
  `Papers.«arxiv-2210.10404».rfmRateAverage`, `Papers.«arxiv-2210.10404».rfmConstantProductionRate`,
  `Papers.«arxiv-2210.10404».rfmPeriodicProductionRate`,
  `Papers.«arxiv-2210.10404».HasRFMGainOfEntrainment`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2210_10404

open ODE Dynamics

/-! ## Forward Invariance of the Closed Unit Cube -/

section BoxInvariance

private theorem hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact ((hasDerivAt_pow 2 r).congr_deriv (by ring)).congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using
        (continuous_abs.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

private theorem hasDerivAt_sq_max_sub_one_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max (s - 1) 0) ^ 2) (2 * max (r - 1) 0) r := by
  have h1 := (hasDerivAt_sq_min_zero (1 - r)).comp r
    (by simpa only [zero_sub] using (hasDerivAt_id' r).const_sub (1 : ℝ))
  have hfun : (fun s : ℝ ↦ (max (s - 1) 0) ^ 2) = fun s : ℝ ↦ (min (1 - s) 0) ^ 2 := by
    funext s
    rcases le_total s 1 with hs | hs
    · simp [min_eq_right (by linarith : 0 ≤ 1 - s), max_eq_right (by linarith : s - 1 ≤ 0)]
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have hderiv : 2 * max (r - 1) 0 = (2 * min (1 - r) 0) * (-1) := by
    rcases le_total r 1 with hr | hr
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
  rwa [hfun, hderiv]

private theorem hasDerivAt_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hx : HasDerivAt x v t) (k : Fin n) :
    HasDerivAt (fun s ↦ x s k) (v k) t := by
  change HasDerivAt (EuclideanSpace.proj k ∘ x) (EuclideanSpace.proj k v) t
  exact (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt t hx

private theorem clampCube_apply_eq_right_of_ge {ι : Type*} {l u : ℝ} (hlu : l ≤ u)
    {x : EuclideanSpace ℝ ι} {i : ι} (hxi : u ≤ x i) : clampCube hlu x i = u := by
  rw [clampCube_apply, Set.projIcc_of_right_le hlu hxi]

private theorem isCompact_boxCube_unit (n : ℕ) : IsCompact (boxCube (Fin n) 0 1) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_boxCube (Fin n) 0 1) ?_
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (n : ℝ), fun x hx ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n),
    EuclideanSpace.real_norm_sq_eq]
  calc ∑ k : Fin n, x k ^ 2
    _ ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        have hk := hx k
        nlinarith [hk.1, hk.2]
    _ = (n : ℝ) := by simp

/-- **Forward invariance of the closed unit cube** `ODE.boxCube (Fin n) 0 1` for the clamped RFM
vector field `Papers.«arxiv-2210.10404».rfmClampedField u`: any continuous solution on `Icc a b`
starting in `[0, 1]^n` under nonnegative rates on `Ioo a b` remains in `[0, 1]^n` throughout `Icc a
b`. -/
theorem rfm_mem_boxCube_of_sol {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {a b : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu_nonneg : ∀ t ∈ Ioo a b, ∀ i, 0 ≤ u i t)
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (rfmClampedField u t (x t)) t)
    (hxa : x a ∈ boxCube (Fin n) 0 1) :
    ∀ t ∈ Icc a b, x t ∈ boxCube (Fin n) 0 1 := by
  let E : ℝ → ℝ := fun t ↦ ∑ k : Fin n, ((min (x t k) 0) ^ 2 + (max (x t k - 1) 0) ^ 2)
  have hE_cont : ContinuousOn E (Icc a b) := by
    have hcoord (k : Fin n) : ContinuousOn (fun t ↦ x t k) (Icc a b) :=
      (EuclideanSpace.proj k).continuous.comp_continuousOn hx_cont
    have hterm (k : Fin n) :
        ContinuousOn (fun t ↦ (min (x t k) 0) ^ 2 + (max (x t k - 1) 0) ^ 2) (Icc a b) := by
      have hk := hcoord k
      fun_prop
    change ContinuousOn (fun t ↦ ∑ k : Fin n, ((min (x t k) 0) ^ 2 + (max (x t k - 1) 0) ^ 2))
      (Icc a b)
    fun_prop
  have hE_deriv : ∀ t ∈ interior (Icc a b),
      HasDerivWithinAt E
        (2 * ∑ k : Fin n, (min (x t k) 0 + max (x t k - 1) 0) * rfmClampedField u t (x t) k)
        (interior (Icc a b)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hsum : HasDerivAt E
        (∑ k : Fin n,
          (2 * min (x t k) 0 * rfmClampedField u t (x t) k +
            2 * max (x t k - 1) 0 * rfmClampedField u t (x t) k)) t :=
      HasDerivAt.fun_sum fun k _ ↦ by
        have hxk := hasDerivAt_coord (hx_deriv t ht) k
        exact ((hasDerivAt_sq_min_zero (x t k)).comp t hxk).add
          ((hasDerivAt_sq_max_sub_one_zero (x t k)).comp t hxk)
    have heq :
        ∑ k : Fin n,
          (2 * min (x t k) 0 * rfmClampedField u t (x t) k +
            2 * max (x t k - 1) 0 * rfmClampedField u t (x t) k) =
        2 * ∑ k : Fin n, (min (x t k) 0 + max (x t k - 1) 0) * rfmClampedField u t (x t) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact (heq ▸ hsum).hasDerivWithinAt
  have hE_nonpos : ∀ t ∈ interior (Icc a b),
      2 * ∑ k : Fin n, (min (x t k) 0 + max (x t k - 1) 0) * rfmClampedField u t (x t) k ≤ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun k _ ↦ ?_)
    set y := clampCube zero_le_one (x t)
    have hy : y ∈ boxCube (Fin n) 0 1 := clampCube_mem_boxCube zero_le_one (x t)
    have hfield : rfmClampedField u t (x t) k = rfmField u t y k := rfl
    rw [hfield]
    rcases lt_or_ge (x t k) 0 with hlt | hge0
    · rw [min_eq_left hlt.le, max_eq_right (by linarith), add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hlt.le (rfmField_apply_nonneg_of_eq_zero
        (hu_nonneg t ht) hy (clampCube_apply_eq_left_of_le zero_le_one hlt.le))
    · rcases le_or_gt (x t k) 1 with hle1 | hgt1
      · rw [min_eq_right hge0, max_eq_right (by linarith), add_zero, zero_mul]
      · rw [min_eq_right hge0, max_eq_left (by linarith), zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (rfmField_apply_nonpos_of_eq_one
          (hu_nonneg t ht) hy (clampCube_apply_eq_right_of_ge zero_le_one hgt1.le))
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hE_cont hE_deriv hE_nonpos
  have hEa : E a = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [min_eq_right (hxa k).1, max_eq_right (by linarith [(hxa k).2]), zero_pow two_ne_zero,
      add_zero]
  intro t ht k
  have hEt_zero : E t = 0 := le_antisymm
    (by linarith [hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1])
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hterm0 : (min (x t k) 0) ^ 2 + (max (x t k - 1) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)).mp
      hEt_zero k (Finset.mem_univ k)
  have hmin0 : (min (x t k) 0) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (max (x t k - 1) 0)]) (sq_nonneg _)
  have hmax0 : (max (x t k - 1) 0) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (min (x t k) 0)]) (sq_nonneg _)
  exact ⟨min_eq_right_iff.mp (sq_eq_zero_iff.mp hmin0),
    by linarith [max_eq_right_iff.mp (sq_eq_zero_iff.mp hmax0)]⟩

end BoxInvariance

/-! ## Smooth `ℓ¹` Contraction Identity and Non-Expansiveness -/

section L1Contraction

private theorem abs_sub_eps_le_sq_div_sqrt (d ε : ℝ) (hε : 0 < ε) :
    |d| - ε ≤ d ^ 2 / Real.sqrt (d ^ 2 + ε ^ 2) := by
  have hpos : 0 < Real.sqrt (d ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hpos]
  by_cases h : |d| ≤ ε
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le) (sq_nonneg d)
  · push Not at h
    have hnonneg : 0 ≤ (|d| - ε) * Real.sqrt (d ^ 2 + ε ^ 2) :=
      mul_nonneg (by linarith) hpos.le
    rw [← sq_le_sq₀ hnonneg (sq_nonneg d), mul_pow, Real.sq_sqrt (by positivity)]
    have hsq : |d| ^ 2 = d ^ 2 := sq_abs d
    have hcube : ε ^ 2 * |d| ^ 2 ≤ ε * |d| ^ 3 := by
      have h1 : ε ^ 2 * |d| ^ 2 = (ε * |d| ^ 2) * ε := by ring
      have h2 : ε * |d| ^ 3 = (ε * |d| ^ 2) * |d| := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left h.le (by positivity)
    have hfourth : ε ^ 4 ≤ 2 * ε ^ 3 * |d| := by
      have h1 : ε ^ 4 = ε ^ 3 * ε := by ring
      have h2 : 2 * ε ^ 3 * |d| = ε ^ 3 * (2 * |d|) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [hsq, hcube, hfourth]

private theorem abs_div_sqrt_le_one (d ε : ℝ) (hε : 0 < ε) :
    |d / Real.sqrt (d ^ 2 + ε ^ 2)| ≤ 1 := by
  have hpos : 0 < Real.sqrt (d ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← sq_le_sq₀ (abs_nonneg d) hpos.le,
    sq_abs, Real.sq_sqrt (by positivity)]
  nlinarith

private theorem hasDerivAt_sqrt_sq_add_sq (d ε : ℝ) (hε : 0 < ε) :
    HasDerivAt (fun r : ℝ ↦ Real.sqrt (r ^ 2 + ε ^ 2)) (d / Real.sqrt (d ^ 2 + ε ^ 2)) d := by
  have hne : d ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun r : ℝ ↦ r ^ 2 + ε ^ 2) (2 * d) d :=
    ((hasDerivAt_pow 2 d).add_const (ε ^ 2)).congr_deriv (by ring)
  have hcomp := hinner.sqrt hne
  refine hcomp.congr_deriv ?_
  have hsqrt_ne : Real.sqrt (d ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private theorem sum_by_parts_fin_succ :
    ∀ (m : ℕ) (s : Fin (m + 1) → ℝ) (Δ : Fin (m + 2) → ℝ),
      ∑ k : Fin (m + 1), s k * (Δ k.castSucc - Δ k.succ) =
        s 0 * Δ 0 - s (Fin.last m) * Δ (Fin.last (m + 1)) +
          ∑ j : Fin m,
            (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) * Δ ⟨j.val + 1, by omega⟩
  | 0, s, Δ => by
    rw [Fin.sum_univ_one]
    have hcast : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have hsucc : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    have hl0 : (Fin.last 0 : Fin 1) = (0 : Fin 1) := rfl
    have hl1 : (Fin.last 1 : Fin 2) = (1 : Fin 2) := rfl
    rw [hcast, hsucc, hl0, hl1, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    ring
  | m + 1, s, Δ => by
    rw [Fin.sum_univ_castSucc]
    have hsucc_eq : ∀ k : Fin (m + 1), k.castSucc.succ = k.succ.castSucc := fun _ ↦ rfl
    simp_rw [hsucc_eq]
    rw [sum_by_parts_fin_succ m (fun k : Fin (m + 1) ↦ s k.castSucc)
      (fun i : Fin (m + 2) ↦ Δ i.castSucc)]
    have hsum_j :
        ∑ j : Fin (m + 1),
          (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) * Δ ⟨j.val + 1, by omega⟩ =
        (∑ j : Fin m,
          (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) * Δ ⟨j.val + 1, by omega⟩) +
          (s ⟨m + 1, by omega⟩ - s ⟨m, by omega⟩) * Δ ⟨m + 1, by omega⟩ := by
      simpa only [Fin.val_castSucc, Fin.val_last] using
        Fin.sum_univ_castSucc (n := m) (fun j : Fin (m + 1) ↦
          (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) * Δ ⟨j.val + 1, by omega⟩)
    rw [hsum_j]
    have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have hΔ0 : (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) := rfl
    have hlast1 : (Fin.last (m + 1)).castSucc = (⟨m + 1, by omega⟩ : Fin (m + 3)) := rfl
    have hlast2 : (Fin.last (m + 1)).succ = Fin.last (m + 2) := Fin.succ_last (m + 1)
    have hfin1 : (Fin.last m : Fin (m + 1)).castSucc = (⟨m, by omega⟩ : Fin (m + 2)) := by
      ext; simp
    have hfin2 : (Fin.last (m + 1) : Fin (m + 2)) = (⟨m + 1, by omega⟩ : Fin (m + 2)) := by
      ext; simp
    have hcong :
        ∑ j : Fin m,
          (s (⟨j.val + 1, by omega⟩ : Fin (m + 1)).castSucc -
            s (⟨j.val, by omega⟩ : Fin (m + 1)).castSucc) *
            Δ (⟨j.val + 1, by omega⟩ : Fin (m + 2)).castSucc =
        ∑ j : Fin m,
          (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) * Δ ⟨j.val + 1, by omega⟩ := rfl
    have hlast_eq : Fin.last (m + 1 + 1) = Fin.last (m + 2) := rfl
    rw [h0, hΔ0, hlast1, hlast2, hfin1, hfin2, hcong, hlast_eq]
    ring

private theorem sum_by_parts_fin {n : ℕ} [NeZero n] (s : Fin n → ℝ) (Δ : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, s k * (Δ k.castSucc - Δ k.succ) =
      s ⟨0, NeZero.pos n⟩ * Δ 0 - s ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ * Δ (Fin.last n) +
        ∑ j : Fin (n - 1),
          (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) * Δ ⟨j.val + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact sum_by_parts_fin_succ m s Δ

private theorem smoothL1_deriv_le {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ} {uMin uMax ε : ℝ}
    (huMin_nn : 0 ≤ uMin) (hu_bounds : ∀ i, uMin ≤ u i ∧ u i ≤ uMax) (hε : 0 < ε)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boxCube (Fin n) 0 1) (hy : y ∈ boxCube (Fin n) 0 1) :
    ∑ k : Fin n,
      ((x k - y k) / Real.sqrt ((x k - y k) ^ 2 + ε ^ 2)) *
        (rfmField (fun i _ ↦ u i) 0 x k - rfmField (fun i _ ↦ u i) 0 y k) ≤
      -uMin * (|x ⟨0, NeZero.pos n⟩ - y ⟨0, NeZero.pos n⟩| +
        |x ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ -
          y ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩|) +
      (2 * uMin + 2 * ((n - 1 : ℕ) : ℝ) * uMax) * ε := by
  let d : Fin n → ℝ := fun k ↦ x k - y k
  let s : Fin n → ℝ := fun k ↦ d k / Real.sqrt ((d k) ^ 2 + ε ^ 2)
  let Δ : Fin (n + 1) → ℝ := fun i ↦ rfmFlowTerm u x i - rfmFlowTerm u y i
  have hrewrite :
      ∑ k : Fin n, s k * (rfmField (fun i _ ↦ u i) 0 x k - rfmField (fun i _ ↦ u i) 0 y k) =
      ∑ k : Fin n, s k * (Δ k.castSucc - Δ k.succ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [rfmField_apply, Δ]
    ring
  change ∑ k : Fin n, s k * (rfmField (fun i _ ↦ u i) 0 x k - rfmField (fun i _ ↦ u i) 0 y k) ≤ _
  rw [hrewrite, sum_by_parts_fin s Δ]
  have hs_abs : ∀ k, |s k| ≤ 1 := fun k ↦ abs_div_sqrt_le_one (d k) ε hε
  have hsd : ∀ k, |d k| - ε ≤ s k * d k := fun k ↦ by
    have h := abs_sub_eps_le_sq_div_sqrt (d k) ε hε
    have heq : s k * d k = (d k) ^ 2 / Real.sqrt ((d k) ^ 2 + ε ^ 2) := by
      dsimp only [s]; ring
    linarith
  have hsd_nn : ∀ k, 0 ≤ s k * d k := fun k ↦ by
    dsimp only [s]
    have hpos : 0 < Real.sqrt (d k ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have heq : d k / Real.sqrt (d k ^ 2 + ε ^ 2) * d k =
        d k ^ 2 / Real.sqrt (d k ^ 2 + ε ^ 2) := by ring
    rw [heq]
    exact div_nonneg (sq_nonneg _) hpos.le
  have hdiff_le : ∀ k l : Fin n, (s l - s k) * d k ≤ ε := fun k l ↦ by
    have h1 : s l * d k ≤ |d k| := by
      calc s l * d k ≤ |s l * d k| := le_abs_self _
        _ = |s l| * |d k| := abs_mul _ _
        _ ≤ 1 * |d k| := mul_le_mul_of_nonneg_right (hs_abs l) (abs_nonneg _)
        _ = |d k| := one_mul _
    linarith [hsd k]
  have hΔ0 : Δ 0 = -u 0 * d ⟨0, NeZero.pos n⟩ := by
    dsimp only [Δ, d]
    rw [rfmFlowTerm_zero, rfmFlowTerm_zero]
    ring
  have hΔlast : Δ (Fin.last n) = u (Fin.last n) * d ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := by
    dsimp only [Δ, d]
    rw [rfmFlowTerm_last, rfmFlowTerm_last]
    ring
  have hterm0 : s ⟨0, NeZero.pos n⟩ * Δ 0 ≤ -uMin * (|d ⟨0, NeZero.pos n⟩| - ε) := by
    rw [hΔ0]
    have h1 := mul_le_mul_of_nonneg_right (hu_bounds 0).1 (hsd_nn ⟨0, NeZero.pos n⟩)
    have h2 := mul_le_mul_of_nonneg_left (hsd ⟨0, NeZero.pos n⟩) huMin_nn
    linarith
  have htermlast :
      -(s ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ * Δ (Fin.last n)) ≤
        -uMin * (|d ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩| - ε) := by
    rw [hΔlast]
    let kL : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
    have h1 := mul_le_mul_of_nonneg_right (hu_bounds (Fin.last n)).1 (hsd_nn kL)
    have h2 := mul_le_mul_of_nonneg_left (hsd kL) huMin_nn
    linarith
  have hinterior :
      ∑ j : Fin (n - 1),
        (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) * Δ ⟨j.val + 1, by omega⟩ ≤
      2 * ((n - 1 : ℕ) : ℝ) * uMax * ε := by
    calc ∑ j : Fin (n - 1),
          (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) * Δ ⟨j.val + 1, by omega⟩
      _ ≤ ∑ _j : Fin (n - 1), (2 * uMax * ε) := Finset.sum_le_sum fun j _ ↦ by
          let kL : Fin n := ⟨j.val, by omega⟩
          let kR : Fin n := ⟨j.val + 1, by omega⟩
          let idx : Fin (n + 1) := ⟨j.val + 1, by omega⟩
          have hj1 : j.val < n := by omega
          have hj2 : j.val + 1 < n := by omega
          have hexpand :
              (s kR - s kL) * Δ idx =
                u idx * ((1 - x kR) * ((s kR - s kL) * d kL) +
                  y kL * ((s kL - s kR) * d kR)) := by
            dsimp only [Δ, d, idx, kL, kR]
            rw [rfmFlowTerm_def, rfmFlowTerm_def,
              rfmExtState_succ_of_lt x hj1, rfmExtState_succ_of_lt y hj1,
              rfmExtState_succ_of_lt x hj2, rfmExtState_succ_of_lt y hj2]
            ring
          change (s kR - s kL) * Δ idx ≤ 2 * uMax * ε
          rw [hexpand]
          have hA : (1 - x kR) * ((s kR - s kL) * d kL) ≤ ε :=
            (mul_le_mul_of_nonneg_left (hdiff_le kL kR) (by linarith [(hx kR).2])).trans
              (by nlinarith [(hx kR).1, hε])
          have hB : y kL * ((s kL - s kR) * d kR) ≤ ε :=
            (mul_le_mul_of_nonneg_left (hdiff_le kR kL) (hy kL).1).trans
              (by nlinarith [(hy kL).2, hε])
          calc u idx * ((1 - x kR) * ((s kR - s kL) * d kL) + y kL * ((s kL - s kR) * d kR))
            _ ≤ u idx * (2 * ε) :=
              mul_le_mul_of_nonneg_left (by linarith) (huMin_nn.trans (hu_bounds idx).1)
            _ ≤ uMax * (2 * ε) := mul_le_mul_of_nonneg_right (hu_bounds idx).2 (by positivity)
            _ = 2 * uMax * ε := by ring
      _ = 2 * ((n - 1 : ℕ) : ℝ) * uMax * ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- **`ℓ¹` non-expansiveness of the RFM** on `ODE.boxCube (Fin n) 0 1`: for any two continuous
solutions `x, y` of `Papers.«arxiv-2210.10404».rfmField u` on `Icc a b` staying in `[0, 1]^n` under
continuous nonnegative rates `u`, the `ℓ¹` distance `∑ k, |x t k - y t k|` is nonincreasing in `t ∈
Icc a b`. -/
theorem rfm_l1_nonexpansive {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {a b : ℝ}
    {x y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu_nonneg : ∀ i, ∀ t ∈ Icc a b, 0 ≤ u i t)
    (hu_cont : ∀ i, ContinuousOn (u i) (Icc a b))
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (rfmField u t (x t)) t)
    (hx_box : ∀ t ∈ Icc a b, x t ∈ boxCube (Fin n) 0 1)
    (hy_cont : ContinuousOn y (Icc a b))
    (hy_deriv : ∀ t ∈ Ioo a b, HasDerivAt y (rfmField u t (y t)) t)
    (hy_box : ∀ t ∈ Icc a b, y t ∈ boxCube (Fin n) 0 1) :
    ∀ t ∈ Icc a b, ∑ k : Fin n, |x t k - y t k| ≤ ∑ k : Fin n, |x a k - y a k| := by
  intro t ht
  by_cases hn : n = 0
  · subst hn; simp
  have : NeZero n := ⟨hn⟩
  have hab : a ≤ b := ht.1.trans ht.2
  have hbound : ∀ i : Fin (n + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc a b, u i s ≤ M := fun i ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu_cont i)
    refine ⟨max C 0, le_max_right C 0, fun s hs ↦ ?_⟩
    have hnorm : |u i s| ≤ C := by simpa only [Real.norm_eq_abs] using hC s hs
    exact (le_abs_self _).trans (hnorm.trans (le_max_left C 0))
  choose M hM_nn hM_le using hbound
  let uMax : ℝ := ∑ i : Fin (n + 1), M i
  have huMax_nn : 0 ≤ uMax := Finset.sum_nonneg fun i _ ↦ hM_nn i
  have hu_le_uMax : ∀ i, ∀ s ∈ Icc a b, u i s ≤ uMax := fun i s hs ↦
    (hM_le i s hs).trans (Finset.single_le_sum (fun j _ ↦ hM_nn j) (Finset.mem_univ i))
  let C : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * uMax
  have hC_nn : 0 ≤ C := by positivity
  have hV_eps : ∀ ε > 0,
      ∑ k : Fin n, |x t k - y t k| ≤
        ∑ k : Fin n, |x a k - y a k| + ((n : ℝ) + C * (t - a)) * ε := by
    intro ε hε
    let V : ℝ → ℝ := fun s ↦ ∑ k : Fin n, Real.sqrt ((x s k - y s k) ^ 2 + ε ^ 2)
    let W : ℝ → ℝ := fun s ↦ V s - C * ε * s
    have hcoord (k : Fin n) : ContinuousOn (fun s ↦ x s k - y s k) (Icc a b) :=
      ((EuclideanSpace.proj k).continuous.comp_continuousOn hx_cont).sub
        ((EuclideanSpace.proj k).continuous.comp_continuousOn hy_cont)
    have hV_cont : ContinuousOn V (Icc a b) := by
      have hterm (k : Fin n) :
          ContinuousOn (fun s ↦ Real.sqrt ((x s k - y s k) ^ 2 + ε ^ 2)) (Icc a b) :=
        Real.continuous_sqrt.comp_continuousOn (((hcoord k).pow 2).add continuousOn_const)
      change ContinuousOn (fun s ↦ ∑ k : Fin n, Real.sqrt ((x s k - y s k) ^ 2 + ε ^ 2)) (Icc a b)
      fun_prop
    have hW_cont : ContinuousOn W (Icc a b) :=
      hV_cont.sub (continuousOn_const.mul continuousOn_id)
    have hW_deriv : ∀ s ∈ interior (Icc a b),
        HasDerivWithinAt W
          ((∑ k : Fin n,
              ((x s k - y s k) / Real.sqrt ((x s k - y s k) ^ 2 + ε ^ 2)) *
                (rfmField u s (x s) k - rfmField u s (y s) k)) - C * ε)
          (interior (Icc a b)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hVd : HasDerivAt V
          (∑ k : Fin n,
            ((x s k - y s k) / Real.sqrt ((x s k - y s k) ^ 2 + ε ^ 2)) *
              (rfmField u s (x s) k - rfmField u s (y s) k)) s :=
        HasDerivAt.fun_sum fun k _ ↦ by
          have hdk : HasDerivAt (fun r ↦ x r k - y r k)
              (rfmField u s (x s) k - rfmField u s (y s) k) s :=
            (hasDerivAt_coord (hx_deriv s hs) k).sub (hasDerivAt_coord (hy_deriv s hs) k)
          exact HasDerivAt.comp s (h₂ := fun r : ℝ ↦ Real.sqrt (r ^ 2 + ε ^ 2))
            (hasDerivAt_sqrt_sq_add_sq (x s k - y s k) ε hε) hdk
      have hlin : HasDerivAt (fun r : ℝ ↦ C * ε * r) (C * ε) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (C * ε)
      exact (hVd.sub hlin).hasDerivWithinAt
    have hW_nonpos : ∀ s ∈ interior (Icc a b),
        (∑ k : Fin n,
          ((x s k - y s k) / Real.sqrt ((x s k - y s k) ^ 2 + ε ^ 2)) *
            (rfmField u s (x s) k - rfmField u s (y s) k)) - C * ε ≤ 0 := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs_Icc : s ∈ Icc a b := Ioo_subset_Icc_self hs
      have hbound_s := smoothL1_deriv_le (u := fun i ↦ u i s) (uMin := 0) (uMax := uMax)
        le_rfl (fun i ↦ ⟨hu_nonneg i s hs_Icc, hu_le_uMax i s hs_Icc⟩) hε
        (hx_box s hs_Icc) (hy_box s hs_Icc)
      have hfield_eq : ∀ z, rfmField (fun i _ ↦ u i s) 0 z = rfmField u s z := fun _ ↦ rfl
      simp_rw [hfield_eq] at hbound_s; dsimp only [C]; linarith
    have hWt : W t ≤ W a := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      hW_cont hW_deriv hW_nonpos ⟨le_rfl, hab⟩ ht ht.1
    have hlb : ∑ k : Fin n, |x t k - y t k| ≤ V t :=
      Finset.sum_le_sum fun k _ ↦ Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt (by nlinarith)
    have hub : V a ≤ ∑ k : Fin n, |x a k - y a k| + (n : ℝ) * ε := by
      have hsum : V a ≤ ∑ k : Fin n, (|x a k - y a k| + ε) := Finset.sum_le_sum fun k _ ↦ by
        rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_abs (x a k - y a k), abs_nonneg (x a k - y a k), hε]
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
    dsimp only [W] at hWt; linarith
  by_contra hnot; push Not at hnot
  set gap := (∑ k : Fin n, |x t k - y t k|) - (∑ k : Fin n, |x a k - y a k|)
  have hgap : 0 < gap := sub_pos.mpr hnot
  have hden : 0 < (n : ℝ) + C * (t - a) := by
    nlinarith [Nat.cast_pos (α := ℝ).mpr (NeZero.pos n), sub_nonneg.mpr ht.1]
  set ε := gap / (2 * ((n : ℝ) + C * (t - a)))
  have hle := hV_eps ε (by positivity)
  have hprod : ((n : ℝ) + C * (t - a)) * ε = gap / 2 := by dsimp only [ε]; field_simp [hden.ne']
  linarith

end L1Contraction

/-! ## Strict Interiority and Existence-Uniqueness of the `T`-Periodic Solution -/

section PeriodicSolution

/-- **Strict interiority of periodic RFM solutions**: every `T`-periodic solution `γ` of
`Papers.«arxiv-2210.10404».rfmField u` staying in `ODE.boxCube (Fin n) 0 1` under strictly positive
transition rates lies in the open unit cube `Papers.«arxiv-2210.10404».rfmOpenCube n` for all `t :
ℝ`. -/
theorem rfmPeriodicSol_mem_openCube {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu_pos : ∀ i t, 0 < u i t)
    (hγ_sol : IsNonautPeriodicODESol T (rfmField u) γ)
    (hγ_box : ∀ t, γ t ∈ boxCube (Fin n) 0 1) :
    ∀ t, γ t ∈ rfmOpenCube n := by
  have hmin_deriv {k : Fin n} {t : ℝ} (heq : 0 = γ t k) : rfmField u t (γ t) k = 0 := by
    have hmin : IsLocalMin (fun s ↦ γ s k) t :=
      Eventually.of_forall fun s ↦ by change γ t k ≤ γ s k; rw [← heq]; exact (hγ_box s k).1
    exact (hasDerivAt_coord (hγ_sol.2 t) k).deriv ▸ hmin.deriv_eq_zero
  have hmax_deriv {k : Fin n} {t : ℝ} (heq : γ t k = 1) : rfmField u t (γ t) k = 0 := by
    have hmax : IsLocalMax (fun s ↦ γ s k) t :=
      Eventually.of_forall fun s ↦ by change γ s k ≤ γ t k; rw [heq]; exact (hγ_box s k).2
    exact (hasDerivAt_coord (hγ_sol.2 t) k).deriv ▸ hmax.deriv_eq_zero
  have hpos : ∀ (m : ℕ) (hm : m < n) (t : ℝ), 0 < γ t ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm t
      refine lt_of_le_of_ne (hγ_box t ⟨0, hm⟩).1 fun heq ↦ ?_
      have hd := hmin_deriv heq
      have hcast : (⟨0, hm⟩ : Fin n).castSucc = (0 : Fin (n + 1)) := rfl
      rw [rfmField_apply, rfmFlowTerm_def, rfmFlowTerm_def, hcast, Fin.val_zero, Fin.val_succ,
        rfmExtState_zero, rfmExtState_succ_of_lt (γ t) hm, ← heq] at hd
      linarith [hu_pos 0 t]
    | succ m ih =>
      intro hm t
      refine lt_of_le_of_ne (hγ_box t ⟨m + 1, hm⟩).1 fun heq ↦ ?_
      have hd := hmin_deriv heq
      have hprev : 0 < u (⟨m + 1, hm⟩ : Fin n).castSucc t * γ t ⟨m, by omega⟩ :=
        mul_pos (hu_pos _ t) (ih (by omega) t)
      rw [rfmField_apply, rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_castSucc, Fin.val_succ,
        rfmExtState_succ_of_lt (γ t) (by omega), rfmExtState_succ_of_lt (γ t) hm, ← heq] at hd
      linarith
  have hlt1 : ∀ (d : ℕ) (hd : d < n) (t : ℝ), γ t ⟨n - 1 - d, by omega⟩ < 1 := by
    intro d
    induction d with
    | zero =>
      intro hd t
      let kLast : Fin n := ⟨n - 1 - 0, by omega⟩
      refine lt_of_le_of_ne (hγ_box t kLast).2 fun heq ↦ ?_
      have hd0 := hmax_deriv heq
      have hgt : n < kLast.val + 1 + 1 := by dsimp only [kLast]; omega
      rw [rfmField_apply, rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_castSucc, Fin.val_succ,
        rfmExtState_succ_fin (γ t) kLast, heq, rfmExtState_of_gt (γ t) hgt] at hd0
      linarith [hu_pos kLast.succ t]
    | succ d ih =>
      intro hd t
      let kCur : Fin n := ⟨n - 1 - (d + 1), by omega⟩
      let kNext : Fin n := ⟨n - 1 - d, by omega⟩
      refine lt_of_le_of_ne (hγ_box t kCur).2 fun heq ↦ ?_
      have hd0 := hmax_deriv heq
      have hprod : 0 < u kCur.succ t * (1 - γ t kNext) :=
        mul_pos (hu_pos _ t) (sub_pos.mpr (ih (by omega) t))
      have hval : kCur.val + 1 + 1 = kNext.val + 1 := by dsimp only [kCur, kNext]; omega
      rw [rfmField_apply, rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_castSucc, Fin.val_succ,
        rfmExtState_succ_fin (γ t) kCur, heq, hval, rfmExtState_succ_fin (γ t) kNext] at hd0
      linarith
  intro t k
  refine ⟨hpos k.val k.isLt t, ?_⟩
  have h1 := hlt1 (n - 1 - k.val) (by omega) t
  have hidx : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := by ext; simp; omega
  rwa [hidx] at h1

private theorem exists_rfmPeriodicSol_boxCube {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsNonautPeriodicODESol T (rfmField u) γ ∧ ∀ t, γ t ∈ boxCube (Fin n) 0 1 := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_rfmClampedField_of_periodic hT hu_cont hu_per
  have hK_ne : (boxCube (Fin n) 0 1).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hK_inv : ∀ x : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn x (Icc 0 (0 + T)) → x 0 ∈ boxCube (Fin n) 0 1 →
      IsNonautODESolOn (rfmClampedField u) x (Icc 0 (0 + T)) →
      ∀ t ∈ Icc 0 (0 + T), x t ∈ boxCube (Fin n) 0 1 := fun x hx_cont hx0 hx_sol ↦
    rfm_mem_boxCube_of_sol (fun t _ i ↦ (hu_pos i t).le) hx_cont
      (fun t ht ↦ hx_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc])) hx0
  obtain ⟨γ, hγ_per, hγ_box⟩ := exists_isNonautPeriodicODESol_of_compactConvex
    (f := rfmClampedField u) (t₀ := 0) (ω := T) (L := L) (K := boxCube (Fin n) 0 1)
    hT (rfmClampedField_periodic hu_per) (continuous_uncurry_rfmClampedField hu_cont)
    (fun t _ ↦ hL t) hK_ne (isCompact_boxCube_unit n) (convex_boxCube (Fin n) 0 1) hK_inv
  exact ⟨γ, ⟨hγ_per.1, fun t ↦ rfmClampedField_eq_rfmField_of_mem_boxCube u t (hγ_box t) ▸
    hγ_per.2 t⟩, hγ_box⟩

private theorem eq_zero_of_periodic_nonneg_integral_zero {T : ℝ} {g : ℝ → ℝ}
    (hT : 0 < T) (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) (hg_per : Periodic g T)
    (hint : ∫ t in (0 : ℝ)..T, g t = 0) : ∀ t, g t = 0 := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hF_deriv : ∀ t, HasDerivAt F (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hF_per : Periodic F T := fun t ↦ by
    dsimp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 T) (hg_cont.intervalIntegrable T (t + T)), hint, zero_add]
    have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := t) g T
    rw [zero_add] at hcomp; rw [← hcomp]; simp only [hg_per _]
  have hF_mono : Monotone F := monotone_of_deriv_nonneg
    (fun t ↦ (hF_deriv t).differentiableAt) (fun t ↦ (hF_deriv t).deriv.symm ▸ hg_nn t)
  have hF_zero : ∀ t : ℝ, F t = 0 := fun t ↦ by
    let m : ℤ := ⌊t / T⌋
    have hs1 : 0 ≤ t - (m : ℝ) * T := by
      have h := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); linarith
    have hs2 : t - (m : ℝ) * T ≤ T := by
      have h := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); linarith
    have hshift : F t = F (t - (m : ℝ) * T) := by
      simpa only [sub_add_cancel] using hF_per.int_mul m (t - (m : ℝ) * T)
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    rw [hshift]
    exact le_antisymm ((hF_mono hs2).trans_eq hint) (hF0 ▸ hF_mono hs1)
  intro t
  exact (hF_deriv t).unique <|
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hF_zero)

private theorem rfmPeriodicSol_unique_aux {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T)
    {x y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_sol : IsNonautPeriodicODESol T (rfmField u) x) (hx_box : ∀ t, x t ∈ boxCube (Fin n) 0 1)
    (hy_sol : IsNonautPeriodicODESol T (rfmField u) y) (hy_box : ∀ t, y t ∈ boxCube (Fin n) 0 1) :
    x = y := by
  have hx_open : ∀ t, x t ∈ rfmOpenCube n := rfmPeriodicSol_mem_openCube hu_pos hx_sol hx_box
  obtain ⟨uMin, uMax, huMin_pos, huMax_pos, hu_bounds⟩ :=
    exists_bounds_periodic_pos hT hu_pos hu_cont hu_per
  let k0 : Fin n := ⟨0, NeZero.pos n⟩
  let kL : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
  have hx_cont : Continuous x := hx_sol.continuous
  have hy_cont : Continuous y := hy_sol.continuous
  have hf_uc : Continuous (uncurry (rfmField u)) := continuous_uncurry_rfmField hu_cont
  have hdk0_cont : Continuous (fun t ↦ |x t k0 - y t k0|) :=
    continuous_abs.comp (((EuclideanSpace.proj k0).continuous.comp hx_cont).sub
      ((EuclideanSpace.proj k0).continuous.comp hy_cont))
  have hI0_le : ∀ ε > 0,
      uMin * (∫ t in (0 : ℝ)..T, |x t k0 - y t k0|) ≤
        (2 * uMin + 2 * ((n - 1 : ℕ) : ℝ) * uMax) * ε * T := by
    intro ε hε
    let V : ℝ → ℝ := fun t ↦ ∑ k : Fin n, Real.sqrt ((x t k - y t k) ^ 2 + ε ^ 2)
    let V' : ℝ → ℝ := fun t ↦ ∑ k : Fin n,
      ((x t k - y t k) / Real.sqrt ((x t k - y t k) ^ 2 + ε ^ 2)) *
        (rfmField u t (x t) k - rfmField u t (y t) k)
    have hV_deriv : ∀ t, HasDerivAt V (V' t) t := fun t ↦
      HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.comp t (h₂ := fun r : ℝ ↦ Real.sqrt (r ^ 2 + ε ^ 2))
        (hasDerivAt_sqrt_sq_add_sq (x t k - y t k) ε hε)
        ((hasDerivAt_coord (hx_sol.2 t) k).sub (hasDerivAt_coord (hy_sol.2 t) k))
    have hV'_cont : Continuous V' := by
      have hterm (k : Fin n) : Continuous (fun t ↦
          ((x t k - y t k) / Real.sqrt ((x t k - y t k) ^ 2 + ε ^ 2)) *
            (rfmField u t (x t) k - rfmField u t (y t) k)) := by
        have hdk : Continuous (fun t ↦ x t k - y t k) :=
          ((EuclideanSpace.proj k).continuous.comp hx_cont).sub
            ((EuclideanSpace.proj k).continuous.comp hy_cont)
        exact (hdk.div (Real.continuous_sqrt.comp ((hdk.pow 2).add continuous_const))
          fun s ↦ (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
            (sq_pos_of_pos hε))).ne').mul
          (((EuclideanSpace.proj k).continuous.comp (hf_uc.comp (continuous_id.prodMk hx_cont))).sub
            ((EuclideanSpace.proj k).continuous.comp (hf_uc.comp (continuous_id.prodMk hy_cont))))
      change Continuous (fun t ↦ ∑ k : Fin n,
        ((x t k - y t k) / Real.sqrt ((x t k - y t k) ^ 2 + ε ^ 2)) *
          (rfmField u t (x t) k - rfmField u t (y t) k))
      fun_prop
    have hV_per : V T = V 0 := by
      dsimp only [V]
      rw [show x T = x 0 by simpa only [zero_add] using hx_sol.1 0,
        show y T = y 0 by simpa only [zero_add] using hy_sol.1 0]
    have hint_zero : ∫ t in (0 : ℝ)..T, V' t = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hV_deriv t)
        (hV'_cont.intervalIntegrable 0 T), hV_per, sub_self]
    have hC_rhs : ∀ t ∈ Icc (0 : ℝ) T,
        V' t ≤ -uMin * |x t k0 - y t k0| +
          (2 * uMin + 2 * ((n - 1 : ℕ) : ℝ) * uMax) * ε := fun t _ ↦ by
      have hstep := smoothL1_deriv_le (u := fun i ↦ u i t) (uMin := uMin) (uMax := uMax)
        huMin_pos.le (fun i ↦ hu_bounds i t) hε (hx_box t) (hy_box t)
      have hfield_eq : ∀ z, rfmField (fun i _ ↦ u i t) 0 z = rfmField u t z := fun _ ↦ rfl
      simp_rw [hfield_eq] at hstep
      dsimp only [V', k0, kL] at hstep ⊢
      linarith [mul_nonneg huMin_pos.le (abs_nonneg (x t kL - y t kL))]
    have hf1_int : IntervalIntegrable (fun t ↦ -uMin * |x t k0 - y t k0|) volume 0 T :=
      (continuous_const.mul hdk0_cont).intervalIntegrable 0 T
    have hf2_int : IntervalIntegrable
        (fun _ : ℝ ↦ (2 * uMin + 2 * ((n - 1 : ℕ) : ℝ) * uMax) * ε) volume 0 T :=
      continuous_const.intervalIntegrable 0 T
    have hmono := intervalIntegral.integral_mono_on hT.le
      (hV'_cont.intervalIntegrable 0 T) (hf1_int.add hf2_int) hC_rhs
    rw [hint_zero, intervalIntegral.integral_add hf1_int hf2_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hmono
    linarith
  have hI0_zero : ∫ t in (0 : ℝ)..T, |x t k0 - y t k0| = 0 := by
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _)
    by_contra hpos; push Not at hpos
    let C : ℝ := (2 * uMin + 2 * ((n - 1 : ℕ) : ℝ) * uMax) * T
    have hC_pos : 0 < C := by positivity
    set ε := (uMin * ∫ t in (0 : ℝ)..T, |x t k0 - y t k0|) / (2 * C)
    have hle := hI0_le ε (by positivity)
    have hprod : (2 * uMin + 2 * ((n - 1 : ℕ) : ℝ) * uMax) * ε * T =
        (uMin * ∫ t in (0 : ℝ)..T, |x t k0 - y t k0|) / 2 := by
      dsimp only [ε, C]; field_simp [hC_pos.ne']
    linarith [mul_pos huMin_pos hpos]
  have hx0_eq_y0 : ∀ t : ℝ, x t k0 = y t k0 := fun t ↦
    sub_eq_zero.mp <| abs_eq_zero.mp <| eq_zero_of_periodic_nonneg_integral_zero hT hdk0_cont
      (fun _ ↦ abs_nonneg _) (fun s ↦ by
        simp only [congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k0) (hx_sol.1 s),
          congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k0) (hy_sol.1 s)]) hI0_zero t
  have hcoord_eq : ∀ (m j : ℕ), j ≤ m → ∀ (hj : j < n) (t : ℝ), x t ⟨j, hj⟩ = y t ⟨j, hj⟩ := by
    intro m
    induction m with
    | zero =>
      intro j hj0 hj t; obtain rfl := Nat.le_zero.mp hj0; exact hx0_eq_y0 t
    | succ m ih =>
      intro j hjm hj t
      rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
      · have hm_lt : m < n := by omega
        let km : Fin n := ⟨m, hm_lt⟩
        let km1 : Fin n := ⟨m + 1, hj⟩
        have hderiv_eq : rfmField u t (x t) km = rfmField u t (y t) km := by
          rw [← (hasDerivAt_coord (hx_sol.2 t) km).deriv,
            ← (hasDerivAt_coord (hy_sol.2 t) km).deriv,
            show (fun s ↦ x s km) = (fun s ↦ y s km) from funext fun s ↦ ih m le_rfl hm_lt s]
        have hprev_ext : rfmExtState (x t) m = rfmExtState (y t) m := by
          cases m with
          | zero => rfl
          | succ m' =>
            rw [rfmExtState_succ_of_lt (x t) (by omega), rfmExtState_succ_of_lt (y t) (by omega)]
            exact ih m' (by omega) (by omega) t
        have hcur : x t km = y t km := ih m le_rfl hm_lt t
        rw [rfmField_apply, rfmField_apply, rfmFlowTerm_def, rfmFlowTerm_def,
          rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_castSucc, Fin.val_succ,
          rfmExtState_succ_fin (x t) km, rfmExtState_succ_fin (y t) km,
          hprev_ext, hcur, show km.val + 1 + 1 = km1.val + 1 from rfl,
          rfmExtState_succ_fin (x t) km1, rfmExtState_succ_fin (y t) km1] at hderiv_eq
        have hprod_pos : 0 < u km.succ t * y t km :=
          hcur ▸ mul_pos (hu_pos km.succ t) (hx_open t km).1
        nlinarith
      · exact ih j (Nat.lt_succ_iff.mp hlt) hj t
  funext t
  ext k
  exact hcoord_eq k.val k.val le_rfl k.isLt t

/-- **Global existence and uniqueness of the `T`-periodic RFM solution**: for `n ≥ 1`, `0 < T`, and
continuous, strictly positive, `T`-periodic transition rates `u : Fin (n + 1) → ℝ → ℝ`, there exists
a unique `T`-periodic solution `γ : ℝ → EuclideanSpace ℝ (Fin n)` of
`Papers.«arxiv-2210.10404».rfmField u` staying in `ODE.boxCube (Fin n) 0 1` (which automatically
stays in `Papers.«arxiv-2210.10404».rfmOpenCube n`). -/
theorem existsUnique_rfmPeriodicSol {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsNonautPeriodicODESol T (rfmField u) γ ∧ ∀ t, γ t ∈ boxCube (Fin n) 0 1 := by
  obtain ⟨γ, hγ_sol, hγ_box⟩ := exists_rfmPeriodicSol_boxCube hT hu_pos hu_cont hu_per
  refine ⟨γ, ⟨hγ_sol, hγ_box⟩, ?_⟩
  rintro γ' ⟨hγ'_sol, hγ'_box⟩
  exact rfmPeriodicSol_unique_aux hT hu_pos hu_cont hu_per hγ'_sol hγ'_box hγ_sol hγ_box

/-- The unique `T`-periodic solution of the $n$-dimensional RFM for continuous, strictly positive,
`T`-periodic transition rates `u : Fin (n + 1) → ℝ → ℝ` with `0 < T` (defaulting to `0` outside
those hypotheses). -/
noncomputable def rfmPeriodicSol {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : 0 < T ∧ (∀ i t, 0 < u i t) ∧ (∀ i, Continuous (u i)) ∧ (∀ i, Periodic (u i) T)
    then (existsUnique_rfmPeriodicSol h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
    else 0

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmPeriodicSol`. -/
theorem rfmPeriodicSol_def {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    rfmPeriodicSol T u = by
      classical
      exact if h : 0 < T ∧ (∀ i t, 0 < u i t) ∧ (∀ i, Continuous (u i)) ∧ (∀ i, Periodic (u i) T)
        then (existsUnique_rfmPeriodicSol h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
        else 0 := rfl

private theorem rfmPeriodicSol_spec {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    IsNonautPeriodicODESol T (rfmField u) (rfmPeriodicSol T u) ∧
      ∀ t, rfmPeriodicSol T u t ∈ boxCube (Fin n) 0 1 := by
  have h : 0 < T ∧ (∀ i t, 0 < u i t) ∧ (∀ i, Continuous (u i)) ∧ (∀ i, Periodic (u i) T) :=
    ⟨hT, hu_pos, hu_cont, hu_per⟩
  have hEq : rfmPeriodicSol T u =
      (existsUnique_rfmPeriodicSol hT hu_pos hu_cont hu_per).exists.choose := by
    classical
    rw [rfmPeriodicSol_def]
    exact dite_eq_left h
  rw [hEq]
  exact (existsUnique_rfmPeriodicSol hT hu_pos hu_cont hu_per).exists.choose_spec

/-- Under continuous, strictly positive, `T`-periodic transition rates (`0 < T`),
`Papers.«arxiv-2210.10404».rfmPeriodicSol T u` is a global `T`-periodic ODE solution of
`Papers.«arxiv-2210.10404».rfmField u`. -/
theorem isNonautPeriodicODESol_rfmPeriodicSol {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    IsNonautPeriodicODESol T (rfmField u) (rfmPeriodicSol T u) :=
  (rfmPeriodicSol_spec hT hu_pos hu_cont hu_per).1

/-- Under continuous, strictly positive, `T`-periodic transition rates (`0 < T`),
`Papers.«arxiv-2210.10404».rfmPeriodicSol T u` stays in `ODE.boxCube (Fin n) 0 1` for all `t : ℝ`.
-/
theorem rfmPeriodicSol_mem_boxCube {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (t : ℝ) :
    rfmPeriodicSol T u t ∈ boxCube (Fin n) 0 1 :=
  (rfmPeriodicSol_spec hT hu_pos hu_cont hu_per).2 t

/-- Under continuous, strictly positive, `T`-periodic transition rates (`0 < T`),
`Papers.«arxiv-2210.10404».rfmPeriodicSol T u` lies strictly inside
`Papers.«arxiv-2210.10404».rfmOpenCube n` for all `t : ℝ`. -/
theorem rfmPeriodicSol_mem_openCube_of_periodic {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (t : ℝ) :
    rfmPeriodicSol T u t ∈ rfmOpenCube n :=
  rfmPeriodicSol_mem_openCube hu_pos
    (isNonautPeriodicODESol_rfmPeriodicSol hT hu_pos hu_cont hu_per)
    (rfmPeriodicSol_mem_boxCube hT hu_pos hu_cont hu_per) t

/-- Under continuous, strictly positive, `T`-periodic transition rates (`0 < T`),
`Papers.«arxiv-2210.10404».rfmPeriodicSol T u` is `T`-periodic. -/
theorem rfmPeriodicSol_periodic {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    Periodic (rfmPeriodicSol T u) T :=
  (isNonautPeriodicODESol_rfmPeriodicSol hT hu_pos hu_cont hu_per).1

/-- Under continuous, strictly positive, `T`-periodic transition rates (`0 < T`),
`Papers.«arxiv-2210.10404».rfmPeriodicSol T u` satisfies the RFM ODE at every `t : ℝ`. -/
theorem rfmPeriodicSol_hasDerivAt {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (t : ℝ) :
    HasDerivAt (rfmPeriodicSol T u) (rfmField u t (rfmPeriodicSol T u t)) t :=
  (isNonautPeriodicODESol_rfmPeriodicSol hT hu_pos hu_cont hu_per).2 t

/-- Under continuous, strictly positive, `T`-periodic transition rates (`0 < T`),
`Papers.«arxiv-2210.10404».rfmPeriodicSol T u` is continuous on `ℝ`. -/
theorem rfmPeriodicSol_continuous {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    Continuous (rfmPeriodicSol T u) :=
  (isNonautPeriodicODESol_rfmPeriodicSol hT hu_pos hu_cont hu_per).continuous

/-- Uniqueness characterization of `Papers.«arxiv-2210.10404».rfmPeriodicSol T u`: any `T`-periodic
solution of `Papers.«arxiv-2210.10404».rfmField u` staying in `ODE.boxCube (Fin n) 0 1` coincides
with `Papers.«arxiv-2210.10404».rfmPeriodicSol T u`. -/
theorem eq_rfmPeriodicSol_of_isNonautPeriodicODESol {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T)
    (hγ_sol : IsNonautPeriodicODESol T (rfmField u) γ)
    (hγ_box : ∀ t, γ t ∈ boxCube (Fin n) 0 1) :
    γ = rfmPeriodicSol T u :=
  (existsUnique_rfmPeriodicSol hT hu_pos hu_cont hu_per).unique
    ⟨hγ_sol, hγ_box⟩ (rfmPeriodicSol_spec hT hu_pos hu_cont hu_per)

/-- For constant strictly positive transition rates `uBar`, the unique `T`-periodic RFM solution (`0
< T`) is identically equal to the constant-rate equilibrium
`Papers.«arxiv-2210.10404».rfmEquilibrium uBar`. -/
theorem rfmPeriodicSol_const_eq_rfmEquilibrium {n : ℕ} [NeZero n] {uBar : Fin (n + 1) → ℝ} {T : ℝ}
    (hT : 0 < T) (hu : ∀ i, 0 < uBar i) (t : ℝ) :
    rfmPeriodicSol T (fun i _ ↦ uBar i) t = rfmEquilibrium uBar := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun _ ↦ rfmEquilibrium uBar
  have hγ_sol : IsNonautPeriodicODESol T (rfmField (fun i _ ↦ uBar i)) γ := by
    refine ⟨fun _ ↦ rfl, fun s ↦ ?_⟩
    rw [(isRFMEquilibrium_rfmEquilibrium hu).rfmField_eq_zero s]
    exact hasDerivAt_const s (rfmEquilibrium uBar)
  have hγ_box : ∀ s, γ s ∈ boxCube (Fin n) 0 1 := fun _ ↦
    rfmOpenCube_subset_boxCube n (rfmEquilibrium_mem_openCube hu)
  have heq : γ = rfmPeriodicSol T (fun i _ ↦ uBar i) :=
    eq_rfmPeriodicSol_of_isNonautPeriodicODESol hT (fun i _ ↦ hu i)
      (fun _ ↦ continuous_const) (fun _ _ ↦ rfl) hγ_sol hγ_box
  exact (congrFun heq t).symm

end PeriodicSolution

/-! ## Production Rates and Gain of Entrainment -/

section GainOfEntrainment

/-- The `i`-th period-averaged transition rate $\bar{u}_i = T^{-1} \int_0^T u_i(t)\,dt$. -/
noncomputable def rfmRateAverage {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) : ℝ :=
  Dynamics.periodAverage T (u i)

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmRateAverage`. -/
theorem rfmRateAverage_def {n : ℕ} (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    rfmRateAverage T u i = Dynamics.periodAverage T (u i) := rfl

/-- The constant-rate production rate $R_C(\bar{u}) = \bar{u}_n e_n$ associated to constant
transition rates `uBar : Fin (n + 1) → ℝ`. -/
noncomputable def rfmConstantProductionRate {n : ℕ} [NeZero n] (uBar : Fin (n + 1) → ℝ) : ℝ :=
  uBar (Fin.last n) * rfmEquilibrium uBar ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmConstantProductionRate`. -/
theorem rfmConstantProductionRate_def {n : ℕ} [NeZero n] (uBar : Fin (n + 1) → ℝ) :
    rfmConstantProductionRate uBar =
      uBar (Fin.last n) * rfmEquilibrium uBar ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := rfl

/-- The periodic average production rate $R_P(u) = T^{-1} \int_0^T u_n(t) \gamma_n(t)\,dt$ along the
unique `T`-periodic RFM solution `Papers.«arxiv-2210.10404».rfmPeriodicSol T u`. -/
noncomputable def rfmPeriodicProductionRate {n : ℕ} [NeZero n] (T : ℝ)
    (u : Fin (n + 1) → ℝ → ℝ) : ℝ :=
  Dynamics.periodAverage T
    (fun t ↦ u (Fin.last n) t * rfmPeriodicSol T u t ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩)

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmPeriodicProductionRate`. -/
theorem rfmPeriodicProductionRate_def {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    rfmPeriodicProductionRate T u =
      Dynamics.periodAverage T
        (fun t ↦ u (Fin.last n) t *
          rfmPeriodicSol T u t ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) := rfl

/-- The $n$-dimensional RFM **admits a Gain of Entrainment (GOE)** for period `T` and transition
rates `u` if the periodic average production rate exceeds the constant-rate production rate at the
averaged rates: $R_P(u) > R_C(\bar{u})$. -/
def HasRFMGainOfEntrainment {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) : Prop :=
  rfmConstantProductionRate (rfmRateAverage T u) < rfmPeriodicProductionRate T u

/-- Defining equality for `Papers.«arxiv-2210.10404».HasRFMGainOfEntrainment`. -/
theorem hasRFMGainOfEntrainment_def {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    HasRFMGainOfEntrainment T u =
      (rfmConstantProductionRate (rfmRateAverage T u) < rfmPeriodicProductionRate T u) := rfl

/-- Characterization of `Papers.«arxiv-2210.10404».HasRFMGainOfEntrainment`. -/
@[simp, grind =]
theorem hasRFMGainOfEntrainment_iff {n : ℕ} [NeZero n] {T : ℝ} {u : Fin (n + 1) → ℝ → ℝ} :
    HasRFMGainOfEntrainment T u ↔
      rfmConstantProductionRate (rfmRateAverage T u) < rfmPeriodicProductionRate T u := Iff.rfl

/-- Characterization of the absence of Gain of Entrainment (`R_P ≤ R_C`). -/
theorem not_hasRFMGainOfEntrainment_iff {n : ℕ} [NeZero n] {T : ℝ} {u : Fin (n + 1) → ℝ → ℝ} :
    ¬ HasRFMGainOfEntrainment T u ↔
      rfmPeriodicProductionRate T u ≤ rfmConstantProductionRate (rfmRateAverage T u) :=
  not_lt

/-- For constant strictly positive transition rates `uBar` and period `0 < T`, the periodic
production rate coincides with the constant production rate (`R_P = R_C`). -/
theorem rfmPeriodicProductionRate_const {n : ℕ} [NeZero n] {uBar : Fin (n + 1) → ℝ} {T : ℝ}
    (hT : 0 < T) (hu : ∀ i, 0 < uBar i) :
    rfmPeriodicProductionRate T (fun i _ ↦ uBar i) = rfmConstantProductionRate uBar := by
  rw [rfmPeriodicProductionRate_def, rfmConstantProductionRate_def]
  have hfun :
      (fun t ↦ uBar (Fin.last n) *
        rfmPeriodicSol T (fun i _ ↦ uBar i) t ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) =
      (fun _ ↦ uBar (Fin.last n) *
        rfmEquilibrium uBar ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) := by
    funext t
    rw [rfmPeriodicSol_const_eq_rfmEquilibrium hT hu t]
  rw [hfun, Dynamics.periodAverage_const hT.ne']

end GainOfEntrainment

end Papers.arxiv_2210_10404
