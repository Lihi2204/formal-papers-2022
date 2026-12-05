module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Gholizadeh Zivlaei and Angelo B.
   Mingarelli, "On the basic theory of some generalized and fractional derivatives",
   arXiv:2204.12450, https://arxiv.org/abs/2204.12450. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2204_12450.Calculus
public import Papers.arxiv_2204_12450.FractionalKernels

import PaperLib.Analysis.ODE.LebesgueGronwall

/-!
# Generalized Riccati Equations and Fractional Calculus Specializations

Existence, Picard contraction convergence, and global uniqueness for the generalized Riccati
initial value problem `D_p u(t) + u(t)^2 = q(t)`, `u(0) = u_0` on `[0, T]`, together with
specializations to Khalil and Abu-Shady–Kaabar fractional kernels and the Section 4 remarks
covering Katugampola's Rolle theorem, Mean Value Theorem, Fundamental Theorem of Calculus, and
Abu-Shady–Kaabar's generalized Cauchy Mean Value Theorem from Zivlaei and Mingarelli,
*On the basic theory of some generalized and fractional derivatives* (`arXiv:2204.12450`).

## Main declarations

- **Interval norm helpers**: `Papers.«arxiv-2204.12450».uniformNormOn`, `uniformNormOn_def`,
  `uniformNormOn_nonneg`, `abs_le_uniformNormOn`, `uniformNormOn_le_of_forall`,
  `Papers.«arxiv-2204.12450».l1NormOn`, `l1NormOn_def`, `l1NormOn_nonneg`,
  `abs_integral_le_l1NormOn`.
- **Generalized Riccati equation (Section 6)**: `Papers.«arxiv-2204.12450».riccatiPicardMap`,
  `riccatiPicardMap_apply`, `riccatiPicardMap_zero`,
  `Papers.«arxiv-2204.12450».riccati_existsUnique_and_picard_convergence`,
  `Papers.«arxiv-2204.12450».existsUnique_continuousOn_pRiccati`,
  `Papers.«arxiv-2204.12450».existsUnique_continuousOn_pRiccati_zero`, and
  `Papers.«arxiv-2204.12450».riccati_nonvacuity_witness`.
- **Section 6 fractional Riccati specializations**:
  `Papers.«arxiv-2204.12450».intervalIntegrable_inv_deriv_khalilKernel`,
  `Papers.«arxiv-2204.12450».l1NormOn_inv_deriv_khalilKernel`,
  `Papers.«arxiv-2204.12450».existsUnique_continuousOn_pRiccati_khalil`,
  `Papers.«arxiv-2204.12450».intervalIntegrable_inv_deriv_abuShadyKaabarKernel`,
  `Papers.«arxiv-2204.12450».l1NormOn_inv_deriv_abuShadyKaabarKernel`,
  `Papers.«arxiv-2204.12450».existsUnique_continuousOn_pRiccati_abuShadyKaabar`,
  `Papers.«arxiv-2204.12450».exists_pDeriv_eq_zero_abuShadyKaabar`, and
  `Papers.«arxiv-2204.12450».exists_pDeriv_mvt_abuShadyKaabar`.
- **Section 4 remark specializations**:
  `Papers.«arxiv-2204.12450».exists_pDeriv_cauchy_mvt_abuShadyKaabar`,
  `Papers.«arxiv-2204.12450».exists_pDeriv_cauchy_mvt_katugampola`,
  `Papers.«arxiv-2204.12450».exists_pDeriv_eq_zero_katugampola`, and
  `Papers.«arxiv-2204.12450».hasPDerivAt_pIntegral_katugampola`.

## Source correspondence

* `main.tex`: Section 6 (`\eqref{hypx}`–`\eqref{rde}`, Remark on
  lines 605–612) and Section 4 Remarks (line 382 `\cite{as}` Theorem 6 and `\cite{kat}`
  Theorem 2.9, line 407 `\cite{kat}` Theorem 2.8, and line 427 `\cite{kat}` Theorem 3.2).
-/

@[expose] public section

namespace Papers.arxiv_2204_12450

open Filter Set MeasureTheory
open scoped Topology

/-! ### 1. Interval Norm Helpers -/

/-- Supremum norm of `q : ℝ → ℝ` on `[a, b]`, defined as `sSup ((fun t ↦ |q t|) '' Set.Icc a b)`. -/
noncomputable def uniformNormOn (q : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun t ↦ |q t|) '' Set.Icc a b)

/-- Definitional formula for `uniformNormOn`. -/
theorem uniformNormOn_def (q : ℝ → ℝ) (a b : ℝ) :
    uniformNormOn q a b = sSup ((fun t ↦ |q t|) '' Set.Icc a b) := rfl

/-- On a nonempty interval `[a, b]`, the uniform norm of a continuous function is nonnegative. -/
theorem uniformNormOn_nonneg {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : ContinuousOn q (Set.Icc a b)) : 0 ≤ uniformNormOn q a b := by
  rw [uniformNormOn_def]
  have hbdd : BddAbove ((fun t ↦ |q t|) '' Set.Icc a b) := isCompact_Icc.bddAbove_image hq.abs
  exact (abs_nonneg (q a)).trans (le_csSup hbdd ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)

/-- Pointwise bound `|q t| ≤ uniformNormOn q a b` for `t ∈ [a, b]` when `q` is continuous on
`[a, b]`. -/
theorem abs_le_uniformNormOn {q : ℝ → ℝ} {a b t : ℝ} (hq : ContinuousOn q (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) : |q t| ≤ uniformNormOn q a b := by
  rw [uniformNormOn_def]
  exact le_csSup (isCompact_Icc.bddAbove_image hq.abs) ⟨t, ht, rfl⟩

/-- Upper bound on `uniformNormOn q a b` from a uniform pointwise bound on `[a, b]` when
`a ≤ b`. -/
theorem uniformNormOn_le_of_forall {q : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hq : ∀ t ∈ Set.Icc a b, |q t| ≤ M) : uniformNormOn q a b ≤ M := by
  rw [uniformNormOn_def]
  exact csSup_le ⟨|q a|, a, Set.left_mem_Icc.mpr hab, rfl⟩ fun _ ⟨t, ht, hqt⟩ ↦ hqt ▸ hq t ht

/-- `L^1` norm of `g : ℝ → ℝ` on `[a, b]`, defined as `∫ t in a..b, |g t|`. -/
noncomputable def l1NormOn (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, |g t|

/-- Definitional formula for `l1NormOn`. -/
theorem l1NormOn_def (g : ℝ → ℝ) (a b : ℝ) :
    l1NormOn g a b = ∫ t in a..b, |g t| := rfl

/-- When `a ≤ b`, `l1NormOn g a b` is nonnegative. -/
theorem l1NormOn_nonneg {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) : 0 ≤ l1NormOn g a b := by
  rw [l1NormOn_def]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for interval integrals: `|∫ t in a..b, g t| ≤ l1NormOn g a b` when
`a ≤ b`. -/
theorem abs_integral_le_l1NormOn {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    |∫ t in a..b, g t| ≤ l1NormOn g a b := by
  rw [l1NormOn_def]
  exact intervalIntegral.abs_integral_le_integral_abs hab

/-! ### 2. Generalized Riccati Picard Map, Contraction, and Global Uniqueness -/

private lemma continuousOn_rhs_of_continuousOn {q u : ℝ → ℝ} {a b : ℝ}
    (hq : ContinuousOn q (Set.Icc a b)) (hu : ContinuousOn u (Set.Icc a b)) :
    ContinuousOn (fun s ↦ q s - u s ^ 2) (Set.Icc a b) :=
  hq.sub (hu.pow 2)

private lemma intervalIntegrable_div_deriv {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun s ↦ (deriv (p s) 0)⁻¹) volume a b) :
    IntervalIntegrable (fun s ↦ f s / deriv (p s) 0) volume a b := by
  simpa [div_eq_mul_inv] using hp_int.continuousOn_mul (by rwa [Set.uIcc_of_le hab])

/-- The Picard integral operator `F u (t) = u₀ + pIntegral p (fun s ↦ q s - u s ^ 2) 0 t` on
`C(Set.Icc 0 T, ℝ)` associated with the generalized Riccati IVP `D_p u + u^2 = q`, `u(0) = u₀`. -/
noncomputable def riccatiPicardMap (p : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (u₀ T : ℝ) (hT : 0 ≤ T)
    (hq : ContinuousOn q (Set.Icc 0 T))
    (hp_int : IntervalIntegrable (fun s ↦ (deriv (p s) 0)⁻¹) volume 0 T)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t := u₀ + pIntegral p (fun s ↦ q s - (Set.IccExtend hT u s) ^ 2) 0 t
  continuous_toFun := by
    have hu_ext : ContinuousOn (Set.IccExtend hT u) (Set.Icc 0 T) :=
      (continuous_IccExtend_iff.mpr u.continuous).continuousOn
    have hcont : ContinuousOn
        (fun t ↦ u₀ + pIntegral p (fun s ↦ q s - (Set.IccExtend hT u s) ^ 2) 0 t)
        (Set.Icc 0 T) :=
      continuousOn_const.add
        (continuousOn_pIntegral hT (continuousOn_rhs_of_continuousOn hq hu_ext) hp_int)
    exact continuousOn_iff_continuous_domRestrict.mp hcont

/-- Pointwise evaluation formula for `riccatiPicardMap`. -/
@[simp]
theorem riccatiPicardMap_apply (p : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (u₀ T : ℝ) (hT : 0 ≤ T)
    (hq : ContinuousOn q (Set.Icc 0 T))
    (hp_int : IntervalIntegrable (fun s ↦ (deriv (p s) 0)⁻¹) volume 0 T)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    riccatiPicardMap p q u₀ T hT hq hp_int u t =
      u₀ + pIntegral p (fun s ↦ q s - (Set.IccExtend hT u s) ^ 2) 0 t := rfl

/-- Evaluation of `riccatiPicardMap` at `t = 0` yields the initial value `u₀`. -/
theorem riccatiPicardMap_zero (p : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (u₀ T : ℝ) (hT : 0 ≤ T)
    (hq : ContinuousOn q (Set.Icc 0 T))
    (hp_int : IntervalIntegrable (fun s ↦ (deriv (p s) 0)⁻¹) volume 0 T)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    riccatiPicardMap p q u₀ T hT hq hp_int u ⟨0, Set.left_mem_Icc.mpr hT⟩ = u₀ := by
  simp [riccatiPicardMap_apply]

private lemma abs_pIntegral_le_const_mul_l1NormOn {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {T t M : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hM : 0 ≤ M)
    (hf : ContinuousOn f (Set.Icc 0 T)) (hf_le : ∀ s ∈ Set.Icc 0 T, |f s| ≤ M)
    (hp_int : IntervalIntegrable (fun s ↦ (deriv (p s) 0)⁻¹) volume 0 T) :
    |pIntegral p f 0 t| ≤ M * l1NormOn (fun s ↦ (deriv (p s) 0)⁻¹) 0 T := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  rw [pIntegral_def, l1NormOn_def]
  have hint_T := intervalIntegrable_div_deriv hT hf hp_int
  have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2
  have hint_abs_t : IntervalIntegrable (fun s ↦ |f s / deriv (p s) 0|) volume 0 t :=
    (hint_T.mono_set hsub).abs
  have hint_rhs_t : IntervalIntegrable (fun s ↦ M * |(deriv (p s) 0)⁻¹|) volume 0 t :=
    (hp_int.mono_set hsub).abs.const_mul M
  have hle1 : |∫ s in 0..t, f s / deriv (p s) 0| ≤ ∫ s in 0..t, |f s / deriv (p s) 0| :=
    intervalIntegral.abs_integral_le_integral_abs ht.1
  have hle2 : (∫ s in 0..t, |f s / deriv (p s) 0|) ≤ ∫ s in 0..t, M * |(deriv (p s) 0)⁻¹| := by
    refine intervalIntegral.integral_mono_on ht.1 hint_abs_t hint_rhs_t fun s hs ↦ ?_
    rw [div_eq_mul_inv, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf_le s ⟨hs.1, hs.2.trans ht.2⟩) (abs_nonneg _)
  have hle3 : (∫ s in 0..t, |(deriv (p s) 0)⁻¹|) ≤ ∫ s in 0..T, |(deriv (p s) 0)⁻¹| := by
    have hsub2 : Set.uIcc t T ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_left ht.1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hp_int.abs.mono_set hsub) (hp_int.abs.mono_set hsub2)
    have hnn : 0 ≤ ∫ s in t..T, |(deriv (p s) 0)⁻¹| :=
      intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ abs_nonneg _
    linarith
  calc
    |∫ s in 0..t, f s / deriv (p s) 0|
      ≤ ∫ s in 0..t, M * |(deriv (p s) 0)⁻¹| := hle1.trans hle2
    _ = M * ∫ s in 0..t, |(deriv (p s) 0)⁻¹| := intervalIntegral.integral_const_mul _ _
    _ ≤ M * ∫ s in 0..T, |(deriv (p s) 0)⁻¹| := mul_le_mul_of_nonneg_left hle3 hM

private lemma riccatiPicardMap_mapsTo_closedBall {p : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {u₀ T b : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hq : ContinuousOn q (Set.Icc 0 T))
    (hp_int : IntervalIntegrable (fun s ↦ (deriv (p s) 0)⁻¹) volume 0 T)
    (hbound : l1NormOn (fun s ↦ (deriv (p s) 0)⁻¹) 0 T <
      (b - |u₀|) / (uniformNormOn q 0 T + b ^ 2)) :
    Set.MapsTo (riccatiPicardMap p q u₀ T hT.le hq hp_int)
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) T, ℝ)) b)
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) T, ℝ)) b) := by
  have hq_nn : 0 ≤ uniformNormOn q 0 T := uniformNormOn_nonneg hT.le hq
  have hdenom_pos : 0 < uniformNormOn q 0 T + b ^ 2 := by positivity
  have hmul_lt : (uniformNormOn q 0 T + b ^ 2) *
      l1NormOn (fun s ↦ (deriv (p s) 0)⁻¹) 0 T < b - |u₀| := by
    rw [mul_comm]; exact (lt_div_iff₀ hdenom_pos).mp hbound
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
  rw [ContinuousMap.norm_le _ hb.le]
  intro t
  rw [riccatiPicardMap_apply, Real.norm_eq_abs]
  have hu_ext : ContinuousOn (Set.IccExtend hT.le u) (Set.Icc 0 T) :=
    (continuous_IccExtend_iff.mpr u.continuous).continuousOn
  have hpt : ∀ s ∈ Set.Icc 0 T, |q s - (Set.IccExtend hT.le u s) ^ 2| ≤
      uniformNormOn q 0 T + b ^ 2 := fun s hs ↦ by
    have hqs := abs_le_uniformNormOn hq hs
    have hus : |Set.IccExtend hT.le u s| ≤ b := by
      rw [Set.IccExtend_of_mem hT.le u hs]
      exact (u.norm_coe_le_norm ⟨s, hs⟩).trans hu
    calc
      |q s - (Set.IccExtend hT.le u s) ^ 2|
        ≤ |q s| + |(Set.IccExtend hT.le u s) ^ 2| := abs_sub _ _
      _ = |q s| + |Set.IccExtend hT.le u s| ^ 2 := by rw [abs_pow]
      _ ≤ uniformNormOn q 0 T + b ^ 2 := by gcongr
  have hint_le := abs_pIntegral_le_const_mul_l1NormOn t.2 hdenom_pos.le
    (continuousOn_rhs_of_continuousOn hq hu_ext) hpt hp_int
  calc
    |u₀ + pIntegral p (fun s ↦ q s - (Set.IccExtend hT.le u s) ^ 2) 0 t|
      ≤ |u₀| + |pIntegral p (fun s ↦ q s - (Set.IccExtend hT.le u s) ^ 2) 0 t| := abs_add_le _ _
    _ ≤ |u₀| + (uniformNormOn q 0 T + b ^ 2) *
          l1NormOn (fun s ↦ (deriv (p s) 0)⁻¹) 0 T := by gcongr
    _ ≤ b := by linarith

private lemma riccatiPicardMap_contractingWith {p : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {u₀ T b : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hq : ContinuousOn q (Set.Icc 0 T))
    (hp_int : IntervalIntegrable (fun s ↦ (deriv (p s) 0)⁻¹) volume 0 T)
    (hbound : l1NormOn (fun s ↦ (deriv (p s) 0)⁻¹) 0 T < 1 / (2 * b))
    (hmaps : Set.MapsTo (riccatiPicardMap p q u₀ T hT.le hq hp_int)
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) T, ℝ)) b)
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) T, ℝ)) b)) :
    let k : NNReal := ⟨2 * b * l1NormOn (fun s ↦ (deriv (p s) 0)⁻¹) 0 T,
      mul_nonneg (by positivity) (l1NormOn_nonneg hT.le)⟩
    ContractingWith k
      (hmaps.restrict (riccatiPicardMap p q u₀ T hT.le hq hp_int)
        (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) T, ℝ)) b)
        (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) T, ℝ)) b)) := by
  intro k
  refine ⟨?_, lipschitzWith_iff_dist_le_mul.mpr fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  · change (2 * b * l1NormOn (fun s ↦ (deriv (p s) 0)⁻¹) 0 T : ℝ) < 1
    rw [lt_div_iff₀' (by positivity : 0 < 2 * b)] at hbound
    exact hbound
  · rw [Metric.mem_closedBall, dist_zero_right] at hu hv
    change dist (riccatiPicardMap p q u₀ T hT.le hq hp_int u)
        (riccatiPicardMap p q u₀ T hT.le hq hp_int v) ≤ (k : ℝ) * dist u v
    rw [ContinuousMap.dist_le (mul_nonneg k.coe_nonneg dist_nonneg)]
    intro t
    rw [Real.dist_eq, riccatiPicardMap_apply, riccatiPicardMap_apply, add_sub_add_left_eq_sub]
    have hu_ext : ContinuousOn (Set.IccExtend hT.le u) (Set.Icc 0 T) :=
      (continuous_IccExtend_iff.mpr u.continuous).continuousOn
    have hv_ext : ContinuousOn (Set.IccExtend hT.le v) (Set.Icc 0 T) :=
      (continuous_IccExtend_iff.mpr v.continuous).continuousOn
    have hsub_u := intervalIntegrable_div_deriv t.2.1
      ((continuousOn_rhs_of_continuousOn hq hu_ext).mono (Set.Icc_subset_Icc_right t.2.2))
      (hp_int.mono_set (by
        rw [Set.uIcc_of_le t.2.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right t.2.2))
    have hsub_v := intervalIntegrable_div_deriv t.2.1
      ((continuousOn_rhs_of_continuousOn hq hv_ext).mono (Set.Icc_subset_Icc_right t.2.2))
      (hp_int.mono_set (by
        rw [Set.uIcc_of_le t.2.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right t.2.2))
    rw [← pIntegral_sub hsub_u hsub_v]
    have hcongr : pIntegral p (fun s ↦ (q s - (Set.IccExtend hT.le u s) ^ 2) -
        (q s - (Set.IccExtend hT.le v s) ^ 2)) 0 t =
        pIntegral p (fun s ↦ (Set.IccExtend hT.le v s) ^ 2 - (Set.IccExtend hT.le u s) ^ 2) 0 t :=
      pIntegral_congr fun s _ ↦ by ring
    rw [hcongr]
    have hdiff_cont : ContinuousOn
        (fun s ↦ (Set.IccExtend hT.le v s) ^ 2 - (Set.IccExtend hT.le u s) ^ 2) (Set.Icc 0 T) :=
      (hv_ext.pow 2).sub (hu_ext.pow 2)
    have hdiff_le : ∀ s ∈ Set.Icc 0 T,
        |(Set.IccExtend hT.le v s) ^ 2 - (Set.IccExtend hT.le u s) ^ 2| ≤
          2 * b * dist u v := fun s hs ↦ by
      rw [Set.IccExtend_of_mem hT.le u hs, Set.IccExtend_of_mem hT.le v hs]
      have hsub : v ⟨s, hs⟩ ^ 2 - u ⟨s, hs⟩ ^ 2 =
          (v ⟨s, hs⟩ - u ⟨s, hs⟩) * (v ⟨s, hs⟩ + u ⟨s, hs⟩) := by ring
      rw [hsub, abs_mul]
      have hd : |v ⟨s, hs⟩ - u ⟨s, hs⟩| ≤ dist u v := by
        rw [← Real.dist_eq, dist_comm]
        exact ContinuousMap.dist_apply_le_dist (f := u) (g := v) ⟨s, hs⟩
      have hsum : |v ⟨s, hs⟩ + u ⟨s, hs⟩| ≤ 2 * b := by
        have hv_s : |v ⟨s, hs⟩| ≤ b := (v.norm_coe_le_norm ⟨s, hs⟩).trans hv
        have hu_s : |u ⟨s, hs⟩| ≤ b := (u.norm_coe_le_norm ⟨s, hs⟩).trans hu
        linarith [abs_add_le (v ⟨s, hs⟩) (u ⟨s, hs⟩)]
      calc
        |v ⟨s, hs⟩ - u ⟨s, hs⟩| * |v ⟨s, hs⟩ + u ⟨s, hs⟩|
          ≤ dist u v * (2 * b) := mul_le_mul hd hsum (abs_nonneg _) dist_nonneg
        _ = 2 * b * dist u v := mul_comm _ _
    have hbound_t := abs_pIntegral_le_const_mul_l1NormOn t.2
      (mul_nonneg (by positivity) dist_nonneg) hdiff_cont hdiff_le hp_int
    have hk_eq : (k : ℝ) = 2 * b * l1NormOn (fun s ↦ (deriv (p s) 0)⁻¹) 0 T := rfl
    exact hbound_t.trans_eq (by rw [hk_eq]; ring)

private lemma pIntegral_eq_sub_of_riccati_sol {p : ℝ → ℝ → ℝ} {q v : ℝ → ℝ} {u₀ T t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) (hq : ContinuousOn q (Set.Icc 0 T))
    (hp_hyp : HasHypHOn p (Set.Ioo 0 T))
    (hp_nz : ∀ s ∈ Set.Ioo 0 T, deriv (p s) 0 ≠ 0)
    (hp_int : IntervalIntegrable (fun s ↦ (deriv (p s) 0)⁻¹) volume 0 T)
    (hv_cont : ContinuousOn v (Set.Icc 0 T)) (hv0 : v 0 = u₀)
    (hv_ode : ∀ s ∈ Set.Ioo 0 T, HasPDerivAt p v (q s - v s ^ 2) s) :
    v t = u₀ + pIntegral p (fun s ↦ q s - v s ^ 2) 0 t := by
  have hT : 0 < T := ht.1.trans ht.2
  let g : ℝ → ℝ := fun s ↦ q s - v s ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := continuousOn_rhs_of_continuousOn hq hv_cont
  have hg_int_T : IntervalIntegrable (fun s ↦ g s / deriv (p s) 0) volume 0 T :=
    intervalIntegrable_div_deriv hT.le hg_cont hp_int
  have h_eps : ∀ ε ∈ Set.Ioo 0 t, v t = v ε + pIntegral p g 0 t - pIntegral p g 0 ε := by
    intro ε hε
    have hsub_Icc : Set.Icc ε t ⊆ Set.Ioo 0 T := fun s hs ↦
      ⟨hε.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
    have hsub_Ioo : Set.Ioo ε t ⊆ Set.Ioo 0 T := fun s hs ↦ hsub_Icc (Set.Ioo_subset_Icc_self hs)
    have hsub_0T : Set.Icc ε t ⊆ Set.Icc 0 T := fun s hs ↦
      Set.Ioo_subset_Icc_self (hsub_Icc hs)
    have hDp_eq : Set.EqOn (pDeriv p v) g (Set.Icc ε t) := fun s hs ↦
      hasPDerivAt_pDeriv_eq (hv_ode s (hsub_Icc hs))
    have hp_int_εt : IntervalIntegrable (fun s ↦ (deriv (p s) 0)⁻¹) volume ε t :=
      hp_int.mono_set (by
        rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le hT.le]; exact hsub_0T)
    have hftc := pIntegral_pDeriv_eq_sub hε.2.le (hp_hyp.mono hsub_Ioo)
      (fun s hs ↦ hp_nz s (hsub_Ioo hs)) (hv_cont.mono hsub_0T)
      (fun s hs ↦ hasPDerivAt_pDifferentiableAt (hv_ode s (hsub_Ioo hs)))
      ((hg_cont.mono hsub_0T).congr (fun s hs ↦ hDp_eq hs)) hp_int_εt
    have hcongr_pInt : pIntegral p (pDeriv p v) ε t = pIntegral p g ε t :=
      pIntegral_congr (by rw [Set.uIcc_of_le hε.2.le]; exact hDp_eq)
    rw [hcongr_pInt] at hftc
    have h0ε : IntervalIntegrable (fun s ↦ g s / deriv (p s) 0) volume 0 ε :=
      hg_int_T.mono_set (by
        rw [Set.uIcc_of_le hε.1.le, Set.uIcc_of_le hT.le]
        exact Set.Icc_subset_Icc_right (hε.2.le.trans ht.2.le))
    have hεt : IntervalIntegrable (fun s ↦ g s / deriv (p s) 0) volume ε t :=
      hg_int_T.mono_set (by
        rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le hT.le]; exact hsub_0T)
    have hadd := pIntegral_add_adjacent_intervals h0ε hεt
    linarith
  have hlim_rhs : Tendsto (fun ε ↦ v ε + pIntegral p g 0 t - pIntegral p g 0 ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (u₀ + pIntegral p g 0 t)) := by
    have hmem : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 T] 0 := by
      refine le_inf nhdsWithin_le_nhds ?_
      rw [le_principal_iff]
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Set.Ioo_subset_Icc_self
    have hv_tend : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 u₀) := by
      rw [← hv0]; exact (hv_cont 0 (Set.left_mem_Icc.mpr hT.le)).mono_left hmem
    have hI_cont := continuousOn_pIntegral hT.le hg_cont hp_int
    have hI_tend : Tendsto (fun ε ↦ pIntegral p g 0 ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [pIntegral_self] using (hI_cont 0 (Set.left_mem_Icc.mpr hT.le)).mono_left hmem
    simpa using (hv_tend.add tendsto_const_nhds).sub hI_tend
  have hlim_const : Tendsto (fun ε ↦ v ε + pIntegral p g 0 t - pIntegral p g 0 ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (v t)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε; exact h_eps ε hε
  exact tendsto_nhds_unique hlim_const hlim_rhs

private lemma riccati_global_uniqueness {p : ℝ → ℝ → ℝ} {q u v : ℝ → ℝ} {u₀ T b : ℝ}
    (hT : 0 < T) (hq : ContinuousOn q (Set.Icc 0 T))
    (hp_hyp : HasHypHOn p (Set.Ioo 0 T))
    (hp_nz : ∀ s ∈ Set.Ioo 0 T, deriv (p s) 0 ≠ 0)
    (hp_int : IntervalIntegrable (fun s ↦ (deriv (p s) 0)⁻¹) volume 0 T)
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_ball : ∀ t ∈ Set.Icc 0 T, |u t| ≤ b)
    (hu_int : ∀ t ∈ Set.Icc 0 T, u t = u₀ + pIntegral p (fun s ↦ q s - u s ^ 2) 0 t)
    (hv_cont : ContinuousOn v (Set.Icc 0 T)) (hv0 : v 0 = u₀)
    (hv_ode : ∀ t ∈ Set.Ioo 0 T, HasPDerivAt p v (q t - v t ^ 2) t) :
    Set.EqOn v u (Set.Icc 0 T) := by
  let M : ℝ := max b (uniformNormOn v 0 T)
  let y : ℝ → ℝ := fun t ↦ |v t - u t|
  let w : ℝ → ℝ := fun s ↦ 2 * M * |(deriv (p s) 0)⁻¹|
  have hy_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 T)] y := ae_of_all _ fun _ ↦ abs_nonneg _
  have hy_bdd : ∃ M', ∀ᵐ t ∂volume.restrict (Ioo 0 T), y t ≤ M' := by
    refine ⟨2 * M, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_Icc := Set.Ioo_subset_Icc_self ht
    have hvt : |v t| ≤ M := (abs_le_uniformNormOn hv_cont ht_Icc).trans (le_max_right _ _)
    have hut : |u t| ≤ M := (hu_ball t ht_Icc).trans (le_max_left _ _)
    exact (abs_sub (v t) (u t)).trans (by linarith)
  have hw : IntegrableOn w (Ioo 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp (hp_int.abs.const_mul (2 * M))
  have hineq : ∀ᵐ t ∂volume.restrict (Ioo 0 T), y t ≤ ∫ s in Ioo 0 t, w s * y s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_Icc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
    have hv_int := pIntegral_eq_sub_of_riccati_sol ht hq hp_hyp hp_nz hp_int hv_cont hv0 hv_ode
    have hu_t := hu_int t ht_Icc
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2.le
    have hp_int_t : IntervalIntegrable (fun s ↦ (deriv (p s) 0)⁻¹) volume 0 t :=
      hp_int.mono_set hsub
    have h_v_int := intervalIntegrable_div_deriv ht.1.le
      ((continuousOn_rhs_of_continuousOn hq hv_cont).mono (Set.Icc_subset_Icc_right ht.2.le))
      hp_int_t
    have h_u_int := intervalIntegrable_div_deriv ht.1.le
      ((continuousOn_rhs_of_continuousOn hq hu_cont).mono (Set.Icc_subset_Icc_right ht.2.le))
      hp_int_t
    have hdiff_eq : v t - u t = pIntegral p (fun s ↦ u s ^ 2 - v s ^ 2) 0 t := by
      rw [hv_int, hu_t, add_sub_add_left_eq_sub, ← pIntegral_sub h_v_int h_u_int]
      exact pIntegral_congr fun s _ ↦ by ring
    have hint_lhs : IntervalIntegrable (fun s ↦ |(u s ^ 2 - v s ^ 2) / deriv (p s) 0|)
        volume 0 t :=
      (intervalIntegrable_div_deriv ht.1.le
        (((hu_cont.pow 2).sub (hv_cont.pow 2)).mono (Set.Icc_subset_Icc_right ht.2.le))
        hp_int_t).abs
    have hint_rhs : IntervalIntegrable (fun s ↦ w s * y s) volume 0 t := by
      have hy_cont : ContinuousOn y (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1.le]
        exact (hv_cont.sub hu_cont).abs.mono (Set.Icc_subset_Icc_right ht.2.le)
      have hmul := (hp_int_t.abs.const_mul (2 * M)).continuousOn_mul hy_cont
      exact hmul.congr fun s _ ↦ by dsimp only [w, y]; ring
    have hmono : (∫ s in 0..t, |(u s ^ 2 - v s ^ 2) / deriv (p s) 0|) ≤
        ∫ s in 0..t, w s * y s := by
      refine intervalIntegral.integral_mono_on ht.1.le hint_lhs hint_rhs fun s hs ↦ ?_
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2.le⟩
      have hsu : |u s| ≤ M := (hu_ball s hs_Icc).trans (le_max_left _ _)
      have hsv : |v s| ≤ M := (abs_le_uniformNormOn hv_cont hs_Icc).trans (le_max_right _ _)
      have hsq : u s ^ 2 - v s ^ 2 = (u s - v s) * (u s + v s) := by ring
      rw [div_eq_mul_inv, hsq, abs_mul, abs_mul]
      calc
        |u s - v s| * |u s + v s| * |(deriv (p s) 0)⁻¹|
          ≤ y s * (2 * M) * |(deriv (p s) 0)⁻¹| := by
            gcongr
            · rw [abs_sub_comm]
            · exact (abs_add_le (u s) (v s)).trans (by linarith)
        _ = w s * y s := by dsimp [w]; ring
    dsimp only [y]
    rw [hdiff_eq, pIntegral_def]
    calc
      |∫ s in 0..t, (u s ^ 2 - v s ^ 2) / deriv (p s) 0|
        ≤ ∫ s in 0..t, |(u s ^ 2 - v s ^ 2) / deriv (p s) 0| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1.le
      _ ≤ ∫ s in 0..t, w s * y s := hmono
      _ = ∫ s in Ioo 0 t, w s * y s := by
          rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hae_zero := MeasureTheory.ae_eq_zero_of_ae_le_setIntegral hy_nn hy_bdd hw hineq
  have hae_eq : v =ᵐ[volume.restrict (Icc 0 T)] u := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hae_zero] with t ht
    exact sub_eq_zero.mp (abs_eq_zero.mp ht)
  exact Measure.eqOn_Icc_of_ae_eq volume hT.ne hae_eq hv_cont hu_cont

/-- Picard contraction, convergence of successive approximations from any initial point in
`Metric.closedBall 0 b`, existence of a continuous solution on `[0, T]`, and global uniqueness among
all continuous solutions on `[0, T]` for `D_p u + u^2 = q`, `u(0) = u₀` under Hypothesis `(H)` and
nonvanishing continuous `p_h(·, 0)` on `(0, T)` with
`l1NormOn (fun t ↦ (deriv (p t) 0)⁻¹) 0 T < min ((b - |u₀|) / (uniformNormOn q 0 T + b ^ 2))
(1 / (2 * b))`. -/
theorem riccati_existsUnique_and_picard_convergence
    {p : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {u₀ T b : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hq : ContinuousOn q (Set.Icc 0 T))
    (hp_hyp : HasHypHOn p (Set.Ioo 0 T))
    (hp_nz : ∀ t ∈ Set.Ioo 0 T, deriv (p t) 0 ≠ 0)
    (hp_cont : ContinuousOn (fun t ↦ deriv (p t) 0) (Set.Ioo 0 T))
    (hp_int : IntervalIntegrable (fun t ↦ (deriv (p t) 0)⁻¹) volume 0 T)
    (hbound : l1NormOn (fun t ↦ (deriv (p t) 0)⁻¹) 0 T <
      min ((b - |u₀|) / (uniformNormOn q 0 T + b ^ 2)) (1 / (2 * b))) :
    let F := riccatiPicardMap p q u₀ T hT.le hq hp_int
    let B : Set C(Set.Icc (0 : ℝ) T, ℝ) := Metric.closedBall 0 b
    ∃ (k : NNReal) (hmaps : Set.MapsTo F B B),
      (k : ℝ) = 2 * b * l1NormOn (fun t ↦ (deriv (p t) 0)⁻¹) 0 T ∧
      ContractingWith k (hmaps.restrict F B B) ∧
      ∃ uC ∈ B,
        Function.IsFixedPt F uC ∧
        (∀ w ∈ B, Function.IsFixedPt F w → w = uC) ∧
        (∀ uInit ∈ B,
          Filter.Tendsto (fun n : ℕ ↦ F^[n] uInit) Filter.atTop (𝓝 uC)) ∧
        (let u : ℝ → ℝ := Set.IccExtend hT.le uC
         ContinuousOn u (Set.Icc 0 T) ∧
         u 0 = u₀ ∧
         (∀ t ∈ Set.Icc 0 T, |u t| ≤ b) ∧
         (∀ t ∈ Set.Ioo 0 T, HasPDerivAt p u (q t - u t ^ 2) t) ∧
         (∀ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 T) → v 0 = u₀ →
           (∀ t ∈ Set.Ioo 0 T, HasPDerivAt p v (q t - v t ^ 2) t) →
           Set.EqOn v u (Set.Icc 0 T))) := by
  intro F B
  have hmaps : Set.MapsTo F B B := riccatiPicardMap_mapsTo_closedBall hT hb hq hp_int
    (lt_of_lt_of_le hbound (min_le_left _ _))
  let k : NNReal := ⟨2 * b * l1NormOn (fun t ↦ (deriv (p t) 0)⁻¹) 0 T,
    mul_nonneg (by positivity) (l1NormOn_nonneg hT.le)⟩
  have hcontr : ContractingWith k (hmaps.restrict F B B) :=
    riccatiPicardMap_contractingWith hT hb hq hp_int
      (lt_of_lt_of_le hbound (min_le_right _ _)) hmaps
  have hcomplete : IsComplete B := Metric.isClosed_closedBall.isComplete
  obtain ⟨uC, huC_mem, huC_fix, -, -⟩ := hcontr.exists_fixedPoint' hcomplete hmaps
    (Metric.mem_closedBall_self hb.le) (edist_ne_top 0 (F 0))
  have huC_uniq : ∀ w ∈ B, Function.IsFixedPt F w → w = uC := fun w hw hw_fix ↦
    Subtype.ext_iff.mp (hcontr.fixedPoint_unique' (x := ⟨w, hw⟩) (y := ⟨uC, huC_mem⟩)
      (Subtype.ext hw_fix.eq) (Subtype.ext huC_fix.eq))
  have hiter : ∀ uInit ∈ B, Tendsto (fun n : ℕ ↦ F^[n] uInit) atTop (𝓝 uC) := by
    intro uInit huInit
    obtain ⟨y, hy_mem, hy_fix, hy_tend, -⟩ :=
      hcontr.exists_fixedPoint' hcomplete hmaps huInit (edist_ne_top uInit (F uInit))
    rwa [huC_uniq y hy_mem hy_fix] at hy_tend
  let u : ℝ → ℝ := Set.IccExtend hT.le uC
  have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
    (continuous_IccExtend_iff.mpr uC.continuous).continuousOn
  have hu_int_eq : ∀ t ∈ Set.Icc 0 T, u t = u₀ + pIntegral p (fun s ↦ q s - u s ^ 2) 0 t := by
    intro t ht
    have hfix_t := DFunLike.congr_fun huC_fix.eq ⟨t, ht⟩
    simpa [u, Set.IccExtend_of_mem hT.le uC ht, F, riccatiPicardMap_apply] using hfix_t.symm
  have hu0 : u 0 = u₀ := by
    simpa [pIntegral_self] using hu_int_eq 0 (Set.left_mem_Icc.mpr hT.le)
  have hu_ball : ∀ t ∈ Set.Icc 0 T, |u t| ≤ b := fun t ht ↦ by
    have huC_norm : ‖uC‖ ≤ b := by simpa [B, Metric.mem_closedBall, dist_zero_right] using huC_mem
    simpa [u, Set.IccExtend_of_mem hT.le uC ht, Real.norm_eq_abs] using
      (uC.norm_coe_le_norm ⟨t, ht⟩).trans huC_norm
  have hu_ode : ∀ t ∈ Set.Ioo 0 T, HasPDerivAt p u (q t - u t ^ 2) t := by
    intro t ht
    have hp_t := hp_hyp t ht
    have hftc := hp_t.hasPDerivAt_pIntegral ht (hp_nz t ht)
      (hp_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))
      (continuousOn_rhs_of_continuousOn hq hu_cont) hp_int
    have hadd : HasPDerivAt p (fun r ↦ u₀ + pIntegral p (fun s ↦ q s - u s ^ 2) 0 r)
        (q t - u t ^ 2) t := by
      simpa using hasPDerivAt_add (hasPDerivAt_const p u₀ t) hftc
    refine hasPDerivAt_congr_of_eventuallyEq_nhds hadd hp_t.tendsto ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hu_int_eq s (Set.Ioo_subset_Icc_self hs)).symm
  refine ⟨k, hmaps, rfl, hcontr, uC, huC_mem, huC_fix, huC_uniq, hiter,
    hu_cont, hu0, hu_ball, hu_ode, ?_⟩
  intro v hv_cont hv0 hv_ode
  exact riccati_global_uniqueness hT hq hp_hyp hp_nz hp_int hu_cont hu_ball hu_int_eq
    hv_cont hv0 hv_ode

/-- Existence and global uniqueness for the generalized Riccati initial value problem
`D_p u(t) + u(t)^2 = q(t)`, `u(0) = u₀` on `[0, T]`. -/
theorem existsUnique_continuousOn_pRiccati
    {p : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {u₀ T b : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hq : ContinuousOn q (Set.Icc 0 T))
    (hp_hyp : HasHypHOn p (Set.Ioo 0 T))
    (hp_nz : ∀ t ∈ Set.Ioo 0 T, deriv (p t) 0 ≠ 0)
    (hp_cont : ContinuousOn (fun t ↦ deriv (p t) 0) (Set.Ioo 0 T))
    (hp_int : IntervalIntegrable (fun t ↦ (deriv (p t) 0)⁻¹) volume 0 T)
    (hbound : l1NormOn (fun t ↦ (deriv (p t) 0)⁻¹) 0 T <
      min ((b - |u₀|) / (uniformNormOn q 0 T + b ^ 2)) (1 / (2 * b))) :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 T) ∧
      u 0 = u₀ ∧
      (∀ t ∈ Set.Icc 0 T, |u t| ≤ b) ∧
      (∀ t ∈ Set.Ioo 0 T, HasPDerivAt p u (q t - u t ^ 2) t) ∧
      ∀ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 T) → v 0 = u₀ →
        (∀ t ∈ Set.Ioo 0 T, HasPDerivAt p v (q t - v t ^ 2) t) →
        Set.EqOn v u (Set.Icc 0 T) := by
  obtain ⟨-, -, -, -, uC, -, -, -, -, hu⟩ :=
    riccati_existsUnique_and_picard_convergence hT hb hq hp_hyp hp_nz hp_cont hp_int hbound
  exact ⟨Set.IccExtend hT.le uC, hu⟩

/-- Specialization of `existsUnique_continuousOn_pRiccati` to zero initial data `u(0) = 0`, where
the contraction bound simplifies to
`l1NormOn (fun t ↦ (deriv (p t) 0)⁻¹) 0 T < min (b / (uniformNormOn q 0 T + b ^ 2)) (1 / (2 * b))`.
-/
theorem existsUnique_continuousOn_pRiccati_zero
    {p : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {T b : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hq : ContinuousOn q (Set.Icc 0 T))
    (hp_hyp : HasHypHOn p (Set.Ioo 0 T))
    (hp_nz : ∀ t ∈ Set.Ioo 0 T, deriv (p t) 0 ≠ 0)
    (hp_cont : ContinuousOn (fun t ↦ deriv (p t) 0) (Set.Ioo 0 T))
    (hp_int : IntervalIntegrable (fun t ↦ (deriv (p t) 0)⁻¹) volume 0 T)
    (hbound : l1NormOn (fun t ↦ (deriv (p t) 0)⁻¹) 0 T <
      min (b / (uniformNormOn q 0 T + b ^ 2)) (1 / (2 * b))) :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 T) ∧
      u 0 = 0 ∧
      (∀ t ∈ Set.Icc 0 T, |u t| ≤ b) ∧
      (∀ t ∈ Set.Ioo 0 T, HasPDerivAt p u (q t - u t ^ 2) t) ∧
      ∀ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 T) → v 0 = 0 →
        (∀ t ∈ Set.Ioo 0 T, HasPDerivAt p v (q t - v t ^ 2) t) →
        Set.EqOn v u (Set.Icc 0 T) :=
  existsUnique_continuousOn_pRiccati hT hb hq hp_hyp hp_nz hp_cont hp_int
    (by simpa using hbound)

/-! ### 3. Fractional Riccati Specializations (`khalilKernel` and `abuShadyKaabarKernel`) -/

/-- For every `α > 0` and `T ≥ 0`, `(deriv (khalilKernel α ·) 0)⁻¹` is interval integrable on
`[0, T]`. -/
theorem intervalIntegrable_inv_deriv_khalilKernel {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t ↦ (deriv (khalilKernel α t) 0)⁻¹) volume 0 T := by
  have hr : -1 < α - 1 := by linarith
  refine (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := T)).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le hT] at ht
  rw [deriv_khalilKernel_zero, ← Real.rpow_neg ht.1.le, neg_sub]

/-- For every `α > 0` and `T ≥ 0`, the `L^1` norm of `(deriv (khalilKernel α ·) 0)⁻¹` on
`[0, T]` equals `T ^ α / α`. -/
theorem l1NormOn_inv_deriv_khalilKernel {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    l1NormOn (fun t ↦ (deriv (khalilKernel α t) 0)⁻¹) 0 T = T ^ α / α := by
  rw [l1NormOn_def]
  have hcongr : (∫ t in 0..T, |(deriv (khalilKernel α t) 0)⁻¹|) =
      ∫ t in 0..T, t ^ (α - 1) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    rw [deriv_khalilKernel_zero, ← Real.rpow_neg ht.1, neg_sub,
      abs_of_nonneg (Real.rpow_nonneg ht.1 _)]
  rw [hcongr, integral_rpow (Or.inl (by linarith : -1 < α - 1))]
  have hadd : α - 1 + 1 = α := by ring
  rw [hadd, Real.zero_rpow hα.ne', sub_zero]

/-- Existence and global uniqueness on `[0, T]` for the Khalil conformable Riccati initial value
problem for every `α > 0`, `T > 0`, `b > 0`, and `q` continuous on `[0, T]`, assuming
`T ^ α / α < min ((b - |u₀|) / (uniformNormOn q 0 T + b ^ 2)) (1 / (2 * b))`. -/
theorem existsUnique_continuousOn_pRiccati_khalil {α : ℝ} {q : ℝ → ℝ} {u₀ T b : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hb : 0 < b) (hq : ContinuousOn q (Set.Icc 0 T))
    (hbound : T ^ α / α <
      min ((b - |u₀|) / (uniformNormOn q 0 T + b ^ 2)) (1 / (2 * b))) :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 T) ∧
      u 0 = u₀ ∧
      (∀ t ∈ Set.Icc 0 T, |u t| ≤ b) ∧
      (∀ t ∈ Set.Ioo 0 T, HasPDerivAt (khalilKernel α) u (q t - u t ^ 2) t) ∧
      ∀ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 T) → v 0 = u₀ →
        (∀ t ∈ Set.Ioo 0 T, HasPDerivAt (khalilKernel α) v (q t - v t ^ 2) t) →
        Set.EqOn v u (Set.Icc 0 T) := by
  have hp_hyp : HasHypHOn (khalilKernel α) (Set.Ioo 0 T) := fun _ ht ↦
    hasHypHAt_khalilKernel α ht.1
  have hp_nz : ∀ t ∈ Set.Ioo 0 T, deriv (khalilKernel α t) 0 ≠ 0 := fun _ ht ↦
    deriv_khalilKernel_zero_ne_zero α ht.1
  have hp_cont : ContinuousOn (fun t ↦ deriv (khalilKernel α t) 0) (Set.Ioo 0 T) := by
    refine (continuousOn_id.rpow_const (p := 1 - α) (s := Set.Ioo 0 T)
      fun t ht ↦ Or.inl ht.1.ne').congr fun t _ ↦ ?_
    exact deriv_khalilKernel_zero α t
  have hp_int := intervalIntegrable_inv_deriv_khalilKernel hα hT.le
  rw [← l1NormOn_inv_deriv_khalilKernel hα hT.le] at hbound
  exact existsUnique_continuousOn_pRiccati hT hb hq hp_hyp hp_nz hp_cont hp_int hbound

/-- For every `α > 0`, `β : ℝ`, and `T ≥ 0`, `(deriv (abuShadyKaabarKernel α β ·) 0)⁻¹` is
interval integrable on `[0, T]`. -/
theorem intervalIntegrable_inv_deriv_abuShadyKaabarKernel {α β T : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t ↦ (deriv (abuShadyKaabarKernel α β t) 0)⁻¹) volume 0 T := by
  let c : ℝ := Real.Gamma (β - α + 1) / Real.Gamma β
  refine ((intervalIntegrable_inv_deriv_khalilKernel hα hT).const_mul c).congr fun t _ ↦ ?_
  simp only [c, deriv_abuShadyKaabarKernel_zero, deriv_khalilKernel_zero, mul_inv, inv_div]

/-- For `0 < α`, `α ≤ 1`, `0 < β`, and `T ≥ 0`, the `L^1` norm of
`(deriv (abuShadyKaabarKernel α β ·) 0)⁻¹` on `[0, T]` equals
`(Real.Gamma (β - α + 1) / Real.Gamma β) * (T ^ α / α)`. -/
theorem l1NormOn_inv_deriv_abuShadyKaabarKernel {α β T : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hT : 0 ≤ T) :
    l1NormOn (fun t ↦ (deriv (abuShadyKaabarKernel α β t) 0)⁻¹) 0 T =
      (Real.Gamma (β - α + 1) / Real.Gamma β) * (T ^ α / α) := by
  let c : ℝ := Real.Gamma (β - α + 1) / Real.Gamma β
  have hc_nonneg : 0 ≤ c := div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
    (Real.Gamma_pos_of_pos hβ).le
  rw [l1NormOn_def]
  have hcongr : (∫ t in 0..T, |(deriv (abuShadyKaabarKernel α β t) 0)⁻¹|) =
      ∫ t in 0..T, c * |(deriv (khalilKernel α t) 0)⁻¹| := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [deriv_abuShadyKaabarKernel_zero, deriv_khalilKernel_zero, mul_inv, inv_div, abs_mul,
      abs_of_nonneg hc_nonneg]
  rw [hcongr, intervalIntegral.integral_const_mul, ← l1NormOn_def,
    l1NormOn_inv_deriv_khalilKernel hα0 hT]

/-- Existence and global uniqueness on `[0, T]` for the Abu-Shady–Kaabar generalized fractional
Riccati initial value problem for `0 < α ≤ 1`, `0 < β`, `T > 0`, `b > 0`, and `q` continuous on
`[0, T]`, assuming `(Real.Gamma (β - α + 1) / Real.Gamma β) * (T ^ α / α) <
min ((b - |u₀|) / (uniformNormOn q 0 T + b ^ 2)) (1 / (2 * b))`. -/
theorem existsUnique_continuousOn_pRiccati_abuShadyKaabar {α β : ℝ} {q : ℝ → ℝ} {u₀ T b : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hT : 0 < T) (hb : 0 < b)
    (hq : ContinuousOn q (Set.Icc 0 T))
    (hbound : (Real.Gamma (β - α + 1) / Real.Gamma β) * (T ^ α / α) <
      min ((b - |u₀|) / (uniformNormOn q 0 T + b ^ 2)) (1 / (2 * b))) :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 T) ∧
      u 0 = u₀ ∧
      (∀ t ∈ Set.Icc 0 T, |u t| ≤ b) ∧
      (∀ t ∈ Set.Ioo 0 T, HasPDerivAt (abuShadyKaabarKernel α β) u (q t - u t ^ 2) t) ∧
      ∀ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 T) → v 0 = u₀ →
        (∀ t ∈ Set.Ioo 0 T, HasPDerivAt (abuShadyKaabarKernel α β) v (q t - v t ^ 2) t) →
        Set.EqOn v u (Set.Icc 0 T) := by
  have hp_hyp : HasHypHOn (abuShadyKaabarKernel α β) (Set.Ioo 0 T) := fun _ ht ↦
    hasHypHAt_abuShadyKaabarKernel_of_pos ht.1 hα1 hβ
  have hp_nz : ∀ t ∈ Set.Ioo 0 T, deriv (abuShadyKaabarKernel α β t) 0 ≠ 0 := fun _ ht ↦
    deriv_abuShadyKaabarKernel_zero_ne_zero_of_pos ht.1 hα1 hβ
  have hp_cont : ContinuousOn (fun t ↦ deriv (abuShadyKaabarKernel α β t) 0) (Set.Ioo 0 T) := by
    refine ((continuousOn_const (c := Real.Gamma β / Real.Gamma (β - α + 1))).mul
      (continuousOn_id.rpow_const (p := 1 - α) (s := Set.Ioo 0 T)
        fun t ht ↦ Or.inl ht.1.ne')).congr fun t _ ↦ ?_
    exact deriv_abuShadyKaabarKernel_zero α β t
  have hp_int := intervalIntegrable_inv_deriv_abuShadyKaabarKernel (β := β) hα0 hT.le
  rw [← l1NormOn_inv_deriv_abuShadyKaabarKernel hα0 hα1 hβ hT.le] at hbound
  exact existsUnique_continuousOn_pRiccati hT hb hq hp_hyp hp_nz hp_cont hp_int hbound

/-- Explicit non-degenerate witness for the generalized Riccati existence and global uniqueness
theorem on `[0, 1 / 64]` with `p := khalilKernel (1 / 2)`, `q := fun _ ↦ 1`, `u₀ := 1 / 4`,
`T := 1 / 64`, and `b := 1`. -/
theorem riccati_nonvacuity_witness :
    ∃ u : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 (1 / 64 : ℝ)) ∧
      u 0 = 1 / 4 ∧
      (∀ t ∈ Set.Icc 0 (1 / 64 : ℝ), |u t| ≤ 1) ∧
      (∀ t ∈ Set.Ioo 0 (1 / 64 : ℝ),
        HasPDerivAt (khalilKernel (1 / 2)) u (1 - u t ^ 2) t) ∧
      ∀ v : ℝ → ℝ, ContinuousOn v (Set.Icc 0 (1 / 64 : ℝ)) → v 0 = 1 / 4 →
        (∀ t ∈ Set.Ioo 0 (1 / 64 : ℝ),
          HasPDerivAt (khalilKernel (1 / 2)) v (1 - v t ^ 2) t) →
        Set.EqOn v u (Set.Icc 0 (1 / 64 : ℝ)) := by
  have hT_nonneg : (0 : ℝ) ≤ 1 / 64 := by norm_num
  have hq_ge : (1 : ℝ) ≤ uniformNormOn (fun _ : ℝ ↦ (1 : ℝ)) 0 (1 / 64) := by
    have h0 := abs_le_uniformNormOn (q := fun _ : ℝ ↦ (1 : ℝ))
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 (1 / 64)))
      (Set.left_mem_Icc.mpr hT_nonneg)
    simpa using h0
  have hq_norm : uniformNormOn (fun _ : ℝ ↦ (1 : ℝ)) 0 (1 / 64) = 1 :=
    le_antisymm (uniformNormOn_le_of_forall hT_nonneg fun _ _ ↦ by norm_num) hq_ge
  have hrpow : (1 / 64 : ℝ) ^ (1 / 2 : ℝ) = 1 / 8 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hbound : (1 / 64 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) <
      min ((1 - |(1 / 4 : ℝ)|) / (uniformNormOn (fun _ : ℝ ↦ (1 : ℝ)) 0 (1 / 64) + 1 ^ 2))
        (1 / (2 * 1)) := by
    rw [hrpow, hq_norm]
    norm_num
  exact existsUnique_continuousOn_pRiccati_khalil
    (by norm_num) (by norm_num) (by norm_num) continuousOn_const hbound

/-- Generalized Rolle's theorem for `abuShadyKaabarKernel α β` on `[a, b]` with `0 ≤ a < b`,
`α ≤ 1`, and `0 < β` (Section 6 Remark). -/
theorem exists_pDeriv_eq_zero_abuShadyKaabar {α β a b : ℝ} {f : ℝ → ℝ}
    (hα : α ≤ 1) (hβ : 0 < β) (ha : 0 ≤ a) (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hf : PDifferentiableOn (abuShadyKaabarKernel α β) f (Set.Ioo a b))
    (hfab : f a = f b) :
    ∃ c ∈ Set.Ioo a b, pDeriv (abuShadyKaabarKernel α β) f c = 0 :=
  exists_pDeriv_eq_zero_of_eq hab
    (fun _ ht ↦ hasHypHAt_abuShadyKaabarKernel_of_pos (ha.trans_lt ht.1) hα hβ)
    hfc hf hfab

/-- Generalized Mean Value Theorem for `abuShadyKaabarKernel α β` on `[a, b]` with `0 ≤ a < b`,
`α ≤ 1`, and `0 < β` (Section 6 Remark). -/
theorem exists_pDeriv_mvt_abuShadyKaabar {α β a b : ℝ} {f : ℝ → ℝ}
    (hα : α ≤ 1) (hβ : 0 < β) (ha : 0 ≤ a) (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hf : PDifferentiableOn (abuShadyKaabarKernel α β) f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b,
      pDeriv (abuShadyKaabarKernel α β) f c =
        ((f b - f a) / (b - a)) * ((Real.Gamma β / Real.Gamma (β - α + 1)) * c ^ (1 - α)) := by
  obtain ⟨c, hc, hmv⟩ := exists_pDeriv_mvt_of_deriv_ne_zero hab
    (fun _ ht ↦ hasHypHAt_abuShadyKaabarKernel_of_pos (ha.trans_lt ht.1) hα hβ)
    (fun _ ht ↦ deriv_abuShadyKaabarKernel_zero_ne_zero_of_pos (ha.trans_lt ht.1) hα hβ)
    hfc hf
  rw [deriv_abuShadyKaabarKernel_zero] at hmv
  exact ⟨c, hc, hmv⟩

/-! ### 4. Fractional Mean Value, Rolle, and FTC Specializations -/

private lemma hasDerivAt_rpow_div_const {t α c : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x ^ α / c) (α * t ^ (α - 1) / c) t :=
  (Real.hasDerivAt_rpow_const (Or.inl ht)).div_const c

private lemma rpow_one_sub_mul_rpow_sub_one {t α : ℝ} (ht : 0 < t) :
    t ^ (1 - α) * t ^ (α - 1) = 1 := by
  rw [← Real.rpow_add ht, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]

/-- Specialization of the generalized Cauchy Mean Value Theorem to `abuShadyKaabarKernel α β` with
`g(t) = t ^ α / Real.Gamma α` on `0 < a < b` for `0 < α < 1` and `0 < β`. -/
theorem exists_pDeriv_cauchy_mvt_abuShadyKaabar {α β a b : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ha : 0 < a) (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hf : PDifferentiableOn (abuShadyKaabarKernel α β) f (Set.Ioo a b)) :
    b ^ α / Real.Gamma α ≠ a ^ α / Real.Gamma α ∧
      ∃ c ∈ Set.Ioo a b,
        (f b - f a) / (b ^ α / Real.Gamma α - a ^ α / Real.Gamma α) =
          pDeriv (abuShadyKaabarKernel α β) f c /
            pDeriv (abuShadyKaabarKernel α β) (fun t ↦ t ^ α / Real.Gamma α) c := by
  let g : ℝ → ℝ := fun t ↦ t ^ α / Real.Gamma α
  have hp_hyp : HasHypHOn (abuShadyKaabarKernel α β) (Set.Ioo a b) := fun _ ht ↦
    hasHypHAt_abuShadyKaabarKernel_of_pos (ha.trans ht.1) hα1.le hβ
  have hp_nz : ∀ t ∈ Set.Ioo a b, deriv (abuShadyKaabarKernel α β t) 0 ≠ 0 := fun _ ht ↦
    deriv_abuShadyKaabarKernel_zero_ne_zero_of_pos (ha.trans ht.1) hα1.le hβ
  have hgc : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_id.rpow_const (s := Set.Icc a b)
      fun t ht ↦ Or.inl (ha.trans_le ht.1).ne').div_const _
  have hg_has : ∀ t ∈ Set.Ioo a b, HasPDerivAt (abuShadyKaabarKernel α β) g
      ((Real.Gamma β / Real.Gamma (β - α + 1)) * (α / Real.Gamma α)) t := by
    intro t ht
    have ht_pos : 0 < t := ha.trans ht.1
    have hder := (hasHypHAt_abuShadyKaabarKernel_of_pos ht_pos hα1.le hβ).hasPDerivAt_iff_hasDerivAt
      (deriv_abuShadyKaabarKernel_zero_ne_zero_of_pos ht_pos hα1.le hβ) |>.mpr
      (hasDerivAt_rpow_div_const (α := α) (c := Real.Gamma α) ht_pos.ne')
    rw [deriv_abuShadyKaabarKernel_zero] at hder
    convert hder using 1
    calc
      (Real.Gamma β / Real.Gamma (β - α + 1)) * (α / Real.Gamma α)
        = (Real.Gamma β / Real.Gamma (β - α + 1)) * (t ^ (1 - α) * t ^ (α - 1)) *
            (α / Real.Gamma α) := by rw [rpow_one_sub_mul_rpow_sub_one ht_pos, mul_one]
      _ = (Real.Gamma β / Real.Gamma (β - α + 1)) * t ^ (1 - α) *
            (α * t ^ (α - 1) / Real.Gamma α) := by ring
  have hg_diff : PDifferentiableOn (abuShadyKaabarKernel α β) g (Set.Ioo a b) := fun t ht ↦
    hasPDerivAt_pDifferentiableAt (hg_has t ht)
  have hg_nz : ∀ t ∈ Set.Ioo a b, pDeriv (abuShadyKaabarKernel α β) g t ≠ 0 := by
    intro t ht
    rw [hasPDerivAt_pDeriv_eq (hg_has t ht)]
    exact mul_ne_zero
      (div_ne_zero (Real.Gamma_pos_of_pos hβ).ne' (Real.Gamma_pos_of_pos (by linarith)).ne')
      (div_ne_zero hα0.ne' (Real.Gamma_pos_of_pos hα0).ne')
  exact exists_pDeriv_cauchy_mvt hab hp_hyp hp_nz hfc hgc hf hg_diff hg_nz

/-- Specialization of the generalized Cauchy Mean Value Theorem to `katugampolaKernel α` with
`g(t) = t ^ α / α` on `0 < a < b` for every `α > 0`. -/
theorem exists_pDeriv_cauchy_mvt_katugampola {α a b : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (ha : 0 < a) (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hf : PDifferentiableOn (katugampolaKernel α) f (Set.Ioo a b)) :
    b ^ α / α ≠ a ^ α / α ∧
      ∃ c ∈ Set.Ioo a b,
        (f b - f a) / (b ^ α / α - a ^ α / α) = pDeriv (katugampolaKernel α) f c := by
  let g : ℝ → ℝ := fun t ↦ t ^ α / α
  have hp_hyp : HasHypHOn (katugampolaKernel α) (Set.Ioo a b) := fun _ ht ↦
    hasHypHAt_katugampolaKernel α (ha.trans ht.1)
  have hp_nz : ∀ t ∈ Set.Ioo a b, deriv (katugampolaKernel α t) 0 ≠ 0 := fun _ ht ↦
    deriv_katugampolaKernel_zero_ne_zero α (ha.trans ht.1)
  have hgc : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_id.rpow_const (s := Set.Icc a b)
      fun t ht ↦ Or.inl (ha.trans_le ht.1).ne').div_const _
  have hg_has : ∀ t ∈ Set.Ioo a b, HasPDerivAt (katugampolaKernel α) g 1 t := by
    intro t ht
    have ht_pos : 0 < t := ha.trans ht.1
    have hder := (hasHypHAt_katugampolaKernel α ht_pos).hasPDerivAt_iff_hasDerivAt
      (deriv_katugampolaKernel_zero_ne_zero α ht_pos) |>.mpr
      (hasDerivAt_rpow_div_const (α := α) (c := α) ht_pos.ne')
    rw [deriv_katugampolaKernel_zero α ht_pos] at hder
    convert hder using 1
    calc
      (1 : ℝ) = (t ^ (1 - α) * t ^ (α - 1)) * (α / α) := by
        rw [rpow_one_sub_mul_rpow_sub_one ht_pos, div_self hα0.ne', mul_one]
      _ = t ^ (1 - α) * (α * t ^ (α - 1) / α) := by ring
  have hg_diff : PDifferentiableOn (katugampolaKernel α) g (Set.Ioo a b) := fun t ht ↦
    hasPDerivAt_pDifferentiableAt (hg_has t ht)
  have hg_nz : ∀ t ∈ Set.Ioo a b, pDeriv (katugampolaKernel α) g t ≠ 0 := by
    intro t ht
    rw [hasPDerivAt_pDeriv_eq (hg_has t ht)]
    exact one_ne_zero
  obtain ⟨hne, c, hc, hratio⟩ :=
    exists_pDeriv_cauchy_mvt hab hp_hyp hp_nz hfc hgc hf hg_diff hg_nz
  rw [hasPDerivAt_pDeriv_eq (hg_has c hc), div_one] at hratio
  exact ⟨hne, c, hc, hratio⟩

/-- Generalized Rolle's theorem for `katugampolaKernel α` on `[a, b]` with `0 ≤ a < b`. -/
theorem exists_pDeriv_eq_zero_katugampola {α a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hfc : ContinuousOn f (Set.Icc a b))
    (hf : PDifferentiableOn (katugampolaKernel α) f (Set.Ioo a b)) (hfab : f a = f b) :
    ∃ c ∈ Set.Ioo a b, pDeriv (katugampolaKernel α) f c = 0 :=
  exists_pDeriv_eq_zero_of_eq hab (fun _ ht ↦ hasHypHAt_katugampolaKernel α (ha.trans_lt ht.1))
    hfc hf hfab

/-- Generalized Fundamental Theorem of Calculus (Part 1) for `katugampolaKernel α` on `[a, b]`
with `0 ≤ a`, `0 < α`, `t ∈ Set.Ioo a b`, and `f` continuous on `[a, b]`. -/
theorem hasPDerivAt_pIntegral_katugampola {α a b t : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (ht : t ∈ Set.Ioo a b) (hfc : ContinuousOn f (Set.Icc a b)) :
    HasPDerivAt (katugampolaKernel α) (pIntegral (katugampolaKernel α) f a) (f t) t := by
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have ht_pos : 0 < t := ha.trans_lt ht.1
  have hp_t := hasHypHAt_katugampolaKernel α ht_pos
  have hp_nz := deriv_katugampolaKernel_zero_ne_zero α ht_pos
  have hp_cont : ContinuousAt (fun x ↦ deriv (katugampolaKernel α x) 0) t := by
    refine (show ContinuousAt (fun x : ℝ ↦ x ^ (1 - α)) t from
      continuousAt_id.rpow_const (p := 1 - α) (Or.inl ht_pos.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht_pos] with x hx
    exact deriv_katugampolaKernel_zero α hx
  have hp_int : IntervalIntegrable (fun x ↦ (deriv (katugampolaKernel α x) 0)⁻¹) volume a b := by
    refine (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).congr
      fun x hx ↦ ?_
    rw [Set.uIoc_of_le hab] at hx
    have hx_pos : 0 < x := ha.trans_lt hx.1
    rw [deriv_katugampolaKernel_zero α hx_pos, ← Real.rpow_neg hx_pos.le, neg_sub]
  exact hp_t.hasPDerivAt_pIntegral ht hp_nz hp_cont hfc hp_int

end Papers.arxiv_2204_12450
