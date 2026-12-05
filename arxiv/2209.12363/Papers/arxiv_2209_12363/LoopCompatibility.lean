module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Equilibria in
   Electrochemistry and Maximal Rates of Reaction", arXiv:2209.12363,
   https://arxiv.org/abs/2209.12363. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2209_12363.Defs
public import Papers.arxiv_2209_12363.IdealThermo
public import Papers.arxiv_2209_12363.Paths
public import Papers.arxiv_2209_12363.IdealErrorAndRates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed Loops, Compatibility Matrix, and Path Existence

Formalization of Section `\label{path}` (`main.tex` lines 3419–3536) of Tristram de Piro,
*Equilibria in Electrochemistry and Maximal Rates of Reaction* (`arXiv:2209.12363`) under standard
Lean axioms.

## Main declarations

* `first_law_extent_deriv_eq_zero`, `loop_first_law_extent_integral_zero`,
  `loop_first_law_extent_integral_zero_of_cycle`: pointwise and cycle-integrated first-law
  integral vanishing.
* `loop_extent_vanishing_of_exact`, `loop_extent_vanishing_of_closed_oneForm`,
  `loop_extent_vanishing_of_vanishing_excess_integral`, `loop_extent_separable_excess_zero`,
  `loop_extent_nonvanishing_counterexample`: repaired closed-loop extent vanishing conditions and
  counterexample showing the omitted closed-excess-integral condition is essential.
* `lam_eq_stdEnthalpy_sub`, `compatMatrix`, `compatMatrix_mulVec_apply`,
  `compatMatrix_mulVec_eq_zero_iff`, `exists_pos_ker_compatMatrix_iff`,
  `path_independence_iff_compat_ratio`, `exists_feasiblePath_between_states`,
  `exists_feasiblePath_between_states_from_ker`: compatibility matrix kernel condition and feasible
  path existence between arbitrary states (including initial kernel composition).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval Matrix

namespace Papers.arxiv_2209_12363

-- ## Section 12: Closed Loops, Compatibility Matrix, and Path Existence

section LoopAndCompatibility

variable {ι : Type*}

/-- Pointwise first-law vanishing of $(\partial G / \partial \xi)_{T,P} \cdot \xi'(t)$ when
$G = U + P V - T S$ and the reversible heat law $T S' = U' + P V'$ holds. -/
theorem first_law_extent_deriv_eq_zero {dGdξ : ℝ → ℝ → ℝ} {G H U V S T P : ℝ → ℝ}
    {t U' V' S' T' P' ξ' : ℝ} (hHG : ∀ s, H s = G s + T s * S s) (hHU : ∀ s, H s = U s + P s * V s)
    (hGd : HasDerivAt G (-S t * T' + V t * P' + dGdξ (T t) (P t) * ξ') t)
    (hUd : HasDerivAt U U' t) (hVd : HasDerivAt V V' t) (hSd : HasDerivAt S S' t)
    (hTd : HasDerivAt T T' t) (hPd : HasDerivAt P P' t) (hLaw : T t * S' = U' + P t * V') :
    dGdξ (T t) (P t) * ξ' = 0 := by
  have hG_eq : G = fun s ↦ U s + P s * V s - T s * S s := funext fun s ↦ by linarith [hHG s, hHU s]
  have hGd' : HasDerivAt G (U' + (P' * V t + P t * V') - (T' * S t + T t * S')) t := by
    rw [hG_eq]; exact (hUd.fun_add (hPd.fun_mul hVd)).fun_sub (hTd.fun_mul hSd)
  linarith [hGd.unique hGd']

/-- Integral vanishing along `[0, 1]` under the pointwise reversible first law. -/
theorem loop_first_law_extent_integral_zero {dGdξ : ℝ → ℝ → ℝ} {G H U V S T P ξ : ℝ → ℝ}
    {U' V' S' T' P' ξ' : ℝ → ℝ} (hHG : ∀ s, H s = G s + T s * S s)
    (hHU : ∀ s, H s = U s + P s * V s)
    (hGd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt G (-S t * T' t + V t * P' t + dGdξ (T t) (P t) * ξ' t) t)
    (hUd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (U' t) t)
    (hVd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt V (V' t) t)
    (hSd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt S (S' t) t)
    (hTd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt T (T' t) t)
    (hPd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P (P' t) t)
    (hξd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ξ (ξ' t) t)
    (hLaw : ∀ t ∈ Icc (0 : ℝ) 1, T t * S' t = U' t + P t * V' t) :
    ∫ t in (0 : ℝ)..1, dGdξ (T t) (P t) * deriv ξ t = 0 := by
  have hzero : ∀ t ∈ uIcc (0 : ℝ) 1, dGdξ (T t) (P t) * deriv ξ t = 0 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht; rw [(hξd t ht).deriv]
    exact first_law_extent_deriv_eq_zero hHG hHU (hGd t ht) (hUd t ht) (hVd t ht) (hSd t ht)
      (hTd t ht) (hPd t ht) (hLaw t ht)
  rw [intervalIntegral.integral_congr hzero]; simp

/-- Closed-loop first-law vanishing using cycle endpoints and the cycle-integrated first law
$\int_0^1 T S' = \int_0^1 (U' + P V')$. -/
theorem loop_first_law_extent_integral_zero_of_cycle {dGdξ : ℝ → ℝ → ℝ}
    {G U V S T P ξ U' V' S' T' P' : ℝ → ℝ} (hG_loop : G 1 = G 0) (hU_loop : U 1 = U 0)
    (hV_loop : V 1 = V 0) (hS_loop : S 1 = S 0) (hT_loop : T 1 = T 0) (hP_loop : P 1 = P 0)
    (hGd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt G (-S t * T' t + V t * P' t + dGdξ (T t) (P t) * deriv ξ t) t)
    (hUd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (U' t) t)
    (hVd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt V (V' t) t)
    (hSd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt S (S' t) t)
    (hTd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt T (T' t) t)
    (hPd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P (P' t) t)
    (hG'_int : IntervalIntegrable (fun t ↦ -S t * T' t + V t * P' t +
      dGdξ (T t) (P t) * deriv ξ t) volume 0 1)
    (hST_int : IntervalIntegrable (fun t ↦ S t * T' t) volume 0 1)
    (hTS_int : IntervalIntegrable (fun t ↦ T t * S' t) volume 0 1)
    (hVP_int : IntervalIntegrable (fun t ↦ V t * P' t) volume 0 1)
    (hPV_int : IntervalIntegrable (fun t ↦ P t * V' t) volume 0 1)
    (hU'_int : IntervalIntegrable U' volume 0 1)
    (hCycle : ∫ t in (0 : ℝ)..1, T t * S' t = ∫ t in (0 : ℝ)..1, (U' t + P t * V' t)) :
    ∫ t in (0 : ℝ)..1, dGdξ (T t) (P t) * deriv ξ t = 0 := by
  have hIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hG_int := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hGd t (hIcc ▸ ht))
    hG'_int
  have hST_int' : IntervalIntegrable (fun t ↦ T' t * S t) volume 0 1 := by
    simpa only [mul_comm] using hST_int
  have hVP_int' : IntervalIntegrable (fun t ↦ P' t * V t) volume 0 1 := by
    simpa only [mul_comm] using hVP_int
  have hTS_prod := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hTd t (hIcc ▸ ht)).fun_mul (hSd t (hIcc ▸ ht))) (hST_int'.add hTS_int)
  have hPV_prod := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hPd t (hIcc ▸ ht)).fun_mul (hVd t (hIcc ▸ ht))) (hVP_int'.add hPV_int)
  have hU_int := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hUd t (hIcc ▸ ht))
    hU'_int
  have hST_eq : (∫ t in (0 : ℝ)..1, T' t * S t) = ∫ t in (0 : ℝ)..1, S t * T' t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  have hVP_eq : (∫ t in (0 : ℝ)..1, P' t * V t) = ∫ t in (0 : ℝ)..1, V t * P' t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  have hNegST : IntervalIntegrable (fun t ↦ -S t * T' t) volume 0 1 := by
    simpa only [neg_mul, one_mul] using hST_int.const_mul (-1)
  have hd_int : IntervalIntegrable (fun t ↦ dGdξ (T t) (P t) * deriv ξ t) volume 0 1 := by
    rw [show (fun t ↦ dGdξ (T t) (P t) * deriv ξ t) = fun t ↦
        (-S t * T' t + V t * P' t + dGdξ (T t) (P t) * deriv ξ t) - (-S t * T' t + V t * P' t) from
      funext fun t ↦ by ring]
    exact hG'_int.sub (hNegST.add hVP_int)
  have hsplit : (∫ t in (0 : ℝ)..1, (-S t * T' t + V t * P' t + dGdξ (T t) (P t) * deriv ξ t)) =
      -(∫ t in (0 : ℝ)..1, S t * T' t) + (∫ t in (0 : ℝ)..1, V t * P' t) +
        (∫ t in (0 : ℝ)..1, dGdξ (T t) (P t) * deriv ξ t) := by
    rw [intervalIntegral.integral_add (hNegST.add hVP_int) hd_int,
      intervalIntegral.integral_add hNegST hVP_int]
    simp_rw [neg_mul]; rw [intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_add hST_int' hTS_int, hST_eq, hT_loop, hS_loop, sub_self]
    at hTS_prod
  rw [intervalIntegral.integral_add hVP_int' hPV_int, hVP_eq, hP_loop, hV_loop, sub_self]
    at hPV_prod
  rw [hU_loop, sub_self] at hU_int; rw [hG_loop, sub_self] at hG_int
  rw [intervalIntegral.integral_add hU'_int hPV_int] at hCycle
  linarith

/-- Loop extent vanishing when the extent is a state function $\xi(t) = \Xi(T(t), P(t))$. -/
theorem loop_extent_vanishing_of_exact {ξ : ℝ → ℝ} {Ξ : ℝ → ℝ → ℝ} {T P : ℝ → ℝ}
    (hΞ : ∀ t ∈ Icc (0 : ℝ) 1, ξ t = Ξ (T t) (P t))
    (hT : T 1 = T 0) (hP : P 1 = P 0) : ξ 1 - ξ 0 = 0 := by
  rw [hΞ 1 (right_mem_Icc.mpr zero_le_one), hΞ 0 (left_mem_Icc.mpr zero_le_one), hT, hP, sub_self]

/-- Loop extent vanishing along a closed loop in an open rectangle when $d\xi = \omega_1\,dT +
\omega_2\,dP$ is a closed $C^1$ 1-form (`exists_potential_of_closed_rect`). -/
theorem loop_extent_vanishing_of_closed_oneForm {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) {ω₁ ω₂ : ℝ × ℝ → ℝ}
    (hω₁ : ContDiffOn ℝ 1 ω₁ (I ×ˢ J)) (hω₂ : ContDiffOn ℝ 1 ω₂ (I ×ˢ J))
    (hclosed : ∀ p ∈ I ×ˢ J, partialSnd ω₁ p = partialFst ω₂ p)
    {T P ξ T' P' : ℝ → ℝ} (hTP : ∀ t ∈ Icc (0 : ℝ) 1, (T t, P t) ∈ I ×ˢ J)
    (hT_loop : T 1 = T 0) (hP_loop : P 1 = P 0)
    (hTd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt T (T' t) t)
    (hPd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P (P' t) t)
    (hξd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ξ (ω₁ (T t, P t) * T' t + ω₂ (T t, P t) * P' t) t) :
    ξ 1 - ξ 0 = 0 := by
  have hTP0 := hTP 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨Ξ, hΞ_cd, _, hΞ₁, hΞ₂⟩ := exists_potential_of_closed_rect (n := 1) le_rfl hI hIc hJ hJc
    (c₀ := 0) hTP0.1 hTP0.2 hω₁ hω₂ hclosed
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ ξ s - Ξ (T s, P s)) 0 t := fun t ht ↦ by
    have hcomp := hasDerivAt_comp_curve (hI.prod hJ) (hΞ_cd.of_le (by norm_num)) (hTP t ht)
      (hTd t ht) (hPd t ht)
    rw [hΞ₁ _ (hTP t ht), hΞ₂ _ (hTP t ht)] at hcomp
    simpa [smul_eq_mul, mul_comm] using ((hξd t ht).fun_sub hcomp).congr_deriv (by ring)
  have hconst : (ξ 1 - Ξ (T 1, P 1)) = (ξ 0 - Ξ (T 0, P 0)) :=
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hdiff t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)]; ext; simp)
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  rw [hT_loop, hP_loop] at hconst; linarith

/-- Repaired loop extent vanishing theorem (`main.tex:3424`): if $\lambda \neq 0$,
$\int_0^1 F(T(t), P(t))\,\xi'(t)\,dt = 0$, and $\int_0^1 (F(T(t), P(t)) - \lambda)\,\xi'(t)\,dt
= 0$, then $\xi(1) - \xi(0) = 0$. -/
theorem loop_extent_vanishing_of_vanishing_excess_integral {F : ℝ → ℝ → ℝ} {T P ξ : ℝ → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) (hξ_diff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ξ (deriv ξ t) t)
    (hξ'_cont : ContinuousOn (deriv ξ) (Icc 0 1))
    (hF_cont : ContinuousOn (fun t ↦ F (T t) (P t)) (Icc 0 1))
    (hTotal : ∫ t in (0 : ℝ)..1, F (T t) (P t) * deriv ξ t = 0)
    (hExcess : ∫ t in (0 : ℝ)..1, (F (T t) (P t) - lam) * deriv ξ t = 0) :
    ξ 1 - ξ 0 = 0 := by
  have hIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h1 : IntervalIntegrable (fun t ↦ F (T t) (P t) * deriv ξ t) volume 0 1 :=
    (hF_cont.mul hξ'_cont |>.mono hIcc.le).intervalIntegrable
  have h2 : IntervalIntegrable (fun t ↦ lam * deriv ξ t) volume 0 1 :=
    ((continuousOn_const.mul hξ'_cont).mono hIcc.le).intervalIntegrable
  rw [show (fun t ↦ (F (T t) (P t) - lam) * deriv ξ t) =
      fun t ↦ F (T t) (P t) * deriv ξ t - lam * deriv ξ t from funext fun t ↦ by ring,
    intervalIntegral.integral_sub h1 h2, hTotal, zero_sub, neg_eq_zero,
    intervalIntegral.integral_const_mul] at hExcess
  have hξ_int := (mul_eq_zero.mp hExcess).resolve_left hlam
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hξ_diff t (hIcc ▸ ht))
    (hξ'_cont.mono hIcc.le).intervalIntegrable
  linarith

/-- Separable excess-integral vanishing (`(D)` in `main.tex:3467–3477`). -/
theorem loop_extent_separable_excess_zero {F : ℝ → ℝ → ℝ} {T P ξ θ φ : ℝ → ℝ} {lam : ℝ}
    {ΩT ΩP : Set ℝ} (hΩT : IsOpen ΩT) (hΩTc : Convex ℝ ΩT) (hΩP : IsOpen ΩP) (hΩPc : Convex ℝ ΩP)
    (hT_loop : T 1 = T 0) (hP_loop : P 1 = P 0)
    (hT_mem : ∀ t ∈ Icc (0 : ℝ) 1, T t ∈ ΩT) (hP_mem : ∀ t ∈ Icc (0 : ℝ) 1, P t ∈ ΩP)
    (hθ : ContinuousOn θ ΩP) (hφ : ContinuousOn φ ΩT)
    (hTd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt T (deriv T t) t)
    (hPd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P (deriv P t) t)
    (hT'_cont : ContinuousOn (deriv T) (Icc 0 1)) (hP'_cont : ContinuousOn (deriv P) (Icc 0 1))
    (hSplit : ∀ t ∈ Icc (0 : ℝ) 1,
      (F (T t) (P t) - lam) * deriv ξ t = θ (P t) * deriv P t + φ (T t) * deriv T t) :
    ∫ t in (0 : ℝ)..1, (F (T t) (P t) - lam) * deriv ξ t = 0 := by
  let Φ : ℝ → ℝ := fun x ↦ ∫ u in T 0..x, φ u; let Θ : ℝ → ℝ := fun y ↦ ∫ v in P 0..y, θ v
  have hΦ_d : ∀ x ∈ ΩT, HasDerivAt Φ (φ x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right ((hφ.mono (hΩTc.ordConnected.uIcc_subset
      (hT_mem 0 (left_mem_Icc.mpr zero_le_one)) hx)).intervalIntegrable)
      (hφ.stronglyMeasurableAtFilter hΩT x hx) (hφ.continuousAt (hΩT.mem_nhds hx))
  have hΘ_d : ∀ y ∈ ΩP, HasDerivAt Θ (θ y) y := fun y hy ↦
    intervalIntegral.integral_hasDerivAt_right ((hθ.mono (hΩPc.ordConnected.uIcc_subset
      (hP_mem 0 (left_mem_Icc.mpr zero_le_one)) hy)).intervalIntegrable)
      (hθ.stronglyMeasurableAtFilter hΩP y hy) (hθ.continuousAt (hΩP.mem_nhds hy))
  have hIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hcont : ContinuousOn (fun t ↦ θ (P t) * deriv P t + φ (T t) * deriv T t) (uIcc 0 1) := by
    rw [hIcc]
    exact ((hθ.comp (fun t ht ↦ (hPd t ht).continuousAt.continuousWithinAt) hP_mem).mul
      hP'_cont).add ((hφ.comp (fun t ht ↦ (hTd t ht).continuousAt.continuousWithinAt) hT_mem).mul
      hT'_cont)
  have h1 := intervalIntegral.integral_congr (μ := volume) fun t ht ↦ hSplit t (hIcc ▸ ht)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Θ (P t) + Φ (T t))
    (fun t ht ↦ ((hΘ_d _ (hP_mem t (hIcc ▸ ht))).comp t (hPd t (hIcc ▸ ht))).fun_add
      ((hΦ_d _ (hT_mem t (hIcc ▸ ht))).comp t (hTd t (hIcc ▸ ht)))) hcont.intervalIntegrable
  rw [h1, h2, hT_loop, hP_loop, sub_self]

/-- Counterexample showing that $\int_0^1 F(T(t), P(t))\,\xi'(t)\,dt = 0$ and $\lambda \neq 0$
along a closed loop do not force $\xi(1) - \xi(0) = 0$ (`main.tex:3424`). -/
theorem loop_extent_nonvanishing_counterexample :
    let lam : ℝ := 1; let F : ℝ → ℝ → ℝ := fun T _ ↦ 1 - T
    let T : ℝ → ℝ := fun t ↦ 1 + (1 - Real.cos (2 * Real.pi * t)) / 2
    let P : ℝ → ℝ := fun _ ↦ 1
    let ξ : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * t) / (2 * Real.pi) + t / 2
    lam ≠ 0 ∧ T 1 = T 0 ∧ P 1 = P 0 ∧ (∀ t, 0 < T t ∧ 0 < P t) ∧
      (∫ t in (0 : ℝ)..1, F (T t) (P t) * deriv ξ t = 0) ∧ ξ 1 - ξ 0 ≠ 0 := by
  intro lam F T P ξ
  have hT_pos : ∀ t, 0 < T t := fun t ↦ by
    have := Real.cos_le_one (2 * Real.pi * t); dsimp [T]; linarith
  have hξ_d : ∀ t : ℝ, HasDerivAt ξ (Real.cos (2 * Real.pi * t) + 1 / 2) t := fun t ↦ by
    have hs := ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
      ((hasDerivAt_id' t).const_mul (2 * Real.pi))).div_const (2 * Real.pi)
    exact (hs.fun_add ((hasDerivAt_id' t).div_const 2)).congr_deriv
      (by field_simp [Real.pi_ne_zero])
  let G : ℝ → ℝ := fun t ↦
    Real.sin (4 * Real.pi * t) / (16 * Real.pi) - Real.sin (2 * Real.pi * t) / (8 * Real.pi)
  have hGd : ∀ t : ℝ, HasDerivAt G
      (Real.cos (2 * Real.pi * t) ^ 2 / 2 - Real.cos (2 * Real.pi * t) / 4 - 1 / 4) t := fun t ↦ by
    have h1 := ((Real.hasDerivAt_sin (4 * Real.pi * t)).comp t
      ((hasDerivAt_id' t).const_mul (4 * Real.pi))).div_const (16 * Real.pi)
    have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
      ((hasDerivAt_id' t).const_mul (2 * Real.pi))).div_const (8 * Real.pi)
    have hcos4 : Real.cos (4 * Real.pi * t) = 2 * Real.cos (2 * Real.pi * t) ^ 2 - 1 := by
      rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul]
    exact (h1.fun_sub h2).congr_deriv (by rw [hcos4]; field_simp [Real.pi_ne_zero]; ring)
  have hint_zero : ∫ t in (0 : ℝ)..1, F (T t) (P t) * deriv ξ t = 0 := by
    rw [show (fun t ↦ F (T t) (P t) * deriv ξ t) = fun t ↦ Real.cos (2 * Real.pi * t) ^ 2 / 2 -
        Real.cos (2 * Real.pi * t) / 4 - 1 / 4 from
      funext fun t ↦ by rw [(hξ_d t).deriv]; dsimp [F, T]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hGd t)
        ((by fun_prop : Continuous fun t ↦ Real.cos (2 * Real.pi * t) ^ 2 / 2 -
          Real.cos (2 * Real.pi * t) / 4 - 1 / 4).intervalIntegrable 0 1)]
    have hsin4 : Real.sin (4 * Real.pi * 1) = 0 := by
      simpa [show (4 : ℝ) * Real.pi * 1 = ↑(4 : ℕ) * Real.pi by norm_num] using
        Real.sin_nat_mul_pi 4
    simpa [G, mul_one] using congrArg (fun x ↦ x / (16 * Real.pi) - 0 - (0 - 0)) hsin4
  exact ⟨one_ne_zero, by simp [T], rfl, fun t ↦ ⟨hT_pos t, one_pos⟩, hint_zero, by simp [ξ]⟩

/-- Formula $\lambda = \Delta H^\circ - \varepsilon \ln P^\circ$ (`Lemma \label{path}`). -/
theorem lam_eq_stdEnthalpy_sub {dGdξ Q ε₂ : ℝ → ℝ → ℝ} {dG₀ dS₀ : ℝ → ℝ}
    {lam eps β sig dH₀ R P₀ T₁ : ℝ} (hR : R ≠ 0) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁)
    (hForm : ∀ T > 0, ∀ P > 0, dGdξ T P = lam + eps * Real.log P + β * T + sig * Real.log T)
    (hQ₀ : ∀ T > 0, Q T P₀ = Real.exp (-ε₂ T P₀ / (R * T)))
    (hQ_pos : ∀ T > 0, ∀ P > 0, 0 < Q T P)
    (hGibbs : ∀ T > 0, ∀ P > 0, dGdξ T P = dG₀ T + R * T * Real.log (Q T P) + ε₂ T P)
    (hdG : ∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T) (hH : ∀ T > 0, dH₀ = dG₀ T + T * dS₀ T) :
    lam = dH₀ - eps * Real.log P₀ := by
  linarith [(idealError_eqlines_eps_ne_zero_twoVar hR hP₀ hT₁ hForm hQ₀ hQ_pos hGibbs hdG hH).2.1]

/-- Compatibility matrix $M$ with $M_{ii} = f_i - 1$ and $M_{ij} = f_i$ ($i \neq j$). -/
def compatMatrix [DecidableEq ι] (f : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then f i - 1 else f i

theorem compatMatrix_def [DecidableEq ι] (f : ι → ℝ) :
    compatMatrix f = Matrix.of fun i j ↦ if i = j then f i - 1 else f i := rfl

@[simp, grind =]
theorem compatMatrix_apply [DecidableEq ι] (f : ι → ℝ) (i j : ι) :
    compatMatrix f i j = if i = j then f i - 1 else f i := rfl

theorem compatMatrix_apply_diag [DecidableEq ι] (f : ι → ℝ) (i : ι) :
    compatMatrix f i i = f i - 1 := by simp

theorem compatMatrix_apply_ne [DecidableEq ι] (f : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    compatMatrix f i j = f i := by simp [hij]

/-- Explicit coordinate formula $(M *ᵥ n_0)_i = f_i \left(\sum_j n_{0,j}\right) - n_{0,i}$. -/
theorem compatMatrix_mulVec_apply [Fintype ι] [DecidableEq ι] (f n₀ : ι → ℝ) (i : ι) :
    (compatMatrix f *ᵥ n₀) i = f i * moleCount n₀ - n₀ i := by
  rw [Matrix.mulVec_apply_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    compatMatrix_apply_diag]
  have hoff : (∑ j ∈ Finset.univ.erase i, compatMatrix f i j * n₀ j) =
      f i * ∑ j ∈ Finset.univ.erase i, n₀ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [compatMatrix_apply_ne f (Finset.mem_erase.mp hj).1.symm]
  rw [hoff, moleCount_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring

/-- Kernel characterization (`L3527–3532`): for $0 < \sum_j n_{0,j}$,
$M *ᵥ n_0 = 0 \iff \forall i, x_i(n_0) = f_i$. -/
theorem compatMatrix_mulVec_eq_zero_iff [Fintype ι] [DecidableEq ι] {f n₀ : ι → ℝ}
    (hpos : 0 < moleCount n₀) :
    compatMatrix f *ᵥ n₀ = 0 ↔ ∀ i, moleFraction n₀ i = f i := by
  rw [moleCount_def] at hpos
  simp_rw [funext_iff, Pi.zero_apply, compatMatrix_mulVec_apply, moleFraction_def, moleCount_def]
  exact forall_congr' fun i ↦
    ⟨fun h ↦ div_eq_of_eq_mul hpos.ne' (by linarith),
     fun h ↦ by have h1 := (div_eq_iff hpos.ne').mp h; linarith⟩

/-- Positive kernel existence iff $\forall i, 0 < f_i$ and $\sum_i f_i = 1$. -/
theorem exists_pos_ker_compatMatrix_iff [Fintype ι] [DecidableEq ι] [Nonempty ι] (f : ι → ℝ) :
    (∃ n₀ : ι → ℝ, (∀ i, 0 < n₀ i) ∧ compatMatrix f *ᵥ n₀ = 0) ↔
      (∀ i, 0 < f i) ∧ ∑ i : ι, f i = 1 := by
  constructor
  · rintro ⟨n₀, hn₀_pos, hker⟩
    have hfrac := (compatMatrix_mulVec_eq_zero_iff (moleCount_pos hn₀_pos)).mp hker
    refine ⟨fun i ↦ hfrac i ▸ moleFraction_pos hn₀_pos i, ?_⟩
    simp_rw [← hfrac]; exact sum_moleFraction_eq_one (moleCount_pos hn₀_pos).ne'
  · rintro ⟨hf_pos, hf_sum⟩
    refine ⟨f, hf_pos, (compatMatrix_mulVec_eq_zero_iff (moleCount_pos hf_pos)).mpr fun i ↦ ?_⟩
    rw [moleFraction_def, moleCount_def, hf_sum, div_one]

/-- Algebraic path-independence equivalence (`(**)` at `main.tex:3514–3526`). -/
theorem path_independence_iff_compat_ratio [Fintype ι] (f n₀ ν : ι → ℝ) :
    let κ : ℝ := ∑ i : ι, ν i
    (∀ ξ : ℝ, moleCount n₀ + ξ * κ ≠ 0 →
      ((∀ i, moleFraction (fun j ↦ n₀ j + ξ * ν j) i = f i) ↔
        ∀ i, (κ * f i - ν i) * ξ = n₀ i - moleCount n₀ * f i)) ∧
    ((∀ i, κ * f i - ν i ≠ 0) → Nonempty ι →
      ((∃ ξ : ℝ, ∀ i, (κ * f i - ν i) * ξ = n₀ i - moleCount n₀ * f i) ↔
        ∀ i j : ι, (n₀ i - moleCount n₀ * f i) / (κ * f i - ν i) =
          (n₀ j - moleCount n₀ * f j) / (κ * f j - ν j))) := by
  intro κ
  refine ⟨fun ξ htot ↦ ?_, fun hden hne ↦ ?_⟩
  · have hcount : moleCount (fun j ↦ n₀ j + ξ * ν j) = moleCount n₀ + ξ * κ := by
      simp only [moleCount_def, Finset.sum_add_distrib, ← Finset.mul_sum, κ]
    simp_rw [moleFraction_def, hcount]
    exact forall_congr' fun i ↦
      ⟨fun h ↦ by have h1 := (div_eq_iff htot).mp h; linear_combination -h1,
       fun h ↦ div_eq_of_eq_mul htot (by linear_combination -h)⟩
  · constructor
    · rintro ⟨ξ, hξ⟩ i j
      calc (n₀ i - moleCount n₀ * f i) / (κ * f i - ν i) = ξ :=
            div_eq_of_eq_mul (hden i) (by linear_combination -hξ i)
        _ = (n₀ j - moleCount n₀ * f j) / (κ * f j - ν j) :=
            (div_eq_of_eq_mul (hden j) (by linear_combination -hξ j)).symm
    · intro hratio; obtain ⟨i₀⟩ := hne
      exact ⟨(n₀ i₀ - moleCount n₀ * f i₀) / (κ * f i₀ - ν i₀), fun i ↦ by
        rw [hratio i₀ i, mul_div_cancel₀ _ (hden i)]⟩

/-- Existence of a feasible path connecting any $(T_0, P_0)$ and $(T_1, P_1)$ whenever $\nu$ mixes
signs (`main.tex:3533`). -/
theorem exists_feasiblePath_between_states [Fintype ι] {ν : ι → ℝ}
    (hpq : ∃ p q : ι, 0 < ν p ∧ ν q < 0) {T₀ P₀ T₁ P₁ : ℝ}
    (hT₀ : 0 < T₀) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁) (hP₁ : 0 < P₁) {Q : ℝ → ℝ → ℝ}
    (hQ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Q ((1 - t) * T₀ + t * T₁) ((1 - t) * P₀ + t * P₁))
    (hQ_diff : DifferentiableOn ℝ (fun t ↦ Q ((1 - t) * T₀ + t * T₁) ((1 - t) * P₀ + t * P₁))
      (Icc 0 1)) :
    ∃ γ : ℝ → ℝ × ℝ × (ι → ℝ),
      IsFeasiblePath ν Q γ ∧ (γ 0).1 = T₀ ∧ (γ 0).2.1 = P₀ ∧ (γ 1).1 = T₁ ∧ (γ 1).2.1 = P₁ := by
  let δ : ℝ → ℝ × ℝ := fun t ↦ ((1 - t) * T₀ + t * T₁, (1 - t) * P₀ + t * P₁)
  have hpos_seg : ∀ a b t : ℝ, 0 < a → 0 < b → t ∈ Icc (0 : ℝ) 1 → 0 < (1 - t) * a + t * b :=
    fun a b t ha hb ht ↦ ht.1.eq_or_lt.elim (fun h ↦ by simpa [← h] using ha) fun ht0 ↦
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos ht0 hb)
  have hδ_diff : DifferentiableOn ℝ δ (Icc 0 1) := fun t _ ↦
    ((((differentiableWithinAt_const 1).sub differentiableWithinAt_id).mul_const T₀).add
      (differentiableWithinAt_id.mul_const T₁)).prodMk
      ((((differentiableWithinAt_const 1).sub differentiableWithinAt_id).mul_const P₀).add
        (differentiableWithinAt_id.mul_const P₁))
  obtain ⟨γ, hγ_feas, hγ_proj⟩ := exists_feasiblePath_over_curve hpq hδ_diff
    (fun t ht ↦ ⟨hpos_seg T₀ T₁ t hT₀ hT₁ ht, hpos_seg P₀ P₁ t hP₀ hP₁ ht⟩) hQ_pos hQ_diff
  have h0 := hγ_proj 0 (left_mem_Icc.mpr zero_le_one)
  have h1 := hγ_proj 1 (right_mem_Icc.mpr zero_le_one)
  simp only [δ, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h0 h1
  exact ⟨γ, hγ_feas, congrArg Prod.fst h0, congrArg Prod.snd h0,
    congrArg Prod.fst h1, congrArg Prod.snd h1⟩

private lemma isOpen_linear_pos_from [Finite ι] (a ν : ι → ℝ) :
    IsOpen {x : ℝ | ∀ i, 0 < a i + x * ν i} := by
  rw [show {x : ℝ | ∀ i, 0 < a i + x * ν i} = ⋂ i : ι, {x : ℝ | 0 < a i + x * ν i} by ext; simp]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop)

private lemma convex_linear_pos_from (a ν : ι → ℝ) :
    Convex ℝ {x : ℝ | ∀ i, 0 < a i + x * ν i} := fun x hx y hy u v hu hv huv i ↦ by
  rw [show a i + (u • x + v • y) * ν i = u * (a i + x * ν i) + v * (a i + y * ν i) by
    simp only [smul_eq_mul]; linear_combination -(a i) * huv]
  exact (eq_or_lt_of_le hu).elim (fun h ↦ by subst h; simp_all [hy i])
    fun hu0 ↦ add_pos_of_pos_of_nonneg (mul_pos hu0 (hx i)) (mul_nonneg hv (hy i).le)

private lemma exists_neg_log_le_from [Fintype ι] (n₀ ν : ι → ℝ) (hn₀ : ∀ i, 0 < n₀ i)
    (hpq : ∃ p q : ι, 0 < ν p ∧ ν q < 0) (y : ℝ) : ∃ ξ : ℝ, (∀ i : ι, 0 < n₀ i + ξ * ν i) ∧
      Real.log (activityQuotient (moleFraction (fun i ↦ n₀ i + ξ * ν i)) ν) ≤ y := by
  classical
  obtain ⟨p, q, hp, hq⟩ := hpq; have : Nonempty ι := ⟨p⟩
  let Ppos := Finset.univ.filter fun i ↦ 0 < ν i
  have hne : Ppos.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  let a := Ppos.sup' hne fun i ↦ -(n₀ i / ν i)
  obtain ⟨i₀, hi₀_mem, ha_eq⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ -(n₀ i / ν i))
  have hi₀_pos : 0 < ν i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have ha_neg : a < 0 := by
    rw [show a = -(n₀ i₀ / ν i₀) from ha_eq]; exact neg_lt_zero.mpr (div_pos (hn₀ i₀) hi₀_pos)
  let N_hi : ℝ := ∑ j : ι, (n₀ j + (-a) * |ν j|)
  have hN_hi : 0 < N_hi := Finset.sum_pos (fun j _ ↦ add_pos_of_pos_of_nonneg (hn₀ j)
    (mul_nonneg (neg_pos.mpr ha_neg).le (abs_nonneg (ν j)))) Finset.univ_nonempty
  have hN_lo : 0 < n₀ q := hn₀ q
  let C : ℝ := |∑ i : ι, ν i| * max (|Real.log (n₀ q)|) (|Real.log N_hi|)
  let K : ℝ := ∑ i ∈ Finset.univ.erase i₀, max 0 (ν i * Real.log (n₀ i + (-a) * |ν i|)) +
    ∑ i ∈ Finset.univ.erase i₀, (if ν i < 0 then ν i * Real.log (n₀ i) else 0)
  let δ : ℝ := min (-a / 2) (Real.exp ((y - C - K) / ν i₀) / ν i₀)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hξ_neg : a + δ < 0 := by
    linarith [min_le_left (-a / 2) (Real.exp ((y - C - K) / ν i₀) / ν i₀)]
  have hpos (i : ι) : 0 < n₀ i + (a + δ) * ν i := (le_or_gt (ν i) 0).elim
    (fun hle ↦ by linarith [hn₀ i, mul_nonneg_of_nonpos_of_nonpos hξ_neg.le hle]) fun hgt ↦ by
      have hle := Finset.le_sup' (s := Ppos) (fun j ↦ -(n₀ j / ν j))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
      have := mul_lt_mul_of_pos_right (lt_of_le_of_lt hle (by linarith : a < a + δ)) hgt
      rw [neg_mul, div_mul_cancel₀ _ hgt.ne'] at this; linarith
  refine ⟨a + δ, hpos, ?_⟩
  let m : ι → ℝ := fun i ↦ n₀ i + (a + δ) * ν i
  have hq_le : n₀ q ≤ m q := by
    dsimp [m]; linarith [mul_nonneg_of_nonpos_of_nonpos hξ_neg.le hq.le]
  have hN_ge : n₀ q ≤ ∑ j : ι, m j :=
    hq_le.trans (Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ q))
  have hN_le : ∑ j : ι, m j ≤ N_hi := Finset.sum_le_sum fun j _ ↦ by
    have : |a + δ| ≤ -a := abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp [m]; nlinarith [abs_nonneg (ν j), le_abs_self ((a + δ) * ν j), abs_mul (a + δ) (ν j)]
  have h_abs_N : |Real.log (∑ j : ι, m j)| ≤ max (|Real.log (n₀ q)|) (|Real.log N_hi|) := by
    have h1 := (neg_abs_le (Real.log (n₀ q))).trans (Real.log_le_log hN_lo hN_ge)
    have h2 := (Real.log_le_log (lt_of_lt_of_le hN_lo hN_ge) hN_le).trans (le_abs_self _)
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans h1, h2.trans (le_max_right _ _)⟩
  have h_tail : -((∑ i : ι, ν i) * Real.log (∑ j : ι, m j)) ≤ C :=
    (le_abs_self _).trans <| by
      rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left h_abs_N (abs_nonneg _)
  have h_sum_le : ∑ i : ι, ν i * Real.log (m i) ≤ ν i₀ * Real.log (m i₀) + K := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    dsimp only [K]; rw [add_le_add_iff_left (ν i₀ * Real.log (m i₀))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases le_or_gt (ν i) 0 with hle | hgt
    · have hm_ge : n₀ i ≤ m i := by
        dsimp [m]; linarith [mul_nonneg_of_nonpos_of_nonpos hξ_neg.le hle]
      by_cases hlt : ν i < 0
      · simp only [hlt, ite_true]
        exact le_add_of_nonneg_of_le (le_max_left _ _)
          (mul_le_mul_of_nonpos_left (Real.log_le_log (hn₀ i) hm_ge) hle)
      · have h0 : ν i = 0 := le_antisymm hle (not_lt.mp hlt); simp [h0]
    · have hm_le : m i ≤ n₀ i + (-a) * |ν i| := by
        dsimp [m]; rw [abs_of_pos hgt]; nlinarith [abs_le.mp (show |a + δ| ≤ -a from
          abs_le.mpr ⟨by linarith, by linarith⟩)]
      have hnonpos : (if ν i < 0 then ν i * Real.log (n₀ i) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hgt.le h)
      rw [hnonpos, add_zero]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log (hpos i) hm_le) hgt.le).trans
        (le_max_right _ _)
  have h_log_i₀ : ν i₀ * Real.log (m i₀) ≤ y - C - K := by
    have h1 : n₀ i₀ + a * ν i₀ = 0 := by
      rw [show a = -(n₀ i₀ / ν i₀) from ha_eq]; field_simp [hi₀_pos.ne']; ring
    have hle : m i₀ ≤ Real.exp ((y - C - K) / ν i₀) := by
      have : δ * ν i₀ ≤ Real.exp ((y - C - K) / ν i₀) := (mul_le_mul_of_nonneg_right
        (min_le_right _ _) hi₀_pos.le).trans_eq (div_mul_cancel₀ _ hi₀_pos.ne')
      dsimp only [m]; rw [add_mul]; linarith
    have h2 := (Real.log_le_log (hpos i₀) hle).trans_eq (Real.log_exp _)
    exact (mul_le_mul_of_nonneg_left h2 hi₀_pos.le).trans_eq (mul_div_cancel₀ _ hi₀_pos.ne')
  rw [log_activityQuotient (moleFraction_pos hpos) ν]
  have hN_sum := (Finset.sum_pos (fun j _ ↦ hpos j) Finset.univ_nonempty).ne'
  have hld (i : ι) := Real.log_div (hpos i).ne' hN_sum
  simp_rw [moleFraction_def, moleCount_def, hld, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

private lemma exists_log_activityQuotient_inv_from [Fintype ι] (n₀ ν : ι → ℝ) (hn₀ : ∀ i, 0 < n₀ i)
    (hpq : ∃ p q : ι, 0 < ν p ∧ ν q < 0) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ (∀ y : ℝ, ∀ i : ι, 0 < n₀ i + g y * ν i) ∧
      (∀ y : ℝ, Real.log (activityQuotient (moleFraction (fun i ↦ n₀ i + g y * ν i)) ν) = y) ∧
      StrictMonoOn (fun x ↦ Real.log (activityQuotient
        (moleFraction (fun i ↦ n₀ i + x * ν i)) ν)) {x : ℝ | ∀ i, 0 < n₀ i + x * ν i} := by
  let S : Set ℝ := {ξ : ℝ | ∀ i : ι, 0 < n₀ i + ξ * ν i}
  let F : ℝ → ℝ := fun ξ ↦ Real.log (activityQuotient (moleFraction (fun i ↦ n₀ i + ξ * ν i)) ν)
  have hF_mono : StrictMonoOn F S := fun _ ha _ hb hab ↦ by
    have hIcc := (convex_linear_pos_from n₀ ν).ordConnected.out ha hb
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ (∑ i : ι, ν i ^ 2 /
        (n₀ i + x * ν i)) - (∑ i : ι, ν i) ^ 2 / (∑ i : ι, (n₀ i + x * ν i))) hab
      (fun x hx ↦ (hasDerivAt_log_activityQuotient_moleFraction
        (hIcc hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hasDerivAt_log_activityQuotient_moleFraction (hIcc (Ioo_subset_Icc_self hx)))
    have hpos_c := sum_sq_div_sub_sq_sum_div_pos_of_pos_neg (hIcc (Ioo_subset_Icc_self hc)) hpq
    rw [hslope, lt_div_iff₀ (sub_pos.mpr hab)] at hpos_c; linarith
  have hF_surj (y : ℝ) : ∃ ξ ∈ S, F ξ = y := by
    obtain ⟨ξ₁, hξ₁, h1⟩ := exists_neg_log_le_from n₀ ν hn₀ hpq y
    obtain ⟨p, q, hp, hq⟩ := hpq; have : Nonempty ι := ⟨p⟩
    obtain ⟨ξ', hξ', h2⟩ := exists_neg_log_le_from n₀ (-ν) hn₀
      ⟨q, p, by simp [hq], by simp [hp]⟩ (-y)
    have hξ₂ : -ξ' ∈ S := fun i ↦ by simpa [mul_neg] using hξ' i
    have hact : activityQuotient (moleFraction (fun i ↦ n₀ i + ξ' * (-ν) i)) (-ν) =
        (activityQuotient (moleFraction (fun i ↦ n₀ i + (-ξ') * ν i)) ν)⁻¹ := by
      simp only [Pi.neg_apply, mul_neg, neg_mul, activityQuotient_def, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ ↦
        by simpa [neg_mul] using Real.rpow_neg (moleFraction_pos hξ₂ i).le (ν i)
    rw [hact, Real.log_inv] at h2
    have hle : ξ₁ ≤ -ξ' := le_of_not_gt fun hgt ↦ by linarith [hF_mono hξ₂ hξ₁ hgt]
    have hIcc := (convex_linear_pos_from n₀ ν).ordConnected.out hξ₁ hξ₂
    obtain ⟨ξ, hξm, hξe⟩ := intermediate_value_Icc hle
      (fun x hx ↦ (hasDerivAt_log_activityQuotient_moleFraction
        (hIcc hx)).continuousAt.continuousWithinAt) ⟨h1, by linarith⟩
    exact ⟨ξ, hIcc hξm, hξe⟩
  let g : ℝ → ℝ := fun y ↦ Classical.choose (hF_surj y)
  have hg_mem (y) : g y ∈ S := (Classical.choose_spec (hF_surj y)).1
  have hg_inv (y) : F (g y) = y := (Classical.choose_spec (hF_surj y)).2
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_linear_pos_from n₀ ν) (g y₀)
        (hg_mem y₀)
      let η := min (ε / 2) (r / 2); have hη : 0 < η := lt_min (by linarith) (by linarith)
      have hmem (s) (hs : |s| ≤ η) : g y₀ + s ∈ S := hr_sub <| by
        simpa [Real.dist_eq] using hs.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      have hl := hmem (-η) (by simp [abs_of_pos hη]); have hr := hmem η (by simp [abs_of_pos hη])
      refine ⟨min (y₀ - F (g y₀ + -η)) (F (g y₀ + η) - y₀),
        lt_min (sub_pos.mpr <| (hF_mono hl (hg_mem y₀) (by linarith)).trans_eq (hg_inv y₀))
          (sub_pos.mpr <| (hg_inv y₀).symm.trans_lt (hF_mono (hg_mem y₀) hr (by linarith))),
        fun {y} hy ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hy ⊢; have h1 := (hF_mono.lt_iff_lt hl (hg_mem y)).mp (by
        rw [hg_inv]; linarith [hy.1, min_le_left (y₀ - F (g y₀ + -η)) (F (g y₀ + η) - y₀)])
      have h2 := (hF_mono.lt_iff_lt (hg_mem y) hr).mp (by
        rw [hg_inv]; linarith [hy.2, min_le_right (y₀ - F (g y₀ + -η)) (F (g y₀ + η) - y₀)])
      exact ⟨by linarith [min_le_left (ε / 2) (r / 2)], by linarith [min_le_left (ε / 2) (r / 2)]⟩
  exact ⟨g, fun y ↦ ((hasDerivAt_log_activityQuotient_moleFraction
    (hg_mem y)).of_local_left_inverse hg_cont.continuousAt
    (sum_sq_div_sub_sq_sum_div_pos_of_pos_neg (hg_mem y) hpq).ne'
    (Eventually.of_forall hg_inv)).differentiableAt, hg_mem, hg_inv, hF_mono⟩

/-- Existence of a feasible path connecting `(T₀, P₀)` and `(T₁, P₁)` starting inside
`Ker(compatMatrix f)` with `(γ 0).2.2 = f` whenever `Q(T₀, P₀) = ∏ f_i^{ν_i}` and `ν` mixes
signs (`main.tex:3527–3533`). -/
theorem exists_feasiblePath_between_states_from_ker [Fintype ι] [DecidableEq ι] {ν f : ι → ℝ}
    (hpq : ∃ p q : ι, 0 < ν p ∧ ν q < 0) (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i : ι, f i = 1)
    {T₀ P₀ T₁ P₁ : ℝ} (hT₀ : 0 < T₀) (hP₀ : 0 < P₀) (hT₁ : 0 < T₁) (hP₁ : 0 < P₁)
    {Q : ℝ → ℝ → ℝ} (hQ_f : Q T₀ P₀ = activityQuotient f ν)
    (hQ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Q ((1 - t) * T₀ + t * T₁) ((1 - t) * P₀ + t * P₁))
    (hQ_diff : DifferentiableOn ℝ (fun t ↦ Q ((1 - t) * T₀ + t * T₁) ((1 - t) * P₀ + t * P₁))
      (Icc 0 1)) :
    ∃ γ : ℝ → ℝ × ℝ × (ι → ℝ),
      IsFeasiblePath ν Q γ ∧ (γ 0).1 = T₀ ∧ (γ 0).2.1 = P₀ ∧ (γ 1).1 = T₁ ∧ (γ 1).2.1 = P₁ ∧
        (γ 0).2.2 = f ∧ compatMatrix f *ᵥ (γ 0).2.2 = 0 := by
  let δ : ℝ → ℝ × ℝ := fun t ↦ ((1 - t) * T₀ + t * T₁, (1 - t) * P₀ + t * P₁)
  have hpos_seg : ∀ a b t : ℝ, 0 < a → 0 < b → t ∈ Icc (0 : ℝ) 1 → 0 < (1 - t) * a + t * b :=
    fun a b t ha hb ht ↦ ht.1.eq_or_lt.elim (fun h ↦ by simpa [← h] using ha) fun ht0 ↦
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos ht0 hb)
  have hδ_diff : DifferentiableOn ℝ δ (Icc 0 1) := fun t _ ↦
    ((((differentiableWithinAt_const 1).sub differentiableWithinAt_id).mul_const T₀).add
      (differentiableWithinAt_id.mul_const T₁)).prodMk
      ((((differentiableWithinAt_const 1).sub differentiableWithinAt_id).mul_const P₀).add
        (differentiableWithinAt_id.mul_const P₁))
  obtain ⟨g, hg_diff, hg_pos, hg_inv, hF_mono⟩ :=
    exists_log_activityQuotient_inv_from f ν hf_pos hpq
  let ξ : ℝ → ℝ := fun t ↦ g (Real.log (Q (δ t).1 (δ t).2))
  have hξ_diff : DifferentiableOn ℝ ξ (Icc 0 1) := fun t ht ↦
    (hg_diff _).comp_differentiableWithinAt t ((hQ_diff t ht).log (hQ_pos t ht).ne')
  let γ : ℝ → ℝ × ℝ × (ι → ℝ) := fun t ↦ ((δ t).1, (δ t).2, fun i ↦ f i + ξ t * ν i)
  have hfeas : IsFeasiblePath ν Q γ := (isFeasiblePath_def _ _ _).mpr
    ⟨fun t ht ↦ (hδ_diff t ht).fst.prodMk ((hδ_diff t ht).snd.prodMk
      (differentiableWithinAt_pi.mpr fun i ↦ (differentiableWithinAt_const (f i)).add
        ((hξ_diff t ht).mul_const (ν i)))),
     fun t ht ↦ ⟨hpos_seg T₀ T₁ t hT₀ hT₁ ht, hpos_seg P₀ P₁ t hP₀ hP₁ ht, hg_pos _⟩,
     fun t ht ↦ ⟨derivWithin ξ (Icc 0 1) t, fun i ↦ ((hasDerivWithinAt_const t (Icc 0 1)
      (f i)).add ((hξ_diff t ht).hasDerivWithinAt.mul_const (ν i))).congr_deriv (by ring)
      |>.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)⟩,
     fun t ht ↦ have : Nonempty ι := ⟨hpq.choose⟩; by
       have hexp := congrArg Real.exp (hg_inv (Real.log (Q (δ t).1 (δ t).2)))
       rw [Real.exp_log (activityQuotient_pos (moleFraction_pos (hg_pos _)) ν),
         Real.exp_log (hQ_pos t ht)] at hexp
       exact hexp.symm⟩
  have : Nonempty ι := ⟨hpq.choose⟩
  have hmf : moleFraction f = f := funext fun i ↦ by rw [moleFraction_def, moleCount_def, hf_sum,
    div_one]
  have hξ0 : ξ 0 = 0 := hF_mono.injOn (hg_pos _) (fun i ↦ by simpa using hf_pos i) <| by
    have hδ0 : δ 0 = (T₀, P₀) := by simp [δ]
    rw [hδ0, hg_inv, hQ_f]; simp only [zero_mul, add_zero, hmf]
  have hγ0_mol : (γ 0).2.2 = f := funext fun i ↦ by simp [γ, hξ0]
  have hker : compatMatrix f *ᵥ (γ 0).2.2 = 0 := by
    rw [hγ0_mol]; exact (compatMatrix_mulVec_eq_zero_iff (moleCount_pos hf_pos)).mpr
      fun i ↦ by rw [hmf]
  exact ⟨γ, hfeas, by simp [γ, δ], by simp [γ, δ], by simp [γ, δ], by simp [γ, δ], hγ0_mol, hker⟩

end LoopAndCompatibility

end Papers.arxiv_2209_12363
