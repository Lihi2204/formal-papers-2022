module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09116.PeriodicH2Pairing

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Galerkin State Spaces, Inner-Product Calculus, and Two-Sided Grönwall Estimates

Calculus, Sobolev embedding, Parseval inner-product identities, two-sided affine Grönwall lemma,
and spectral tail bounds on `trigPolySubmodule N × trigPolySubmodule N` supporting the Galerkin
ODE approximation of `(4.1)` / `(4.3)` (`arXiv:2207.09116v1`).

## Main declarations

- `Papers.arxiv_2207_09116.GalerkinState`: product Fourier polynomial state space.
- `Papers.arxiv_2207_09116.galerkinH2EnergySq`,
  `Papers.arxiv_2207_09116.galerkinL2EnergySq`: exact $H^2$ and $L^2$ Galerkin energies.
- `Papers.arxiv_2207_09116.contDiff_three_of_four`: $C^3$ regularity of `CircleSobolev 4 ℂ`.
- `Papers.arxiv_2207_09116.two_sided_affine_gronwall`: two-sided affine Grönwall inequality
  centered at an arbitrary interior anchor `x₀ ∈ [0, L]`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open Complex CompressibleEuler Filter MeasureTheory Set TauCeti
open scoped ContDiff Real Topology

section GalerkinPreliminaries

/-- Product Galerkin space of real-valued trigonometric polynomials of degree at most `N`. -/
abbrev GalerkinState (N : ℕ) := trigPolySubmodule N × trigPolySubmodule N

/-- Exact squared $H^2(0, P)$ energy on `GalerkinState N`. -/
def galerkinH2EnergySq (P : ℝ) [Fact (0 < P)] {N : ℕ} (v : GalerkinState N) : ℝ :=
  periodicH2EnergySq P (trigPolyToSobolev 2 N v.1) +
    periodicH2EnergySq P (trigPolyToSobolev 2 N v.2)

theorem galerkinH2EnergySq_def (P : ℝ) [Fact (0 < P)] {N : ℕ} (v : GalerkinState N) :
    galerkinH2EnergySq P v =
      periodicH2EnergySq P (trigPolyToSobolev 2 N v.1) +
        periodicH2EnergySq P (trigPolyToSobolev 2 N v.2) := rfl

theorem galerkinH2EnergySq_nonneg (P : ℝ) [Fact (0 < P)] {N : ℕ} (v : GalerkinState N) :
    0 ≤ galerkinH2EnergySq P v :=
  add_nonneg (periodicH2EnergySq_nonneg P _) (periodicH2EnergySq_nonneg P _)

/-- Exact squared $L^2(0, P)$ energy on `GalerkinState N`. -/
def galerkinL2EnergySq (P : ℝ) {N : ℕ} (v : GalerkinState N) : ℝ :=
  P * (‖(v.1 : CircleSobolev 0 ℂ)‖ ^ 2 + ‖(v.2 : CircleSobolev 0 ℂ)‖ ^ 2)

theorem galerkinL2EnergySq_def (P : ℝ) {N : ℕ} (v : GalerkinState N) :
    galerkinL2EnergySq P v =
      P * (‖(v.1 : CircleSobolev 0 ℂ)‖ ^ 2 + ‖(v.2 : CircleSobolev 0 ℂ)‖ ^ 2) := rfl

private lemma isBoundedBilinearMap_realInner :
    IsBoundedBilinearMap ℝ fun p : CircleSobolev 0 ℂ × CircleSobolev 0 ℂ ↦ realInner p.1 p.2 :=
  { add_left := realInner_add_left
    smul_left := realInner_smul_left
    add_right := realInner_add_right
    smul_right := realInner_smul_right
    bound := ⟨1, one_pos, fun a b ↦ by
      rw [Real.norm_eq_abs, one_mul]; exact abs_realInner_le a b⟩ }

/-- Product rule for `realInner` along differentiable curves on an interval `s`. -/
theorem hasDerivWithinAt_realInner {u v : ℝ → CircleSobolev 0 ℂ} {u' v' : CircleSobolev 0 ℂ}
    {s : Set ℝ} {x : ℝ} (hu : HasDerivWithinAt u u' s x) (hv : HasDerivWithinAt v v' s x) :
    HasDerivWithinAt (fun ξ ↦ realInner (u ξ) (v ξ))
      (realInner (u x) v' + realInner u' (v x)) s x := by
  have hprod : HasDerivWithinAt (fun ξ ↦ (u ξ, v ξ)) (u', v') s x :=
    HasDerivWithinAt.prodMk hu hv
  have hf :=
    (isBoundedBilinearMap_realInner.hasFDerivAt (u x, v x)).comp_hasDerivWithinAt x hprod
  refine hf.congr_deriv ?_
  change isBoundedBilinearMap_realInner.deriv (u x, v x) (u', v') = _
  simp only [IsBoundedBilinearMap.deriv_apply]

/-- Derivative of `ξ ↦ ‖L (v ξ)‖ ^ 2` along a continuous linear map `L` on `E`. -/
theorem hasDerivWithinAt_norm_sq_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] CircleSobolev 0 ℂ) {v : ℝ → E} {v' : E} {s : Set ℝ} {x : ℝ}
    (hv : HasDerivWithinAt v v' s x) :
    HasDerivWithinAt (fun ξ ↦ ‖L (v ξ)‖ ^ 2) (2 * realInner (L (v x)) (L v')) s x := by
  have hLv : HasDerivWithinAt (fun ξ ↦ L (v ξ)) (L v') s x :=
    L.hasFDerivAt.comp_hasDerivWithinAt x hv
  have hri := hasDerivWithinAt_realInner hLv hLv
  have heq : (fun ξ ↦ realInner (L (v ξ)) (L (v ξ))) = fun ξ ↦ ‖L (v ξ)‖ ^ 2 :=
    funext fun ξ ↦ realInner_self (L (v ξ))
  rw [heq] at hri
  exact hri.congr_deriv (by rw [realInner_symm (L v') (L (v x))]; ring)

/-- Every `CircleSobolev 4 ℂ` element yields a $C^3$ real function with classical first and second
derivatives matching `CircleSobolev.derivative`. -/
theorem contDiff_three_of_four (P : ℝ) [Fact (0 < P)] (p : CircleSobolev 4 ℂ) :
    ContDiff ℝ 3 (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) p) ∧
      deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) p) =
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3)
          (CircleSobolev.derivative P (s := 3) (by norm_num) p) ∧
      iteratedDeriv 2 (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) p) =
        realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2)
          (CircleSobolev.derivative P (s := 2) (by norm_num)
            (CircleSobolev.derivative P (s := 3) (by norm_num) p)) := by
  have hd1 : deriv (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) p) =
      realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3)
        (CircleSobolev.derivative P (s := 3) (by norm_num) p) := funext fun t ↦
    (hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3)
      (by norm_num : (3 : ℝ) + 1 ≤ 4) p t).deriv
  have hsub := contDiff_two_of_three P (CircleSobolev.derivative P (s := 3) (by norm_num) p)
  have hcd3 : ContDiff ℝ 3 (realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) p) := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 3)
        (by norm_num : (3 : ℝ) + 1 ≤ 4) p t).differentiableAt, by simp, ?_⟩
    rw [hd1]; exact hsub.1
  refine ⟨hcd3, hd1, funext fun t ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact (hasDerivAt_realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 2)
    (by norm_num : (2 : ℝ) + 1 ≤ 3) _ t).deriv

theorem norm_galerkinState_le_of_energy (P : ℝ) [hP : Fact (0 < P)] {N : ℕ}
    (v : GalerkinState N) {B : ℝ} (hE : galerkinH2EnergySq P v ≤ B) :
    ‖v‖ ≤ Real.sqrt (B / P) := by
  have hP0 := hP.out
  have hB : 0 ≤ B := (galerkinH2EnergySq_nonneg P v).trans hE
  have hv1 : (v.1 : CircleSobolev 0 ℂ) = CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
      (trigPolyToSobolev 2 N v.1) := by
    rw [inclusion_trigPolyToSobolev]; rfl
  have hv2 : (v.2 : CircleSobolev 0 ℂ) = CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
      (trigPolyToSobolev 2 N v.2) := by
    rw [inclusion_trigPolyToSobolev]; rfl
  have h1sq : P * ‖v.1‖ ^ 2 ≤ B := by
    change P * ‖(v.1 : CircleSobolev 0 ℂ)‖ ^ 2 ≤ B
    rw [hv1]
    have hle : P * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (trigPolyToSobolev 2 N v.1)‖ ^ 2 ≤ periodicH2EnergySq P (trigPolyToSobolev 2 N v.1) := by
      rw [periodicH2EnergySq_def]
      nlinarith [sq_nonneg ‖CircleSobolev.derivative P (s := 0) (by norm_num)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (trigPolyToSobolev 2 N v.1))‖,
        sq_nonneg ‖CircleSobolev.derivative P (s := 0) (by norm_num)
        (CircleSobolev.derivative P (s := 1) (by norm_num) (trigPolyToSobolev 2 N v.1))‖, hP0]
    exact hle.trans (le_trans (le_add_of_nonneg_right (periodicH2EnergySq_nonneg P _)) hE)
  have h2sq : P * ‖v.2‖ ^ 2 ≤ B := by
    change P * ‖(v.2 : CircleSobolev 0 ℂ)‖ ^ 2 ≤ B
    rw [hv2]
    have hle : P * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
        (trigPolyToSobolev 2 N v.2)‖ ^ 2 ≤ periodicH2EnergySq P (trigPolyToSobolev 2 N v.2) := by
      rw [periodicH2EnergySq_def]
      nlinarith [sq_nonneg ‖CircleSobolev.derivative P (s := 0) (by norm_num)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (trigPolyToSobolev 2 N v.2))‖,
        sq_nonneg ‖CircleSobolev.derivative P (s := 0) (by norm_num)
        (CircleSobolev.derivative P (s := 1) (by norm_num) (trigPolyToSobolev 2 N v.2))‖, hP0]
    exact hle.trans (le_trans (le_add_of_nonneg_left (periodicH2EnergySq_nonneg P _)) hE)
  refine max_le ?_ ?_
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
      (by rw [Real.sq_sqrt (div_nonneg hB hP0.le), le_div_iff₀ hP0]; linarith)
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
      (by rw [Real.sq_sqrt (div_nonneg hB hP0.le), le_div_iff₀ hP0]; linarith)

theorem galerkinDerivH2HasDeriv {P : ℝ} [Fact (0 < P)] {N : ℕ}
    {v : ℝ → GalerkinState N} {v' : GalerkinState N} {s : Set ℝ} {x : ℝ}
    (hv : HasDerivWithinAt v v' s x) :
    HasDerivWithinAt (fun ξ ↦ galerkinH2EnergySq P (v ξ))
      (2 * P *
        ((realInner (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (trigPolyToSobolev 2 N (v x).1))
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (trigPolyToSobolev 2 N v'.1)) +
          realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (trigPolyToSobolev 2 N (v x).1)))
            (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (trigPolyToSobolev 2 N v'.1))) +
          realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.derivative P (s := 1) (by norm_num) (trigPolyToSobolev 2 N (v x).1)))
            (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.derivative P (s := 1) (by norm_num) (trigPolyToSobolev 2 N v'.1)))) +
         (realInner (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
            (trigPolyToSobolev 2 N (v x).2))
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (trigPolyToSobolev 2 N v'.2)) +
          realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (trigPolyToSobolev 2 N (v x).2)))
            (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (trigPolyToSobolev 2 N v'.2))) +
          realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.derivative P (s := 1) (by norm_num) (trigPolyToSobolev 2 N (v x).2)))
            (CircleSobolev.derivative P (s := 0) (by norm_num)
            (CircleSobolev.derivative P (s := 1) (by norm_num) (trigPolyToSobolev 2 N v'.2))))))
      s x := by
  let L0 := ((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)).restrictScalars ℝ).comp
    (trigPolyToSobolev 2 N)
  let L1 := ((CircleSobolev.derivative P (s := 0) (by norm_num)).restrictScalars ℝ).comp
    (((CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)).restrictScalars ℝ).comp
      (trigPolyToSobolev 2 N))
  let L2 := ((CircleSobolev.derivative P (s := 0) (by norm_num)).restrictScalars ℝ).comp
    (((CircleSobolev.derivative P (s := 1) (by norm_num)).restrictScalars ℝ).comp
      (trigPolyToSobolev 2 N))
  have hv1 : HasDerivWithinAt (fun ξ ↦ (v ξ).1) v'.1 s x :=
    (ContinuousLinearMap.fst ℝ (trigPolySubmodule N) (trigPolySubmodule N)).hasFDerivAt
      |>.comp_hasDerivWithinAt x hv
  have hv2 : HasDerivWithinAt (fun ξ ↦ (v ξ).2) v'.2 s x :=
    (ContinuousLinearMap.snd ℝ (trigPolySubmodule N) (trigPolySubmodule N)).hasFDerivAt
      |>.comp_hasDerivWithinAt x hv
  have hd := (((hasDerivWithinAt_norm_sq_clm_comp L0 hv1).add
    (hasDerivWithinAt_norm_sq_clm_comp L1 hv1)).add
    (hasDerivWithinAt_norm_sq_clm_comp L2 hv1)).add
    (((hasDerivWithinAt_norm_sq_clm_comp L0 hv2).add
    (hasDerivWithinAt_norm_sq_clm_comp L1 hv2)).add
    (hasDerivWithinAt_norm_sq_clm_comp L2 hv2)) |>.const_mul P
  refine (hd.congr (fun ξ _ ↦ ?_) ?_).congr_deriv ?_
  · simp only [Pi.add_apply, galerkinH2EnergySq_def, periodicH2EnergySq_def, L0, L1, L2,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    ring
  · simp only [Pi.add_apply, galerkinH2EnergySq_def, periodicH2EnergySq_def, L0, L1, L2,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    ring
  · simp only [L0, L1, L2, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars']; ring

theorem realInner_trigPoly_eq_integral_of_coeff {P : ℝ} [Fact (0 < P)] (N : ℕ)
    (w : CircleSobolev 0 ℂ) (hw : ∀ n : ℤ, (N : ℤ) < |n| → w.coeff n = 0)
    {g₁ g₂ : ℝ → ℝ} (hg₁_c : Continuous g₁) (hg₂_c : Continuous g₂)
    (hg₁_p : Function.Periodic g₁ P) (hg₂_p : Function.Periodic g₂ P)
    (r : CircleSobolev 0 ℂ)
    (hw_eq : w = CircleSobolev.ofContinuousMap P (periodicRealToCircleC hg₁_c hg₁_p))
    (hr_eq : r = projN 0 N (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hg₂_c hg₂_p))) :
    P * realInner w r = ∫ t in (0 : ℝ)..P, g₁ t * g₂ t := by
  have hri : realInner w r = realInner
      (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hg₁_c hg₁_p))
      (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hg₂_c hg₂_p)) := by
    rw [hr_eq, realInner_symm]
    change (inner ℂ (projN 0 N (CircleSobolev.ofContinuousMap P
        (periodicRealToCircleC hg₂_c hg₂_p))) w).re = _
    rw [inner_projN_eq_self N _ w hw]
    change realInner (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hg₂_c hg₂_p)) w = _
    rw [realInner_symm, hw_eq]
  rw [hri, ← circleIntegral_eq_mul_realInner P 0 hg₁_c hg₂_c hg₁_p hg₂_p, zero_add]

theorem ofContinuousMap_periodicReal_eq_inclusion {P : ℝ} [Fact (0 < P)] {s : ℝ}
    (hs : 1 / 2 < s) {a : CircleSobolev s ℂ} (ha : IsRealValued a)
    {f : ℝ → ℝ} (hf_c : Continuous f) (hf_p : Function.Periodic f P)
    (hf_eq : realToContinuousMap P hs a = f) :
    CircleSobolev.ofContinuousMap P (periodicRealToCircleC hf_c hf_p) =
      CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) a := by
  have hC : periodicRealToCircleC hf_c hf_p = CircleSobolev.toContinuousMap P hs a := by
    ext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [periodicRealToCircleC_coe, toContinuousMap_eq_ofReal_realToContinuousMap P hs ha t,
      hf_eq]
  rw [hC, CircleSobolev.ofContinuousMap_toContinuousMap P hs a]

theorem trigPoly_coe_eq_ofContinuousMap {P : ℝ} [Fact (0 < P)] {N : ℕ}
    (u : trigPolySubmodule N) :
    (u : CircleSobolev 0 ℂ) = CircleSobolev.ofContinuousMap P
      (periodicRealToCircleC (contDiff_three_of_four P (trigPolyToSobolev 4 N u)).1.continuous
        (realToContinuousMap_periodic P _ _)) := by
  let u4 := trigPolyToSobolev 4 N u
  rw [ofContinuousMap_periodicReal_eq_inclusion (by norm_num)
    (isRealValued_trigPolyToSobolev 4 N u) (contDiff_three_of_four P u4).1.continuous
    (realToContinuousMap_periodic P _ u4) rfl]
  exact CircleSobolev.ext (funext fun n ↦ by simp)

theorem realInner_trigPoly_derivative_eq_integral {P : ℝ} [Fact (0 < P)] {N : ℕ}
    (u : trigPolySubmodule N) {R : ℝ → ℝ} (hR_cd : ContDiff ℝ 2 R) (hR_per : Function.Periodic R P)
    (r : trigPolySubmodule N)
    (hr : (r : CircleSobolev 0 ℂ) = projN 0 N
      (CircleSobolev.ofContinuousMap P (periodicRealToCircleC hR_cd.continuous hR_per))) :
    let f := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) (trigPolyToSobolev 4 N u)
    P * (realInner (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (trigPolyToSobolev 2 N u))
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (trigPolyToSobolev 2 N r)) +
        realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (trigPolyToSobolev 2 N u)))
          (CircleSobolev.derivative P (s := 0) (by norm_num)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (trigPolyToSobolev 2 N r))) +
        realInner (CircleSobolev.derivative P (s := 0) (by norm_num)
          (CircleSobolev.derivative P (s := 1) (by norm_num) (trigPolyToSobolev 2 N u)))
          (CircleSobolev.derivative P (s := 0) (by norm_num)
          (CircleSobolev.derivative P (s := 1) (by norm_num) (trigPolyToSobolev 2 N r)))) =
      ∫ t in (0 : ℝ)..P, (f t * R t + deriv f t * deriv R t +
        iteratedDeriv 2 f t * iteratedDeriv 2 R t) := by
  dsimp only
  let u4 := trigPolyToSobolev 4 N u
  let f := realToContinuousMap P (by norm_num : (1 : ℝ) / 2 < 4) u4
  obtain ⟨hf_cd, hdf1, hdf2⟩ := contDiff_three_of_four P u4
  have hf_per : Function.Periodic f P := realToContinuousMap_periodic P _ u4
  have hf2_eq : iteratedDeriv 2 f = deriv (deriv f) := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hf2_per : Function.Periodic (iteratedDeriv 2 f) P := by
    rw [hf2_eq]; exact hf_per.deriv.deriv
  have hR1_cd : ContDiff ℝ 1 (deriv R) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) R from hR_cd)).2.2
  have hR2_c : Continuous (iteratedDeriv 2 R) := hR_cd.continuous_iteratedDeriv 2 le_rfl
  have hR2_eq : iteratedDeriv 2 R = deriv (deriv R) := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hR2_per : Function.Periodic (iteratedDeriv 2 R) P := by
    rw [hR2_eq]; exact hR_per.deriv.deriv
  let F0 := periodicRealToCircleC hR_cd.continuous hR_per
  let F1 := periodicRealToCircleC (hR_cd.continuous_deriv one_le_two) hR_per.deriv
  let F2 := periodicRealToCircleC hR2_c hR2_per
  have hF01 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F0 (y : AddCircle P)) (F1 (x : AddCircle P)) x :=
    fun x ↦ by
      simpa [F0, F1, Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          (hR_cd.differentiable (by norm_num) x).hasDerivAt
  have hF12 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F1 (y : AddCircle P)) (F2 (x : AddCircle P)) x :=
    fun x ↦ by
      simpa [F1, F2, hR2_eq, Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          (hR1_cd.differentiable one_ne_zero x).hasDerivAt
  obtain ⟨R1_s, hR1_C, hR1_d⟩ :=
    CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq P F0 F1 hF01
  obtain ⟨R2_s, hR2_C, hR2_d⟩ :=
    CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq P F1 F2 hF12
  have hcF1 : ∀ n : ℤ, (CircleSobolev.ofContinuousMap P F1).coeff n =
      (2 * π * Complex.I * n / P : ℂ) • (CircleSobolev.ofContinuousMap P F0).coeff n := fun n ↦ by
    have h0 : (CircleSobolev.ofContinuousMap P F0).coeff n = R1_s.coeff n := by
      rw [← hR1_C, CircleSobolev.ofContinuousMap_toContinuousMap, CircleSobolev.coeff_inclusion]
    rw [← hR1_d, CircleSobolev.coeff_derivative, h0]
  have hcF2 : ∀ n : ℤ, (CircleSobolev.ofContinuousMap P F2).coeff n =
      (2 * π * Complex.I * n / P : ℂ) • (CircleSobolev.ofContinuousMap P F1).coeff n := fun n ↦ by
    have h0 : (CircleSobolev.ofContinuousMap P F1).coeff n = R2_s.coeff n := by
      rw [← hR2_C, CircleSobolev.ofContinuousMap_toContinuousMap, CircleSobolev.coeff_inclusion]
    rw [← hR2_d, CircleSobolev.coeff_derivative, h0]
  let u1' := CircleSobolev.derivative P (s := 3) (by norm_num) u4
  let u2'' := CircleSobolev.derivative P (s := 2) (by norm_num) u1'
  have hu4_r : IsRealValued u4 := isRealValued_trigPolyToSobolev 4 N u
  have hu1'_r : IsRealValued u1' := isRealValued_derivative P (by norm_num) hu4_r
  have hu2''_r : IsRealValued u2'' := isRealValued_derivative P (by norm_num) hu1'_r
  have hr_c : ∀ n : ℤ, (r : CircleSobolev 0 ℂ).coeff n =
      (projN 0 N (CircleSobolev.ofContinuousMap P F0)).coeff n := fun n ↦ congrArg (·.coeff n) hr
  have hI0 := realInner_trigPoly_eq_integral_of_coeff N
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (trigPolyToSobolev 2 N u))
    (fun n hn ↦ by simp [u.2.2 n hn]) hf_cd.continuous hR_cd.continuous hf_per hR_per
    (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (trigPolyToSobolev 2 N r))
    (by
      rw [ofContinuousMap_periodicReal_eq_inclusion (by norm_num) hu4_r hf_cd.continuous hf_per rfl]
      exact CircleSobolev.ext (funext fun n ↦ by simp [u4]))
    (CircleSobolev.ext (funext fun n ↦ by simpa using hr_c n))
  have hI1 := realInner_trigPoly_eq_integral_of_coeff N
    (CircleSobolev.derivative P (s := 0) (by norm_num)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (trigPolyToSobolev 2 N u)))
    (fun n hn ↦ by simp [u.2.2 n hn]) (hf_cd.continuous_deriv (by norm_num))
    (hR_cd.continuous_deriv one_le_two) hf_per.deriv hR_per.deriv
    (CircleSobolev.derivative P (s := 0) (by norm_num)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (trigPolyToSobolev 2 N r)))
    (by
      rw [ofContinuousMap_periodicReal_eq_inclusion (by norm_num) hu1'_r
        (hf_cd.continuous_deriv (by norm_num)) hf_per.deriv hdf1.symm]
      exact CircleSobolev.ext (funext fun n ↦ by simp [u1', u4]))
    (CircleSobolev.ext (funext fun n ↦ by
      simp only [CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion,
        coeff_trigPolyToSobolev, coeff_projN]
      rw [hr_c n, coeff_projN, hcF1 n]
      split_ifs <;> simp))
  have hI2 := realInner_trigPoly_eq_integral_of_coeff N
    (CircleSobolev.derivative P (s := 0) (by norm_num)
      (CircleSobolev.derivative P (s := 1) (by norm_num) (trigPolyToSobolev 2 N u)))
    (fun n hn ↦ by simp [u.2.2 n hn]) (hf_cd.continuous_iteratedDeriv 2 (by norm_num)) hR2_c
    hf2_per hR2_per
    (CircleSobolev.derivative P (s := 0) (by norm_num)
      (CircleSobolev.derivative P (s := 1) (by norm_num) (trigPolyToSobolev 2 N r)))
    (by
      rw [ofContinuousMap_periodicReal_eq_inclusion (by norm_num) hu2''_r
        (hf_cd.continuous_iteratedDeriv 2 (by norm_num)) hf2_per hdf2.symm]
      exact CircleSobolev.ext (funext fun n ↦ by simp [u2'', u1', u4]))
    (CircleSobolev.ext (funext fun n ↦ by
      simp only [CircleSobolev.coeff_derivative, coeff_trigPolyToSobolev, coeff_projN]
      rw [hr_c n, coeff_projN, hcF2 n, hcF1 n]
      split_ifs <;> simp))
  have hic0 : IntervalIntegrable (fun t ↦ f t * R t) volume 0 P :=
    (hf_cd.continuous.mul hR_cd.continuous).intervalIntegrable 0 P
  have hic1 : IntervalIntegrable (fun t ↦ deriv f t * deriv R t) volume 0 P :=
    ((hf_cd.continuous_deriv (by norm_num)).mul
      (hR_cd.continuous_deriv one_le_two)).intervalIntegrable 0 P
  have hic2 : IntervalIntegrable (fun t ↦ iteratedDeriv 2 f t * iteratedDeriv 2 R t) volume 0 P :=
    ((hf_cd.continuous_iteratedDeriv 2 (by norm_num)).mul hR2_c).intervalIntegrable 0 P
  rw [mul_add, mul_add, hI0, hI1, hI2, ← intervalIntegral.integral_add hic0 hic1,
    ← intervalIntegral.integral_add (hic0.add hic1) hic2]

theorem periodicH1EnergySq_of_contDiff {P : ℝ} [hP : Fact (0 < P)] {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f P) :
    ∃ a : CircleSobolev 1 ℂ, IsRealValued a ∧
      (∀ t : ℝ, realToContinuousMap P (by norm_num) a t = f t) ∧
      periodicH1EnergySq P a = ∫ t in (0 : ℝ)..P, (f t ^ 2 + deriv f t ^ 2) := by
  have hP0 := hP.out
  obtain ⟨t0, -, ht0⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP0.le)
    hf.continuous.norm.continuousOn
  obtain ⟨t1, -, ht1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hP0.le)
    (hf.continuous_deriv le_rfl).norm.continuousOn
  have hb_per : ∀ {g : ℝ → ℝ} (hg : Function.Periodic g P) {m : ℝ}
      (hm : ∀ τ ∈ Icc 0 P, |g τ| ≤ m) (t : ℝ), |g t| ≤ m := fun {g} hg {m} hm t ↦ by
    let k : ℤ := Int.floor (t / P); let r : ℝ := t - (k : ℝ) * P
    have hr : r ∈ Icc 0 P := ⟨by linarith [(le_div_iff₀ hP0).mp (Int.floor_le (t / P))],
      by linarith [(div_lt_iff₀ hP0).mp (Int.lt_floor_add_one (t / P))]⟩
    have heq : t = r + k • P := by simp [r, zsmul_eq_mul]
    rw [heq, hg.zsmul k r]; exact hm r hr
  obtain ⟨a, ha_real, ha_C, ha_eq, ha_d, -⟩ := circleSobolevOne_of_contDiff P hf hper
    (abs_nonneg (f t0)) (abs_nonneg (deriv f t1))
    (hb_per hper fun τ hτ ↦ isMaxOn_iff.mp ht0 τ hτ)
    (hb_per hper.deriv fun τ hτ ↦ isMaxOn_iff.mp ht1 τ hτ)
  refine ⟨a, ha_real, ha_eq, ?_⟩
  have h0 : P * ‖CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) a‖ ^ 2 =
      ∫ t in (0 : ℝ)..P, f t ^ 2 := by
    rw [← CircleSobolev.ofContinuousMap_toContinuousMap P (by norm_num) a, ha_C, ← realInner_self,
      ← circleIntegral_eq_mul_realInner P 0 hf.continuous hf.continuous hper hper, zero_add]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have h1 : P * ‖CircleSobolev.derivative P (s := 0) (by norm_num) a‖ ^ 2 =
      ∫ t in (0 : ℝ)..P, deriv f t ^ 2 := by
    rw [ha_d, ← realInner_self, ← circleIntegral_eq_mul_realInner P 0
      (hf.continuous_deriv le_rfl) (hf.continuous_deriv le_rfl) hper.deriv hper.deriv, zero_add]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [periodicH1EnergySq_def, mul_add, h0, h1]
  exact (intervalIntegral.integral_add ((hf.continuous.pow 2).intervalIntegrable 0 P)
    (((hf.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 P)).symm

/-- Two-sided affine Grönwall inequality centered at `x₀ ∈ [0, L]`. -/
theorem two_sided_affine_gronwall {E E' : ℝ → ℝ} {L x₀ K ε : ℝ}
    (hx₀ : x₀ ∈ Icc 0 L) (hK : 0 < K) (hε : 0 ≤ ε)
    (hderiv : ∀ x ∈ Icc 0 L, HasDerivWithinAt E (E' x) (Icc 0 L) x)
    (hbd : ∀ x ∈ Icc 0 L, |E' x| ≤ K * E x + ε) :
    ∀ x ∈ Icc 0 L, E x ≤ (E x₀ + ε / K) * Real.exp (K * |x - x₀|) := by
  let W : ℝ → ℝ := fun x ↦ E x + ε / K
  have hW_deriv : ∀ x ∈ Icc 0 L, HasDerivWithinAt W (E' x) (Icc 0 L) x := fun x hx ↦
    (((hderiv x hx).add (hasDerivWithinAt_const x (Icc 0 L) (ε / K))).congr
      (fun _ _ ↦ rfl) rfl).congr_deriv (add_zero _)
  have hW_bd : ∀ x ∈ Icc 0 L, |E' x| ≤ K * W x := fun x hx ↦ by
    calc |E' x| ≤ K * E x + ε := hbd x hx
      _ = K * W x := by dsimp only [W]; field_simp [hK.ne']
  have hright : ∀ x ∈ Icc x₀ L, W x ≤ W x₀ * Real.exp (K * (x - x₀)) := by
    let g : ℝ → ℝ := fun x ↦ W x * Real.exp (-K * x)
    have hg : ∀ x ∈ Icc x₀ L,
        HasDerivWithinAt g ((E' x - K * W x) * Real.exp (-K * x)) (Icc x₀ L) x := fun x hx ↦ by
      have hx' : x ∈ Icc 0 L := ⟨hx₀.1.trans hx.1, hx.2⟩
      have hexp : HasDerivAt (fun y ↦ Real.exp (-K * y)) (-K * Real.exp (-K * x)) x :=
        (((hasDerivAt_id x).const_mul (-K)).exp).congr_deriv (by simp; ring)
      exact (((hW_deriv x hx').mono (Icc_subset_Icc_left hx₀.1)).mul
        hexp.hasDerivWithinAt).congr_deriv (by ring)
    have hanti : AntitoneOn g (Icc x₀ L) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x₀ L)
      (fun x hx ↦ (hg x hx).continuousWithinAt)
      (fun x hx ↦ (hg x (interior_subset hx)).mono interior_subset)
      (fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((le_abs_self _).trans (hW_bd x ⟨hx₀.1.trans (interior_subset hx).1,
          (interior_subset hx).2⟩)))
        (Real.exp_pos _).le)
    intro x hx
    have hga : W x * Real.exp (-K * x) ≤ W x₀ * Real.exp (-K * x₀) :=
      hanti ⟨le_rfl, hx₀.2⟩ hx hx.1
    have hmul := mul_le_mul_of_nonneg_right hga (Real.exp_pos (K * x)).le
    calc W x = (W x * Real.exp (-K * x)) * Real.exp (K * x) := by
          rw [mul_assoc, ← Real.exp_add, show -K * x + K * x = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (W x₀ * Real.exp (-K * x₀)) * Real.exp (K * x) := hmul
      _ = W x₀ * Real.exp (K * (x - x₀)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hleft : ∀ x ∈ Icc 0 x₀, W x ≤ W x₀ * Real.exp (K * (x₀ - x)) := by
    let g : ℝ → ℝ := fun x ↦ W x * Real.exp (K * x)
    have hg : ∀ x ∈ Icc 0 x₀,
        HasDerivWithinAt g ((E' x + K * W x) * Real.exp (K * x)) (Icc 0 x₀) x := fun x hx ↦ by
      have hx' : x ∈ Icc 0 L := ⟨hx.1, hx.2.trans hx₀.2⟩
      have hexp : HasDerivAt (fun y ↦ Real.exp (K * y)) (K * Real.exp (K * x)) x :=
        (((hasDerivAt_id x).const_mul K).exp).congr_deriv (by simp; ring)
      exact (((hW_deriv x hx').mono (Icc_subset_Icc_right hx₀.2)).mul
        hexp.hasDerivWithinAt).congr_deriv (by ring)
    have hmono : MonotoneOn g (Icc 0 x₀) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x₀)
      (fun x hx ↦ (hg x hx).continuousWithinAt)
      (fun x hx ↦ (hg x (interior_subset hx)).mono interior_subset)
      (fun x hx ↦ mul_nonneg
        (by linarith [neg_abs_le (E' x), hW_bd x ⟨(interior_subset hx).1,
          (interior_subset hx).2.trans hx₀.2⟩])
        (Real.exp_pos _).le)
    intro x hx
    have hga : W x * Real.exp (K * x) ≤ W x₀ * Real.exp (K * x₀) :=
      hmono hx ⟨hx₀.1, le_rfl⟩ hx.2
    have hmul := mul_le_mul_of_nonneg_right hga (Real.exp_pos (-K * x)).le
    calc W x = (W x * Real.exp (K * x)) * Real.exp (-K * x) := by
          rw [mul_assoc, ← Real.exp_add, show K * x + -K * x = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (W x₀ * Real.exp (K * x₀)) * Real.exp (-K * x) := hmul
      _ = W x₀ * Real.exp (K * (x₀ - x)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  intro x hx
  have hW_nn : E x ≤ W x := le_add_of_nonneg_right (div_nonneg hε hK.le)
  rcases le_total x₀ x with hge | hle
  · refine hW_nn.trans ((hright x ⟨hge, hx.2⟩).trans_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  · refine hW_nn.trans ((hleft x ⟨hx.1, hle⟩).trans_eq ?_)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]

theorem norm_projN_sub_projN_le {r s : ℝ} (hrs : r ≤ s) {N M : ℕ} (hNM : N ≤ M)
    (a : CircleSobolev s ℂ) :
    ‖projN r M (CircleSobolev.inclusion hrs a) - projN r N (CircleSobolev.inclusion hrs a)‖ ≤
      (1 + (N : ℝ)) ^ (r - s) * ‖a‖ := by
  have hle : ‖projN r M (CircleSobolev.inclusion hrs a) -
      projN r N (CircleSobolev.inclusion hrs a)‖ ≤
      ‖CircleSobolev.inclusion hrs (a - projN s N a)‖ := by
    refine (CircleSobolev.norm_le_of_forall_le (C := 1) fun n ↦ ?_).trans_eq (one_mul _)
    simp only [one_mul, CircleSobolev.coeff_sub, Pi.sub_apply, coeff_projN,
      CircleSobolev.coeff_inclusion]
    by_cases hn : |n| ≤ (N : ℤ)
    · have hm : |n| ≤ (M : ℤ) := hn.trans (by exact_mod_cast hNM)
      simp [hn, hm]
    · by_cases hm : |n| ≤ (M : ℤ)
      · simp [hn, hm]
      · simp only [hn, hm, ↓reduceIte, sub_self, norm_zero, mul_zero]
        exact mul_nonneg (CircleSobolev.weight_nonneg r n) (norm_nonneg _)
  exact hle.trans (norm_inclusion_sub_projN_le hrs N a)

end GalerkinPreliminaries

end Papers.arxiv_2207_09116

end
