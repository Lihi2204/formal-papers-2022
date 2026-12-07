module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Anil Alan,
   Adam K. Kiss, Aaron D. Ames, and Gábor Orosz, "Input-to-State Safety with Input Delay in
   Longitudinal Vehicle Control", arXiv:2205.14567 (v2), https://arxiv.org/abs/2205.14567.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2205_14567.DelayFreeSafety
public import Papers.arxiv_2205_14567.DelaySafety
public import Papers.arxiv_2205_14567.Preliminaries

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Longitudinal Control of a Connected Automated Truck (CAT)

Formalization of Section 2, Problem 1, and Section 3.3 of `arXiv:2205.14567v2` (*Input-to-State
Safety with Input Delay in Longitudinal Vehicle Control*):

1. **Connected Automated Truck (CAT) Model and Barrier Function (`truckDrift`,
   `truckInputMatrix`, `truckBarrier`)**:
   three-state longitudinal car-following dynamics $x = [D, v, v_{\rm L}]^\top \in \mathbb{R}^3$,
   scalar acceleration command $u \in \mathbb{R}^1$, headway barrier
   $h(x) = D - D_{\rm sf} - T v$, exact Lie derivatives $L_f h = v_{\rm L} - v$ and
   $L_g h = -T$, and verification of both `IsCBFWith` and `IsDelayCBFWith` for $T > 0$.
2. **Nominal Car-Following Controller and Delay-Free / Predictor-Feedback Safety
   (`speedPolicy`, `rangePolicy`, `truckNominalCtrl`, `barrierDeriv_truckNominalCtrl_ge`,
   `safety_truck_delayFree`, `safety_truck_delay`)**:
   proof that $D_{\rm st} \ge D_{\rm sf}$ and $B = \kappa = 1/T$ enforce
   $\dot{h}(t, x, k_{\rm n}(x)) \ge -A h(x)$ on all of $\mathbb{R}^3$, yielding forward
   invariance of the safe distance set with and without input delay.

## Main declarations

- `Papers.arxiv_2205_14567.mkState3`, `Papers.arxiv_2205_14567.mkState4`,
  `Papers.arxiv_2205_14567.mkInput1`.
- `Papers.arxiv_2205_14567.truckDrift`, `Papers.arxiv_2205_14567.truckInputMatrix`,
  `Papers.arxiv_2205_14567.truckBarrier`, `Papers.arxiv_2205_14567.isCBFWith_truck`,
  `Papers.arxiv_2205_14567.isDelayCBFWith_truck`.
- `Papers.arxiv_2205_14567.speedPolicy`, `Papers.arxiv_2205_14567.rangePolicy`,
  `Papers.arxiv_2205_14567.truckNominalCtrl`,
  `Papers.arxiv_2205_14567.barrierDeriv_truckNominalCtrl_ge`,
  `Papers.arxiv_2205_14567.safety_truck_delayFree`,
  `Papers.arxiv_2205_14567.safety_truck_delay`.

## Source correspondence

- `tds2022.tex`:
  Section 2 (Eqs. `(1)–(4)`, Problem 1) and Section 3.3 (Eqs. `(17)–(19)`).

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_14567

/-! ## 1. Connected Automated Truck (CAT) Dynamics and Barrier Function -/

section TruckModel

/-- Helper constructor for a 3-dimensional state vector `[a, b, c]^\top : State 3`. -/
@[expose] def mkState3 (a b c : ℝ) : State 3 :=
  WithLp.toLp 2 ![a, b, c]

/-- Helper constructor for a 4-dimensional state vector `[a, b, c, d]^\top : State 4`. -/
@[expose] def mkState4 (a b c d : ℝ) : State 4 :=
  WithLp.toLp 2 ![a, b, c, d]

/-- Helper constructor for a 1-dimensional input vector `[a]^\top : Input 1`. -/
@[expose] def mkInput1 (a : ℝ) : Input 1 :=
  WithLp.toLp 2 ![a]

@[simp] theorem mkState3_zero (a b c : ℝ) : mkState3 a b c 0 = a := rfl
@[simp] theorem mkState3_one (a b c : ℝ) : mkState3 a b c 1 = b := rfl
@[simp] theorem mkState3_two (a b c : ℝ) : mkState3 a b c 2 = c := rfl
@[simp] theorem mkState4_zero (a b c d : ℝ) : mkState4 a b c d 0 = a := rfl
@[simp] theorem mkState4_one (a b c d : ℝ) : mkState4 a b c d 1 = b := rfl
@[simp] theorem mkState4_two (a b c d : ℝ) : mkState4 a b c d 2 = c := rfl
@[simp] theorem mkState4_three (a b c d : ℝ) : mkState4 a b c d 3 = d := rfl
@[simp] theorem mkInput1_zero (a : ℝ) : mkInput1 a 0 = a := rfl

private lemma state3_ext {x y : State 3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by ext i; fin_cases i <;> assumption

private lemma state4_ext {x y : State 4} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) : x = y := by ext i; fin_cases i <;> assumption

private lemma input1_ext {u v : Input 1} (h0 : u 0 = v 0) : u = v := by
  ext i; fin_cases i; exact h0

private lemma abs_apply_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma mkState3_decomp (a b c : ℝ) :
    mkState3 a b c = a • mkState3 1 0 0 + b • mkState3 0 1 0 + c • mkState3 0 0 1 := by
  apply state3_ext <;> simp [mkState3]

private lemma continuous_mkState3 {α : Type*} [TopologicalSpace α]
    {f0 f1 f2 : α → ℝ} (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) :
    Continuous (fun a ↦ mkState3 (f0 a) (f1 a) (f2 a)) := by
  have heq : (fun a ↦ mkState3 (f0 a) (f1 a) (f2 a)) =
      fun a ↦ f0 a • mkState3 1 0 0 + f1 a • mkState3 0 1 0 + f2 a • mkState3 0 0 1 :=
    funext fun a ↦ mkState3_decomp (f0 a) (f1 a) (f2 a)
  rw [heq]
  exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add (h2.smul continuous_const)

private noncomputable def truckInputCLM : Input 1 →L[ℝ] State 3 where
  toLinearMap :=
    { toFun := fun u ↦ mkState3 0 (u 0) 0
      map_add' := fun _ _ ↦ by apply state3_ext <;> simp
      map_smul' := fun _ _ ↦ by apply state3_ext <;> simp }
  cont :=
    continuous_mkState3 continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const

/-- Longitudinal CAT drift vector field
$f(t, [D, v, v_{\rm L}]^\top) = [v_{\rm L} - v, 0, a_{\rm L}(t)]^\top$. -/
def truckDrift (aL : ℝ → ℝ) (t : ℝ) (x : State 3) : State 3 :=
  mkState3 (x 2 - x 1) 0 (aL t)

theorem truckDrift_def (aL : ℝ → ℝ) (t : ℝ) (x : State 3) :
    truckDrift aL t x = mkState3 (x 2 - x 1) 0 (aL t) := by rfl

@[simp, grind =]
theorem truckDrift_apply_zero (aL : ℝ → ℝ) (t : ℝ) (x : State 3) :
    truckDrift aL t x 0 = x 2 - x 1 := by rfl

@[simp, grind =]
theorem truckDrift_apply_one (aL : ℝ → ℝ) (t : ℝ) (x : State 3) :
    truckDrift aL t x 1 = 0 := by rfl

@[simp, grind =]
theorem truckDrift_apply_two (aL : ℝ → ℝ) (t : ℝ) (x : State 3) :
    truckDrift aL t x 2 = aL t := by rfl

/-- Constant CAT input matrix $g(t, x) u = [0, u_0, 0]^\top$. -/
noncomputable def truckInputMatrix : ℝ → State 3 → (Input 1 →L[ℝ] State 3) :=
  fun _ _ ↦ truckInputCLM

@[simp, grind =]
theorem truckInputMatrix_apply_zero (t : ℝ) (x : State 3) (u : Input 1) :
    truckInputMatrix t x u 0 = 0 := by rfl

@[simp, grind =]
theorem truckInputMatrix_apply_one (t : ℝ) (x : State 3) (u : Input 1) :
    truckInputMatrix t x u 1 = u 0 := by rfl

@[simp, grind =]
theorem truckInputMatrix_apply_two (t : ℝ) (x : State 3) (u : Input 1) :
    truckInputMatrix t x u 2 = 0 := by rfl

/-- Time-headway safety barrier function $h(x) = D - D_{\rm sf} - T v$ for the CAT. -/
def truckBarrier (Dsf T : ℝ) (x : State 3) : ℝ :=
  x 0 - Dsf - T * x 1

theorem truckBarrier_def (Dsf T : ℝ) (x : State 3) :
    truckBarrier Dsf T x = x 0 - Dsf - T * x 1 := by rfl

@[simp, grind =]
theorem truckBarrier_apply (Dsf T : ℝ) (x : State 3) :
    truckBarrier Dsf T x = x 0 - Dsf - T * x 1 := by rfl

private noncomputable def truckBarrierCovector (T : ℝ) : State 3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : State 3 →L[ℝ] ℝ) -
    T • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : State 3 →L[ℝ] ℝ)

private lemma truckBarrierCovector_apply (T : ℝ) (v : State 3) :
    truckBarrierCovector T v = v 0 - T * v 1 := by
  simp only [truckBarrierCovector, sub_apply, smul_apply, smul_eq_mul]
  rfl

private lemma hasFDerivAt_truckBarrier (Dsf T : ℝ) (x : State 3) :
    HasFDerivAt (truckBarrier Dsf T) (truckBarrierCovector T) x := by
  have h0 : HasFDerivAt (fun z : State 3 ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) z - Dsf)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : State 3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : State 3 →L[ℝ] ℝ).hasFDerivAt.sub_const Dsf
  have h1 : HasFDerivAt (fun z : State 3 ↦ T * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) z)
      (T • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : State 3 →L[ℝ] ℝ)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : State 3 →L[ℝ] ℝ).hasFDerivAt).const_mul T
  have heq : truckBarrier Dsf T =
      fun z : State 3 ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) z - Dsf) -
          T * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) z := by
    ext z; rfl
  rw [heq]
  exact h0.sub h1

/-- Smoothness `ContDiff ℝ 2` of the CAT headway barrier `truckBarrier Dsf T`. -/
theorem contDiff_truckBarrier (Dsf T : ℝ) : ContDiff ℝ 2 (truckBarrier Dsf T) := by
  have heq : truckBarrier Dsf T = fun z : State 3 ↦ truckBarrierCovector T z - Dsf := by
    ext z
    rw [truckBarrier_apply, truckBarrierCovector_apply]
    ring
  rw [heq]
  exact (truckBarrierCovector T).contDiff.sub contDiff_const

/-- Fréchet derivative of `truckBarrier Dsf T` at any state `x` evaluated on `v`. -/
@[simp, grind =]
theorem fderiv_truckBarrier_apply (Dsf T : ℝ) (x v : State 3) :
    fderiv ℝ (truckBarrier Dsf T) x v = v 0 - T * v 1 := by
  rw [(hasFDerivAt_truckBarrier Dsf T x).fderiv, truckBarrierCovector_apply]

/-- Lie derivative $L_f h(t, x) = v_{\rm L} - v$ of the CAT barrier along `truckDrift`. -/
@[simp, grind =]
theorem lieDerivF_truckBarrier (Dsf T : ℝ) (aL : ℝ → ℝ) (t : ℝ) (x : State 3) :
    lieDerivF (truckBarrier Dsf T) (truckDrift aL) t x = x 2 - x 1 := by
  rw [lieDerivF_def, fderiv_truckBarrier_apply, truckDrift_apply_zero, truckDrift_apply_one]
  ring

/-- Lie derivative $L_g h(t, x) u = -T u_0$ of the CAT barrier along `truckInputMatrix`. -/
theorem lieDerivG_truckBarrier_apply (Dsf T : ℝ) (t : ℝ) (x : State 3) (u : Input 1) :
    lieDerivG (truckBarrier Dsf T) truckInputMatrix t x u = -T * u 0 := by
  rw [lieDerivG_apply, fderiv_truckBarrier_apply, truckInputMatrix_apply_zero,
    truckInputMatrix_apply_one]
  ring

/-- Operator norm $\|L_g h(t, x)\| = |T|$ for the CAT barrier. -/
@[simp, grind =]
theorem norm_lieDerivG_truckBarrier (Dsf T : ℝ) (t : ℝ) (x : State 3) :
    ‖lieDerivG (truckBarrier Dsf T) truckInputMatrix t x‖ = |T| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg T) fun u ↦ ?_
    rw [lieDerivG_truckBarrier_apply, Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_norm u 0) (abs_nonneg T)
  · have h1 := (lieDerivG (truckBarrier Dsf T) truckInputMatrix t x).le_opNorm (mkInput1 1)
    have hnorm1 : ‖mkInput1 1‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [mkInput1_zero]
    rw [lieDerivG_truckBarrier_apply, mkInput1_zero, mul_one, Real.norm_eq_abs, abs_neg,
      hnorm1, mul_one] at h1
    exact h1

/-- Riesz transpose $L_g h^\top(t, x) = [-T]^\top \in \mathbb{R}^1$ for the CAT barrier. -/
@[simp, grind =]
theorem lieDerivGTranspose_truckBarrier_zero (Dsf T : ℝ) (t : ℝ) (x : State 3) :
    lieDerivGTranspose (truckBarrier Dsf T) truckInputMatrix t x 0 = -T := by
  have hinner := lieDerivG_eq_inner (truckBarrier Dsf T) truckInputMatrix t x (mkInput1 1)
  rw [lieDerivG_truckBarrier_apply, mkInput1_zero, mul_one, EuclideanSpace.inner_eq_star_dotProduct]
    at hinner
  have hdot : (mkInput1 1).ofLp ⬝ᵥ
      star (lieDerivGTranspose (truckBarrier Dsf T) truckInputMatrix t x).ofLp =
      lieDerivGTranspose (truckBarrier Dsf T) truckInputMatrix t x 0 := by
    simp [dotProduct, mkInput1_zero]
  linarith

/-- Barrier derivative $\dot{h}(t, x, u) = v_{\rm L} - v - T u_0$ along the CAT dynamics. -/
theorem barrierDeriv_truckBarrier (Dsf T : ℝ) (aL : ℝ → ℝ) (t : ℝ) (x : State 3) (u : Input 1) :
    barrierDeriv (truckBarrier Dsf T) (truckDrift aL) truckInputMatrix t x u =
      x 2 - x 1 - T * u 0 := by
  rw [barrierDeriv_apply, lieDerivF_truckBarrier, lieDerivG_truckBarrier_apply]
  ring

/-- Global state-Lipschitz bound (`LipschitzWith 2`) for `truckDrift aL s` at any fixed time `s`. -/
theorem lipschitzWith_truckDrift_state (aL : ℝ → ℝ) (s : ℝ) :
    LipschitzWith 2 (truckDrift aL s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  have h1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply] using abs_apply_le_norm (x - y) 1
  have h2 : |x 2 - y 2| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply] using abs_apply_le_norm (x - y) 2
  have hdiff : |(x 2 - x 1) - (y 2 - y 1)| ≤ 2 * ‖x - y‖ := by
    have htri : |(x 2 - x 1) - (y 2 - y 1)| ≤ |x 2 - y 2| + |x 1 - y 1| := by
      have hsplit : (x 2 - x 1) - (y 2 - y 1) = (x 2 - y 2) - (x 1 - y 1) := by ring
      rw [hsplit]
      exact abs_sub _ _
    linarith
  have hsq : ‖truckDrift aL s x - truckDrift aL s y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, truckDrift_apply_zero, truckDrift_apply_one, truckDrift_apply_two,
      sub_self, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    have hsq1 : ((x 2 - x 1) - (y 2 - y 1)) ^ 2 ≤ (2 * ‖x - y‖) ^ 2 :=
      sq_le_sq.mpr (hdiff.trans (le_abs_self _))
    linarith
  nlinarith [norm_nonneg (truckDrift aL s x - truckDrift aL s y), norm_nonneg (x - y)]

/-- Local Lipschitz regularity of `(t, x) ↦ truckDrift aL t x` whenever `aL` is locally
Lipschitz. -/
theorem locallyLipschitz_truckDrift {aL : ℝ → ℝ} (haL : LocallyLipschitz aL) :
    LocallyLipschitz (uncurry (truckDrift aL)) := by
  intro p
  obtain ⟨Ka, U, hU_nhds, hU⟩ := haL p.1
  refine ⟨2 + Ka, U ×ˢ univ, prod_mem_nhds hU_nhds univ_mem, fun a ha b hb ↦ ?_⟩
  have hstep1 : edist (truckDrift aL a.1 a.2) (truckDrift aL a.1 b.2) ≤
      (2 : ℝ≥0∞) * edist a.2 b.2 :=
    (lipschitzWith_truckDrift_state aL a.1).edist_le_mul a.2 b.2
  have hstep2 : edist (truckDrift aL a.1 b.2) (truckDrift aL b.1 b.2) ≤
      (Ka : ℝ≥0∞) * edist a.1 b.1 := by
    rw [edist_dist, dist_eq_norm]
    have hnorm_eq : ‖truckDrift aL a.1 b.2 - truckDrift aL b.1 b.2‖ = |aL a.1 - aL b.1| := by
      have hsq : ‖truckDrift aL a.1 b.2 - truckDrift aL b.1 b.2‖ ^ 2 = |aL a.1 - aL b.1| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [PiLp.sub_apply, truckDrift_apply_zero, truckDrift_apply_one, truckDrift_apply_two,
          Real.norm_eq_abs]
      nlinarith [norm_nonneg (truckDrift aL a.1 b.2 - truckDrift aL b.1 b.2),
        abs_nonneg (aL a.1 - aL b.1)]
    rw [hnorm_eq, ← Real.dist_eq, ← edist_dist]
    exact hU ha.1 hb.1
  have hd2 : edist a.2 b.2 ≤ edist a b := le_max_right _ _
  have hd1 : edist a.1 b.1 ≤ edist a b := le_max_left _ _
  calc edist (truckDrift aL a.1 a.2) (truckDrift aL b.1 b.2)
    _ ≤ edist (truckDrift aL a.1 a.2) (truckDrift aL a.1 b.2) +
          edist (truckDrift aL a.1 b.2) (truckDrift aL b.1 b.2) := edist_triangle _ _ _
    _ ≤ (2 : ℝ≥0∞) * edist a.2 b.2 + (Ka : ℝ≥0∞) * edist a.1 b.1 := add_le_add hstep1 hstep2
    _ ≤ (2 : ℝ≥0∞) * edist a b + (Ka : ℝ≥0∞) * edist a b := by gcongr
    _ = ((2 + Ka : ℝ≥0) : ℝ≥0∞) * edist a b := by push_cast; ring

/-- Global state-Lipschitz bound (`LipschitzWith 0`) for the constant CAT input matrix
`truckInputMatrix s` at any fixed time `s`. -/
theorem lipschitzWith_truckInputMatrix_state (s : ℝ) :
    LipschitzWith 0 (truckInputMatrix s) :=
  LipschitzWith.const truckInputCLM

/-- Local Lipschitz regularity of the constant CAT input matrix `truckInputMatrix`. -/
theorem locallyLipschitz_truckInputMatrix :
    LocallyLipschitz (uncurry truckInputMatrix) := by
  have heq : uncurry truckInputMatrix = fun _ : ℝ × State 3 ↦ truckInputCLM := rfl
  rw [heq]
  exact (LipschitzWith.const truckInputCLM).locallyLipschitz

/-- Smoothness `ContDiff ℝ 1` of the constant CAT input matrix `truckInputMatrix`. -/
theorem contDiff_truckInputMatrix : ContDiff ℝ 1 (uncurry truckInputMatrix) :=
  contDiff_const

/-- For `0 < T` and `0 < A`, `truckBarrier Dsf T` is a delay-free CBF with linear class
$\mathcal{K}_\infty^{\rm e}$ witness $\alpha(r) = A r$. -/
theorem isCBFWith_truck {Dsf T A : ℝ} (hT : 0 < T) (hA : 0 < A) (aL : ℝ → ℝ) :
    IsCBFWith (truckBarrier Dsf T) (truckDrift aL) truckInputMatrix (fun r ↦ A * r) := by
  refine isCBFWith_iff.mpr ⟨isExtendedClassKInf_smul_id hA, fun t _ x _ ↦ ?_⟩
  refine coe_lt_supBarrierDeriv_iff_ne_zero_or.mpr (Or.inl fun hzero ↦ ?_)
  have heval := DFunLike.congr_fun hzero (mkInput1 1)
  rw [lieDerivG_truckBarrier_apply, mkInput1_zero, mul_one, zero_apply] at heval
  linarith

/-- For `0 < T`, `0 < A`, and any delay `τ`, `truckBarrier Dsf T` is a delay CBF with linear
witness $\alpha(r) = A r$. -/
theorem isDelayCBFWith_truck {Dsf T A τ : ℝ} (hT : 0 < T) (hA : 0 < A) (aL : ℝ → ℝ) :
    IsDelayCBFWith (truckBarrier Dsf T) (truckDrift aL) truckInputMatrix τ (fun r ↦ A * r) := by
  refine isDelayCBFWith_iff.mpr ⟨isExtendedClassKInf_smul_id hA, fun t _ x _ η ↦ ?_⟩
  refine coe_lt_supBarrierDeriv_iff_ne_zero_or.mpr (Or.inl fun hzero ↦ ?_)
  have heval := DFunLike.congr_fun hzero (mkInput1 1)
  rw [lieDerivG_truckBarrier_apply, mkInput1_zero, mul_one, zero_apply] at heval
  linarith

end TruckModel

/-! ## 2. Nominal CAT Controller and Delay-Free / Predictor-Feedback Safety -/

section TruckNominalControl

/-- Lead-vehicle speed policy $W(v_{\rm L}) = \min\{v_{\rm L}, v_{\max}\}$. -/
def speedPolicy (vmax vL : ℝ) : ℝ :=
  min vL vmax

theorem speedPolicy_def (vmax vL : ℝ) : speedPolicy vmax vL = min vL vmax := by rfl

/-- Spacing-dependent desired speed policy $V(D) = \min\{\kappa (D - D_{\rm st}), v_{\max}\}$. -/
def rangePolicy (κ Dst vmax D : ℝ) : ℝ :=
  min (κ * (D - Dst)) vmax

theorem rangePolicy_def (κ Dst vmax D : ℝ) :
    rangePolicy κ Dst vmax D = min (κ * (D - Dst)) vmax := by rfl

/-- Nominal car-following controller $k_{\rm n}(x) = A(V(D) - v) + B(W(v_{\rm L}) - v)$. -/
def truckNominalCtrl (A B κ Dst vmax : ℝ) : ℝ → State 3 → Input 1 :=
  fun _ x ↦
    mkInput1 (A * (rangePolicy κ Dst vmax (x 0) - x 1) + B * (speedPolicy vmax (x 2) - x 1))

theorem truckNominalCtrl_def (A B κ Dst vmax t : ℝ) (x : State 3) :
    truckNominalCtrl A B κ Dst vmax t x =
      mkInput1 (A * (rangePolicy κ Dst vmax (x 0) - x 1) + B * (speedPolicy vmax (x 2) - x 1)) := by
  rfl

@[simp, grind =]
theorem truckNominalCtrl_apply_zero (A B κ Dst vmax t : ℝ) (x : State 3) :
    truckNominalCtrl A B κ Dst vmax t x 0 =
      A * (rangePolicy κ Dst vmax (x 0) - x 1) + B * (speedPolicy vmax (x 2) - x 1) := by rfl

/-- Global state-Lipschitz regularity of `truckNominalCtrl A B κ Dst vmax t`. -/
theorem lipschitzWith_truckNominalCtrl (A B κ Dst vmax t : ℝ) :
    LipschitzWith ((|A| * |κ| + (|A| + |B|) + |B|).toNNReal)
      (truckNominalCtrl A B κ Dst vmax t) := by
  let L : ℝ := |A| * |κ| + (|A| + |B|) + |B|
  have hL_nn : 0 ≤ L := by positivity
  have hcoe : ((L.toNNReal : ℝ)) = L := Real.coe_toNNReal L hL_nn
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, hcoe]
  have h0 : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply] using abs_apply_le_norm (x - y) 0
  have h1 : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply] using abs_apply_le_norm (x - y) 1
  have h2 : |x 2 - y 2| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply] using abs_apply_le_norm (x - y) 2
  have hV : |rangePolicy κ Dst vmax (x 0) - rangePolicy κ Dst vmax (y 0)| ≤ |κ| * |x 0 - y 0| := by
    rw [rangePolicy_def, rangePolicy_def]
    calc |min (κ * (x 0 - Dst)) vmax - min (κ * (y 0 - Dst)) vmax|
      _ ≤ |κ * (x 0 - Dst) - κ * (y 0 - Dst)| :=
          (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
      _ = |κ| * |x 0 - y 0| := by
          rw [show κ * (x 0 - Dst) - κ * (y 0 - Dst) = κ * (x 0 - y 0) by ring, abs_mul]
  have hW : |speedPolicy vmax (x 2) - speedPolicy vmax (y 2)| ≤ |x 2 - y 2| := by
    rw [speedPolicy_def, speedPolicy_def]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  have hnorm_in : ‖truckNominalCtrl A B κ Dst vmax t x - truckNominalCtrl A B κ Dst vmax t y‖ =
      |truckNominalCtrl A B κ Dst vmax t x 0 - truckNominalCtrl A B κ Dst vmax t y 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [hnorm_in]
  have hsplit : truckNominalCtrl A B κ Dst vmax t x 0 - truckNominalCtrl A B κ Dst vmax t y 0 =
      A * (rangePolicy κ Dst vmax (x 0) - rangePolicy κ Dst vmax (y 0)) -
        (A + B) * (x 1 - y 1) + B * (speedPolicy vmax (x 2) - speedPolicy vmax (y 2)) := by
    simp only [truckNominalCtrl_apply_zero]; ring
  rw [hsplit]
  calc |A * (rangePolicy κ Dst vmax (x 0) - rangePolicy κ Dst vmax (y 0)) -
          (A + B) * (x 1 - y 1) + B * (speedPolicy vmax (x 2) - speedPolicy vmax (y 2))|
    _ ≤ |A * (rangePolicy κ Dst vmax (x 0) - rangePolicy κ Dst vmax (y 0)) -
          (A + B) * (x 1 - y 1)| +
          |B * (speedPolicy vmax (x 2) - speedPolicy vmax (y 2))| := abs_add_le _ _
    _ ≤ |A * (rangePolicy κ Dst vmax (x 0) - rangePolicy κ Dst vmax (y 0))| +
          |(A + B) * (x 1 - y 1)| +
          |B * (speedPolicy vmax (x 2) - speedPolicy vmax (y 2))| := by
        linarith [abs_sub (A * (rangePolicy κ Dst vmax (x 0) - rangePolicy κ Dst vmax (y 0)))
          ((A + B) * (x 1 - y 1))]
    _ = |A| * |rangePolicy κ Dst vmax (x 0) - rangePolicy κ Dst vmax (y 0)| +
          |A + B| * |x 1 - y 1| + |B| * |speedPolicy vmax (x 2) - speedPolicy vmax (y 2)| := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ |A| * (|κ| * |x 0 - y 0|) + (|A| + |B|) * |x 1 - y 1| + |B| * |x 2 - y 2| := by
        gcongr
        exact abs_add_le A B
    _ ≤ |A| * (|κ| * ‖x - y‖) + (|A| + |B|) * ‖x - y‖ + |B| * ‖x - y‖ := by
        gcongr
    _ = L * ‖x - y‖ := by dsimp only [L]; ring

/-- Joint time-state local Lipschitz regularity of `truckNominalCtrl`. -/
theorem locallyLipschitz_truckNominalCtrl (A B κ Dst vmax : ℝ) :
    LocallyLipschitz (uncurry (truckNominalCtrl A B κ Dst vmax)) := by
  have heq : uncurry (truckNominalCtrl A B κ Dst vmax) =
      fun p : ℝ × State 3 ↦ truckNominalCtrl A B κ Dst vmax 0 p.2 := rfl
  rw [heq]
  exact (lipschitzWith_truckNominalCtrl A B κ Dst vmax 0).locallyLipschitz.comp
    LipschitzWith.prod_snd.locallyLipschitz

/-- Safe parameter inequality for the nominal CAT controller: when $0 \le A$, $0 < T$,
$D_{\rm st} \ge D_{\rm sf}$, and $B = \kappa = 1/T$, $\dot{h}(t, x, k_{\rm n}(x)) \ge -A h(x)$
holds for all $t \in \mathbb{R}$ and all $x \in \mathbb{R}^3$. -/
theorem barrierDeriv_truckNominalCtrl_ge {A B κ Dst Dsf T vmax : ℝ}
    (hA : 0 ≤ A) (hT : 0 < T) (hD : Dsf ≤ Dst) (hB : B = T⁻¹) (hκ : κ = T⁻¹)
    (aL : ℝ → ℝ) (t : ℝ) (x : State 3) :
    -(A * truckBarrier Dsf T x) ≤
      barrierDeriv (truckBarrier Dsf T) (truckDrift aL) truckInputMatrix t x
        (truckNominalCtrl A B κ Dst vmax t x) := by
  have hT_ne : T ≠ 0 := hT.ne'
  rw [barrierDeriv_truckBarrier, truckNominalCtrl_apply_zero, truckBarrier_apply,
    rangePolicy_def, speedPolicy_def, hB, hκ]
  have hW_le : min (x 2) vmax ≤ x 2 := min_le_left _ _
  have hV_le : min (T⁻¹ * (x 0 - Dst)) vmax ≤ T⁻¹ * (x 0 - Dst) := min_le_left _ _
  have h1 : 0 ≤ x 2 - x 1 - T * (T⁻¹ * (min (x 2) vmax - x 1)) := by
    have hmul : T * (T⁻¹ * (min (x 2) vmax - x 1)) = min (x 2) vmax - x 1 := by
      rw [← mul_assoc, mul_inv_cancel₀ hT_ne, one_mul]
    linarith
  have h2 : T * (min (T⁻¹ * (x 0 - Dst)) vmax - x 1) ≤ x 0 - Dsf - T * x 1 := by
    calc T * (min (T⁻¹ * (x 0 - Dst)) vmax - x 1)
      _ ≤ T * (T⁻¹ * (x 0 - Dst) - x 1) := mul_le_mul_of_nonneg_left (by linarith) hT.le
      _ = (T * T⁻¹) * (x 0 - Dst) - T * x 1 := by ring
      _ = x 0 - Dst - T * x 1 := by rw [mul_inv_cancel₀ hT_ne, one_mul]
      _ ≤ x 0 - Dsf - T * x 1 := by linarith
  have h3 : -(A * (x 0 - Dsf - T * x 1)) ≤ -(T * (A * (min (T⁻¹ * (x 0 - Dst)) vmax - x 1))) := by
    have hmul := mul_le_mul_of_nonneg_left h2 hA
    linarith
  linarith

/-- **Delay-Free CAT Safety Theorem**:
With $0 < A$, $0 < T$, $D_{\rm st} \ge D_{\rm sf}$, and $B = \kappa = 1/T$, the nominal controller
$k_{\rm n}$ renders the CAT safe set $\{x \mid D - D_{\rm sf} - T v \ge 0\}$ forward invariant. -/
theorem safety_truck_delayFree {A B κ Dst Dsf T vmax : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hD : Dsf ≤ Dst) (hB : B = T⁻¹) (hκ : κ = T⁻¹)
    {aL : ℝ → ℝ} (haL : LocallyLipschitz aL) {x : ℝ → State 3}
    (hx_sol : IsCaratheodorySol
      (closedLoopField (truckDrift aL) truckInputMatrix (truckNominalCtrl A B κ Dst vmax)) x)
    (hx0 : x 0 ∈ safeSet (truckBarrier Dsf T)) :
    ∀ t ≥ (0 : ℝ), x t ∈ safeSet (truckBarrier Dsf T) :=
  safety_of_cbfWith ((contDiff_truckBarrier Dsf T).of_le one_le_two)
    (locallyLipschitz_truckDrift haL) locallyLipschitz_truckInputMatrix
    (isCBFWith_truck hT hA aL) (locallyLipschitz_truckNominalCtrl A B κ Dst vmax)
    (fun t _ x _ ↦ barrierDeriv_truckNominalCtrl_ge hA.le hT hD hB hκ aL t x)
    hx_sol hx0

/-- **Predictor-Feedback Delayed CAT Safety Theorem**:
With input delay $\tau > 0$ and $0 < A$, $0 < T$, $D_{\rm st} \ge D_{\rm sf}$, $B = \kappa = 1/T$,
the predictor-feedback controller $k(t, x, u_t) = k_{\rm n}(\Psi(\tau, t, x, u_t))$ renders the
CAT safe set forward invariant from any initially safe history on $[0, \tau]$. -/
theorem safety_truck_delay {A B κ Dst Dsf T vmax τ : ℝ}
    (hτ : 0 < τ) (hA : 0 < A) (hT : 0 < T) (hD : Dsf ≤ Dst) (hB : B = T⁻¹) (hκ : κ = T⁻¹)
    {aL : ℝ → ℝ} (haL : LocallyLipschitz aL)
    {u₀ : InputHistory τ 1} {x : ℝ → State 3} {u : ℝ → Input 1}
    (htraj : IsDelayedClosedLoopTraj (truckDrift aL) truckInputMatrix τ u₀
      (fun t z η ↦ truckNominalCtrl A B κ Dst vmax (t + τ)
        (predictorFlow (truckDrift aL) truckInputMatrix τ τ t z η)) x u)
    (hx_init : ∀ t ∈ Icc 0 τ, x t ∈ safeSet (truckBarrier Dsf T)) :
    ∀ t ≥ (0 : ℝ), x t ∈ safeSet (truckBarrier Dsf T) :=
  safety_of_delay_cbfWith hτ ((contDiff_truckBarrier Dsf T).of_le one_le_two)
    (locallyLipschitz_truckDrift haL)
    locallyLipschitz_truckInputMatrix (isDelayCBFWith_truck hT hA aL)
    (fun t _ x _ η ↦ barrierDeriv_truckNominalCtrl_ge hA.le hT hD hB hκ aL (t + τ)
      (predictorFlow (truckDrift aL) truckInputMatrix τ τ t x η))
    htraj hx_init

end TruckNominalControl

end Papers.arxiv_2205_14567
