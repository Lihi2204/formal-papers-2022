module

public import Papers.arxiv_2205_12200.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Contraction Semigroup Generation and Resolvent for the Linear Kawahara Operator

One-dimensional Sobolev integration by parts, boundary-dissipation identities, graph-norm
equivalence, domain density, Volterra/Fredholm resolvent construction, and Lumer–Phillips
contraction semigroup generation for the fifth-order Kawahara operator
`A u = -u_{xxx} + u_{xxxxx}` on `I = (0, 1)` with damping boundary condition
`u_{xx}(1) = α u_{xx}(0)` (`|α| < 1`), following Roberto de A. Capistrano-Filho and Isadora Maria
de Jesus, *Massera's theorems for a higher order dispersive system* (`arXiv:2205.12200v1`, *Acta
Applicandae Mathematicae* 185, 5 (2023)).

## Main declarations

* `integral_contDiff_mul_iteratedDerivLpL_mul_eq`, `integral_iteratedDerivLpL_mul_eq`,
  `integral_mul_x_iteratedDerivLpL_mul_eq`: one-dimensional Sobolev integration by parts on
  `(0, 1)` with endpoint trace functionals `traceZeroL` and `traceOneL`.
* `kawaharaOp_inner_self`, `kawaharaAdjointOp_inner_self`, `kawaharaOp_inner_adjoint`,
  `kawaharaOp_isDissipative`, `kawaharaAdjointOp_isDissipative`, `kawaharaDomain_norm_equiv`:
  exact boundary-dissipation identities for `A` and `A^*`, Hilbert dissipativity for `|α| < 1`,
  and equivalence of the graph norm `‖u‖_{L²(I)} + ‖A u‖_{L²(I)}` with `‖u‖_{H⁵(I)}`.
* `kawaharaOp_dense_domain`, `kawaharaOp_isMDissipative`, `kawaharaResolventOne`,
  `proposition_2_1_generates_contractionSemigroup`, `kawaharaSemigroup`: density of `D(A)`,
  m-dissipativity via the fifth-order Green's kernel and the Fredholm alternative, bounded
  resolvent `(I - A)⁻¹ : L²(I) →L[ℝ] H⁵(I)`, and contraction semigroup generation on `L²(I)`.

## Source correspondence

* Section 2.1, Proposition 2.1 (`main.tex` L245–259): `kawaharaOp_inner_self`,
  `kawaharaAdjointOp_inner_self`,
  `kawaharaOp_isDissipative`, `kawaharaAdjointOp_isDissipative`, `kawaharaOp_dense_domain`,
  `kawaharaOp_isMDissipative`, `proposition_2_1_generates_contractionSemigroup`,
  `kawaharaSemigroup`, `kawaharaResolventOne`.
* Section 2.2 (`main.tex` L359): `kawaharaDomain_norm_equiv`.

## Formalization Notes

None in this module. All results are proved under standard Lean axioms.
-/

public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff Distributions Interval

namespace Papers.arxiv_2205_12200

/-! ### 1. One-dimensional Sobolev integration by parts on `I = (0, 1)` -/

private lemma inner_l2Space_eq_setIntegral (f g : L2Space) :
    ⟪f, g⟫_ℝ = ∫ x in (unitIntervalOpen : Set ℝ), f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])

private lemma norm_sq_l2Space_eq_setIntegral (f : L2Space) :
    ‖f‖ ^ 2 = ∫ x in (unitIntervalOpen : Set ℝ), (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_l2Space_eq_setIntegral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma intervalIntegral_zero_one_eq_setIntegral (h : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, h x = ∫ x in (unitIntervalOpen : Set ℝ), h x := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rfl

/-- Weighted one-dimensional Sobolev integration by parts against a `C¹` multiplier `φ : ℝ → ℝ`
on `I = (0, 1)`. -/
theorem integral_contDiff_mul_iteratedDerivLpL_mul_eq {j k m n : ℕ} (hj : j < k) (hm : m < n)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (u : HkSpace k) (v : HkSpace n) :
    ∫ x in (unitIntervalOpen : Set ℝ),
        φ x * (iteratedDerivLpL (j + 1) k hj u x) * (iteratedDerivLpL m n hm.le v x) =
      φ 1 * traceOneL j k hj u * traceOneL m n hm v -
        φ 0 * traceZeroL j k hj u * traceZeroL m n hm v -
      (∫ x in (unitIntervalOpen : Set ℝ),
        deriv φ x * (iteratedDerivLpL j k hj.le u x) * (iteratedDerivLpL m n hm.le v x)) -
      (∫ x in (unitIntervalOpen : Set ℝ),
        φ x * (iteratedDerivLpL j k hj.le u x) * (iteratedDerivLpL (m + 1) n hm v x)) := by
  let f : H1Space := iteratedH1L j k hj u
  let g : H1Space := iteratedH1L m n hm v
  have hφ' : ContDiff ℝ (1 : ℕ) φ := by exact_mod_cast hφ
  let w : H1Space := iteratedH1L 0 1 zero_lt_one (ofContDiffHk 1 φ hφ')
  let F : ℝ → ℝ := fun t ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one_real f (Set.projIcc 0 1 zero_le_one t)
  let G : ℝ → ℝ := fun t ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one_real g (Set.projIcc 0 1 zero_le_one t)
  let W : ℝ → ℝ := fun t ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one_real w (Set.projIcc 0 1 zero_le_one t)
  have hF_ac := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL
    zero_lt_one_real f
  have hG_ac := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL
    zero_lt_one_real g
  have hW_ac := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL
    zero_lt_one_real w
  have hWG_ac : AbsolutelyContinuousOnInterval (fun t ↦ W t * G t) 0 1 :=
    (AbsolutelyContinuousOnInterval.prodMk hW_ac hG_ac).comp_of_contDiffAt
      (fun _ _ ↦ (contDiff_mul (𝕜 := ℝ) (n := 1)).contDiffAt)
  have hW_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, W t = φ t := fun t ht ↦ by
    dsimp only [W, w]
    rw [← iteratedRepL_def 0 1 zero_lt_one (ofContDiffHk 1 φ hφ'),
      Set.projIcc_of_mem zero_le_one ht, iteratedRepL_ofContDiffHk_apply]
    simp
  have hW_der : ∀ᵐ t, t ∈ Set.uIoc 0 1 → HasDerivAt W (deriv φ t) t := by
    filter_upwards [volume.ae_ne (1 : ℝ)] with t ht1 hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
    refine ((hφ.differentiable one_ne_zero t).hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs using hW_eq s (Ioo_subset_Icc_self hs)
  have hF_der := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one_real f
  have hG_der := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one_real g
  have hWG_der : ∀ᵐ t, t ∈ Set.uIoc 0 1 →
      HasDerivAt (fun s ↦ W s * G s) (deriv φ t * G t + W t * TauCeti.W1p.gradient g t) t := by
    filter_upwards [hW_der, hG_der] with t htW htG hmem using (htW hmem).mul (htG hmem)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hWG_ac hF_ac hWG_der hF_der
  have hint1 : IntervalIntegrable (fun t ↦ deriv φ t * G t * F t) volume 0 1 :=
    (((hφ.continuous_deriv le_rfl).continuousOn.mul hG_ac.continuousOn).mul
      hF_ac.continuousOn).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun t ↦ W t * TauCeti.W1p.gradient g t * F t) volume 0 1 :=
    ((hG_ac.intervalIntegrable_of_ae_hasDerivAt hG_der).continuousOn_mul
      hW_ac.continuousOn).mul_continuousOn hF_ac.continuousOn
  have hsplit : (fun t ↦ (deriv φ t * G t + W t * TauCeti.W1p.gradient g t) * F t) =
      fun t ↦ deriv φ t * G t * F t + W t * TauCeti.W1p.gradient g t * F t := by ext t; ring
  rw [hsplit, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral_zero_one_eq_setIntegral, intervalIntegral_zero_one_eq_setIntegral,
    intervalIntegral_zero_one_eq_setIntegral] at hibp
  have hLHS : ∫ x in (unitIntervalOpen : Set ℝ),
        φ x * (iteratedDerivLpL (j + 1) k hj u x) * (iteratedDerivLpL m n hm.le v x) =
      ∫ x in (unitIntervalOpen : Set ℝ), W x * G x * TauCeti.W1p.gradient f x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      iteratedDerivLpL_ae_eq_iteratedRepL m n hm v] with x hx hGx
    dsimp only [G, f, g]
    rw [hGx, hW_eq x (Ioo_subset_Icc_self hx), gradient_iteratedH1L j k hj u, ← iteratedRepL_def]
    ring
  have hR1 : ∫ x in (unitIntervalOpen : Set ℝ), deriv φ x * G x * F x =
      ∫ x in (unitIntervalOpen : Set ℝ),
        deriv φ x * (iteratedDerivLpL j k hj.le u x) * (iteratedDerivLpL m n hm.le v x) := by
    refine integral_congr_ae ?_
    filter_upwards [iteratedDerivLpL_ae_eq_iteratedRepL j k hj u,
      iteratedDerivLpL_ae_eq_iteratedRepL m n hm v] with x hFx hGx
    dsimp only [F, G, f, g]; rw [hFx, hGx, ← iteratedRepL_def, ← iteratedRepL_def]; ring
  have hR2 : ∫ x in (unitIntervalOpen : Set ℝ), W x * TauCeti.W1p.gradient g x * F x =
      ∫ x in (unitIntervalOpen : Set ℝ),
        φ x * (iteratedDerivLpL j k hj.le u x) * (iteratedDerivLpL (m + 1) n hm v x) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      iteratedDerivLpL_ae_eq_iteratedRepL j k hj u] with x hx hFx
    dsimp only [F, f, g]
    rw [hFx, hW_eq x (Ioo_subset_Icc_self hx), gradient_iteratedH1L m n hm v, ← iteratedRepL_def]
    ring
  have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = rightEnd := Subtype.ext <| by
    rw [coe_rightEnd]
    exact congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one (Set.right_mem_Icc.mpr zero_le_one))
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = leftEnd := Subtype.ext <| by
    rw [coe_leftEnd]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.left_mem_Icc.mpr zero_le_one))
  have hEnd1 : W 1 * G 1 * F 1 = φ 1 * traceOneL j k hj u * traceOneL m n hm v := by
    dsimp only [F, G, f, g]
    rw [hW_eq 1 (Set.right_mem_Icc.mpr zero_le_one), h1, ← iteratedRepL_def, ← iteratedRepL_def,
      ← traceOneL_apply, ← traceOneL_apply]; ring
  have hEnd0 : W 0 * G 0 * F 0 = φ 0 * traceZeroL j k hj u * traceZeroL m n hm v := by
    dsimp only [F, G, f, g]
    rw [hW_eq 0 (Set.left_mem_Icc.mpr zero_le_one), h0, ← iteratedRepL_def, ← iteratedRepL_def,
      ← traceZeroL_apply, ← traceZeroL_apply]; ring
  rw [hLHS, hibp, hR1, hR2, hEnd1, hEnd0]; ring

/-- One-dimensional Sobolev integration by parts on `I = (0, 1)`. -/
theorem integral_iteratedDerivLpL_mul_eq {j k m n : ℕ} (hj : j < k) (hm : m < n)
    (u : HkSpace k) (v : HkSpace n) :
    ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL (j + 1) k hj u x) * (iteratedDerivLpL m n hm.le v x) =
      traceOneL j k hj u * traceOneL m n hm v -
        traceZeroL j k hj u * traceZeroL m n hm v -
      (∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL j k hj.le u x) * (iteratedDerivLpL (m + 1) n hm v x)) := by
  have h := integral_contDiff_mul_iteratedDerivLpL_mul_eq hj hm (fun _ ↦ 1) contDiff_const u v
  simp only [one_mul, deriv_const', zero_mul, MeasureTheory.integral_zero, sub_zero] at h
  exact h

/-- One-dimensional Sobolev integration by parts on `I = (0, 1)` with spatial weight `x`. -/
theorem integral_mul_x_iteratedDerivLpL_mul_eq {j k m n : ℕ} (hj : j < k) (hm : m < n)
    (u : HkSpace k) (v : HkSpace n) :
    ∫ x in (unitIntervalOpen : Set ℝ),
        x * (iteratedDerivLpL (j + 1) k hj u x) * (iteratedDerivLpL m n hm.le v x) =
      traceOneL j k hj u * traceOneL m n hm v -
      (∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL j k hj.le u x) * (iteratedDerivLpL m n hm.le v x)) -
      (∫ x in (unitIntervalOpen : Set ℝ),
        x * (iteratedDerivLpL j k hj.le u x) * (iteratedDerivLpL (m + 1) n hm v x)) := by
  have h := integral_contDiff_mul_iteratedDerivLpL_mul_eq hj hm (fun x ↦ x) contDiff_id u v
  have hd : deriv (fun x : ℝ ↦ x) = fun _ ↦ 1 := by ext x; exact deriv_id x
  rw [hd] at h
  simp only [one_mul, zero_mul, sub_zero] at h
  exact h

/-! ### 2. Dissipativity, formal adjointness, and graph-norm equivalence -/

private lemma integral_thirdDeriv_mul_eq_neg {u v : HkSpace 5}
    (hu0 : traceZeroL 0 5 (by decide) u = 0) (hu1 : traceOneL 0 5 (by decide) u = 0)
    (hu0' : traceZeroL 1 5 (by decide) u = 0) (hu1' : traceOneL 1 5 (by decide) u = 0)
    (hv0 : traceZeroL 0 5 (by decide) v = 0) (hv1 : traceOneL 0 5 (by decide) v = 0) :
    ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 3 5 (by decide) u x) * (iteratedDerivLpL 0 5 (by decide) v x) =
      -∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 0 5 (by decide) u x) * (iteratedDerivLpL 3 5 (by decide) v x) := by
  have h1 := integral_iteratedDerivLpL_mul_eq (j := 2) (m := 0) (by decide) (by decide) u v
  have h2 := integral_iteratedDerivLpL_mul_eq (j := 1) (m := 1) (by decide) (by decide) u v
  have h3 := integral_iteratedDerivLpL_mul_eq (j := 0) (m := 2) (by decide) (by decide) u v
  rw [hv1, hv0, mul_zero, mul_zero] at h1
  rw [hu1', hu0', zero_mul, zero_mul] at h2
  rw [hu1, hu0, zero_mul, zero_mul] at h3
  linarith

private lemma integral_fifthDeriv_mul_eq_mid {u v : HkSpace 5}
    (hv0 : traceZeroL 0 5 (by decide) v = 0) (hv1 : traceOneL 0 5 (by decide) v = 0)
    (hv0' : traceZeroL 1 5 (by decide) v = 0) (hv1' : traceOneL 1 5 (by decide) v = 0) :
    ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 5 5 le_rfl u x) * (iteratedDerivLpL 0 5 (by decide) v x) =
      ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 3 5 (by decide) u x) * (iteratedDerivLpL 2 5 (by decide) v x) := by
  have h1 := integral_iteratedDerivLpL_mul_eq (j := 4) (m := 0) (by decide) (by decide) u v
  have h2 := integral_iteratedDerivLpL_mul_eq (j := 3) (m := 1) (by decide) (by decide) u v
  rw [hv1, hv0, mul_zero, mul_zero] at h1
  rw [hv1', hv0', mul_zero, mul_zero] at h2
  linarith

private lemma integral_self_deriv3_and_deriv5 {u : HkSpace 5}
    (hu0 : traceZeroL 0 5 (by decide) u = 0) (hu1 : traceOneL 0 5 (by decide) u = 0)
    (hu0' : traceZeroL 1 5 (by decide) u = 0) (hu1' : traceOneL 1 5 (by decide) u = 0) :
    (∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 3 5 (by decide) u x) * (iteratedDerivLpL 0 5 (by decide) u x) = 0) ∧
    (∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 5 5 le_rfl u x) * (iteratedDerivLpL 0 5 (by decide) u x) =
      (1 / 2) * ((traceOneL 2 5 (by decide) u) ^ 2 - (traceZeroL 2 5 (by decide) u) ^ 2)) := by
  have h3 := integral_thirdDeriv_mul_eq_neg hu0 hu1 hu0' hu1' hu0 hu1
  have h3c : ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 0 5 (by decide) u x) * (iteratedDerivLpL 3 5 (by decide) u x) =
      ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 3 5 (by decide) u x) * (iteratedDerivLpL 0 5 (by decide) u x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have h5 := integral_fifthDeriv_mul_eq_mid (u := u) hu0 hu1 hu0' hu1'
  have hmid := integral_iteratedDerivLpL_mul_eq (j := 2) (m := 2) (by decide) (by decide) u u
  have hmc : ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 2 5 (by decide) u x) * (iteratedDerivLpL 3 5 (by decide) u x) =
      ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 3 5 (by decide) u x) * (iteratedDerivLpL 2 5 (by decide) u x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hmc] at hmid
  exact ⟨by linarith, by rw [h5]; nlinarith⟩

/-- Exact boundary-dissipation identity for the linear Kawahara operator on `H⁵_α(I)`. -/
theorem kawaharaOp_inner_self {α : ℝ} {u : HkSpace 5} (hu : u ∈ hkAlphaSubmodule α 5) :
    ⟪kawaharaOp α ⟨valueHkL 5 u, valueHkL_mem_kawaharaOp_domain hu⟩, valueHkL 5 u⟫_ℝ =
      (1 / 2) * (α ^ 2 - 1) * (traceZeroL 2 5 (by decide) u) ^ 2 := by
  obtain ⟨hu0, hu1, hu0', hu1', hu2⟩ :=
    (mem_hkAlphaSubmodule_of_three_le_of_le_five (by decide) le_rfl).mp hu
  obtain ⟨h3, h5⟩ := integral_self_deriv3_and_deriv5 hu0 hu1 hu0' hu1'
  rw [kawaharaOp_apply_of_mem, kawaharaDiffL_apply, ← iteratedDerivLpL_zero 5 u,
    inner_add_left, inner_neg_left, inner_l2Space_eq_setIntegral, inner_l2Space_eq_setIntegral,
    h3, h5, hu2]
  ring

/-- Exact boundary-dissipation identity for the formal Hilbert adjoint `A^*` on `D(A^*)`. -/
theorem kawaharaAdjointOp_inner_self {α : ℝ} {v : HkSpace 5}
    (hv : v ∈ kawaharaAdjointSubmodule α) :
    ⟪kawaharaAdjointOp α ⟨valueHkL 5 v, valueHkL_mem_kawaharaAdjointOp_domain hv⟩,
        valueHkL 5 v⟫_ℝ =
      (1 / 2) * (α ^ 2 - 1) * (traceOneL 2 5 (by decide) v) ^ 2 := by
  obtain ⟨hv0, hv1, hv0', hv1', hv2⟩ := mem_kawaharaAdjointSubmodule_iff.mp hv
  obtain ⟨h3, h5⟩ := integral_self_deriv3_and_deriv5 hv0 hv1 hv0' hv1'
  rw [kawaharaAdjointOp_apply_of_mem, kawaharaAdjointDiffL_apply, ← iteratedDerivLpL_zero 5 v,
    inner_sub_left, inner_l2Space_eq_setIntegral, inner_l2Space_eq_setIntegral, h3, h5, hv2]
  ring

/-- Formal Hilbert adjointness `⟪A u, v⟫ = ⟪u, A^* v⟫` for `u ∈ D(A)` and `v ∈ D(A^*)`. -/
theorem kawaharaOp_inner_adjoint {α : ℝ} {u v : HkSpace 5}
    (hu : u ∈ hkAlphaSubmodule α 5) (hv : v ∈ kawaharaAdjointSubmodule α) :
    ⟪kawaharaOp α ⟨valueHkL 5 u, valueHkL_mem_kawaharaOp_domain hu⟩, valueHkL 5 v⟫_ℝ =
      ⟪valueHkL 5 u,
        kawaharaAdjointOp α ⟨valueHkL 5 v, valueHkL_mem_kawaharaAdjointOp_domain hv⟩⟫_ℝ := by
  obtain ⟨hu0, hu1, hu0', hu1', hu2⟩ :=
    (mem_hkAlphaSubmodule_of_three_le_of_le_five (by decide) le_rfl).mp hu
  obtain ⟨hv0, hv1, hv0', hv1', hv2⟩ := mem_kawaharaAdjointSubmodule_iff.mp hv
  rw [kawaharaOp_apply_of_mem, kawaharaAdjointOp_apply_of_mem, kawaharaDiffL_apply,
    kawaharaAdjointDiffL_apply, ← iteratedDerivLpL_zero 5 u, ← iteratedDerivLpL_zero 5 v,
    inner_add_left, inner_neg_left, inner_sub_right,
    inner_l2Space_eq_setIntegral, inner_l2Space_eq_setIntegral,
    inner_l2Space_eq_setIntegral, inner_l2Space_eq_setIntegral]
  have h3 := integral_thirdDeriv_mul_eq_neg hu0 hu1 hu0' hu1' hv0 hv1
  have h5_1 := integral_fifthDeriv_mul_eq_mid (u := u) hv0 hv1 hv0' hv1'
  have h5_2 := integral_iteratedDerivLpL_mul_eq (j := 2) (m := 2) (by decide) (by decide) u v
  have h5_3 := integral_iteratedDerivLpL_mul_eq (j := 1) (m := 3) (by decide) (by decide) u v
  have h5_4 := integral_iteratedDerivLpL_mul_eq (j := 0) (m := 4) (by decide) (by decide) u v
  have hbnd : traceOneL 2 5 (by decide) u * traceOneL 2 5 (by decide) v -
      traceZeroL 2 5 (by decide) u * traceZeroL 2 5 (by decide) v = 0 := by rw [hu2, hv2]; ring
  rw [hbnd] at h5_2
  rw [hu1', hu0', zero_mul, zero_mul] at h5_3
  rw [hu1, hu0, zero_mul, zero_mul] at h5_4
  linarith

/-- Dissipativity of the linear Kawahara operator `A` on `L²(I)` for `|α| < 1`. -/
theorem kawaharaOp_isDissipative {α : ℝ} (hα : |α| < 1) :
    TauCeti.Semigroups.IsDissipative (kawaharaOp α) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro x
  obtain ⟨u, hu, hval⟩ := mem_kawaharaDomain_iff.mp
    (Eq.mp (congrArg (x.1 ∈ ·) (kawaharaOp_domain α)) x.2)
  rw [show x = ⟨valueHkL 5 u, valueHkL_mem_kawaharaOp_domain hu⟩ from Subtype.ext hval.symm,
    kawaharaOp_inner_self hu]
  have hα2 : α ^ 2 - 1 < 0 := by nlinarith [abs_lt.mp hα]
  nlinarith [sq_nonneg (traceZeroL 2 5 (by decide) u)]

/-- Dissipativity of the formal Hilbert adjoint `A^*` on `L²(I)` for `|α| < 1`. -/
theorem kawaharaAdjointOp_isDissipative {α : ℝ} (hα : |α| < 1) :
    TauCeti.Semigroups.IsDissipative (kawaharaAdjointOp α) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro x
  obtain ⟨v, hv, hval⟩ := mem_kawaharaAdjointDomain_iff.mp
    (Eq.mp (congrArg (x.1 ∈ ·) (kawaharaAdjointOp_domain α)) x.2)
  have hx : x = ⟨valueHkL 5 v, valueHkL_mem_kawaharaAdjointOp_domain hv⟩ := Subtype.ext hval.symm
  rw [hx, kawaharaAdjointOp_inner_self hv]
  have hα2 : α ^ 2 - 1 < 0 := by nlinarith [abs_lt.mp hα]
  nlinarith [sq_nonneg (traceOneL 2 5 (by decide) v)]

/-- Compatibility of `iteratedDerivLpL` with `lowerOrderHkL` across Sobolev orders. -/
theorem iteratedDerivLpL_lowerOrderHkL :
    ∀ (j k : ℕ) (h : j ≤ k) (u : HkSpace (k + 1)),
      iteratedDerivLpL j k h (lowerOrderHkL k u) =
        iteratedDerivLpL j (k + 1) (Nat.le_succ_of_le h) u
  | 0, k, _, u => by
      rw [iteratedDerivLpL_zero, iteratedDerivLpL_zero, valueHkL_apply, valueHkL_apply,
        lowerOrderHkL_apply, TauCeti.Wkp.value_succ]
  | j + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero j)
  | j + 1, k + 1, h, u => by
      rw [iteratedDerivLpL_succ_succ, iteratedDerivLpL_succ_succ, lowerOrderHkL_apply,
        ← lowerOrder_derivStepL k u, ← lowerOrderHkL_apply]
      exact iteratedDerivLpL_lowerOrderHkL j k (Nat.le_of_succ_le_succ h) (derivStepL (k + 1) u)

private lemma isCompactOperator_lowerOrderHkL_four :
    IsCompactOperator ((lowerOrderHkL 4).toLinearMap : HkSpace 5 → HkSpace 4) := by
  have hfun : ((lowerOrderHkL 4).toLinearMap : HkSpace 5 → HkSpace 4) =
      (TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := unitIntervalOpen) (p := 2) 4 :
        HkSpace 5 → HkSpace 4) :=
    funext fun u ↦ (lowerOrderHkL_apply 4 u).trans (TauCeti.Wkp.lowerOrderL_apply 4 u).symm
  exact hfun.symm ▸ TauCeti.Wkp.isCompactOperator_lowerOrderL_interval (p := 2) (by norm_num)
    zero_lt_one_real 4

/-- Equivalence of the Kawahara graph norm `‖u‖_{L²(I)} + ‖-u_{xxx} + u_{xxxxx}‖_{L²(I)}` with the
full `H⁵(I)` Sobolev norm. -/
theorem kawaharaDomain_norm_equiv :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧
      ∀ u : HkSpace 5,
        M₁ * ‖u‖ ≤ ‖valueHkL 5 u‖ + ‖kawaharaDiffL u‖ ∧
          ‖valueHkL 5 u‖ + ‖kawaharaDiffL u‖ ≤ M₂ * ‖u‖ := by
  obtain ⟨C, hC0, hEhr⟩ :=
    isCompactOperator_lowerOrderHkL_four.exists_norm_le_mul_norm_add_mul_norm
      (j := valueHkL 4) (valueHkL_injective 4) (ε := (1 / 4 : ℝ)) (by norm_num)
  refine ⟨1 / (2 * (2 * C + 1)), 3, by positivity, by norm_num, fun u ↦ ⟨?_, ?_⟩⟩
  · have hsum5 := norm_hkSpace_sq_eq_sum 5 u
    have hsum4 := norm_hkSpace_sq_eq_sum 4 (lowerOrderHkL 4 u)
    rw [Fin.sum_univ_castSucc] at hsum5
    have hsum_eq : ∑ i : Fin 5,
          ‖iteratedDerivLpL (Fin.castSucc i).1 5 (Nat.lt_succ_iff.mp (Fin.castSucc i).2) u‖ ^ 2 =
        ‖lowerOrderHkL 4 u‖ ^ 2 := by
      rw [hsum4]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Fin.val_castSucc]
      rw [iteratedDerivLpL_lowerOrderHkL i.1 4 (Nat.lt_succ_iff.mp i.2) u]
    rw [hsum_eq] at hsum5
    dsimp only [Fin.val_last] at hsum5
    have hu_le : ‖u‖ ≤ ‖lowerOrderHkL 4 u‖ + ‖iteratedDerivLpL 5 5 le_rfl u‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (by
          nlinarith [norm_nonneg (lowerOrderHkL 4 u),
            norm_nonneg (iteratedDerivLpL 5 5 le_rfl u)])
    have hu3_le : ‖iteratedDerivLpL 3 5 (by decide) u‖ ≤ ‖lowerOrderHkL 4 u‖ := by
      rw [← iteratedDerivLpL_lowerOrderHkL 3 4 (by decide) u]
      exact norm_iteratedDerivLpL_apply_le 3 4 (by decide) (lowerOrderHkL 4 u)
    have hu5_le : ‖iteratedDerivLpL 5 5 le_rfl u‖ ≤ ‖kawaharaDiffL u‖ + ‖lowerOrderHkL 4 u‖ := by
      rw [show iteratedDerivLpL 5 5 le_rfl u =
          kawaharaDiffL u + iteratedDerivLpL 3 5 (by decide) u by rw [kawaharaDiffL_apply]; abel]
      exact (norm_add_le _ _).trans (add_le_add_right hu3_le _)
    have hval4 : valueHkL 4 (lowerOrderHkL 4 u) = valueHkL 5 u := by
      rw [← iteratedDerivLpL_zero 4, ← iteratedDerivLpL_zero 5 u]
      exact iteratedDerivLpL_lowerOrderHkL 0 4 (Nat.zero_le 4) u
    have heu : ‖lowerOrderHkL 4 u‖ ≤
        (1 / 4 : ℝ) * ‖u‖ + C * ‖valueHkL 4 (lowerOrderHkL 4 u)‖ := hEhr u
    rw [hval4] at heu
    have hpos : 0 < 2 * (2 * C + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith [norm_nonneg (valueHkL 5 u), norm_nonneg (kawaharaDiffL u)]
  · have hdiff : ‖kawaharaDiffL u‖ ≤ 2 * ‖u‖ := by
      rw [kawaharaDiffL_apply]
      calc ‖-iteratedDerivLpL 3 5 (by decide) u + iteratedDerivLpL 5 5 le_rfl u‖
          ≤ ‖iteratedDerivLpL 3 5 (by decide) u‖ + ‖iteratedDerivLpL 5 5 le_rfl u‖ := by
            simpa only [norm_neg] using norm_add_le
              (-iteratedDerivLpL 3 5 (by decide) u) (iteratedDerivLpL 5 5 le_rfl u)
        _ ≤ ‖u‖ + ‖u‖ := add_le_add (norm_iteratedDerivLpL_apply_le 3 5 (by decide) u)
            (norm_iteratedDerivLpL_apply_le 5 5 le_rfl u)
        _ = 2 * ‖u‖ := by ring
    linarith [norm_valueHkL_apply_le 5 u]

/-! ### 3. Domain density, Volterra/Fredholm range condition, and contraction semigroup -/

private lemma integrableOn_l2Space (g : L2Space) :
    IntegrableOn (g : ℝ → ℝ) (Set.Ioo 0 1) volume := by
  have : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  exact (Lp.memLp g).integrable one_le_two

/-- Density of `D(A) = H⁵_α(I)` in `L²(I)` for every boundary parameter `α : ℝ`. -/
theorem kawaharaOp_dense_domain (α : ℝ) : Dense ((kawaharaOp α).domain : Set L2Space) := by
  rw [kawaharaOp_domain, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  have hzero : ∀ᵐ x ∂volume.restrict (unitIntervalOpen : Set ℝ), f x = 0 := by
    rw [ae_restrict_iff' unitIntervalOpen.isOpen.measurableSet]
    refine unitIntervalOpen.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (integrableOn_l2Space f).locallyIntegrableOn fun g hg hgc hgs ↦ ?_
    let u : HkSpace 5 := ofContDiffHk 5 g (hg.of_le (by simp))
    have hzero_tr : ∀ j : ℕ, iteratedDeriv j g 0 = 0 ∧ iteratedDeriv j g 1 = 0 := fun j ↦ by
      have hts : tsupport (iteratedDeriv j g) ⊆ tsupport g := by
        induction j with
        | zero => simp
        | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
      exact ⟨image_eq_zero_of_notMem_tsupport fun h ↦ (hgs (hts h)).1.ne rfl,
        image_eq_zero_of_notMem_tsupport fun h ↦ (hgs (hts h)).2.ne rfl⟩
    have hu : u ∈ hkAlphaSubmodule α 5 := by
      rw [mem_hkAlphaSubmodule_of_three_le_of_le_five (by decide) le_rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [traceZeroL_ofContDiffHk]; exact (hzero_tr 0).1
      · rw [traceOneL_ofContDiffHk]; exact (hzero_tr 0).2
      · rw [traceZeroL_ofContDiffHk]; exact (hzero_tr 1).1
      · rw [traceOneL_ofContDiffHk]; exact (hzero_tr 1).2
      · rw [traceOneL_ofContDiffHk, traceZeroL_ofContDiffHk, (hzero_tr 2).1, (hzero_tr 2).2,
          mul_zero]
    have hinner : ⟪valueHkL 5 u, f⟫_ℝ = 0 := hf _ (mem_kawaharaDomain_iff.mpr ⟨u, hu, rfl⟩)
    rw [inner_l2Space_eq_setIntegral] at hinner
    calc ∫ x, g x • f x ∂volume
        = ∫ x in (unitIntervalOpen : Set ℝ), g x • f x ∂volume := by
          rw [← integral_indicator unitIntervalOpen.isOpen.measurableSet]
          congr 1; symm
          exact Set.indicator_eq_self.2 <|
            (Function.support_smul_subset_left g fun x ↦ f x).trans
              ((subset_tsupport g).trans hgs)
      _ = 0 := by
          rw [← hinner]
          refine integral_congr_ae ?_
          filter_upwards [valueHkL_ofContDiffHk_ae 5 g (hg.of_le (by simp))] with x hx
          simp [u, hx]
  exact Filter.EventuallyEq.trans hzero
    (Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))).symm

private lemma peelInnerLIE_symm_zero (c : ℝ) :
    (peelInnerLIE 0).symm c = (ContinuousLinearMap.id ℝ ℝ).smulRight c := by
  rw [LinearIsometryEquiv.symm_apply_eq, peelInnerLIE_zero]
  change c = (1 : ℝ) • c; simp

private lemma peelInnerLIE_symm_succ (j : ℕ) (M : TauCeti.IteratedGradient ℝ (j + 1)) :
    (peelInnerLIE (j + 1)).symm M =
      (peelInnerLIE j).symm.toLinearIsometry.toContinuousLinearMap.comp M := by
  rw [LinearIsometryEquiv.symm_apply_eq, peelInnerLIE_succ]
  exact ContinuousLinearMap.ext fun _ ↦ by simp

private lemma memLp_volterraFun (g : L2Space) :
    MemLp (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, (g : ℝ → ℝ) s) 2
      (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  have hbound := TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := 2)
    one_le_two (integrableOn_l2Space g) (Set.left_mem_Icc.mpr zero_le_one)
  exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top g))

private lemma norm_toLp_volterraFun_le (g : L2Space) :
    ‖(memLp_volterraFun g).toLp (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, (g : ℝ → ℝ) s)‖ ≤ ‖g‖ := by
  have hbound := TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := 2)
    one_le_two (integrableOn_l2Space g) (Set.left_mem_Icc.mpr zero_le_one)
  have h1 : ENNReal.ofReal ((1 : ℝ) - 0) = 1 := by simp
  rw [h1, one_mul] at hbound
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) hbound

private lemma hasWeakFDerivOn_volterraFun (g : L2Space) :
    TauCeti.HasWeakFDerivOn volume unitIntervalOpen
      ((memLp_volterraFun g).toLp (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, (g : ℝ → ℝ) s))
      (fun x ↦ innerSL ℝ (g x)) := by
  have hline := TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_l2Space g)
  have hf : TauCeti.HasWeakFDerivOn volume unitIntervalOpen
      (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, (g : ℝ → ℝ) s) (fun x ↦ innerSL ℝ (g x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv := hline.smul_direction v
    rw [smul_eq_mul, mul_one] at hv
    exact hv.congr_ae_deriv (Filter.Eventually.of_forall fun _ ↦ by simp)
  exact hf.congr_ae (memLp_volterraFun g).coeFn_toLp.symm

private lemma intervalIntegral_l2_sub (g : L2Space) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IntervalIntegrable (g : ℝ → ℝ) volume 0 x :=
  (((integrableOn_l2Space g).congr_set_ae Ioo_ae_eq_Icc.symm).mono_set
    (by rw [Set.uIcc_of_le hx.1.le]; exact Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable

private def ofH1L : H1Space →L[ℝ] HkSpace 1 := ContinuousLinearMap.id ℝ H1Space

private lemma valueHkL_ofH1L (u : H1Space) : valueHkL 1 (ofH1L u) = TauCeti.W1p.value u :=
  (valueHkL_apply 1 _).trans (TauCeti.Wkp.value_one u)

private lemma hkOneToH1L_ofH1L (u : H1Space) : hkOneToH1L (ofH1L u) = u := by
  apply TauCeti.W1p.ext_value
  rw [value_hkOneToH1L, ← valueHkL_apply, valueHkL_ofH1L]

private def volterraW1pL : L2Space →L[ℝ] H1Space :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ TauCeti.W1p.mk
        ((memLp_volterraFun g).toLp (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, (g : ℝ → ℝ) s))
        g (hasWeakFDerivOn_volterraFun g)
      map_add' := fun f g ↦ by
        apply TauCeti.W1p.ext_value
        rw [TauCeti.W1p.value_mk, ← TauCeti.W1p.valueL_apply, map_add,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.value_mk, TauCeti.W1p.value_mk]
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_volterraFun (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_volterraFun f).toLp _) ((memLp_volterraFun g).toLp _),
          (memLp_volterraFun f).coeFn_toLp, (memLp_volterraFun g).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x hx1 hxadd hxf hxg hxI
        rw [hx1, hxadd, Pi.add_apply, hxf, hxg]
        have heq : ∫ s in (0 : ℝ)..x, ((f + g : L2Space) : ℝ → ℝ) s =
            ∫ s in (0 : ℝ)..x, ((f : ℝ → ℝ) s + (g : ℝ → ℝ) s) := by
          rw [intervalIntegral.integral_of_le hxI.1.le, intervalIntegral.integral_of_le hxI.1.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
            (Set.Ioo_subset_Ioo_right hxI.2.le) (Lp.coeFn_add f g))
        rw [heq, intervalIntegral.integral_add (intervalIntegral_l2_sub f hxI)
          (intervalIntegral_l2_sub g hxI)]
      map_smul' := fun c g ↦ by
        apply TauCeti.W1p.ext_value
        rw [RingHom.id_apply, TauCeti.W1p.value_mk, ← TauCeti.W1p.valueL_apply, map_smul,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.value_mk]
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_volterraFun (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_volterraFun g).toLp _), (memLp_volterraFun g).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x hx1 hxsm hxg hxI
        rw [hx1, hxsm, Pi.smul_apply, smul_eq_mul, hxg]
        have heq : ∫ s in (0 : ℝ)..x, ((c • g : L2Space) : ℝ → ℝ) s =
            ∫ s in (0 : ℝ)..x, c * (g : ℝ → ℝ) s := by
          rw [intervalIntegral.integral_of_le hxI.1.le, intervalIntegral.integral_of_le hxI.1.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
            (Set.Ioo_subset_Ioo_right hxI.2.le) (Lp.coeFn_smul c g))
        rw [heq, intervalIntegral.integral_const_mul] }
    (Real.sqrt 2)
    (fun g ↦ by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      change ‖TauCeti.W1p.mk _ g _‖ ^ 2 ≤ (Real.sqrt 2 * ‖g‖) ^ 2
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
        TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_volterraFun_le g) 2])

/-- Bounded Volterra antiderivative operator `(volterraH1L g)(x) = ∫_0^x g(s) ds` from `L²(I)`
into `H¹(I)`. -/
def volterraH1L : L2Space →L[ℝ] HkSpace 1 := ofH1L.comp volterraW1pL

private lemma value_volterraW1pL (g : L2Space) :
    TauCeti.W1p.value (volterraW1pL g) =
      (memLp_volterraFun g).toLp (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, (g : ℝ → ℝ) s) :=
  TauCeti.W1p.value_mk _ _ _

private lemma gradient_volterraW1pL (g : L2Space) :
    TauCeti.W1p.gradient (volterraW1pL g) = g :=
  TauCeti.W1p.gradient_mk _ _ _

private lemma value_volterraH1L_ae (g : L2Space) :
    (valueHkL 1 (volterraH1L g) : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ ∫ s in (0 : ℝ)..x, (g : ℝ → ℝ) s := by
  change (valueHkL 1 (ofH1L (volterraW1pL g)) : ℝ → ℝ) =ᵐ[_] _
  rw [valueHkL_ofH1L, value_volterraW1pL]
  exact (memLp_volterraFun g).coeFn_toLp

private lemma traceZeroL_volterraH1L (g : L2Space) :
    traceZeroL 0 1 zero_lt_one (volterraH1L g) = 0 := by
  let w : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ ∫ s in (0 : ℝ)..(x : ℝ), (g : ℝ → ℝ) s,
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (integrableOn_l2Space g) (Set.left_mem_Icc.mpr zero_le_one)).domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one_real
      (iteratedH1L 0 1 zero_lt_one (volterraH1L g)) = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, value_iteratedH1L, iteratedDerivLpL_zero]
    filter_upwards [value_volterraH1L_ae g, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht]
    change _ = ∫ s in (0 : ℝ)..(Set.projIcc 0 1 zero_le_one t : ℝ), (g : ℝ → ℝ) s
    rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]
  rw [traceZeroL_apply, iteratedRepL_def, hrep]
  change ∫ s in (0 : ℝ)..(leftEnd : ℝ), (g : ℝ → ℝ) s = 0
  rw [coe_leftEnd, intervalIntegral.integral_same]

private lemma norm_compLpL_peelSymm_le (j : ℕ) (w : HkSpace (j + 1)) :
    ‖(peelInnerLIE j).symm.toLinearIsometry.toContinuousLinearMap.compLpL 2
        (volume.restrict (unitIntervalOpen : Set ℝ))
        (TauCeti.Wkp.iteratedGradient j w)‖ ≤ ‖w‖ := by
  let emb := (peelInnerLIE j).symm.toLinearIsometry.toContinuousLinearMap.compLpL 2
    (volume.restrict (unitIntervalOpen : Set ℝ))
  calc ‖emb (TauCeti.Wkp.iteratedGradient j w)‖
      ≤ ‖emb‖ * ‖TauCeti.Wkp.iteratedGradient j w‖ := emb.le_opNorm _
    _ ≤ 1 * ‖TauCeti.Wkp.iteratedGradient j w‖ := by
        gcongr
        exact (ContinuousLinearMap.norm_compLpL_le (p := 2)
          (μ := volume.restrict (unitIntervalOpen : Set ℝ))
          (L := (peelInnerLIE j).symm.toLinearIsometry.toContinuousLinearMap)).trans
          (peelInnerLIE j).symm.toLinearIsometry.norm_toContinuousLinearMap_le
    _ ≤ ‖w‖ := by rw [one_mul]; exact TauCeti.Wkp.norm_iteratedGradient_le j w

private inductive VolterraData : ℕ → Type where
  | zero (L : HkSpace 0 →L[ℝ] HkSpace 1)
      (hgrad : ∀ g : HkSpace 0, TauCeti.Wkp.iteratedGradient 0 (L g) = g) : VolterraData 0
  | succ {k : ℕ} (prev : VolterraData k) (L : HkSpace (k + 1) →L[ℝ] HkSpace (k + 2))
      (hval : ∀ w : HkSpace (k + 1),
        valueHkL (k + 2) (L w) = valueHkL 1 (volterraH1L (valueHkL (k + 1) w)))
      (hgrad : ∀ w : HkSpace (k + 1),
        TauCeti.Wkp.iteratedGradient (k + 1) (L w) =
          (peelInnerLIE k).symm.toLinearIsometry.toContinuousLinearMap.compLpL 2
            (volume.restrict (unitIntervalOpen : Set ℝ))
            (TauCeti.Wkp.iteratedGradient k w)) : VolterraData (k + 1)

private def VolterraData.map : ∀ {k : ℕ}, VolterraData k → (HkSpace k →L[ℝ] HkSpace (k + 1))
  | 0, .zero L _ => L
  | _ + 1, .succ _ L _ _ => L

private def buildVolterraData : (k : ℕ) → VolterraData k
  | 0 => .zero volterraH1L fun g ↦
      (TauCeti.Wkp.iteratedGradient_zero (mu := volume) (Omega := unitIntervalOpen)
        (p := 2) (volterraW1pL g)).trans (gradient_volterraW1pL g)
  | 1 =>
      let emb0 := (peelInnerLIE 0).symm.toLinearIsometry.toContinuousLinearMap.compLpL 2
        (volume.restrict (unitIntervalOpen : Set ℝ))
      let mkFun : HkSpace 1 → HkSpace 2 := fun w ↦
        TauCeti.Wkp.mk 0 (volterraH1L (valueHkL 1 w))
          (emb0 (TauCeti.Wkp.iteratedGradient 0 w)) (by
            have hg1 : TauCeti.Wkp.iteratedGradient 0 (volterraH1L (valueHkL 1 w)) =
                TauCeti.Wkp.value 1 w := by
              rw [valueHkL_apply]
              exact (TauCeti.Wkp.iteratedGradient_zero (mu := volume) (Omega := unitIntervalOpen)
                (p := 2) (volterraW1pL (TauCeti.Wkp.value 1 w))).trans (gradient_volterraW1pL _)
            rw [hg1]
            refine (TauCeti.Wkp.hasWeakFDerivOn_value w).congr_ae_deriv ?_
            filter_upwards [
              (peelInnerLIE 0).symm.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL
                (μ := volume.restrict (unitIntervalOpen : Set ℝ)) (p := 2)
                (TauCeti.Wkp.iteratedGradient 0 w)] with x hx
            refine ContinuousLinearMap.ext fun v ↦ ?_
            rw [hx, LinearIsometry.coe_toContinuousLinearMap,
              LinearIsometryEquiv.coe_toLinearIsometry, peelInnerLIE_symm_zero]; simp)
      have hnorm : ∀ w : HkSpace 1, ‖mkFun w‖ ≤ (‖volterraH1L‖ + 1) * ‖w‖ := fun w ↦ by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 (mkFun w),
          TauCeti.Wkp.lowerOrder_mk, TauCeti.Wkp.iteratedGradient_mk]
        have h1 : ‖volterraH1L (valueHkL 1 w)‖ ≤ ‖volterraH1L‖ * ‖w‖ :=
          (volterraH1L.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_valueHkL_apply_le 1 w) (norm_nonneg _))
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
          pow_le_pow_left₀ (norm_nonneg _) (norm_compLpL_peelSymm_le 0 w) 2,
          norm_nonneg volterraH1L, norm_nonneg w]
      have hmk : ∀ w, TauCeti.Wkp.lowerOrder 1 (mkFun w) = volterraH1L (valueHkL 1 w) :=
        fun _ ↦ TauCeti.Wkp.lowerOrder_mk _ _ _ _
      let L1 : HkSpace 1 →L[ℝ] HkSpace 2 := LinearMap.mkContinuous
        { toFun := mkFun
          map_add' := fun u v ↦ TauCeti.Wkp.ext_lowerOrder 1 <| by
            rw [← TauCeti.Wkp.lowerOrderL_apply 1 (mkFun u + mkFun v), map_add,
              TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
              hmk (u + v), hmk u, hmk v, map_add, map_add]
          map_smul' := fun c u ↦ TauCeti.Wkp.ext_lowerOrder 1 <| by
            rw [RingHom.id_apply, ← TauCeti.Wkp.lowerOrderL_apply 1 (c • mkFun u), map_smul,
              TauCeti.Wkp.lowerOrderL_apply, hmk (c • u), hmk u, map_smul, map_smul] }
        (‖volterraH1L‖ + 1) hnorm
      .succ (buildVolterraData 0) L1
        (fun w ↦ by
          change valueHkL 2 (mkFun w) = _
          rw [valueHkL_apply, valueHkL_apply, TauCeti.Wkp.value_mk])
        (fun _ ↦ TauCeti.Wkp.iteratedGradient_mk _ _ _ _)
  | k + 2 =>
      match buildVolterraData (k + 1) with
      | .succ _ prevL hprev_val hprev_grad =>
        let emb := (peelInnerLIE (k + 1)).symm.toLinearIsometry.toContinuousLinearMap.compLpL 2
          (volume.restrict (unitIntervalOpen : Set ℝ))
        let mkFun : HkSpace (k + 2) → HkSpace (k + 3) := fun w ↦
          TauCeti.Wkp.mk (k + 1) (prevL (lowerOrderHkL (k + 1) w))
            (emb (TauCeti.Wkp.iteratedGradient (k + 1) w)) (by
              have hbase : TauCeti.HasWeakFDerivOn volume unitIntervalOpen
                  (TauCeti.Wkp.iteratedGradient k (lowerOrderHkL (k + 1) w))
                  (TauCeti.Wkp.iteratedGradient (k + 1) w) := by
                rw [lowerOrderHkL_apply]; exact TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient k w
              rw [hprev_grad (lowerOrderHkL (k + 1) w)]
              have hcomp := hbase.clm_comp
                (peelInnerLIE k).symm.toLinearIsometry.toContinuousLinearMap
              refine (hcomp.congr_ae
                ((peelInnerLIE k).symm.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL
                  (TauCeti.Wkp.iteratedGradient k (lowerOrderHkL (k + 1) w))).symm).congr_ae_deriv
                ?_
              filter_upwards [
                (peelInnerLIE (k + 1)).symm.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL
                (TauCeti.Wkp.iteratedGradient (k + 1) w)] with x hx
              rw [hx, LinearIsometry.coe_toContinuousLinearMap,
                LinearIsometryEquiv.coe_toLinearIsometry, peelInnerLIE_symm_succ])
        have hnorm : ∀ w : HkSpace (k + 2), ‖mkFun w‖ ≤ (‖prevL‖ + 1) * ‖w‖ := fun w ↦ by
          refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
          rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 2)
              (mkFun w),
            TauCeti.Wkp.lowerOrder_mk, TauCeti.Wkp.iteratedGradient_mk]
          have h1 : ‖prevL (lowerOrderHkL (k + 1) w)‖ ≤ ‖prevL‖ * ‖w‖ :=
            (prevL.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (by rw [lowerOrderHkL_apply]; exact TauCeti.Wkp.norm_lowerOrder_le (k + 1) w)
              (norm_nonneg _))
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
            pow_le_pow_left₀ (norm_nonneg _) (norm_compLpL_peelSymm_le (k + 1) w) 2,
            norm_nonneg prevL, norm_nonneg w]
        have hmk : ∀ w,
            TauCeti.Wkp.lowerOrder (k + 2) (mkFun w) = prevL (lowerOrderHkL (k + 1) w) :=
          fun _ ↦ TauCeti.Wkp.lowerOrder_mk _ _ _ _
        let L : HkSpace (k + 2) →L[ℝ] HkSpace (k + 3) := LinearMap.mkContinuous
          { toFun := mkFun
            map_add' := fun u v ↦ TauCeti.Wkp.ext_lowerOrder (k + 2) <| by
              rw [← TauCeti.Wkp.lowerOrderL_apply (k + 2) (mkFun u + mkFun v), map_add,
                TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
                hmk (u + v), hmk u, hmk v, map_add, map_add]
            map_smul' := fun c u ↦ TauCeti.Wkp.ext_lowerOrder (k + 2) <| by
              rw [RingHom.id_apply,
                ← TauCeti.Wkp.lowerOrderL_apply (k + 2) (c • mkFun u), map_smul,
                TauCeti.Wkp.lowerOrderL_apply, hmk (c • u), hmk u, map_smul, map_smul] }
          (‖prevL‖ + 1) hnorm
        .succ (buildVolterraData (k + 1)) L
          (fun w ↦ by
            change valueHkL (k + 3) (mkFun w) = _
            rw [valueHkL_apply, TauCeti.Wkp.value_mk, ← valueHkL_apply,
              hprev_val (lowerOrderHkL (k + 1) w), ← iteratedDerivLpL_zero (k + 1),
              iteratedDerivLpL_lowerOrderHkL 0 (k + 1) (Nat.zero_le _) w, iteratedDerivLpL_zero])
          (fun _ ↦ TauCeti.Wkp.iteratedGradient_mk _ _ _ _)

/-- Bounded Volterra antiderivative operator `H^k(I) →L[ℝ] H^{k+1}(I)` with zero trace at `0`. -/
def volterraHk (k : ℕ) : HkSpace k →L[ℝ] HkSpace (k + 1) := (buildVolterraData k).map

private lemma valueHkL_volterraHk (k : ℕ) (w : HkSpace k) :
    valueHkL (k + 1) (volterraHk k w) = valueHkL 1 (volterraH1L (valueHkL k w)) := by
  unfold volterraHk
  rcases k with _ | k
  · dsimp only [buildVolterraData, VolterraData.map]
    rw [valueHkL_apply 0 w, TauCeti.Wkp.value_zero]
  · rcases buildVolterraData (k + 1) with _ | ⟨_, _, hval, _⟩; exact hval w

/-- `derivStepL k` is a left inverse to `volterraHk k` at every Sobolev order. -/
theorem derivStepL_volterraHk (k : ℕ) (w : HkSpace k) :
    derivStepL k (volterraHk k w) = w := by
  apply valueHkL_injective k
  rw [valueHkL_apply, value_derivStepL k (volterraHk k w)]
  have htoH1 : toH1L (k + 1) (Nat.succ_pos k) (volterraHk k w) = volterraW1pL (valueHkL k w) := by
    apply TauCeti.W1p.ext_value
    rw [value_toH1L, ← valueHkL_apply, valueHkL_volterraHk k w]
    exact valueHkL_ofH1L (volterraW1pL (valueHkL k w))
  rw [htoH1, gradient_volterraW1pL]

/-- `volterraHk k w` vanishes at the left endpoint `x = 0`. -/
theorem traceZeroL_zero_volterraHk (k : ℕ) (w : HkSpace k) :
    traceZeroL 0 (k + 1) (Nat.succ_pos k) (volterraHk k w) = 0 := by
  have htoH1 : iteratedH1L 0 (k + 1) (Nat.succ_pos k) (volterraHk k w) =
      iteratedH1L 0 1 zero_lt_one (volterraH1L (valueHkL k w)) := by
    apply TauCeti.W1p.ext_value
    rw [value_iteratedH1L, value_iteratedH1L, iteratedDerivLpL_zero, iteratedDerivLpL_zero,
      valueHkL_volterraHk]
  rw [traceZeroL_apply, iteratedRepL_def, htoH1, ← iteratedRepL_def, ← traceZeroL_apply]
  exact traceZeroL_volterraH1L (valueHkL k w)

private lemma gradient_real_eq_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    _root_.gradient ψ x = deriv ψ x := by
  apply (InnerProductSpace.toDual ℝ ℝ).injective; refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [_root_.toDual_gradient, ((hψ.differentiable (by simp)) x).hasDerivAt.hasFDerivAt.fderiv]
  simp

private lemma cosh_sinh_bounds :
    (0 : ℝ) ≤ Real.exp 1 ∧
      (∀ x ∈ (unitIntervalOpen : Set ℝ), |Real.cosh x| ≤ Real.exp 1) ∧
      (∀ x ∈ (unitIntervalOpen : Set ℝ), ‖_root_.gradient Real.cosh x‖ ≤ Real.exp 1) ∧
      (∀ x ∈ (unitIntervalOpen : Set ℝ), |Real.sinh x| ≤ Real.exp 1) ∧
      (∀ x ∈ (unitIntervalOpen : Set ℝ), ‖_root_.gradient Real.sinh x‖ ≤ Real.exp 1) := by
  have hc : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |Real.cosh x| ≤ Real.exp 1 := fun x hx ↦ by
    rw [Real.cosh_eq, abs_of_pos (by positivity)]
    linarith [Real.exp_le_exp.mpr hx.2.le, Real.exp_le_exp.mpr (show -x ≤ 1 by linarith [hx.1])]
  have hs : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |Real.sinh x| ≤ Real.exp 1 := fun x hx ↦ by
    rw [abs_of_pos (Real.sinh_pos_iff.mpr hx.1), Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr hx.2.le, Real.exp_pos (-x), Real.exp_pos 1]
  refine ⟨(Real.exp_pos 1).le, hc, fun x hx ↦ ?_, hs, fun x hx ↦ ?_⟩
  · rw [gradient_real_eq_deriv Real.contDiff_cosh x, Real.deriv_cosh, Real.norm_eq_abs]
    exact hs x hx
  · rw [gradient_real_eq_deriv Real.contDiff_sinh x, Real.deriv_sinh, Real.norm_eq_abs]
    exact hc x hx

private def mulCoshW1pL : H1Space →L[ℝ] H1Space :=
  TauCeti.W1p.contDiffSMulL Real.cosh Real.contDiff_cosh cosh_sinh_bounds.1
    cosh_sinh_bounds.2.1 cosh_sinh_bounds.2.2.1

private def mulSinhW1pL : H1Space →L[ℝ] H1Space :=
  TauCeti.W1p.contDiffSMulL Real.sinh Real.contDiff_sinh cosh_sinh_bounds.1
    cosh_sinh_bounds.2.2.2.1 cosh_sinh_bounds.2.2.2.2

private def mulCoshL2 : L2Space →L[ℝ] L2Space :=
  TauCeti.W1p.gradientL.comp (mulCoshW1pL.comp volterraW1pL) -
    TauCeti.W1p.valueL.comp (mulSinhW1pL.comp volterraW1pL)

private def mulSinhL2 : L2Space →L[ℝ] L2Space :=
  TauCeti.W1p.gradientL.comp (mulSinhW1pL.comp volterraW1pL) -
    TauCeti.W1p.valueL.comp (mulCoshW1pL.comp volterraW1pL)

private lemma mulCosh_mulSinh_ae (u : H1Space) :
    ((TauCeti.W1p.value (mulCoshW1pL u) : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ Real.cosh x * (TauCeti.W1p.value u : ℝ → ℝ) x) ∧
    ((TauCeti.W1p.value (mulSinhW1pL u) : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ Real.sinh x * (TauCeti.W1p.value u : ℝ → ℝ) x) ∧
    ((TauCeti.W1p.gradient (mulCoshW1pL u) : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ Real.cosh x * (TauCeti.W1p.gradient u : ℝ → ℝ) x +
        Real.sinh x * (TauCeti.W1p.value u : ℝ → ℝ) x) ∧
    ((TauCeti.W1p.gradient (mulSinhW1pL u) : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ Real.sinh x * (TauCeti.W1p.gradient u : ℝ → ℝ) x +
        Real.cosh x * (TauCeti.W1p.value u : ℝ → ℝ) x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mulCoshW1pL, TauCeti.W1p.contDiffSMulL_apply]
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae Real.contDiff_cosh cosh_sinh_bounds.1
      cosh_sinh_bounds.2.1 cosh_sinh_bounds.2.2.1 u] with x hx using by rw [hx, smul_eq_mul]
  · rw [mulSinhW1pL, TauCeti.W1p.contDiffSMulL_apply]
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae Real.contDiff_sinh cosh_sinh_bounds.1
      cosh_sinh_bounds.2.2.2.1 cosh_sinh_bounds.2.2.2.2 u] with x hx using by rw [hx, smul_eq_mul]
  · rw [mulCoshW1pL, TauCeti.W1p.contDiffSMulL_apply]
    filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae Real.contDiff_cosh cosh_sinh_bounds.1
      cosh_sinh_bounds.2.1 cosh_sinh_bounds.2.2.1 u] with x hx
    rw [hx, gradient_real_eq_deriv Real.contDiff_cosh x, Real.deriv_cosh, smul_eq_mul,
      smul_eq_mul]
    ring
  · rw [mulSinhW1pL, TauCeti.W1p.contDiffSMulL_apply]
    filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae Real.contDiff_sinh cosh_sinh_bounds.1
      cosh_sinh_bounds.2.2.2.1 cosh_sinh_bounds.2.2.2.2 u] with x hx
    rw [hx, gradient_real_eq_deriv Real.contDiff_sinh x, Real.deriv_sinh, smul_eq_mul,
      smul_eq_mul]
    ring

private lemma mulCoshL2_mulSinhL2_ae (g : L2Space) :
    ((mulCoshL2 g : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ Real.cosh x * (g : ℝ → ℝ) x) ∧
    ((mulSinhL2 g : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ Real.sinh x * (g : ℝ → ℝ) x) := by
  obtain ⟨hvC, hvS, hgC, hgS⟩ := mulCosh_mulSinh_ae (volterraW1pL g)
  have h1 : mulCoshL2 g = TauCeti.W1p.gradient (mulCoshW1pL (volterraW1pL g)) -
      TauCeti.W1p.value (mulSinhW1pL (volterraW1pL g)) := by
    rw [mulCoshL2, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
  have h2 : mulSinhL2 g = TauCeti.W1p.gradient (mulSinhW1pL (volterraW1pL g)) -
      TauCeti.W1p.value (mulCoshW1pL (volterraW1pL g)) := by
    rw [mulSinhL2, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
  refine ⟨?_, ?_⟩
  · rw [h1]
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (mulCoshW1pL (volterraW1pL g)))
      (TauCeti.W1p.value (mulSinhW1pL (volterraW1pL g))), hgC, hvS] with x hsub ha hb
    rw [hsub, Pi.sub_apply, ha, hb, gradient_volterraW1pL]; ring
  · rw [h2]
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (mulSinhW1pL (volterraW1pL g)))
      (TauCeti.W1p.value (mulCoshW1pL (volterraW1pL g))), hgS, hvC] with x hsub ha hb
    rw [hsub, Pi.sub_apply, ha, hb, gradient_volterraW1pL]; ring

private lemma traceZeroL_ofH1L_mulSmooth {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {M : ℝ} (hM : 0 ≤ M) (h1 : ∀ x ∈ (unitIntervalOpen : Set ℝ), |ψ x| ≤ M)
    (h2 : ∀ x ∈ (unitIntervalOpen : Set ℝ), ‖_root_.gradient ψ x‖ ≤ M) (u : H1Space) :
    traceZeroL 0 1 zero_lt_one (ofH1L (TauCeti.W1p.contDiffSMulL ψ hψ hM h1 h2 u)) =
      ψ 0 * traceZeroL 0 1 zero_lt_one (ofH1L u) := by
  let U : H1Space := TauCeti.W1p.contDiffSMulL ψ hψ hM h1 h2 u
  let repU : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ ψ (x : ℝ) * iteratedRepL 0 1 zero_lt_one (ofH1L u) x,
      (hψ.continuous.comp continuous_subtype_val).mul
        (iteratedRepL 0 1 zero_lt_one (ofH1L u)).continuous⟩
  have hrep : iteratedRepL 0 1 zero_lt_one (ofH1L U) = repU := by
    rw [iteratedRepL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff,
      value_iteratedH1L, iteratedDerivLpL_zero, valueHkL_ofH1L]
    have hu := iteratedDerivLpL_ae_eq_iteratedRepL 0 1 zero_lt_one (ofH1L u)
    rw [iteratedDerivLpL_zero, valueHkL_ofH1L] at hu
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hM h1 h2 u, hu,
      ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 htI
    dsimp only [U]; rw [TauCeti.W1p.contDiffSMulL_apply, ht1, smul_eq_mul, ht2]
    change _ = ψ (Set.projIcc 0 1 zero_le_one t : ℝ) * _
    rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]
  rw [traceZeroL_apply, hrep]
  change ψ (leftEnd : ℝ) * iteratedRepL 0 1 zero_lt_one (ofH1L u) leftEnd = _
  rw [coe_leftEnd, ← traceZeroL_apply]

private def particularH2L : L2Space →L[ℝ] HkSpace 2 :=
  let A : L2Space →L[ℝ] H1Space := volterraW1pL.comp mulCoshL2
  let B : L2Space →L[ℝ] H1Space := volterraW1pL.comp mulSinhL2
  (volterraHk 1).comp (ofH1L.comp (-mulCoshW1pL.comp A + mulSinhW1pL.comp B))

private lemma hkOne_eq_of_deriv_and_traceZero {u v : HkSpace 1}
    (h0 : traceZeroL 0 1 zero_lt_one u = traceZeroL 0 1 zero_lt_one v)
    (hd : derivStepL 0 u = derivStepL 0 v) : u = v := by
  have hrep : iteratedRepL 0 1 zero_lt_one u = iteratedRepL 0 1 zero_lt_one v := by
    ext x
    have hftc_u := integral_iteratedDerivLpL_eq_iteratedRepL_sub 0 1 zero_lt_one u leftEnd x
    have hftc_v := integral_iteratedDerivLpL_eq_iteratedRepL_sub 0 1 zero_lt_one v leftEnd x
    rw [iteratedDerivLpL_succ_succ, hd, ← iteratedDerivLpL_succ_succ 0 0 le_rfl v] at hftc_u
    rw [traceZeroL_apply, traceZeroL_apply] at h0; linarith
  apply valueHkL_injective 1; apply Lp.ext_iff.mpr
  filter_upwards [iteratedDerivLpL_ae_eq_iteratedRepL 0 1 zero_lt_one u,
    iteratedDerivLpL_ae_eq_iteratedRepL 0 1 zero_lt_one v] with t htu htv
  rw [iteratedDerivLpL_zero] at htu htv; rw [htu, htv, hrep]

private lemma particularH2L_eq (g : L2Space) :
    valueHkL 2 (particularH2L g) - iteratedDerivLpL 2 2 le_rfl (particularH2L g) = g := by
  let A : H1Space := volterraW1pL (mulCoshL2 g)
  let B : H1Space := volterraW1pL (mulSinhL2 g)
  let w1 : H1Space := -mulCoshW1pL A + mulSinhW1pL B
  let Z : H1Space := -mulSinhW1pL A + mulCoshW1pL B
  obtain ⟨hvCA, hvSA, hgCA, hgSA⟩ := mulCosh_mulSinh_ae A
  obtain ⟨hvCB, hvSB, hgCB, hgSB⟩ := mulCosh_mulSinh_ae B
  obtain ⟨hcG, hsG⟩ := mulCoshL2_mulSinhL2_ae g
  have hZ0 : traceZeroL 0 1 zero_lt_one (ofH1L Z) = 0 := by
    have hA0 : traceZeroL 0 1 zero_lt_one (ofH1L A) = 0 := traceZeroL_volterraH1L _
    have hB0 : traceZeroL 0 1 zero_lt_one (ofH1L B) = 0 := traceZeroL_volterraH1L _
    dsimp only [Z]
    rw [map_add, map_neg, map_add, map_neg, mulSinhW1pL, mulCoshW1pL,
      traceZeroL_ofH1L_mulSmooth Real.contDiff_sinh _ _ _ A,
      traceZeroL_ofH1L_mulSmooth Real.contDiff_cosh _ _ _ B, hA0, hB0]; ring
  have hZd : derivStepL 0 (ofH1L Z) = valueHkL 1 (ofH1L w1) := by
    rw [derivStepL_zero_apply, hkOneToH1L_ofH1L, valueHkL_ofH1L]; apply Lp.ext_iff.mpr
    dsimp only [Z, w1]
    rw [← TauCeti.W1p.gradientL_apply, map_add, map_neg,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply,
      ← TauCeti.W1p.valueL_apply, map_add, map_neg,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    filter_upwards [Lp.coeFn_add (-TauCeti.W1p.gradient (mulSinhW1pL A)) _,
      Lp.coeFn_neg (TauCeti.W1p.gradient (mulSinhW1pL A)), hgSA, hgCB,
      Lp.coeFn_add (-TauCeti.W1p.value (mulCoshW1pL A)) _,
      Lp.coeFn_neg (TauCeti.W1p.value (mulCoshW1pL A)), hvCA, hvSB, hcG, hsG] with x
      ha1 hn1 hdS hdC ha2 hn2 hvC hvS hcA hsB
    rw [ha1, Pi.add_apply, hn1, Pi.neg_apply, hdS, hdC, ha2, Pi.add_apply, hn2, Pi.neg_apply,
      hvC, hvS]
    change -(Real.sinh x * (TauCeti.W1p.gradient A : ℝ → ℝ) x + _) +
      (Real.cosh x * (TauCeti.W1p.gradient B : ℝ → ℝ) x + _) = _
    rw [gradient_volterraW1pL, gradient_volterraW1pL, hcA, hsB]; ring
  have hW_lo : lowerOrderHkL 1 (particularH2L g) = ofH1L Z := by
    apply hkOne_eq_of_deriv_and_traceZero
    · have hrep : iteratedRepL 0 1 zero_lt_one (lowerOrderHkL 1 (particularH2L g)) =
          iteratedRepL 0 2 (by decide) (particularH2L g) := by
        rw [iteratedRepL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff,
          value_iteratedH1L, iteratedDerivLpL_lowerOrderHkL 0 1 (Nat.zero_le 1)]
        exact iteratedDerivLpL_ae_eq_iteratedRepL 0 2 (by decide) (particularH2L g)
      rw [traceZeroL_apply, hrep, ← traceZeroL_apply, hZ0]
      exact traceZeroL_zero_volterraHk 1 (ofH1L w1)
    · have h0 := (valueHkL_apply 0 (derivStepL 0 (lowerOrderHkL 1 (particularH2L g)))).trans
        (TauCeti.Wkp.value_zero _)
      rw [← h0, ← iteratedDerivLpL_zero 0, ← iteratedDerivLpL_succ_succ 0 0 le_rfl,
        iteratedDerivLpL_lowerOrderHkL 1 1 le_rfl, iteratedDerivLpL_succ_succ,
        iteratedDerivLpL_zero]
      change valueHkL 1 (derivStepL 1 (volterraHk 1 (ofH1L w1))) = derivStepL 0 (ofH1L Z)
      rw [derivStepL_volterraHk 1 (ofH1L w1), hZd]
  have hvalW : valueHkL 2 (particularH2L g) = TauCeti.W1p.value Z := by
    rw [← iteratedDerivLpL_zero 2, ← iteratedDerivLpL_lowerOrderHkL 0 1 (Nat.zero_le 1),
      iteratedDerivLpL_zero, hW_lo, valueHkL_ofH1L]
  have hd2W : iteratedDerivLpL 2 2 le_rfl (particularH2L g) = TauCeti.W1p.gradient w1 := by
    rw [iteratedDerivLpL_succ_succ, iteratedDerivLpL_succ_succ, iteratedDerivLpL_zero,
      valueHkL_apply, TauCeti.Wkp.value_zero]
    change derivStepL 0 (derivStepL 1 (volterraHk 1 (ofH1L w1))) = _
    rw [derivStepL_volterraHk 1 (ofH1L w1), derivStepL_zero_apply, hkOneToH1L_ofH1L]
  rw [hvalW, hd2W]; apply Lp.ext_iff.mpr; dsimp only [Z, w1]
  rw [← TauCeti.W1p.valueL_apply, map_add, map_neg,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
    ← TauCeti.W1p.gradientL_apply, map_add, map_neg,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  filter_upwards [
    Lp.coeFn_sub (-TauCeti.W1p.value (mulSinhW1pL A) + TauCeti.W1p.value (mulCoshW1pL B))
      (-TauCeti.W1p.gradient (mulCoshW1pL A) + TauCeti.W1p.gradient (mulSinhW1pL B)),
    Lp.coeFn_add (-TauCeti.W1p.value (mulSinhW1pL A)) _,
    Lp.coeFn_neg (TauCeti.W1p.value (mulSinhW1pL A)), hvSA, hvCB,
    Lp.coeFn_add (-TauCeti.W1p.gradient (mulCoshW1pL A)) _,
    Lp.coeFn_neg (TauCeti.W1p.gradient (mulCoshW1pL A)), hgCA, hgSB, hcG, hsG] with x
    hsub ha1 hn1 hvS hvC ha2 hn2 hdC hdS hcA hsB
  rw [hsub, Pi.sub_apply, ha1, Pi.add_apply, hn1, Pi.neg_apply, hvS, hvC,
    ha2, Pi.add_apply, hn2, Pi.neg_apply, hdC, hdS]
  change _ - (-(Real.cosh x * (TauCeti.W1p.gradient A : ℝ → ℝ) x + _) +
    (Real.sinh x * (TauCeti.W1p.gradient B : ℝ → ℝ) x + _)) = _
  rw [gradient_volterraW1pL, gradient_volterraW1pL, hcA, hsB]
  linear_combination (g : ℝ → ℝ) x * Real.cosh_sq_sub_sinh_sq x

private def rawInvKawaharaL : L2Space →L[ℝ] HkSpace 5 :=
  (volterraHk 4).comp ((volterraHk 3).comp ((volterraHk 2).comp particularH2L))

private lemma rawInvKawaharaL_diff (g : L2Space) :
    kawaharaDiffL (rawInvKawaharaL g) = -g := by
  have hd3 : derivStepL 2 (derivStepL 3 (derivStepL 4 (rawInvKawaharaL g))) =
      particularH2L g := by
    change derivStepL 2 (derivStepL 3 (derivStepL 4
      (volterraHk 4 (volterraHk 3 (volterraHk 2 (particularH2L g)))))) = _
    rw [derivStepL_volterraHk, derivStepL_volterraHk, derivStepL_volterraHk]
  have h3 : iteratedDerivLpL 3 5 (by decide) (rawInvKawaharaL g) =
      valueHkL 2 (particularH2L g) := by
    rw [iteratedDerivLpL_succ_succ, iteratedDerivLpL_succ_succ, iteratedDerivLpL_succ_succ,
      iteratedDerivLpL_zero, hd3]
  have h5 : iteratedDerivLpL 5 5 le_rfl (rawInvKawaharaL g) =
      iteratedDerivLpL 2 2 le_rfl (particularH2L g) := by
    rw [iteratedDerivLpL_succ_succ, iteratedDerivLpL_succ_succ, iteratedDerivLpL_succ_succ, hd3]
  rw [kawaharaDiffL_apply, h3, h5]
  have heq := congrArg Neg.neg (particularH2L_eq g)
  rw [neg_sub] at heq; rwa [sub_eq_add_neg, add_comm] at heq

private lemma rawInvKawaharaL_traces_zero (g : L2Space) :
    traceZeroL 0 5 (by decide) (rawInvKawaharaL g) = 0 ∧
      traceZeroL 1 5 (by decide) (rawInvKawaharaL g) = 0 ∧
      traceZeroL 2 5 (by decide) (rawInvKawaharaL g) = 0 := by
  refine ⟨traceZeroL_zero_volterraHk 4 _, ?_, ?_⟩
  · rw [traceZeroL_succ_succ]
    change traceZeroL 0 4 (by decide) (derivStepL 4 (volterraHk 4 _)) = 0
    rw [derivStepL_volterraHk]; exact traceZeroL_zero_volterraHk 3 _
  · rw [traceZeroL_succ_succ, traceZeroL_succ_succ]
    change traceZeroL 0 3 (by decide) (derivStepL 3 (derivStepL 4
      (volterraHk 4 (volterraHk 3 (volterraHk 2 (particularH2L g)))))) = 0
    rw [derivStepL_volterraHk, derivStepL_volterraHk]; exact traceZeroL_zero_volterraHk 2 _

private def homBasis2 : HkSpace 5 := ofContDiffHk 5 (fun x ↦ x ^ 2 / 2) (by fun_prop)
private def homBasis3 : HkSpace 5 :=
  ofContDiffHk 5 (fun x ↦ Real.cosh x - 1) (Real.contDiff_cosh.sub contDiff_const)
private def homBasis4 : HkSpace 5 :=
  ofContDiffHk 5 (fun x ↦ Real.sinh x - x) (Real.contDiff_sinh.sub contDiff_id)

private lemma homBasis_traces_and_diff :
    traceZeroL 0 5 (by decide) homBasis2 = 0 ∧ traceZeroL 1 5 (by decide) homBasis2 = 0 ∧
    traceZeroL 2 5 (by decide) homBasis2 = 1 ∧ traceOneL 0 5 (by decide) homBasis2 = 1 / 2 ∧
    traceOneL 1 5 (by decide) homBasis2 = 1 ∧ traceOneL 2 5 (by decide) homBasis2 = 1 ∧
    kawaharaDiffL homBasis2 = 0 ∧
    traceZeroL 0 5 (by decide) homBasis3 = 0 ∧ traceZeroL 1 5 (by decide) homBasis3 = 0 ∧
    traceZeroL 2 5 (by decide) homBasis3 = 1 ∧
    traceOneL 0 5 (by decide) homBasis3 = Real.cosh 1 - 1 ∧
    traceOneL 1 5 (by decide) homBasis3 = Real.sinh 1 ∧
    traceOneL 2 5 (by decide) homBasis3 = Real.cosh 1 ∧ kawaharaDiffL homBasis3 = 0 ∧
    traceZeroL 0 5 (by decide) homBasis4 = 0 ∧ traceZeroL 1 5 (by decide) homBasis4 = 0 ∧
    traceZeroL 2 5 (by decide) homBasis4 = 0 ∧
    traceOneL 0 5 (by decide) homBasis4 = Real.sinh 1 - 1 ∧
    traceOneL 1 5 (by decide) homBasis4 = Real.cosh 1 - 1 ∧
    traceOneL 2 5 (by decide) homBasis4 = Real.sinh 1 ∧ kawaharaDiffL homBasis4 = 0 := by
  have hdq : deriv (fun x : ℝ ↦ x ^ 2 / 2) = fun x ↦ x := by
    ext x; rw [((hasDerivAt_pow 2 x).div_const 2).deriv]; norm_num
  have hdc : deriv (fun x : ℝ ↦ Real.cosh x - 1) = Real.sinh := by
    ext x; exact ((Real.hasDerivAt_cosh x).sub_const 1).deriv
  have hds : deriv (fun x : ℝ ↦ Real.sinh x - x) = fun x ↦ Real.cosh x - 1 := by
    ext x; exact ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).deriv
  have hd2_2 : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2 / 2) = fun _ ↦ 1 := by
    rw [iteratedDeriv_succ', hdq, iteratedDeriv_one]; ext x; exact deriv_id x
  have hd3_2 : iteratedDeriv 3 (fun x : ℝ ↦ x ^ 2 / 2) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, hd2_2]; ext x; exact deriv_const x 1
  have hd5_2 : iteratedDeriv 5 (fun x : ℝ ↦ x ^ 2 / 2) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, show iteratedDeriv 4 (fun x : ℝ ↦ x ^ 2 / 2) = fun _ ↦ 0 by
      rw [iteratedDeriv_succ, hd3_2]; ext x; exact deriv_const x 0]
    ext x; exact deriv_const x 0
  have hd1_3 : iteratedDeriv 1 (fun x : ℝ ↦ Real.cosh x - 1) = Real.sinh := by
    rw [iteratedDeriv_one, hdc]
  have hd2_3 : iteratedDeriv 2 (fun x : ℝ ↦ Real.cosh x - 1) = Real.cosh := by
    rw [iteratedDeriv_succ, hd1_3, Real.deriv_sinh]
  have hd3_3 : iteratedDeriv 3 (fun x : ℝ ↦ Real.cosh x - 1) = Real.sinh := by
    rw [iteratedDeriv_succ, hd2_3, Real.deriv_cosh]
  have hd4_3 : iteratedDeriv 4 (fun x : ℝ ↦ Real.cosh x - 1) = Real.cosh := by
    rw [iteratedDeriv_succ, hd3_3, Real.deriv_sinh]
  have hd5_3 : iteratedDeriv 5 (fun x : ℝ ↦ Real.cosh x - 1) = Real.sinh := by
    rw [iteratedDeriv_succ, hd4_3, Real.deriv_cosh]
  have hd_4_shift : ∀ j, iteratedDeriv (j + 1) (fun x : ℝ ↦ Real.sinh x - x) =
      iteratedDeriv j (fun x : ℝ ↦ Real.cosh x - 1) := fun j ↦ by rw [iteratedDeriv_succ', hds]
  have hdiff_of : ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ (5 : ℕ) f),
      iteratedDeriv 3 f = iteratedDeriv 5 f → kawaharaDiffL (ofContDiffHk 5 f hf) = 0 := by
    intro f hf heq; rw [kawaharaDiffL_apply]; apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_add (-iteratedDerivLpL 3 5 (by decide) (ofContDiffHk 5 f hf))
        (iteratedDerivLpL 5 5 le_rfl (ofContDiffHk 5 f hf)),
      Lp.coeFn_neg (iteratedDerivLpL 3 5 (by decide) (ofContDiffHk 5 f hf)),
      iteratedDerivLpL_ofContDiffHk_ae 3 5 (by decide) f hf,
      iteratedDerivLpL_ofContDiffHk_ae 5 5 le_rfl f hf,
      Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))] with x ha hn h3 h5 hz
    rw [ha, Pi.add_apply, hn, Pi.neg_apply, h3, h5, heq, hz, Pi.zero_apply, neg_add_cancel]
  refine ⟨by rw [homBasis2, traceZeroL_ofContDiffHk]; simp,
    by rw [homBasis2, traceZeroL_ofContDiffHk, iteratedDeriv_one, hdq],
    by rw [homBasis2, traceZeroL_ofContDiffHk, hd2_2],
    by rw [homBasis2, traceOneL_ofContDiffHk]; norm_num,
    by rw [homBasis2, traceOneL_ofContDiffHk, iteratedDeriv_one, hdq],
    by rw [homBasis2, traceOneL_ofContDiffHk, hd2_2],
    hdiff_of _ _ (hd3_2.trans hd5_2.symm),
    by rw [homBasis3, traceZeroL_ofContDiffHk]; simp,
    by rw [homBasis3, traceZeroL_ofContDiffHk, hd1_3, Real.sinh_zero],
    by rw [homBasis3, traceZeroL_ofContDiffHk, hd2_3, Real.cosh_zero],
    by rw [homBasis3, traceOneL_ofContDiffHk]; simp,
    by rw [homBasis3, traceOneL_ofContDiffHk, hd1_3],
    by rw [homBasis3, traceOneL_ofContDiffHk, hd2_3],
    hdiff_of _ _ (hd3_3.trans hd5_3.symm),
    by rw [homBasis4, traceZeroL_ofContDiffHk]; simp,
    by rw [homBasis4, traceZeroL_ofContDiffHk, hd_4_shift 0]; simp,
    by rw [homBasis4, traceZeroL_ofContDiffHk, hd_4_shift 1, hd1_3, Real.sinh_zero],
    by rw [homBasis4, traceOneL_ofContDiffHk]; simp,
    by rw [homBasis4, traceOneL_ofContDiffHk, hd_4_shift 0]; simp,
    by rw [homBasis4, traceOneL_ofContDiffHk, hd_4_shift 1, hd1_3],
    hdiff_of _ _ (by rw [hd_4_shift 2, hd_4_shift 4, hd2_3, hd4_3])⟩

private def liftCoeff3 (α : ℝ) : HkSpace 5 →L[ℝ] ℝ :=
  let T0 := traceOneL 0 5 (by decide); let T1 := traceOneL 1 5 (by decide)
  let Bα := traceOneL 2 5 (by decide) - α • traceZeroL 2 5 (by decide)
  (kawaharaLiftDet α)⁻¹ • ((Real.sinh 1 - (1 - α) * (Real.cosh 1 - 1)) • ((2 : ℝ) • T0 - T1) -
    (2 * Real.sinh 1 - 1 - Real.cosh 1) • (Bα - (1 - α) • T1))

private def liftCoeff4 (α : ℝ) : HkSpace 5 →L[ℝ] ℝ :=
  let T0 := traceOneL 0 5 (by decide); let T1 := traceOneL 1 5 (by decide)
  let Bα := traceOneL 2 5 (by decide) - α • traceZeroL 2 5 (by decide)
  (kawaharaLiftDet α)⁻¹ • ((2 * Real.cosh 1 - 2 - Real.sinh 1) • (Bα - (1 - α) • T1) -
    ((Real.cosh 1 - α) - (1 - α) * Real.sinh 1) • ((2 : ℝ) • T0 - T1))

private def liftCoeff2 (α : ℝ) : HkSpace 5 →L[ℝ] ℝ :=
  traceOneL 1 5 (by decide) - (Real.sinh 1) • liftCoeff3 α - (Real.cosh 1 - 1) • liftCoeff4 α

private def invL0 (α : ℝ) : L2Space →L[ℝ] HkSpace 5 :=
  (ContinuousLinearMap.id ℝ (HkSpace 5) - (liftCoeff2 α).smulRight homBasis2 -
      (liftCoeff3 α).smulRight homBasis3 -
      (liftCoeff4 α).smulRight homBasis4).comp rawInvKawaharaL

private lemma invL0_apply (α : ℝ) (g : L2Space) :
    invL0 α g = rawInvKawaharaL g - liftCoeff2 α (rawInvKawaharaL g) • homBasis2 -
      liftCoeff3 α (rawInvKawaharaL g) • homBasis3 -
      liftCoeff4 α (rawInvKawaharaL g) • homBasis4 := rfl

private lemma invL0_mem_and_diff {α : ℝ} (hα : |α| < 1) (g : L2Space) :
    invL0 α g ∈ hkAlphaSubmodule α 5 ∧ kawaharaDiffL (invL0 α g) = -g := by
  obtain ⟨hb2_00, hb2_10, hb2_20, hb2_01, hb2_11, hb2_21, hdb2,
    hb3_00, hb3_10, hb3_20, hb3_01, hb3_11, hb3_21, hdb3,
    hb4_00, hb4_10, hb4_20, hb4_01, hb4_11, hb4_21, hdb4⟩ := homBasis_traces_and_diff
  obtain ⟨hw0, hw1, hw2⟩ := rawInvKawaharaL_traces_zero g
  set w := rawInvKawaharaL g; set t0 := traceOneL 0 5 (by decide) w
  set t1 := traceOneL 1 5 (by decide) w; set t2 := traceOneL 2 5 (by decide) w
  set a11 : ℝ := 2 * Real.cosh 1 - 2 - Real.sinh 1
  set a12 : ℝ := 2 * Real.sinh 1 - 1 - Real.cosh 1
  set a21 : ℝ := (Real.cosh 1 - α) - (1 - α) * Real.sinh 1
  set a22 : ℝ := Real.sinh 1 - (1 - α) * (Real.cosh 1 - 1)
  have hdet_eq : a11 * a22 - a12 * a21 = kawaharaLiftDet α := by
    have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    dsimp only [a11, a12, a21, a22]
    rw [kawaharaLiftDet_eq, Real.cosh_eq, Real.sinh_eq, Real.exp_neg 1]; field_simp [he]; ring
  have hdet_ne : kawaharaLiftDet α ≠ 0 := kawaharaLiftDet_ne_zero hα
  have hc3 : liftCoeff3 α w =
      (kawaharaLiftDet α)⁻¹ * (a22 * (2 * t0 - t1) - a12 * (t2 - (1 - α) * t1)) := by
    change (kawaharaLiftDet α)⁻¹ *
      (a22 * (2 * t0 - t1) - a12 * ((t2 - α * traceZeroL 2 5 (by decide) w) - (1 - α) * t1)) = _
    rw [hw2, mul_zero, sub_zero]
  have hc4 : liftCoeff4 α w =
      (kawaharaLiftDet α)⁻¹ * (a11 * (t2 - (1 - α) * t1) - a21 * (2 * t0 - t1)) := by
    change (kawaharaLiftDet α)⁻¹ *
      (a11 * ((t2 - α * traceZeroL 2 5 (by decide) w) - (1 - α) * t1) - a21 * (2 * t0 - t1)) = _
    rw [hw2, mul_zero, sub_zero]
  have hc2 : liftCoeff2 α w =
      t1 - Real.sinh 1 * liftCoeff3 α w - (Real.cosh 1 - 1) * liftCoeff4 α w := rfl
  have hsys1 : a11 * liftCoeff3 α w + a12 * liftCoeff4 α w = 2 * t0 - t1 := by
    rw [hc3, hc4]; field_simp [hdet_ne]; linear_combination (2 * t0 - t1) * hdet_eq
  have hsys2 : a21 * liftCoeff3 α w + a22 * liftCoeff4 α w = t2 - (1 - α) * t1 := by
    rw [hc3, hc4]; field_simp [hdet_ne]; linear_combination (t2 - (1 - α) * t1) * hdet_eq
  rw [invL0_apply]
  refine ⟨(mem_hkAlphaSubmodule_of_three_le_of_le_five (by decide) le_rfl).mpr
      ⟨?_, ?_, ?_, ?_, ?_⟩,
    by simp only [map_sub, map_smul, rawInvKawaharaL_diff g, hdb2, hdb3, hdb4, smul_zero,
      sub_zero]⟩
  · simp only [map_sub, map_smul, smul_eq_mul, hb2_00, hb3_00, hb4_00, mul_zero, sub_zero]
    exact hw0
  · simp only [map_sub, map_smul, smul_eq_mul, hb2_01, hb3_01, hb4_01]
    change t0 - liftCoeff2 α w * (1 / 2) - liftCoeff3 α w * (Real.cosh 1 - 1) -
      liftCoeff4 α w * (Real.sinh 1 - 1) = 0
    rw [hc2]; linear_combination -(1 / 2 : ℝ) * hsys1
  · simp only [map_sub, map_smul, smul_eq_mul, hb2_10, hb3_10, hb4_10, mul_zero, sub_zero]
    exact hw1
  · simp only [map_sub, map_smul, smul_eq_mul, hb2_11, hb3_11, hb4_11]
    change t1 - liftCoeff2 α w * 1 - liftCoeff3 α w * Real.sinh 1 -
      liftCoeff4 α w * (Real.cosh 1 - 1) = 0
    rw [hc2]; ring
  · simp only [map_sub, map_smul, smul_eq_mul, hb2_20, hb3_20, hb4_20, hb2_21, hb3_21, hb4_21]
    change t2 - liftCoeff2 α w * 1 - liftCoeff3 α w * Real.cosh 1 - liftCoeff4 α w * Real.sinh 1 =
      α * (traceZeroL 2 5 (by decide) w - liftCoeff2 α w * 1 - liftCoeff3 α w * 1 -
        liftCoeff4 α w * 0)
    rw [hw2, hc2]; linear_combination -hsys2

attribute [irreducible] invL0

private lemma exists_right_inv_one_add_comp_invL0 {α : ℝ} (hα : |α| < 1) :
    ∃ R : L2Space →L[ℝ] L2Space,
      ((ContinuousLinearMap.id ℝ L2Space) + (valueHkL 5).comp (invL0 α)).comp R =
        ContinuousLinearMap.id ℝ L2Space := by
  let K : L2Space →L[ℝ] L2Space := (valueHkL 5).comp (invL0 α)
  have hcomp5 : IsCompactOperator (valueHkL 5 : HkSpace 5 → L2Space) := by
    have h := isCompactOperator_lowerOrderHkL_four.clm_comp (valueHkL 4)
    refine (show ((valueHkL 4 : HkSpace 4 → L2Space) ∘
        ((lowerOrderHkL 4).toLinearMap : HkSpace 5 → HkSpace 4)) =
        (valueHkL 5 : HkSpace 5 → L2Space) from funext fun u ↦ ?_) ▸ h
    change valueHkL 4 (lowerOrderHkL 4 u) = valueHkL 5 u
    rw [← iteratedDerivLpL_zero 4, iteratedDerivLpL_lowerOrderHkL 0 4 (Nat.zero_le 4),
      iteratedDerivLpL_zero]
  have hK_comp : IsCompactOperator K := hcomp5.comp_clm (invL0 α)
  have hno_eig : ¬ Module.End.HasEigenvalue (K : Module.End ℝ L2Space) (-1 : ℝ) := by
    intro heig
    obtain ⟨g, hg_mem, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
    rw [Module.End.mem_eigenspace_iff] at hg_mem
    have hKg : K g = -g := by simpa using hg_mem
    let u : HkSpace 5 := invL0 α g
    obtain ⟨hu_mem, hu_diff⟩ := invL0_mem_and_diff hα g
    have hvu : valueHkL 5 u = -g := hKg
    have hdu : kawaharaDiffL u = valueHkL 5 u := hu_diff.trans hvu.symm
    have hdiss : ⟪kawaharaOp α ⟨valueHkL 5 u, valueHkL_mem_kawaharaOp_domain hu_mem⟩,
        valueHkL 5 u⟫_ℝ ≤ 0 :=
      (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos (kawaharaOp α)).mp
        (kawaharaOp_isDissipative hα) ⟨valueHkL 5 u, valueHkL_mem_kawaharaOp_domain hu_mem⟩
    rw [kawaharaOp_apply_of_mem, hdu, hvu, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq] at hdiss
    exact hg_ne (norm_eq_zero.mp (by nlinarith [norm_nonneg g]))
  have hres : (-1 : ℝ) ∈ resolventSet ℝ K :=
    (hK_comp.hasEigenvalue_or_mem_resolventSet (by norm_num)).resolve_left hno_eig
  rw [spectrum.mem_resolventSet_iff] at hres
  have heq : algebraMap ℝ (L2Space →L[ℝ] L2Space) (-1) - K = -(1 + K) := by
    rw [map_neg, map_one]; abel
  rw [heq, IsUnit.neg_iff] at hres
  obtain ⟨R, hR⟩ := hres.exists_right_inv
  exact ⟨R, hR⟩

/-- Bounded resolvent `(I - A)⁻¹ : L²(I) →L[ℝ] H⁵(I)` mapping `f ↦ u ∈ H⁵_α(I)` with
`u - A u = f` for `|α| < 1`. -/
def kawaharaResolventOne (α : ℝ) (hα : |α| < 1) : L2Space →L[ℝ] HkSpace 5 :=
  (invL0 α).comp (exists_right_inv_one_add_comp_invL0 hα).choose

/-- Every value of `kawaharaResolventOne α hα` lies in `H⁵_α(I)`. -/
theorem kawaharaResolventOne_mem_hkAlphaSubmodule {α : ℝ} (hα : |α| < 1) (f : L2Space) :
    kawaharaResolventOne α hα f ∈ hkAlphaSubmodule α 5 :=
  (invL0_mem_and_diff hα ((exists_right_inv_one_add_comp_invL0 hα).choose f)).1

/-- Right-inverse identity `(I - A)(kawaharaResolventOne α hα f) = f` on `L²(I)`. -/
theorem kawaharaResolventOne_right_inv {α : ℝ} (hα : |α| < 1) (f : L2Space) :
    valueHkL 5 (kawaharaResolventOne α hα f) -
      kawaharaDiffL (kawaharaResolventOne α hα f) = f := by
  let R := (exists_right_inv_one_add_comp_invL0 hα).choose
  have hR := (exists_right_inv_one_add_comp_invL0 hα).choose_spec
  have hdef : kawaharaResolventOne α hα f = invL0 α (R f) := rfl
  rw [hdef, (invL0_mem_and_diff hα (R f)).2, sub_neg_eq_add]
  have happ := DFunLike.congr_fun hR f
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply] at happ
  rwa [add_comm] at happ

/-- Left-inverse identity `kawaharaResolventOne α hα (u - A u) = u` for `u ∈ H⁵_α(I)`. -/
theorem kawaharaResolventOne_left_inv {α : ℝ} (hα : |α| < 1) {u : HkSpace 5}
    (hu : u ∈ hkAlphaSubmodule α 5) :
    kawaharaResolventOne α hα (valueHkL 5 u - kawaharaDiffL u) = u := by
  let w := kawaharaResolventOne α hα (valueHkL 5 u - kawaharaDiffL u)
  have hw : w ∈ hkAlphaSubmodule α 5 := kawaharaResolventOne_mem_hkAlphaSubmodule hα _
  have hdiff_eq : valueHkL 5 (w - u) - kawaharaDiffL (w - u) = 0 := by
    rw [map_sub, map_sub, show valueHkL 5 w - valueHkL 5 u - (kawaharaDiffL w - kawaharaDiffL u) =
      (valueHkL 5 w - kawaharaDiffL w) - (valueHkL 5 u - kawaharaDiffL u) by abel,
      kawaharaResolventOne_right_inv hα, sub_self]
  have hdiss := (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos (kawaharaOp α)).mp
    (kawaharaOp_isDissipative hα)
    ⟨valueHkL 5 (w - u), valueHkL_mem_kawaharaOp_domain (Submodule.sub_mem _ hw hu)⟩
  rw [kawaharaOp_apply_of_mem] at hdiss
  have h0 : ⟪valueHkL 5 (w - u) - kawaharaDiffL (w - u), valueHkL 5 (w - u)⟫_ℝ = 0 := by
    rw [hdiff_eq, inner_zero_left]
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h0
  have hv0 : valueHkL 5 w = valueHkL 5 u := sub_eq_zero.mp <| by
    rw [← map_sub]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (valueHkL 5 (w - u))])
  exact valueHkL_injective 5 hv0

/-- The linear Kawahara operator `A` is m-dissipative on `L²(I)` for `|α| < 1`. -/
theorem kawaharaOp_isMDissipative {α : ℝ} (hα : |α| < 1) :
    TauCeti.Semigroups.IsMDissipative (kawaharaOp α) := by
  refine (kawaharaOp_isDissipative hα).isMDissipative zero_lt_one fun f ↦ ?_
  let u := kawaharaResolventOne α hα f
  have hu := kawaharaResolventOne_mem_hkAlphaSubmodule hα f
  refine ⟨⟨valueHkL 5 u, valueHkL_mem_kawaharaOp_domain hu⟩, ?_⟩
  change (1 : ℝ) • valueHkL 5 u -
    kawaharaOp α ⟨valueHkL 5 u, valueHkL_mem_kawaharaOp_domain hu⟩ = f
  rw [one_smul, kawaharaOp_apply_of_mem]
  exact kawaharaResolventOne_right_inv hα f

/-- The linear Kawahara operator generates a strongly continuous semigroup of contractions on
`L²(I)` for `|α| < 1`. -/
theorem proposition_2_1_generates_contractionSemigroup {α : ℝ} (hα : |α| < 1) :
    ∃ S : TauCeti.Semigroups.ContractionSemigroup L2Space,
      S.toStronglyContinuousSemigroup.generator = kawaharaOp α :=
  (kawaharaOp_isMDissipative hα).exists_contractionSemigroup_generator_eq
    (kawaharaOp_dense_domain α)

/-- Canonical contraction semigroup `{S(t)}_{t ≥ 0}` on `L²(I)` generated by `kawaharaOp α` for
`|α| < 1`. -/
def kawaharaSemigroup (α : ℝ) (hα : |α| < 1) :
    TauCeti.Semigroups.ContractionSemigroup L2Space :=
  (kawaharaOp_isMDissipative hα).yosidaLimitSemigroup (kawaharaOp_dense_domain α)

@[simp]
theorem kawaharaSemigroup_generator (α : ℝ) (hα : |α| < 1) :
    (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.generator = kawaharaOp α :=
  (kawaharaOp_isMDissipative hα).yosidaLimitSemigroup_generator (kawaharaOp_dense_domain α)

end Papers.arxiv_2205_12200
