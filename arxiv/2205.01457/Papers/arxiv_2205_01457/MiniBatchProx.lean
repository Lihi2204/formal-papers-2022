module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v2),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.QuantileLoss
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2205_01457.ConjugateLosses
public import Papers.arxiv_2205_01457.ConvexDuality

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

/-!
# Single-Sample Proximal Specializations and Mini-Batch Proximal Duality

Formalization of end-to-end single-sample proximal formulas (logistic binary cross-entropy,
quantile regression conjugate and dual characterization, and closed-form proximal operators for
half-squared, `Real.softplus`, `Real.relu`, and `Statistics.quantileLoss` losses composed with
affine functionals) together with general mini-batch convex-onto-linear Lagrangian duality and
primal proximal recovery (`miniBatchLoss`, `miniBatchDual`, `exists_isMaxOn_miniBatchDual`,
`exists_isMaxOn_miniBatchDual_of_real`, `proximalMap_and_isMinOn_of_isMaxOn_miniBatchDual`), under
standard Lean axioms. Concrete mini-batch solver classes (`HalfSquared`, `Logistic`, `Hinge`) live
in `MiniBatchClasses.lean`.

(In the source paper's logistic regression cases display, the `y = -1` and `y = 1` labels are
swapped relative to `ln(1 + exp(-y ⟨a, x⟩))` under `σ(x) = (1 + exp(-⟨a, x⟩))⁻¹`, witnessed by
`exists_swappedBinaryCrossEntropy_ne_softplus`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01457

open Filter Set Topology PaperLib
open scoped Matrix NNReal RealInnerProductSpace

/-! ### Single-sample loss identities and closed-form proximal operators -/

section SingleSample

variable {d : ℕ}

private lemma neg_log_sigmoid (z : ℝ) :
    -Real.log (Real.sigmoid z) = Real.softplus (-z) := by
  rw [Real.sigmoid_def, Real.log_inv, neg_neg, Real.softplus_def]

private lemma neg_log_one_sub_sigmoid (z : ℝ) :
    -Real.log (1 - Real.sigmoid z) = Real.softplus z := by
  rw [← Real.sigmoid_neg z, Real.sigmoid_def, neg_neg, Real.log_inv, neg_neg, Real.softplus_def]

/-- Binary cross-entropy identity: with `σ(x) = P(y = 1 | x) = Real.sigmoid ⟪a, x⟫`, the
negative log-likelihood for `y ∈ {-1, 1}` equals `Real.softplus (-y * ⟪a, x⟫)`. -/
theorem binaryCrossEntropy_eq_softplus {y : ℝ} (hy : y = -1 ∨ y = 1)
    (a x : EuclideanSpace ℝ (Fin d)) :
    (if y = 1 then -Real.log (Real.sigmoid ⟪a, x⟫)
      else -Real.log (1 - Real.sigmoid ⟪a, x⟫)) = Real.softplus (-y * ⟪a, x⟫) := by
  rcases hy with rfl | rfl <;> split_ifs with h
  · norm_num at h
  · rw [neg_log_one_sub_sigmoid]; ring_nf
  · rw [neg_log_sigmoid]; ring_nf
  · exact absurd rfl h

/-- The swapped-branch cases formula from the compiled prose evaluates to
`Real.softplus (y * ⟪a, x⟫)`. -/
theorem swappedBinaryCrossEntropy_eq_softplus {y : ℝ} (hy : y = -1 ∨ y = 1)
    (a x : EuclideanSpace ℝ (Fin d)) :
    (if y = -1 then -Real.log (Real.sigmoid ⟪a, x⟫)
      else -Real.log (1 - Real.sigmoid ⟪a, x⟫)) = Real.softplus (y * ⟪a, x⟫) := by
  rcases hy with rfl | rfl <;> split_ifs with h
  · rw [neg_log_sigmoid]; ring_nf
  · exact absurd rfl h
  · norm_num at h
  · rw [neg_log_one_sub_sigmoid]; ring_nf

/-- Genuine-carrier witness showing the swapped-branch cases display does not equal
`Real.softplus (-y * ⟪a, x⟫)`. -/
theorem exists_swappedBinaryCrossEntropy_ne_softplus :
    ∃ (y : ℝ) (a x : EuclideanSpace ℝ (Fin 1)), (y = -1 ∨ y = 1) ∧
      (if y = -1 then -Real.log (Real.sigmoid ⟪a, x⟫)
        else -Real.log (1 - Real.sigmoid ⟪a, x⟫)) ≠ Real.softplus (-y * ⟪a, x⟫) := by
  refine ⟨1, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, Or.inr rfl, ?_⟩
  rw [swappedBinaryCrossEntropy_eq_softplus (Or.inr rfl)]
  have hinner : ⟪(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)),
      EuclideanSpace.single 0 1⟫ = 1 := by simp
  rw [hinner, one_mul, neg_one_mul]
  intro heq
  have hlt : Real.exp (-1 : ℝ) < Real.exp 1 := Real.exp_strictMono (by norm_num)
  have hlog : Real.log (1 + Real.exp (-1 : ℝ)) < Real.log (1 + Real.exp 1) :=
    Real.log_lt_log (by linarith [Real.exp_pos (-1 : ℝ)]) (by linarith)
  simp only [Real.softplus_def] at heq; linarith

/-- `Statistics.quantileLoss p` is convex on `ℝ`. -/
theorem convexOn_quantileLoss (p : ℝ) : ConvexOn ℝ Set.univ (Statistics.quantileLoss p) := by
  rw [show Statistics.quantileLoss p = fun z ↦ max (p * z) ((p - 1) * z) from
    funext (Statistics.quantileLoss_eq_max p)]
  exact ((p • LinearMap.id (R := ℝ) (M := ℝ)).convexOn convex_univ).sup
    (((p - 1) • LinearMap.id (R := ℝ) (M := ℝ)).convexOn convex_univ)

/-- For `p ∈ (0, 1)`, `Statistics.quantileLoss p` is strictly positive away from `0`. -/
theorem quantileLoss_pos_iff {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {z : ℝ} :
    0 < Statistics.quantileLoss p z ↔ z ≠ 0 :=
  ⟨fun h hz ↦ by simp [hz, Statistics.quantileLoss_zero] at h,
    fun hz ↦ Statistics.quantileLoss_pos_of_ne_zero hp.1 hp.2 hz⟩

/-- The Legendre–Fenchel conjugate of `Statistics.quantileLoss p` is the indicator of `[p - 1, p]`.
-/
theorem fenchelConjugate_quantileLoss (p s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (Statistics.quantileLoss p z : EReal)) s =
      TauCeti.erealIndicator (Set.Icc (p - 1) p) s := by
  by_cases hs : s ∈ Set.Icc (p - 1) p
  · rw [TauCeti.erealIndicator_of_mem hs]
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun z ↦ ?_) ?_
    · rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm s z, ← EReal.coe_sub,
        EReal.coe_nonpos, sub_nonpos, Statistics.quantileLoss_eq_max]
      rcases le_or_gt z 0 with hz | hz
      · exact (mul_le_mul_of_nonpos_left hs.1 hz).trans ((mul_comm z (p - 1)).le.trans
          (le_max_right _ _))
      · exact (mul_le_mul_of_nonneg_left hs.2 hz.le).trans ((mul_comm z p).le.trans
          (le_max_left _ _))
    · simpa [Statistics.quantileLoss_zero] using
        TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
          (fun z ↦ (Statistics.quantileLoss p z : EReal)) 0 s
  · rw [TauCeti.erealIndicator_of_notMem hs, ← top_le_iff]
    have hle (r : ℝ) : (r : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ ℝ) (fun z ↦ (Statistics.quantileLoss p z : EReal)) s := by
      rcases not_and_or.mp hs with hs0 | hs1
      · have hneg : s - (p - 1) < 0 := sub_neg.2 (not_le.mp hs0)
        let z := min 0 (r / (s - (p - 1)))
        have hz0 : z ≤ 0 := min_le_left _ _
        have hzr : r ≤ (s - (p - 1)) * z := by
          nlinarith [min_le_right 0 (r / (s - (p - 1))), mul_div_cancel₀ r hneg.ne]
        have hq : Statistics.quantileLoss p z = (p - 1) * z := by
          rw [Statistics.quantileLoss_eq_max]; exact max_eq_right (by nlinarith)
        refine (EReal.coe_le_coe_iff.2 (show r ≤ z * s - Statistics.quantileLoss p z by
          rw [hq]; linarith)).trans ?_
        simpa [innerₗ_apply_apply, mul_comm] using
          TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
            (fun w ↦ (Statistics.quantileLoss p w : EReal)) z s
      · have hpos : 0 < s - p := sub_pos.2 (not_le.mp hs1)
        let z := max 0 (r / (s - p))
        have hz0 : 0 ≤ z := le_max_left _ _
        have hzr : r ≤ (s - p) * z := by
          nlinarith [le_max_right 0 (r / (s - p)), mul_div_cancel₀ r hpos.ne']
        have hq : Statistics.quantileLoss p z = p * z := by
          rw [Statistics.quantileLoss_eq_max]; exact max_eq_left (by nlinarith)
        refine (EReal.coe_le_coe_iff.2 (show r ≤ z * s - Statistics.quantileLoss p z by
          rw [hq]; linarith)).trans ?_
        simpa [innerₗ_apply_apply, mul_comm] using
          TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
            (fun w ↦ (Statistics.quantileLoss p w : EReal)) z s
    generalize TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun z ↦ (Statistics.quantileLoss p z : EReal)) s = u at hle ⊢
    induction u using EReal.rec with
    | bot => exact absurd (hle 0) (by simp)
    | coe a => have h1 := hle (a + 1); norm_cast at h1; linarith
    | top => exact le_rfl

/-- Closed-form proximal operator of `x ↦ halfSquaredLoss (⟪a, x⟫ + b)` for `0 < η`. -/
theorem proximalMap_halfSquaredLoss_comp_affine (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    TauCeti.proximalMap (fun x ↦ (halfSquaredLoss (⟪a, x⟫ + b) : EReal)) ⟨η, hη.le⟩ xₜ =
      xₜ - (η * ((⟪a, xₜ⟫ + b) / (1 + η * ‖a‖ ^ 2))) • a := by
  have hα : 0 < 1 + η * ‖a‖ ^ 2 := by positivity
  have hmax_real := (halfSquared_dual_isMaxOn_iff hα (⟪a, xₜ⟫ + b)
    ((⟪a, xₜ⟫ + b) / (1 + η * ‖a‖ ^ 2))).2 rfl
  have hmax : IsMaxOn (cvxLinDual (fun z ↦ (halfSquaredLoss z : EReal)) a xₜ b η) Set.univ
      ((⟪a, xₜ⟫ + b) / (1 + η * ‖a‖ ^ 2)) := by
    refine isMaxOn_univ_iff.2 fun s ↦ ?_
    have heq (t : ℝ) : cvxLinDual (fun z ↦ (halfSquaredLoss z : EReal)) a xₜ b η t =
        ((-((1 + η * ‖a‖ ^ 2) / 2) * t ^ 2 + (⟪a, xₜ⟫ + b) * t : ℝ) : EReal) := by
      rw [cvxLinDual_apply, fenchelConjugate_halfSquaredLoss, halfSquaredLoss_apply,
        ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
    rw [heq, heq, EReal.coe_le_coe_iff]
    exact isMaxOn_univ_iff.1 hmax_real s
  exact (proximalMap_eq_of_isMaxOn_cvxLinDual isProper_halfSquaredLoss
    convex_epigraph_halfSquaredLoss lowerSemicontinuous_halfSquaredLoss_ereal a xₜ b hη hmax).symm

/-- Proximal operator of `x ↦ Real.softplus (⟪a, x⟫ + b)` via the unique root `sStar ∈ (0, 1)` of
`logisticDualDeriv (η * ‖a‖ ^ 2) (⟪a, xₜ⟫ + b)`. -/
theorem proximalMap_softplus_comp_affine (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ} (hs : sStar ∈ Set.Ioo (0 : ℝ) 1)
    (hderiv : logisticDualDeriv (η * ‖a‖ ^ 2) (⟪a, xₜ⟫ + b) sStar = 0) :
    TauCeti.proximalMap (fun x ↦ (Real.softplus (⟪a, x⟫ + b) : EReal)) ⟨η, hη.le⟩ xₜ =
      xₜ - (η * sStar) • a := by
  have hα : 0 ≤ η * ‖a‖ ^ 2 := by positivity
  have hmax_icc := (isMaxOn_logisticDual_iff_deriv_eq_zero hα hs).2 hderiv
  have hmax : IsMaxOn (cvxLinDual (fun z ↦ (Real.softplus z : EReal)) a xₜ b η)
      Set.univ sStar := by
    refine isMaxOn_univ_iff.2 fun s ↦ ?_
    by_cases hs_mem : s ∈ Set.Icc (0 : ℝ) 1
    · rw [cvxLinDual_apply, cvxLinDual_apply, fenchelConjugate_softplus,
        fenchelConjugate_softplus, TauCeti.erealIndicator_of_mem hs_mem,
        TauCeti.erealIndicator_of_mem (Set.Ioo_subset_Icc_self hs), add_zero, add_zero,
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff,
        sub_neg_eq_add, sub_neg_eq_add, ← logisticDual_apply, ← logisticDual_apply]
      exact isMaxOn_iff.1 hmax_icc s hs_mem
    · rw [cvxLinDual_apply, fenchelConjugate_softplus, TauCeti.erealIndicator_of_notMem hs_mem,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.sub_top]
      exact bot_le
  exact (proximalMap_eq_of_isMaxOn_cvxLinDual isProper_softplus
    convex_epigraph_softplus lowerSemicontinuous_softplus_ereal a xₜ b hη hmax).symm

/-- Closed-form proximal operator of `x ↦ Real.relu (⟪a, x⟫ + b)` for `0 < η` and `a ≠ 0`. -/
theorem proximalMap_relu_comp_affine {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    TauCeti.proximalMap (fun x ↦ (Real.relu (⟪a, x⟫ + b) : EReal)) ⟨η, hη.le⟩ xₜ =
      xₜ - (η * max 0 (min 1 ((⟪a, xₜ⟫ + b) / (η * ‖a‖ ^ 2)))) • a := by
  have hα : 0 < η * ‖a‖ ^ 2 := mul_pos hη (sq_pos_of_pos (norm_pos_iff.2 ha))
  set sStar := max 0 (min 1 ((⟪a, xₜ⟫ + b) / (η * ‖a‖ ^ 2)))
  have hs_mem : sStar ∈ Set.Icc (0 : ℝ) 1 := hinge_dual_mem_Icc (η * ‖a‖ ^ 2) (⟪a, xₜ⟫ + b)
  have hmax_icc := (hinge_dual_isMaxOn_iff hα (⟪a, xₜ⟫ + b) hs_mem).2 rfl
  have hmax : IsMaxOn (cvxLinDual (fun z ↦ (Real.relu z : EReal)) a xₜ b η) Set.univ sStar := by
    refine isMaxOn_univ_iff.2 fun s ↦ ?_
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [cvxLinDual_apply, cvxLinDual_apply, fenchelConjugate_relu,
        fenchelConjugate_relu, TauCeti.erealIndicator_of_mem hs,
        TauCeti.erealIndicator_of_mem hs_mem, sub_zero, sub_zero, EReal.coe_le_coe_iff]
      exact isMaxOn_iff.1 hmax_icc s hs
    · rw [cvxLinDual_apply, fenchelConjugate_relu, TauCeti.erealIndicator_of_notMem hs]
      simp [sub_eq_add_neg]
  exact (proximalMap_eq_of_isMaxOn_cvxLinDual isProper_relu
    convex_epigraph_relu lowerSemicontinuous_relu_ereal a xₜ b hη hmax).symm

/-- Characterization of maximizers of the quantile dual quadratic objective on `[p - 1, p]`. -/
theorem quantileLoss_dual_isMaxOn_iff (p : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (p - 1) p) :
    IsMaxOn (fun s ↦ -(α / 2) * s ^ 2 + β * s) (Set.Icc (p - 1) p) s ↔
      s = max (p - 1) (min p (β / α)) := by
  set sStar := max (p - 1) (min p (β / α))
  have hsStar_mem : sStar ∈ Set.Icc (p - 1) p :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hlin : ∀ x ∈ Set.Icc (p - 1) p, 0 ≤ (β - α * sStar) * (sStar - x) := fun x hx ↦ by
    rcases le_or_gt β (α * (p - 1)) with hβ1 | hβ1
    · have hs0 : sStar = p - 1 :=
        max_eq_left (min_le_of_right_le ((div_le_iff₀ hα).2 (by linarith)))
      rw [hs0]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.2 hx.1)
    · rcases le_or_gt β (α * p) with hβ2 | hβ2
      · have hs1 : sStar = β / α := by
          dsimp only [sStar]
          rw [min_eq_right ((div_le_iff₀ hα).2 (by linarith)),
            max_eq_right ((le_div_iff₀ hα).2 (by linarith))]
        rw [hs1, mul_div_cancel₀ _ hα.ne', sub_self, zero_mul]
      · have hs1 : sStar = p := by
          dsimp only [sStar]
          rw [min_eq_left ((le_div_iff₀ hα).2 (by linarith)), max_eq_right (by linarith)]
        rw [hs1]
        exact mul_nonneg (by linarith) (sub_nonneg.2 hx.2)
  have hid (x : ℝ) : -(α / 2) * sStar ^ 2 + β * sStar - (-(α / 2) * x ^ 2 + β * x) =
      (α / 2) * (x - sStar) ^ 2 + (β - α * sStar) * (sStar - x) := by ring
  rw [isMaxOn_iff]; refine ⟨fun hmax ↦ ?_, fun h x hx ↦ ?_⟩
  · have hle := hmax sStar hsStar_mem
    have h0 : (α / 2) * (s - sStar) ^ 2 = 0 :=
      le_antisymm (by linarith [hid s, hlin s hs]) (by positivity)
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left (by positivity)))
  · rw [h]; nlinarith [hid x, hlin x hx, mul_nonneg (half_pos hα).le (sq_nonneg (x - sStar))]

/-- Closed-form proximal operator of `x ↦ Statistics.quantileLoss p (⟪a, x⟫ + b)` for `0 < η` and
`a ≠ 0`. -/
theorem proximalMap_quantileLoss_comp_affine (p : ℝ) {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    TauCeti.proximalMap (fun x ↦ (Statistics.quantileLoss p (⟪a, x⟫ + b) : EReal))
        ⟨η, hη.le⟩ xₜ =
      xₜ - (η * max (p - 1) (min p ((⟪a, xₜ⟫ + b) / (η * ‖a‖ ^ 2)))) • a := by
  have hα : 0 < η * ‖a‖ ^ 2 := mul_pos hη (sq_pos_of_pos (norm_pos_iff.2 ha))
  set sStar := max (p - 1) (min p ((⟪a, xₜ⟫ + b) / (η * ‖a‖ ^ 2)))
  have hs_mem : sStar ∈ Set.Icc (p - 1) p :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hmax_icc := (quantileLoss_dual_isMaxOn_iff p hα (⟪a, xₜ⟫ + b) hs_mem).2 rfl
  have hmax : IsMaxOn (cvxLinDual (fun z ↦ (Statistics.quantileLoss p z : EReal)) a xₜ b η)
      Set.univ sStar := by
    refine isMaxOn_univ_iff.2 fun s ↦ ?_
    by_cases hs : s ∈ Set.Icc (p - 1) p
    · rw [cvxLinDual_apply, cvxLinDual_apply, fenchelConjugate_quantileLoss,
        fenchelConjugate_quantileLoss, TauCeti.erealIndicator_of_mem hs,
        TauCeti.erealIndicator_of_mem hs_mem, sub_zero, sub_zero, EReal.coe_le_coe_iff]
      exact isMaxOn_iff.1 hmax_icc s hs
    · rw [cvxLinDual_apply, fenchelConjugate_quantileLoss, TauCeti.erealIndicator_of_notMem hs]
      simp [sub_eq_add_neg]
  have hconv : Convex ℝ {q : ℝ × ℝ | (Statistics.quantileLoss p q.1 : EReal) ≤ (q.2 : EReal)} := by
    convert (convexOn_quantileLoss p).convex_epigraph using 1; ext q; simp [EReal.coe_le_coe_iff]
  exact (proximalMap_eq_of_isMaxOn_cvxLinDual (TauCeti.isProper_coe (Statistics.quantileLoss p))
    hconv (EReal.continuous_coe_iff.2 (Statistics.continuous_quantileLoss p)).lowerSemicontinuous
    a xₜ b hη hmax).symm

end SingleSample

/-! ### Mini-batch convex-onto-linear duality and primal proximal recovery -/

section MiniBatchDuality

variable {m d : ℕ}

/-- Mini-batch empirical convex-onto-linear loss
`x ↦ ∑ i : Fin m, ((m : ℝ)⁻¹ : EReal) * h (A x i + b i)`. -/
def miniBatchLoss (h : ℝ → EReal) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) * h (A.toEuclideanLin x i + b i)

/-- Unapplied defining formula for `miniBatchLoss`. -/
theorem miniBatchLoss_def (h : ℝ → EReal) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    miniBatchLoss h A b = fun x ↦
      ∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) * h (A.toEuclideanLin x i + b i) := by rfl

/-- Pointwise evaluation formula for `miniBatchLoss`. -/
@[simp] theorem miniBatchLoss_apply (h : ℝ → EReal) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    miniBatchLoss h A b x =
      ∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) * h (A.toEuclideanLin x i + b i) := by rfl

/-- Mini-batch dual objective
`s ↦ -(η / 2) * ‖Aᵀ s‖ ^ 2 + ⟪A xₜ + b, s⟫ - ∑ i, (1 / m) * h* (m * s i)`. -/
def miniBatchDual (h : ℝ → EReal) (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (s : EuclideanSpace ℝ (Fin m)) : EReal :=
  ((-(η / 2) * ‖Aᵀ.toEuclideanLin s‖ ^ 2 + ⟪A.toEuclideanLin xₜ + b, s⟫ : ℝ) : EReal) -
    ∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) *
      TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s i)

/-- Unapplied defining formula for `miniBatchDual`. -/
theorem miniBatchDual_def (h : ℝ → EReal) (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    miniBatchDual h A xₜ b η = fun s ↦
      ((-(η / 2) * ‖Aᵀ.toEuclideanLin s‖ ^ 2 + ⟪A.toEuclideanLin xₜ + b, s⟫ : ℝ) : EReal) -
        ∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) *
          TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s i) := by rfl

/-- Pointwise evaluation formula for `miniBatchDual`. -/
@[simp] theorem miniBatchDual_apply (h : ℝ → EReal) (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (s : EuclideanSpace ℝ (Fin m)) :
    miniBatchDual h A xₜ b η s =
      ((-(η / 2) * ‖Aᵀ.toEuclideanLin s‖ ^ 2 + ⟪A.toEuclideanLin xₜ + b, s⟫ : ℝ) : EReal) -
        ∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) *
          TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s i) := by rfl

private lemma inner_transpose_toEuclideanLin (A : Matrix (Fin m) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪Aᵀ.toEuclideanLin s, x⟫ = ⟪s, A.toEuclideanLin x⟫ := by
  have hadj : Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, LinearMap.adjoint_inner_left]

/-- Completing the square on the mini-batch `x`-Lagrangian quadratic functional. -/
theorem miniBatch_quad_complete_square (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ x : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : η ≠ 0)
    (s : EuclideanSpace ℝ (Fin m)) :
    (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + ⟪Aᵀ.toEuclideanLin s, x⟫ =
      (1 / (2 * η)) * ‖x - (xₜ - η • Aᵀ.toEuclideanLin s)‖ ^ 2 +
        (-(η / 2) * ‖Aᵀ.toEuclideanLin s‖ ^ 2 + ⟪A.toEuclideanLin xₜ, s⟫) := by
  have hdiff : x - (xₜ - η • Aᵀ.toEuclideanLin s) = (x - xₜ) + η • Aᵀ.toEuclideanLin s := by abel
  have hxt : ⟪xₜ, Aᵀ.toEuclideanLin s⟫ = ⟪A.toEuclideanLin xₜ, s⟫ := by
    rw [real_inner_comm, inner_transpose_toEuclideanLin, real_inner_comm]
  rw [hdiff, norm_add_sq_real, real_inner_smul_right, inner_sub_left, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_comm (Aᵀ.toEuclideanLin s) x, hxt]
  field_simp [hη]; ring

/-- Unique minimizer characterization `x = xₜ - η • Aᵀ.toEuclideanLin s` for the mini-batch
`x`-Lagrangian quadratic functional (`0 < η`). -/
theorem isMinOn_miniBatch_quad_iff (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ x : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η)
    (s : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun u ↦ (1 / (2 * η)) * ‖u - xₜ‖ ^ 2 + ⟪Aᵀ.toEuclideanLin s, u⟫) Set.univ x ↔
      x = xₜ - η • Aᵀ.toEuclideanLin s := by
  constructor
  · intro hx
    have hle := isMinOn_univ_iff.1 hx (xₜ - η • Aᵀ.toEuclideanLin s)
    rw [miniBatch_quad_complete_square A xₜ x hη.ne' s,
      miniBatch_quad_complete_square A xₜ (xₜ - η • Aᵀ.toEuclideanLin s) hη.ne' s] at hle
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add] at hle
    have h0 : (1 / (2 * η)) * ‖x - (xₜ - η • Aᵀ.toEuclideanLin s)‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (by positivity)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      ((mul_eq_zero.1 h0).resolve_left (by positivity))))
  · rintro rfl
    refine isMinOn_univ_iff.2 fun u ↦ ?_
    rw [miniBatch_quad_complete_square A xₜ u hη.ne' s,
      miniBatch_quad_complete_square A xₜ (xₜ - η • Aᵀ.toEuclideanLin s) hη.ne' s]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add]
    have hnn : 0 ≤ (1 / (2 * η)) * ‖u - (xₜ - η • Aᵀ.toEuclideanLin s)‖ ^ 2 := by positivity
    linarith

/-- Minimum value of the mini-batch `x`-Lagrangian quadratic functional in `EReal` (`0 < η`). -/
theorem iInf_miniBatch_quad_ereal (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η)
    (s : EuclideanSpace ℝ (Fin m)) :
    (⨅ x : EuclideanSpace ℝ (Fin d),
        (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + ⟪Aᵀ.toEuclideanLin s, x⟫ : ℝ) : EReal)) =
      ((-(η / 2) * ‖Aᵀ.toEuclideanLin s‖ ^ 2 + ⟪A.toEuclideanLin xₜ, s⟫ : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 ?_)
  · refine (iInf_le _ (xₜ - η • Aᵀ.toEuclideanLin s)).trans_eq ?_
    rw [EReal.coe_eq_coe_iff,
      miniBatch_quad_complete_square A xₜ (xₜ - η • Aᵀ.toEuclideanLin s) hη.ne' s]; simp
  · rw [miniBatch_quad_complete_square A xₜ x hη.ne' s]
    have hnn : 0 ≤ (1 / (2 * η)) * ‖x - (xₜ - η • Aᵀ.toEuclideanLin s)‖ ^ 2 := by positivity
    linarith

private lemma coe_pos_mul_ne_bot {c : ℝ} (hc : 0 < c) {x : EReal} (hx : x ≠ ⊥) :
    (c : EReal) * x ≠ ⊥ := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rw [EReal.coe_mul_top_of_pos hc]; exact top_ne_bot

private lemma coe_pos_mul_ne_top {c : ℝ} (hc : 0 < c) {x : EReal} (hx : x ≠ ⊤) :
    (c : EReal) * x ≠ ⊤ := by
  induction x using EReal.rec with
  | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact bot_ne_top
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  | top => exact absurd rfl hx

private lemma coe_pos_inv_mul_cancel {c : ℝ} (hc : 0 < c) (x : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) = x := by
  induction x using EReal.rec with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.2 hc)]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
  | top => rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.2 hc)]

private lemma coe_pos_mul_inv_cancel {c : ℝ} (hc : 0 < c) (x : EReal) :
    (c : EReal) * (((c⁻¹ : ℝ) : EReal) * x) = x := by
  simpa [inv_inv] using coe_pos_inv_mul_cancel (inv_pos.2 hc) x

private lemma ereal_coe_sum {ι : Type*} (S : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ S, r i : ℝ) : EReal) = ∑ i ∈ S, (r i : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- Coordinatewise conjugate identity (`0 < m`):
`⨅ z, ((1 / m) * h z - z * s_i) = -(1 / m) * h* (m * s_i)`. -/
theorem iInf_miniBatch_coord_ereal {m : ℕ} (hm : 0 < m) (h : ℝ → EReal) (s_i : ℝ) :
    (⨅ z : ℝ, ((((m : ℝ)⁻¹ : ℝ) : EReal) * h z - ((z * s_i : ℝ) : EReal))) =
      -((((m : ℝ)⁻¹ : ℝ) : EReal) *
        TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s_i)) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  have hc : 0 < (m : ℝ)⁻¹ := inv_pos.2 hm_pos
  have hterm (z : ℝ) :
      ((((m : ℝ)⁻¹ : ℝ) : EReal) * h z - ((z * s_i : ℝ) : EReal)) =
        -((((m : ℝ)⁻¹ : ℝ) : EReal) *
          (((innerₗ ℝ z ((m : ℝ) * s_i) : ℝ) : EReal) - h z)) := by
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    generalize h z = u
    induction u using EReal.rec with
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hc, EReal.bot_sub, sub_eq_add_neg, EReal.neg_bot,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos hc, EReal.neg_top]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_neg,
        EReal.coe_eq_coe_iff]
      field_simp [hm_pos.ne']; ring
    | top =>
      rw [EReal.coe_mul_top_of_pos hc, EReal.top_sub (EReal.coe_ne_top _),
        EReal.sub_top, EReal.coe_mul_bot_of_pos hc, EReal.neg_bot]
  refine le_antisymm ?_ (le_iInf fun z ↦ ?_)
  · set L := ⨅ z : ℝ, ((((m : ℝ)⁻¹ : ℝ) : EReal) * h z - ((z * s_i : ℝ) : EReal))
    rw [← EReal.neg_le_neg_iff, neg_neg]
    have hconj : TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s_i) ≤
        ((m : ℝ) : EReal) * (-L) := by
      refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun z ↦ ?_
      have hz' := EReal.neg_le_neg_iff.2
        ((iInf_le (fun w ↦ (((m : ℝ)⁻¹ : ℝ) : EReal) * h w - ((w * s_i : ℝ) : EReal))
          z).trans_eq (hterm z))
      rw [neg_neg] at hz'
      have hm_mul := mul_le_mul_of_nonneg_left hz' (EReal.coe_nonneg.2 hm_pos.le)
      conv_lhs at hm_mul =>
        rw [show ((m : ℝ) : EReal) = (((m : ℝ)⁻¹)⁻¹ : ℝ) by simp, coe_pos_inv_mul_cancel hc]
      exact hm_mul
    have hc_mul := mul_le_mul_of_nonneg_left hconj (EReal.coe_nonneg.2 hc.le)
    rwa [show ((m : ℝ) : EReal) = (((m : ℝ)⁻¹)⁻¹ : ℝ) by simp,
      coe_pos_mul_inv_cancel hc] at hc_mul
  · rw [hterm z, EReal.neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left
      (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) h z ((m : ℝ) * s_i))
      (EReal.coe_nonneg.2 hc.le)

/-- Auxiliary constrained objective `(x, z) ↦ (1 / m) * ∑ i, h (z i) + (1 / (2 * η)) * ‖x - xₜ‖²`
on `EuclideanSpace ℝ (Fin (d + m))`. -/
def miniBatchAuxObj (h : ℝ → EReal) (xₜ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin (d + m))) : EReal :=
  (∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) * h ((EuclideanSpace.finAddEquivProd w).2 i)) +
    (((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2 : ℝ) : EReal)

/-- Unapplied defining formula for `miniBatchAuxObj`. -/
theorem miniBatchAuxObj_def (h : ℝ → EReal) (xₜ : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    miniBatchAuxObj (m := m) h xₜ η = fun w ↦
      (∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) * h ((EuclideanSpace.finAddEquivProd w).2 i)) +
        (((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Pointwise evaluation formula for `miniBatchAuxObj`. -/
@[simp] theorem miniBatchAuxObj_apply (h : ℝ → EReal) (xₜ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin (d + m))) :
    miniBatchAuxObj h xₜ η w =
      (∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) * h ((EuclideanSpace.finAddEquivProd w).2 i)) +
        (((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Auxiliary constraint matrix encoding `(x, z) ↦ A x - z` (`= -b` iff `z = A x + b`). -/
def miniBatchAuxMat (A : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin m) (Fin (d + m)) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun k ↦ A i k) (fun k ↦ if i = k then -1 else 0) j

/-- Defining formula for `miniBatchAuxMat`. -/
theorem miniBatchAuxMat_def (A : Matrix (Fin m) (Fin d) ℝ) :
    miniBatchAuxMat A =
      Matrix.of fun i j ↦ Fin.addCases (fun k ↦ A i k) (fun k ↦ if i = k then -1 else 0) j := by
  rfl

/-- Evaluation of `miniBatchAuxMat` on spatial columns. -/
@[simp] theorem miniBatchAuxMat_apply_castAdd (A : Matrix (Fin m) (Fin d) ℝ)
    (i : Fin m) (k : Fin d) :
    miniBatchAuxMat A i (Fin.castAdd m k) = A i k := by simp [miniBatchAuxMat]

/-- Evaluation of `miniBatchAuxMat` on auxiliary coordinates. -/
@[simp] theorem miniBatchAuxMat_apply_natAdd (A : Matrix (Fin m) (Fin d) ℝ)
    (i k : Fin m) :
    miniBatchAuxMat A i (Fin.natAdd d k) = if i = k then -1 else 0 := by simp [miniBatchAuxMat]

/-- Action of `(miniBatchAuxMat A).toEuclideanLin` on `EuclideanSpace ℝ (Fin (d + m))`. -/
@[simp] theorem miniBatchAuxMat_toEuclideanLin_apply (A : Matrix (Fin m) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin (d + m))) :
    (miniBatchAuxMat A).toEuclideanLin w =
      A.toEuclideanLin (EuclideanSpace.finAddEquivProd w).1 -
        (EuclideanSpace.finAddEquivProd w).2 := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add, sub_eq_add_neg]

/-- Primal equivalence between the linearly constrained auxiliary problem and the unconstrained
mini-batch proximal objective. -/
theorem miniBatchAux_primalVal_eq_iInf (h : ℝ → EReal) (A : Matrix (Fin m) (Fin d) ℝ)
    (xₜ : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    linConstrPrimalVal (miniBatchAuxObj h xₜ η) (miniBatchAuxMat A) (-b) =
      ⨅ x, (miniBatchLoss h A b x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)) := by
  refine le_antisymm (le_iInf_iff.2 fun x ↦ ?_) (le_linConstrPrimalVal_iff.2 fun w hw ↦ ?_)
  · let w := EuclideanSpace.finAddEquivProd.symm (x, A.toEuclideanLin x + b)
    have hfeas : (miniBatchAuxMat A).toEuclideanLin w = -b := by
      rw [miniBatchAuxMat_toEuclideanLin_apply, EuclideanSpace.finAddEquivProd.apply_symm_apply]
      dsimp only; abel
    refine (linConstrPrimalVal_le hfeas).trans_eq ?_
    rw [miniBatchAuxObj_apply, EuclideanSpace.finAddEquivProd.apply_symm_apply,
      miniBatchLoss_apply]
    simp only [PiLp.add_apply]
  · rw [miniBatchAuxMat_toEuclideanLin_apply] at hw
    have hz (i : Fin m) : (EuclideanSpace.finAddEquivProd w).2 i =
        A.toEuclideanLin (EuclideanSpace.finAddEquivProd w).1 i + b i := by
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u i) hw
      simp only [PiLp.sub_apply, PiLp.neg_apply] at hi; linarith
    refine (iInf_le _ (EuclideanSpace.finAddEquivProd w).1).trans_eq ?_
    simp only [miniBatchAuxObj_apply, miniBatchLoss_apply, hz]

private lemma ereal_add_add_coe_add_coe (u v : EReal) (c₁ c₂ : ℝ) :
    (u + v) + ((c₁ + c₂ : ℝ) : EReal) = (u + (c₁ : EReal)) + (v + (c₂ : EReal)) := by
  induction u using EReal.rec <;> induction v using EReal.rec <;> simp
  norm_cast; ring

private lemma ereal_sum_sub_coe_sum {ι : Type*} (S : Finset ι) (u : ι → EReal) (r : ι → ℝ) :
    (∑ i ∈ S, u i) + ((-(∑ i ∈ S, r i) : ℝ) : EReal) =
      ∑ i ∈ S, (u i - (r i : EReal)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, neg_add,
      ereal_add_add_coe_add_coe, ih, sub_eq_add_neg, EReal.coe_neg]

private lemma ereal_sum_ne_bot {ι : Type*} {S : Finset ι} {u : ι → EReal}
    (hu : ∀ i ∈ S, u i ≠ ⊥) : ∑ i ∈ S, u i ≠ ⊥ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨hu a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_eq_top_of_exists_top {ι : Type*} {S : Finset ι} {u : ι → EReal}
    (hbot : ∀ i ∈ S, u i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ S) (htop : u i₀ = ⊤) :
    ∑ i ∈ S, u i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase S u hi₀, htop]
  exact EReal.top_add_of_ne_bot
    (ereal_sum_ne_bot fun i hi ↦ hbot i (Finset.mem_of_mem_erase hi))

private lemma ereal_iInf_pi_sum_of_ne_top {m : ℕ} (S : Finset (Fin m)) (g : Fin m → ℝ → EReal)
    (hnt : ∀ i ∈ S, (⨅ t : ℝ, g i t) ≠ ⊤) :
    (⨅ z : Fin m → ℝ, ∑ i ∈ S, g i (z i)) = ∑ i ∈ S, ⨅ t : ℝ, g i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_nt : ∀ i ∈ s, (⨅ t : ℝ, g i t) ≠ ⊤ :=
      fun i hi ↦ hnt i (Finset.mem_insert_of_mem hi)
    have ha_nt : (⨅ t : ℝ, g a t) ≠ ⊤ := hnt a (Finset.mem_insert_self a s)
    have hB_nt : (⨅ z : Fin m → ℝ, ∑ i ∈ s, g i (z i)) ≠ ⊤ := by
      rw [ih hs_nt]
      intro htop
      have hall_coe : ∀ i ∈ s, ∃ r : ℝ, (⨅ t : ℝ, g i t) ≤ (r : EReal) := fun i hi ↦ by
        obtain ⟨t, ht⟩ := iInf_lt_iff.1 (lt_top_iff_ne_top.2 (hs_nt i hi))
        obtain ⟨r, htr, _⟩ := EReal.lt_iff_exists_real_btwn.1 ht
        exact ⟨r, (iInf_le _ t).trans htr.le⟩
      choose r hr using hall_coe
      have hle : (∑ i ∈ s, ⨅ t : ℝ, g i t) ≤ ((∑ i ∈ s, if h : i ∈ s then r i h else 0 : ℝ) :
          EReal) := by
        rw [ereal_coe_sum]
        exact Finset.sum_le_sum fun i hi ↦ by
          rw [dite_eq_left_of_eq_true (eq_true hi)]; exact hr i hi
      rw [htop] at hle; simp at hle
    rw [Finset.sum_insert ha, ← ih hs_nt]
    set A := ⨅ t : ℝ, g a t
    set B := ⨅ z : Fin m → ℝ, ∑ i ∈ s, g i (z i)
    refine le_antisymm ?_ (le_iInf fun z ↦ by
      rw [Finset.sum_insert ha]; exact add_le_add (iInf_le _ _) (iInf_le _ _))
    have eval_upd (t : ℝ) (z : Fin m → ℝ) :
        (∑ i ∈ insert a s, g i (Function.update z a t i)) =
          g a t + ∑ i ∈ s, g i (z i) := by
      rw [Finset.sum_insert ha, Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (fun (h : j = a) ↦ ha (h ▸ hj))]
    rcases eq_or_ne A ⊥ with hA_bot | hA_bot
    · rw [hA_bot, EReal.bot_add]
      obtain ⟨z₀, hz₀⟩ := iInf_lt_iff.1 (lt_top_iff_ne_top.2 hB_nt)
      rcases eq_or_ne (∑ i ∈ s, g i (z₀ i)) ⊥ with hbot | hbot
      · exact (iInf_le _ z₀).trans (by rw [Finset.sum_insert ha, hbot, EReal.add_bot])
      · have hcoe := EReal.coe_toReal (ne_top_of_lt hz₀) hbot
        have hinf : (⨅ t : ℝ, (g a t + ∑ i ∈ s, g i (z₀ i))) = ⊥ := by
          rw [← hcoe, ← EReal.iInf_add_coe]; change A + _ = ⊥; rw [hA_bot, EReal.bot_add]
        exact (le_iInf fun t ↦ (iInf_le _ (Function.update z₀ a t)).trans_eq
          (eval_upd t z₀)).trans (by rw [hinf])
    rcases eq_or_ne B ⊥ with hB_bot | hB_bot
    · rw [hB_bot, EReal.add_bot]
      obtain ⟨t₀, ht₀⟩ := iInf_lt_iff.1 (lt_top_iff_ne_top.2 ha_nt)
      rcases eq_or_ne (g a t₀) ⊥ with hbot | hbot
      · exact (iInf_le _ (fun _ ↦ t₀)).trans (by rw [Finset.sum_insert ha, hbot, EReal.bot_add])
      · have hcoe := EReal.coe_toReal (ne_top_of_lt ht₀) hbot
        have hinf : (⨅ z : Fin m → ℝ, (g a t₀ + ∑ i ∈ s, g i (z i))) = ⊥ := by
          rw [← hcoe, ← EReal.add_iInf_coe]; change _ + B = ⊥; rw [hB_bot, EReal.add_bot]
        exact (le_iInf fun z ↦ (iInf_le _ (Function.update z a t₀)).trans_eq
          (eval_upd t₀ z)).trans (by rw [hinf])
    rw [← EReal.coe_toReal ha_nt hA_bot, ← EReal.coe_toReal hB_nt hB_bot, ← EReal.coe_add]
    suffices heps : ∀ ε > (0 : ℝ),
        (⨅ z : Fin m → ℝ, ∑ i ∈ insert a s, g i (z i)) ≤
          ((A.toReal + B.toReal + ε : ℝ) : EReal) by
      generalize (⨅ z : Fin m → ℝ, ∑ i ∈ insert a s, g i (z i)) = u at heps ⊢
      induction u using EReal.rec with
      | bot => exact bot_le
      | coe r =>
        rw [EReal.coe_le_coe_iff]; by_contra! hgt
        have h1 := heps ((r - (A.toReal + B.toReal)) / 2) (by linarith)
        rw [EReal.coe_le_coe_iff] at h1; linarith
      | top =>
        exact absurd (heps 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))
    intro ε hε
    have ht_lt : A < ((A.toReal + ε / 2 : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal ha_nt hA_bot]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    have hz_lt : B < ((B.toReal + ε / 2 : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hB_nt hB_bot]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨t₀, ht₀⟩ := iInf_lt_iff.1 ht_lt
    obtain ⟨z₀, hz₀⟩ := iInf_lt_iff.1 hz_lt
    refine (iInf_le _ (Function.update z₀ a t₀)).trans ?_
    rw [eval_upd]
    exact (add_le_add ht₀.le hz₀.le).trans_eq (by rw [← EReal.coe_add]; congr 1; ring)

/-- Dual equivalence (`0 < m`, `0 < η`): the Lagrangian dual objective of the auxiliary constrained
problem equals `miniBatchDual h A xₜ b η s`. -/
theorem linConstrDualObj_miniBatchAux_eq_miniBatchDual (h : ℝ → EReal)
    (A : Matrix (Fin m) (Fin d) ℝ) (xₜ : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (s : EuclideanSpace ℝ (Fin m)) :
    linConstrDualObj (miniBatchAuxObj h xₜ η) (miniBatchAuxMat A) (-b) s =
      miniBatchDual h A xₜ b η s := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  have hc : 0 < (m : ℝ)⁻¹ := inv_pos.2 hm_pos
  let g : Fin m → ℝ → EReal := fun i z ↦
    ((((m : ℝ)⁻¹ : ℝ) : EReal) * h z - ((z * s i : ℝ) : EReal))
  have hlag (w : EuclideanSpace ℝ (Fin (d + m))) :
      linConstrLagrangian (miniBatchAuxObj h xₜ η) (miniBatchAuxMat A) (-b) w s =
        (∑ i : Fin m, g i ((EuclideanSpace.finAddEquivProd w).2 i)) +
          (((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2 +
            ⟪Aᵀ.toEuclideanLin s, (EuclideanSpace.finAddEquivProd w).1⟫ + ⟪b, s⟫ : ℝ) : EReal) := by
    rw [linConstrLagrangian_apply, miniBatchAuxObj_apply, miniBatchAuxMat_toEuclideanLin_apply,
      sub_neg_eq_add]
    set x := (EuclideanSpace.finAddEquivProd w).1
    set z := (EuclideanSpace.finAddEquivProd w).2
    have hinner : ⟪s, A.toEuclideanLin x - z + b⟫ =
        -(∑ i : Fin m, z i * s i) + (⟪Aᵀ.toEuclideanLin s, x⟫ + ⟪b, s⟫) := by
      have hz : ⟪s, z⟫ = ∑ i : Fin m, z i * s i := by simp [PiLp.inner_apply]
      rw [inner_add_right, inner_sub_right, ← inner_transpose_toEuclideanLin, real_inner_comm s b,
        hz]; ring
    rw [hinner]
    have hassoc (U : EReal) (c₁ c₂ c₃ : ℝ) :
        (U + (c₁ : EReal)) + ((c₂ + c₃ : ℝ) : EReal) =
          (U + (c₂ : EReal)) + ((c₁ + c₃ : ℝ) : EReal) := by
      induction U using EReal.rec with
      | bot => simp
      | coe r => norm_cast; ring
      | top => simp [EReal.top_add_of_ne_bot]
    rw [hassoc (∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) * h (z i)),
      ereal_sum_sub_coe_sum Finset.univ (fun i ↦ (((m : ℝ)⁻¹ : ℝ) : EReal) * h (z i))
        (fun i ↦ z i * s i),
      add_assoc ((1 / (2 * η)) * ‖x - xₜ‖ ^ 2)]
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  by_cases hall_top : ∀ z : ℝ, h z = ⊤
  · have hlhs : linConstrDualObj (miniBatchAuxObj h xₜ η) (miniBatchAuxMat A) (-b) s = ⊤ := by
      rw [linConstrDualObj_eq_iInf, iInf_eq_top]
      intro w; rw [hlag w]
      obtain ⟨i₀, hi₀⟩ := hne_fin
      have htop : ∑ i : Fin m, g i ((EuclideanSpace.finAddEquivProd w).2 i) = ⊤ :=
        ereal_sum_eq_top_of_exists_top
          (fun i _ ↦ by dsimp [g]; rw [hall_top, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul,
            EReal.top_sub (EReal.coe_ne_top _)]; exact top_ne_bot)
          hi₀ (by dsimp [g]; rw [hall_top, EReal.coe_mul_top_of_pos hc, ← EReal.coe_mul,
            EReal.top_sub (EReal.coe_ne_top _)])
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    have hrhs : miniBatchDual h A xₜ b η s = ⊤ := by
      have hfc (u : ℝ) : TauCeti.fenchelConjugate (innerₗ ℝ) h u = ⊥ := by
        simp [TauCeti.fenchelConjugate_apply, hall_top]
      have hsum_bot : (∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) *
          TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s i)) = ⊥ := by
        obtain ⟨i₀, hi₀⟩ := hne_fin
        rw [← Finset.add_sum_erase _ _ hi₀, hfc, EReal.coe_mul_bot_of_pos hc, EReal.bot_add]
      rw [miniBatchDual_apply, hsum_bot, sub_eq_add_neg, EReal.neg_bot,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rw [hlhs, hrhs]
  push Not at hall_top
  obtain ⟨z₀, hz₀⟩ := hall_top
  let r₀ : ℝ := -(η / 2) * ‖Aᵀ.toEuclideanLin s‖ ^ 2 + ⟪A.toEuclideanLin xₜ + b, s⟫
  let xStar : EuclideanSpace ℝ (Fin d) := xₜ - η • Aᵀ.toEuclideanLin s
  have hquad_ge (x : EuclideanSpace ℝ (Fin d)) :
      r₀ ≤ (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + ⟪Aᵀ.toEuclideanLin s, x⟫ + ⟪b, s⟫ := by
    rw [miniBatch_quad_complete_square A xₜ x hη.ne' s]
    have hnn : 0 ≤ (1 / (2 * η)) * ‖x - xStar‖ ^ 2 := by positivity
    simp only [r₀, xStar, inner_add_left] at hnn ⊢; linarith
  have hquad_eq :
      (1 / (2 * η)) * ‖xStar - xₜ‖ ^ 2 + ⟪Aᵀ.toEuclideanLin s, xStar⟫ + ⟪b, s⟫ = r₀ := by
    rw [miniBatch_quad_complete_square A xₜ xStar hη.ne' s]
    simp [r₀, xStar, inner_add_left]; ring
  have hsplit : linConstrDualObj (miniBatchAuxObj h xₜ η) (miniBatchAuxMat A) (-b) s =
      (⨅ z : Fin m → ℝ, ∑ i : Fin m, g i (z i)) + (r₀ : EReal) := by
    rw [linConstrDualObj_eq_iInf, EReal.iInf_add_coe]
    refine le_antisymm (le_iInf fun z ↦ ?_) (le_iInf fun w ↦ ?_)
    · let w := EuclideanSpace.finAddEquivProd.symm (xStar, WithLp.toLp 2 z)
      refine (iInf_le _ w).trans_eq ?_
      rw [hlag w, EuclideanSpace.finAddEquivProd.apply_symm_apply]
      dsimp only; rw [hquad_eq]
    · rw [hlag w]
      exact (iInf_le (fun z : Fin m → ℝ ↦ (∑ i : Fin m, g i (z i)) + (r₀ : EReal))
        (EuclideanSpace.finAddEquivProd w).2.ofLp).trans
        (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (hquad_ge _)))
  let v : Fin m → EReal := fun i ↦
    (((m : ℝ)⁻¹ : ℝ) : EReal) * TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s i)
  have hv_bot (i : Fin m) : v i ≠ ⊥ :=
    coe_pos_mul_ne_bot hc (TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hz₀ _)
  have hcoord (i : Fin m) : (⨅ t : ℝ, g i t) = -v i := iInf_miniBatch_coord_ereal hm h (s i)
  have hnt (i : Fin m) (_ : i ∈ (Finset.univ : Finset (Fin m))) : (⨅ t : ℝ, g i t) ≠ ⊤ := by
    rw [hcoord i]; exact fun ht ↦ hv_bot i (EReal.neg_eq_top_iff.1 ht)
  have hsum_neg : (∑ i : Fin m, -v i) = -(∑ i : Fin m, v i) := by
    by_cases hex_top : ∃ i₀ : Fin m, v i₀ = ⊤
    · obtain ⟨i₀, hi₀⟩ := hex_top
      rw [ereal_sum_eq_top_of_exists_top (fun i _ ↦ hv_bot i) (Finset.mem_univ i₀) hi₀,
        EReal.neg_top, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, EReal.neg_top,
        EReal.bot_add]
    · push Not at hex_top
      have hv_coe (i : Fin m) : v i = ((v i).toReal : EReal) :=
        (EReal.coe_toReal (hex_top i) (hv_bot i)).symm
      conv_lhs =>
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [hv_coe i, ← EReal.coe_neg]]
      conv_rhs =>
        rw [Finset.sum_congr rfl fun i _ ↦ hv_coe i, ← ereal_coe_sum, ← EReal.coe_neg,
          ← Finset.sum_neg_distrib, ereal_coe_sum]
  rw [hsplit, ereal_iInf_pi_sum_of_ne_top Finset.univ g hnt,
    Finset.sum_congr rfl fun i _ ↦ hcoord i, hsum_neg, miniBatchDual_apply, sub_eq_add_neg,
    add_comm]

private lemma lsc_coe_pos_mul {X : Type*} [TopologicalSpace X] {c : ℝ} (hc : 0 < c)
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ (c : EReal) * f x) := by
  intro x t hxt
  rcases eq_or_ne t ⊥ with rfl | ht_bot
  · exact Filter.Eventually.of_forall fun y ↦ bot_lt_iff_ne_bot.2 (coe_pos_mul_ne_bot hc (hf_bot y))
  have ht_top : t ≠ ⊤ := ne_top_of_lt hxt
  rw [← EReal.coe_toReal ht_top ht_bot] at hxt ⊢
  have hlt : ((c⁻¹ * t.toReal : ℝ) : EReal) < f x := by
    by_contra! hle
    have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 hc.le)
    rw [← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne'] at hmul
    exact hxt.not_ge hmul
  filter_upwards [hf_lsc x _ hlt] with y hy
  have hmul : (t.toReal : EReal) ≤ (c : EReal) * f y := by
    simpa [← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne'] using
      mul_le_mul_of_nonneg_left hy.le (EReal.coe_nonneg.2 hc.le)
  exact lt_of_le_of_ne hmul fun heq ↦ hy.ne' <| by
    rw [← coe_pos_inv_mul_cancel hc (f y), ← heq, ← EReal.coe_mul]

private lemma lsc_finset_sum {X ι : Type*} [TopologicalSpace X] (S : Finset ι)
    {f : ι → X → EReal} (hf_lsc : ∀ i ∈ S, LowerSemicontinuous (f i))
    (hf_bot : ∀ i ∈ S, ∀ x, f i x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | insert a s ha ih =>
    have hs_lsc := ih (fun i hi ↦ hf_lsc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_bot i (Finset.mem_insert_of_mem hi))
    have hadd := (hf_lsc a (Finset.mem_insert_self a s)).add' hs_lsc fun x ↦
      EReal.continuousAt_add (Or.inr (ereal_sum_ne_bot fun i hi ↦
        hf_bot i (Finset.mem_insert_of_mem hi) x))
        (Or.inl (hf_bot a (Finset.mem_insert_self a s) x))
    simpa [Finset.sum_insert ha] using hadd

private lemma convex_epigraph_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f g : E → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | f p.1 + g p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a₁ a₂ ha₁ ha₂ hsum
  simp only [mem_ofPred_eq] at hp hq ⊢
  have hpf : f p.1 ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (hg_bot p.1)] at hp; simp at hp
  have hpg : g p.1 ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot (hf_bot p.1)] at hp; simp at hp
  have hqf : f q.1 ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (hg_bot q.1)] at hq; simp at hq
  have hqg : g q.1 ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot (hf_bot q.1)] at hq; simp at hq
  have hcf := TauCeti.le_coe_of_convex_epigraph hf_conv hpf hqf ha₁ ha₂ hsum
  have hcg := TauCeti.le_coe_of_convex_epigraph hg_conv hpg hqg ha₁ ha₂ hsum
  rw [← EReal.coe_toReal hpf (hf_bot p.1), ← EReal.coe_toReal hpg (hg_bot p.1),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
  rw [← EReal.coe_toReal hqf (hf_bot q.1), ← EReal.coe_toReal hqg (hg_bot q.1),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
  have hle : (a₁ * (f p.1).toReal + a₂ * (f q.1).toReal) +
      (a₁ * (g p.1).toReal + a₂ * (g q.1).toReal) ≤ (a₁ • p + a₂ • q).2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
  exact (add_le_add hcf hcg).trans (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact hle)

private lemma convex_epigraph_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Finset ι) {f : ι → E → EReal}
    (hf_bot : ∀ i ∈ S, ∀ x, f i x ≠ ⊥)
    (hf_conv : ∀ i ∈ S, Convex ℝ {p : E × ℝ | f i p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | (∑ i ∈ S, f i p.1) ≤ (p.2 : EReal)} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro p hp q hq a₁ a₂ ha₁ ha₂ _
    simp only [Finset.sum_empty, mem_ofPred_eq, EReal.coe_nonneg] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha₁ hp) (mul_nonneg ha₂ hq)
  | insert a s ha ih =>
    have hs_conv := ih (fun i hi ↦ hf_bot i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_conv i (Finset.mem_insert_of_mem hi))
    have hadd := convex_epigraph_add
      (hf_bot a (Finset.mem_insert_self a s))
      (fun x ↦ ereal_sum_ne_bot fun i hi ↦ hf_bot i (Finset.mem_insert_of_mem hi) x)
      (hf_conv a (Finset.mem_insert_self a s)) hs_conv
    simpa [Finset.sum_insert ha] using hadd

private lemma mem_intrinsicInterior_box {k : ℕ} (D : Set ℝ) {z : EuclideanSpace ℝ (Fin k)}
    (hz : ∀ i : Fin k, z i ∈ intrinsicInterior ℝ D) :
    z ∈ intrinsicInterior ℝ {u : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, u i ∈ D} := by
  induction k with
  | zero =>
    have huniv : {u : EuclideanSpace ℝ (Fin 0) | ∀ i : Fin 0, u i ∈ D} = Set.univ := by
      ext u; simp
    rw [huniv]; exact interior_subset_intrinsicInterior (by simp)
  | succ k ih =>
    let e₁ : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm)
    let e : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr e₁).trans EuclideanSpace.finAddEquivProd.symm
    have hset : {u : EuclideanSpace ℝ (Fin (k + 1)) | ∀ i : Fin (k + 1), u i ∈ D} =
        e.toContinuousAffineEquiv ''
          ({v : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, v i ∈ D} ×ˢ D) := by
      ext u
      refine ⟨fun hu ↦ ⟨e.symm u, ⟨fun i ↦ ?_, ?_⟩, e.apply_symm_apply u⟩,
        fun ⟨p, ⟨hp1, hp2⟩, hpu⟩ ↦ ?_⟩
      · simpa [e, e₁] using hu (Fin.castAdd 1 i)
      · simpa [e, e₁] using hu (Fin.natAdd k 0)
      · change e p = u at hpu; subst hpu
        intro i; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa [e, e₁] using hp1 j
        · fin_cases j; simpa [e, e₁] using hp2
    rw [hset, ContinuousAffineEquiv.intrinsicInterior_image, intrinsicInterior_prod_eq]
    refine ⟨e.symm z, ⟨ih fun i ↦ ?_, ?_⟩, e.apply_symm_apply z⟩
    · simpa [e, e₁] using hz (Fin.castAdd 1 i)
    · simpa [e, e₁] using hz (Fin.natAdd k 0)

private lemma exists_miniBatchDual_ne_bot {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h)
    (A : Matrix (Fin m) (Fin d) ℝ) (xₜ : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ) (hm : 0 < m) :
    ∃ s₀ : EuclideanSpace ℝ (Fin m), miniBatchDual h A xₜ b η s₀ ≠ ⊥ := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  have hStar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc
  obtain ⟨u₀, hu₀_top⟩ := hStar_prop.exists_ne_top
  let s₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ u₀ / m)
  refine ⟨s₀, ?_⟩
  rw [miniBatchDual_apply]
  have hi (i : Fin m) : (((m : ℝ)⁻¹ : ℝ) : EReal) *
      TauCeti.fenchelConjugate (innerₗ ℝ) h ((m : ℝ) * s₀ i) =
      (((m : ℝ)⁻¹ * (TauCeti.fenchelConjugate (innerₗ ℝ) h u₀).toReal : ℝ) : EReal) := by
    have hmul : (m : ℝ) * s₀ i = u₀ := mul_div_cancel₀ u₀ hm_pos.ne'
    rw [hmul]
    conv_lhs => rw [← EReal.coe_toReal hu₀_top (hStar_prop.ne_bot u₀), ← EReal.coe_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hi i, ← ereal_coe_sum, ← EReal.coe_sub]
  exact EReal.coe_ne_bot _

/-- Strong duality and dual attainment for mini-batch convex-onto-linear proximal operators under
relative-interior qualification (`0 < m`, `0 < η`). -/
theorem exists_isMaxOn_miniBatchDual {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h)
    (A : Matrix (Fin m) (Fin d) ℝ) (xₜ : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (hqual : ∃ xHat : EuclideanSpace ℝ (Fin d),
      ∀ i : Fin m, A.toEuclideanLin xHat i + b i ∈ intrinsicInterior ℝ {z | h z ≠ ⊤}) :
    ∃ sStar : EuclideanSpace ℝ (Fin m),
      IsMaxOn (miniBatchDual h A xₜ b η) Set.univ sStar ∧
        miniBatchDual h A xₜ b η sStar =
          ⨅ x, (miniBatchLoss h A b x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  have hc : 0 < (m : ℝ)⁻¹ := inv_pos.2 hm_pos
  have hsum_bot : ∀ w : EuclideanSpace ℝ (Fin (d + m)),
      (∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) *
        h ((EuclideanSpace.finAddEquivProd w).2 i)) ≠ ⊥ := fun w ↦
    ereal_sum_ne_bot fun i _ ↦ coe_pos_mul_ne_bot hc (hh_prop.ne_bot _)
  have hf_bot : ∀ w, miniBatchAuxObj (m := m) h xₜ η w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.2 ⟨hsum_bot w, EReal.coe_ne_bot _⟩
  have hsum_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin (d + m)) × ℝ |
      (∑ i : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) *
        h ((EuclideanSpace.finAddEquivProd p.1).2 i)) ≤ (p.2 : EReal)} := by
    refine convex_epigraph_finset_sum (E := EuclideanSpace ℝ (Fin (d + m)))
      (f := fun i w ↦ (((m : ℝ)⁻¹ : ℝ) : EReal) * h ((EuclideanSpace.finAddEquivProd w).2 i))
      (Finset.univ : Finset (Fin m))
      (fun i _ w ↦ coe_pos_mul_ne_bot hc (hh_prop.ne_bot ((EuclideanSpace.finAddEquivProd w).2 i)))
      fun i _ p hp q hq a₁ a₂ ha₁ ha₂ hs ↦ ?_
    simp only [mem_ofPred_eq] at hp hq ⊢
    have hp' : h ((EuclideanSpace.finAddEquivProd p.1).2 i) ≤ (((m : ℝ) * p.2 : ℝ) : EReal) := by
      have hm_le := mul_le_mul_of_nonneg_left hp (EReal.coe_nonneg.2 hm_pos.le)
      conv_lhs at hm_le =>
        rw [show ((m : ℝ) : EReal) = (((m : ℝ)⁻¹)⁻¹ : ℝ) by simp, coe_pos_inv_mul_cancel hc]
      conv_rhs at hm_le => rw [← EReal.coe_mul]
      exact hm_le
    have hq' : h ((EuclideanSpace.finAddEquivProd q.1).2 i) ≤ (((m : ℝ) * q.2 : ℝ) : EReal) := by
      have hm_le := mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.2 hm_pos.le)
      conv_lhs at hm_le =>
        rw [show ((m : ℝ) : EReal) = (((m : ℝ)⁻¹)⁻¹ : ℝ) by simp, coe_pos_inv_mul_cancel hc]
      conv_rhs at hm_le => rw [← EReal.coe_mul]
      exact hm_le
    have hlin : (EuclideanSpace.finAddEquivProd (a₁ • p.1 + a₂ • q.1)).2 i =
        a₁ * (EuclideanSpace.finAddEquivProd p.1).2 i +
          a₂ * (EuclideanSpace.finAddEquivProd q.1).2 i := by
      rw [map_add, map_smul, map_smul]; simp
    have hcomb := hh_conv (x := (_, (m : ℝ) * p.2)) (y := (_, (m : ℝ) * q.2)) hp' hq' ha₁ ha₂ hs
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      mem_ofPred_eq, ← hlin] at hcomb
    exact (mul_le_mul_of_nonneg_left hcomb (EReal.coe_nonneg.2 hc.le)).trans_eq
      (by
        rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [hm_pos.ne'])
  have hquad_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin (d + m)) × ℝ |
      (((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd p.1).1 - xₜ‖ ^ 2 : ℝ) : EReal) ≤
        (p.2 : EReal)} := by
    intro p hp q hq a₁ a₂ ha₁ ha₂ hsum
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
    set u₁ := (EuclideanSpace.finAddEquivProd p.1).1 - xₜ
    set u₂ := (EuclideanSpace.finAddEquivProd q.1).1 - xₜ
    have hvec : (EuclideanSpace.finAddEquivProd (a₁ • p.1 + a₂ • q.1)).1 - xₜ =
        a₁ • u₁ + a₂ • u₂ := by
      have hxt_sum : (a₁ + a₂) • xₜ = xₜ := by rw [hsum, one_smul]
      rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst]
      calc a₁ • (EuclideanSpace.finAddEquivProd p.1).1 +
            a₂ • (EuclideanSpace.finAddEquivProd q.1).1 - xₜ
          = a₁ • (EuclideanSpace.finAddEquivProd p.1).1 +
              a₂ • (EuclideanSpace.finAddEquivProd q.1).1 - (a₁ + a₂) • xₜ := by rw [hxt_sum]
        _ = a₁ • u₁ + a₂ • u₂ := by dsimp [u₁, u₂]; rw [add_smul, smul_sub, smul_sub]; abel
    have hgap : a₁ * ‖u₁‖ ^ 2 + a₂ * ‖u₂‖ ^ 2 - ‖a₁ • u₁ + a₂ • u₂‖ ^ 2 =
        a₁ * a₂ * ‖u₁ - u₂‖ ^ 2 := by
      have hb : a₂ = 1 - a₁ := by linarith
      subst hb
      have hadd := norm_add_sq_real (a₁ • u₁) ((1 - a₁) • u₂)
      have hsub := norm_sub_sq_real u₁ u₂
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
        sq_abs, real_inner_smul_left, real_inner_smul_right] at hadd
      rw [hadd, hsub]; ring
    have hle_sq : ‖(EuclideanSpace.finAddEquivProd (a₁ • p.1 + a₂ • q.1)).1 - xₜ‖ ^ 2 ≤
        a₁ * ‖u₁‖ ^ 2 + a₂ * ‖u₂‖ ^ 2 := by
      rw [hvec]; linarith [hgap, mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg ‖u₁ - u₂‖)]
    have hmul := mul_le_mul_of_nonneg_left hle_sq (by positivity : 0 ≤ 1 / (2 * η))
    nlinarith
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin (d + m)) × ℝ |
      miniBatchAuxObj (m := m) h xₜ η p.1 ≤ (p.2 : EReal)} := by
    simp only [miniBatchAuxObj_apply]
    exact convex_epigraph_add hsum_bot
      (fun w ↦ EReal.coe_ne_bot ((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2))
      hsum_conv hquad_conv
  have hf_lsc : LowerSemicontinuous (miniBatchAuxObj (m := m) h xₜ η) := by
    have hsum_lsc := lsc_finset_sum Finset.univ
      (f := fun i (w : EuclideanSpace ℝ (Fin (d + m))) ↦
        (((m : ℝ)⁻¹ : ℝ) : EReal) * h ((EuclideanSpace.finAddEquivProd w).2 i))
      (fun i _ ↦ lsc_coe_pos_mul hc
        (hh_lsc.comp ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp
          (continuous_snd.comp EuclideanSpace.finAddEquivProd.continuous)))
        (fun _ ↦ hh_prop.ne_bot _))
      (fun i _ _ ↦ coe_pos_mul_ne_bot hc (hh_prop.ne_bot _))
    have hq_cont : Continuous (fun w : EuclideanSpace ℝ (Fin (d + m)) ↦
        (((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2 : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.2 <| continuous_const.mul <|
        (((continuous_fst.comp EuclideanSpace.finAddEquivProd.continuous).sub
          continuous_const).norm).pow 2
    exact hsum_lsc.add' hq_cont.lowerSemicontinuous fun w ↦
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inl (hsum_bot w))
  obtain ⟨s₀, hs₀_bot⟩ := exists_miniBatchDual_ne_bot hh_prop hh_conv hh_lsc A xₜ b η hm
  have hopt_bot : linConstrPrimalVal (miniBatchAuxObj h xₜ η) (miniBatchAuxMat A) (-b) ≠ ⊥ := by
    refine ne_bot_of_le_ne_bot hs₀_bot ?_
    rw [← linConstrDualObj_miniBatchAux_eq_miniBatchDual h A xₜ b hm hη s₀]
    exact linConstrDualObj_le_linConstrPrimalVal _ _ _ s₀
  obtain ⟨xHat, hxHat⟩ := hqual
  let zHat : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin xHat + b
  let wHat : EuclideanSpace ℝ (Fin (d + m)) := EuclideanSpace.finAddEquivProd.symm (xHat, zHat)
  have hwHat_feas : (miniBatchAuxMat A).toEuclideanLin wHat = -b := by
    rw [miniBatchAuxMat_toEuclideanLin_apply, EuclideanSpace.finAddEquivProd.apply_symm_apply]
    dsimp [zHat]; abel
  have hwHat_int : wHat ∈ intrinsicInterior ℝ {w | miniBatchAuxObj h xₜ η w ≠ ⊤} := by
    have hdom : {w : EuclideanSpace ℝ (Fin (d + m)) | miniBatchAuxObj h xₜ η w ≠ ⊤} =
        EuclideanSpace.finAddEquivProd.symm.toContinuousAffineEquiv ''
          (Set.univ ×ˢ {z : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, h (z i) ≠ ⊤}) := by
      ext w
      refine ⟨fun hw ↦ ⟨EuclideanSpace.finAddEquivProd w, ⟨trivial, fun i htop ↦ hw ?_⟩,
        EuclideanSpace.finAddEquivProd.symm_apply_apply w⟩, fun ⟨⟨x, z⟩, ⟨_, hz⟩, hw⟩ ↦ ?_⟩
      · rw [miniBatchAuxObj_apply, ereal_sum_eq_top_of_exists_top
            (fun j _ ↦ coe_pos_mul_ne_bot hc (hh_prop.ne_bot _)) (Finset.mem_univ i)
            (by rw [htop, EReal.coe_mul_top_of_pos hc]),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      · change EuclideanSpace.finAddEquivProd.symm (x, z) = w at hw; subst hw
        rw [mem_ofPred_eq, miniBatchAuxObj_apply,
          EuclideanSpace.finAddEquivProd.apply_symm_apply]
        refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
        have hall_coe (i : Fin m) :
            (((m : ℝ)⁻¹ : ℝ) : EReal) * h (z i) =
              (((m : ℝ)⁻¹ * (h (z i)).toReal : ℝ) : EReal) := by
          conv_lhs => rw [← EReal.coe_toReal (hz i) (hh_prop.ne_bot _), ← EReal.coe_mul]
        rw [Finset.sum_congr rfl fun i _ ↦ hall_coe i, ← ereal_coe_sum]
        exact EReal.coe_ne_top _
    rw [hdom, ContinuousAffineEquiv.intrinsicInterior_image, intrinsicInterior_prod_eq]
    exact ⟨(xHat, zHat), ⟨interior_subset_intrinsicInterior (by simp),
      mem_intrinsicInterior_box {z : ℝ | h z ≠ ⊤} fun i ↦ by simpa [zHat] using hxHat i⟩, rfl⟩
  obtain ⟨sStar, hsStar_eq, hsStar_max, _, _⟩ :=
    strongDuality hf_bot hf_conv hf_lsc hopt_bot ⟨wHat, hwHat_int, hwHat_feas⟩
  refine ⟨sStar, isMaxOn_univ_iff.2 fun s ↦ ?_, ?_⟩
  · rw [← linConstrDualObj_miniBatchAux_eq_miniBatchDual h A xₜ b hm hη s,
      ← linConstrDualObj_miniBatchAux_eq_miniBatchDual h A xₜ b hm hη sStar]
    exact isMaxOn_univ_iff.1 hsStar_max s
  · rw [← linConstrDualObj_miniBatchAux_eq_miniBatchDual h A xₜ b hm hη sStar, hsStar_eq,
      miniBatchAux_primalVal_eq_iInf]

/-- Strong duality and dual attainment for any finite real-valued convex loss `h : ℝ → ℝ`
(`0 < m`, `0 < η`), where the qualification condition holds automatically on `Set.univ`. -/
theorem exists_isMaxOn_miniBatchDual_of_real {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ Set.univ h)
    (A : Matrix (Fin m) (Fin d) ℝ) (xₜ : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hm : 0 < m) (hη : 0 < η) :
    ∃ sStar : EuclideanSpace ℝ (Fin m),
      IsMaxOn (miniBatchDual (fun z ↦ (h z : EReal)) A xₜ b η) Set.univ sStar ∧
        miniBatchDual (fun z ↦ (h z : EReal)) A xₜ b η sStar =
          ⨅ x, (miniBatchLoss (fun z ↦ (h z : EReal)) A b x +
            (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)) := by
  have hh_cont : Continuous h := continuousOn_univ.1 <|
    hh_conv.continuousOn_intrinsicInterior.mono fun x _ ↦
      interior_subset_intrinsicInterior (by simp : x ∈ interior (Set.univ : Set ℝ))
  have hh_epi : Convex ℝ {p : ℝ × ℝ | (h p.1 : EReal) ≤ (p.2 : EReal)} := by
    convert hh_conv.convex_epigraph using 1; ext p; simp [EReal.coe_le_coe_iff]
  have hdom : {z : ℝ | (h z : EReal) ≠ ⊤} = Set.univ := by ext z; simp
  exact exists_isMaxOn_miniBatchDual (TauCeti.isProper_coe h) hh_epi
    (EReal.continuous_coe_iff.2 hh_cont).lowerSemicontinuous A xₜ b hm hη
    ⟨0, fun _ ↦ by rw [hdom]; exact interior_subset_intrinsicInterior (by simp)⟩

private lemma coord_subdifferential_of_isMaxOn_miniBatchDual {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h)
    (A : Matrix (Fin m) (Fin d) ℝ) (xₜ : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hm : 0 < m)
    {sStar : EuclideanSpace ℝ (Fin m)}
    (hsStar : IsMaxOn (miniBatchDual h A xₜ b η) Set.univ sStar) (i : Fin m) :
    ((m : ℝ) * sStar i) ∈ TauCeti.subdifferential (innerₗ ℝ) h
      (A.toEuclideanLin (xₜ - η • Aᵀ.toEuclideanLin sStar) i + b i) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  have hc : 0 < (m : ℝ)⁻¹ := inv_pos.2 hm_pos
  let hStar := TauCeti.fenchelConjugate (innerₗ ℝ) h
  have hStar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc
  obtain ⟨s₀, hs₀_bot⟩ := exists_miniBatchDual_ne_bot hh_prop hh_conv hh_lsc A xₜ b η hm
  have hsStar_bot : miniBatchDual h A xₜ b η sStar ≠ ⊥ :=
    ne_bot_of_le_ne_bot hs₀_bot (isMaxOn_univ_iff.1 hsStar s₀)
  have hsStar_top : ∀ j : Fin m, hStar ((m : ℝ) * sStar j) ≠ ⊤ := fun j htop ↦ hsStar_bot <| by
    rw [miniBatchDual_apply, ereal_sum_eq_top_of_exists_top
        (fun k _ ↦ coe_pos_mul_ne_bot hc (hStar_prop.ne_bot _)) (Finset.mem_univ j)
        (by change (((m : ℝ)⁻¹ : ℝ) : EReal) * hStar ((m : ℝ) * sStar j) = ⊤
            rw [htop, EReal.coe_mul_top_of_pos hc]),
      EReal.sub_top]
  let zStar_i : ℝ := A.toEuclideanLin (xₜ - η • Aᵀ.toEuclideanLin sStar) i + b i
  let uStar_i : ℝ := (m : ℝ) * sStar i
  have hzStar_sub : zStar_i ∈ TauCeti.subdifferential (innerₗ ℝ) hStar uStar_i := by
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hStar_prop.ne_bot
      (hsStar_top i)).2 fun u hu_top ↦ ?_
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    by_contra! hgt
    set δ : ℝ := (hStar uStar_i).toReal + zStar_i * (u - uStar_i) - (hStar u).toReal
    let e_i : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
    set d_u : ℝ := (u - uStar_i) / m
    set C : ℝ := (m : ℝ) * ((|η| / 2) * ‖Aᵀ.toEuclideanLin (d_u • e_i)‖ ^ 2)
    set t : ℝ := min (2⁻¹ : ℝ) (δ / (2 * (C + 1)))
    have hδ : 0 < δ := sub_pos.2 hgt; have hC : 0 ≤ C := by positivity
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    let u_t : ℝ := (1 - t) * uStar_i + t * u
    let s_t : EuclideanSpace ℝ (Fin m) := sStar + (t * d_u) • e_i
    have hst_coord_i : (m : ℝ) * s_t i = u_t := by
      simp only [s_t, e_i, u_t, uStar_i, d_u, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, ite_true, smul_eq_mul]
      field_simp [hm_pos.ne']; ring
    have hst_coord_ne {j : Fin m} (hj : j ≠ i) : s_t j = sStar j := by
      simp [s_t, e_i, hj]
    have hconv_ut := TauCeti.le_coe_of_convex_epigraph
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
      (x := uStar_i) (y := u) (a := 1 - t) (b := t) (hsStar_top i) hu_top
      (sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))) ht_pos.le (by ring)
    have hut_top : hStar u_t ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv_ut
    have hst_top : ∀ j : Fin m, hStar ((m : ℝ) * s_t j) ≠ ⊤ := fun j ↦ by
      by_cases hj : j = i
      · subst hj; rwa [hst_coord_i]
      · rw [hst_coord_ne hj]; exact hsStar_top j
    have hmax_t := isMaxOn_univ_iff.1 hsStar s_t
    have hdual_coe (v : EuclideanSpace ℝ (Fin m)) (hv : ∀ j, hStar ((m : ℝ) * v j) ≠ ⊤) :
        miniBatchDual h A xₜ b η v =
          ((-(η / 2) * ‖Aᵀ.toEuclideanLin v‖ ^ 2 + ⟪A.toEuclideanLin xₜ + b, v⟫ -
            ∑ j : Fin m, (m : ℝ)⁻¹ * (hStar ((m : ℝ) * v j)).toReal : ℝ) : EReal) := by
      rw [miniBatchDual_apply]
      have hj (j : Fin m) : (((m : ℝ)⁻¹ : ℝ) : EReal) * hStar ((m : ℝ) * v j) =
          (((m : ℝ)⁻¹ * (hStar ((m : ℝ) * v j)).toReal : ℝ) : EReal) := by
        conv_lhs => rw [← EReal.coe_toReal (hv j) (hStar_prop.ne_bot _), ← EReal.coe_mul]
      change _ - ∑ j : Fin m, (((m : ℝ)⁻¹ : ℝ) : EReal) * hStar ((m : ℝ) * v j) = _
      rw [Finset.sum_congr rfl fun j _ ↦ hj j, ← ereal_coe_sum, ← EReal.coe_sub]
    rw [hdual_coe s_t hst_top, hdual_coe sStar hsStar_top, EReal.coe_le_coe_iff] at hmax_t
    have hsum_diff : (∑ j : Fin m, (m : ℝ)⁻¹ * (hStar ((m : ℝ) * s_t j)).toReal) -
        (∑ j : Fin m, (m : ℝ)⁻¹ * (hStar ((m : ℝ) * sStar j)).toReal) =
        (m : ℝ)⁻¹ * ((hStar u_t).toReal - (hStar uStar_i).toReal) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have herase : (∑ j ∈ Finset.univ.erase i, (m : ℝ)⁻¹ * (hStar ((m : ℝ) * s_t j)).toReal) =
          ∑ j ∈ Finset.univ.erase i, (m : ℝ)⁻¹ * (hStar ((m : ℝ) * sStar j)).toReal :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hst_coord_ne (Finset.ne_of_mem_erase hj)]
      rw [herase, hst_coord_i]; dsimp only [uStar_i]; ring
    have hquad_le :
        (m : ℝ)⁻¹ * (t * (zStar_i * (u - uStar_i)) - t ^ 2 * C) ≤
          (-(η / 2) * ‖Aᵀ.toEuclideanLin s_t‖ ^ 2 + ⟪A.toEuclideanLin xₜ + b, s_t⟫) -
            (-(η / 2) * ‖Aᵀ.toEuclideanLin sStar‖ ^ 2 + ⟪A.toEuclideanLin xₜ + b, sStar⟫) := by
      have hnorm : ‖Aᵀ.toEuclideanLin s_t‖ ^ 2 =
          ‖Aᵀ.toEuclideanLin sStar‖ ^ 2 +
            2 * t * ⟪Aᵀ.toEuclideanLin sStar, Aᵀ.toEuclideanLin (d_u • e_i)⟫ +
            t ^ 2 * ‖Aᵀ.toEuclideanLin (d_u • e_i)‖ ^ 2 := by
        have hlin : Aᵀ.toEuclideanLin s_t =
            Aᵀ.toEuclideanLin sStar + t • Aᵀ.toEuclideanLin (d_u • e_i) := by
          simp [s_t, mul_smul]
        rw [hlin, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]; ring
      have hadj : ⟪Aᵀ.toEuclideanLin sStar, Aᵀ.toEuclideanLin (d_u • e_i)⟫ =
          d_u * (A.toEuclideanLin (Aᵀ.toEuclideanLin sStar) i) := by
        rw [real_inner_comm, inner_transpose_toEuclideanLin, real_inner_smul_left,
          EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
      have hlin2 : ⟪A.toEuclideanLin xₜ + b, s_t⟫ - ⟪A.toEuclideanLin xₜ + b, sStar⟫ =
          t * d_u * (A.toEuclideanLin xₜ i + b i) := by
        rw [← inner_sub_right, show s_t - sStar = (t * d_u) • e_i by simp [s_t],
          real_inner_smul_right, real_inner_comm, EuclideanSpace.inner_single_left,
          starRingEnd_apply, star_trivial, one_mul, PiLp.add_apply]
      have hz_eq : A.toEuclideanLin xₜ i + b i -
          η * (A.toEuclideanLin (Aᵀ.toEuclideanLin sStar) i) = zStar_i := by
        simp [zStar_i, map_sub, map_smul]; ring
      have h_eq : (-(η / 2) * ‖Aᵀ.toEuclideanLin s_t‖ ^ 2 + ⟪A.toEuclideanLin xₜ + b, s_t⟫) -
          (-(η / 2) * ‖Aᵀ.toEuclideanLin sStar‖ ^ 2 + ⟪A.toEuclideanLin xₜ + b, sStar⟫) =
          (m : ℝ)⁻¹ * (t * (zStar_i * (u - uStar_i))) -
            (η / 2) * t ^ 2 * ‖Aᵀ.toEuclideanLin (d_u • e_i)‖ ^ 2 := by
        rw [hnorm]
        have h1 : (-(η / 2) * (‖Aᵀ.toEuclideanLin sStar‖ ^ 2 +
              2 * t * ⟪Aᵀ.toEuclideanLin sStar, Aᵀ.toEuclideanLin (d_u • e_i)⟫ +
              t ^ 2 * ‖Aᵀ.toEuclideanLin (d_u • e_i)‖ ^ 2) + ⟪A.toEuclideanLin xₜ + b, s_t⟫) -
            (-(η / 2) * ‖Aᵀ.toEuclideanLin sStar‖ ^ 2 + ⟪A.toEuclideanLin xₜ + b, sStar⟫) =
            (⟪A.toEuclideanLin xₜ + b, s_t⟫ - ⟪A.toEuclideanLin xₜ + b, sStar⟫) -
              η * t * ⟪Aᵀ.toEuclideanLin sStar, Aᵀ.toEuclideanLin (d_u • e_i)⟫ -
              (η / 2) * t ^ 2 * ‖Aᵀ.toEuclideanLin (d_u • e_i)‖ ^ 2 := by ring
        rw [h1, hlin2, hadj]; simp only [d_u, ← hz_eq]; field_simp [hm_pos.ne']
      rw [h_eq]
      have habs : η ≤ |η| := le_abs_self η
      have hterm_le : (η / 2) * t ^ 2 * ‖Aᵀ.toEuclideanLin (d_u • e_i)‖ ^ 2 ≤
          (|η| / 2) * t ^ 2 * ‖Aᵀ.toEuclideanLin (d_u • e_i)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t))
          (sq_nonneg _)
      have hc_id : (m : ℝ)⁻¹ * (t ^ 2 * C) =
          (|η| / 2) * t ^ 2 * ‖Aᵀ.toEuclideanLin (d_u • e_i)‖ ^ 2 := by
        simp only [C]; field_simp [hm_pos.ne']
      linarith
    have hut_le : (hStar u_t).toReal ≤ (1 - t) * (hStar uStar_i).toReal + t * (hStar u).toReal := by
      change hStar u_t ≤ _ at hconv_ut
      rwa [← EReal.coe_toReal hut_top (hStar_prop.ne_bot u_t), EReal.coe_le_coe_iff] at hconv_ut
    have hineq : t * (zStar_i * (u - uStar_i)) - t ^ 2 * C ≤
        (hStar u_t).toReal - (hStar uStar_i).toReal :=
      le_of_mul_le_mul_left (by linarith) hc
    have ht_bound : t * (2 * (C + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have hstep : δ ≤ t * C := le_of_mul_le_mul_left (by dsimp only [δ]; nlinarith) ht_pos
    nlinarith
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by ext; simp
  have hbi : TauCeti.fenchelConjugate (innerₗ ℝ).flip hStar zStar_i = h zStar_i := by
    rw [hflip]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hh_conv hh_lsc
      hh_prop.ne_bot) zStar_i
  have hzStar_sub' : zStar_i ∈ TauCeti.subdifferential (innerₗ ℝ).flip hStar uStar_i := by
    rwa [hflip]
  exact (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ ℝ) hbi).1 hzStar_sub'

/-- Mini-batch dual-to-primal recovery: any global maximizer `sStar` of `miniBatchDual h A xₜ b η`
recovers `TauCeti.proximalMap (miniBatchLoss h A b) ⟨η, hη.le⟩ xₜ = xₜ - η • Aᵀ sStar`, which is
the unique global minimizer of `x ↦ miniBatchLoss h A b x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2`
(`0 < m`, `0 < η`). -/
theorem proximalMap_and_isMinOn_of_isMaxOn_miniBatchDual {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h)
    (A : Matrix (Fin m) (Fin d) ℝ) (xₜ : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hm : 0 < m) (hη : 0 < η)
    {sStar : EuclideanSpace ℝ (Fin m)}
    (hsStar : IsMaxOn (miniBatchDual h A xₜ b η) Set.univ sStar) :
    let xStar := xₜ - η • Aᵀ.toEuclideanLin sStar
    TauCeti.proximalMap (miniBatchLoss h A b) ⟨η, hη.le⟩ xₜ = xStar ∧
      IsMinOn (fun x ↦ miniBatchLoss h A b x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal))
        Set.univ xStar ∧
      ∀ y, IsMinOn (fun x ↦ miniBatchLoss h A b x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal))
        Set.univ y → y = xStar := by
  intro xStar
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.2 hm
  have hc : 0 < (m : ℝ)⁻¹ := inv_pos.2 hm_pos
  have hsub (i : Fin m) := coord_subdifferential_of_isMaxOn_miniBatchDual hh_prop hh_conv hh_lsc
    A xₜ b hm hsStar i
  have hz_top (i : Fin m) : h (A.toEuclideanLin xStar i + b i) ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) (hsub i)
  have hloss_xStar : miniBatchLoss h A b xStar =
      ((∑ i : Fin m, (m : ℝ)⁻¹ * (h (A.toEuclideanLin xStar i + b i)).toReal : ℝ) : EReal) := by
    rw [miniBatchLoss_apply]
    have hi (i : Fin m) : (((m : ℝ)⁻¹ : ℝ) : EReal) * h (A.toEuclideanLin xStar i + b i) =
        (((m : ℝ)⁻¹ * (h (A.toEuclideanLin xStar i + b i)).toReal : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal (hz_top i) (hh_prop.ne_bot _), ← EReal.coe_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ hi i, ← ereal_coe_sum]
  have hstrong (x : EuclideanSpace ℝ (Fin d)) :
      miniBatchLoss h A b xStar + (((1 / (2 * η)) * ‖xStar - xₜ‖ ^ 2 : ℝ) : EReal) +
        (((1 / (2 * η)) * ‖x - xStar‖ ^ 2 : ℝ) : EReal) ≤
        miniBatchLoss h A b x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal) := by
    have hcoord_le (i : Fin m) :
        (((m : ℝ)⁻¹ * (h (A.toEuclideanLin xStar i + b i)).toReal +
          A.toEuclideanLin (x - xStar) i * sStar i : ℝ) : EReal) ≤
          (((m : ℝ)⁻¹ : ℝ) : EReal) * h (A.toEuclideanLin x i + b i) := by
      have hi := TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) (hsub i)
        (A.toEuclideanLin x i + b i)
      change h (A.toEuclideanLin xStar i + b i) + _ ≤ _ at hi
      rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_toReal (hz_top i) (hh_prop.ne_bot _), ← EReal.coe_add] at hi
      refine (mul_le_mul_of_nonneg_left hi (EReal.coe_nonneg.2 hc.le)).trans' ?_
      dsimp only [xStar]
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
      simp only [map_sub, PiLp.sub_apply]
      field_simp [hm_pos.ne']; exact le_of_eq (by ring)
    have hsum_le : miniBatchLoss h A b xStar + ((⟪Aᵀ.toEuclideanLin sStar, x - xStar⟫ : ℝ) : EReal)
        ≤ miniBatchLoss h A b x := by
      rw [hloss_xStar, ← EReal.coe_add, miniBatchLoss_apply]
      have hinner_sum : ⟪Aᵀ.toEuclideanLin sStar, x - xStar⟫ =
          ∑ i : Fin m, A.toEuclideanLin (x - xStar) i * sStar i := by
        rw [inner_transpose_toEuclideanLin]; simp [PiLp.inner_apply]
      rw [hinner_sum, ← Finset.sum_add_distrib, ereal_coe_sum]
      exact Finset.sum_le_sum fun i _ ↦ hcoord_le i
    have hnorm_id : (1 / (2 * η)) * ‖xStar - xₜ‖ ^ 2 + (1 / (2 * η)) * ‖x - xStar‖ ^ 2 =
        ⟪Aᵀ.toEuclideanLin sStar, x - xStar⟫ + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 := by
      have hsub_xt : xStar - xₜ = -(η • Aᵀ.toEuclideanLin sStar) := by simp [xStar]
      have hdiff : x - xₜ = (x - xStar) + (xStar - xₜ) := by abel
      rw [hdiff, norm_add_sq_real, hsub_xt, inner_neg_right, real_inner_smul_right,
        real_inner_comm]
      field_simp [hη.ne']; ring
    have h1 := add_le_add hsum_le (le_rfl (a := (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)))
    rw [hloss_xStar, ← EReal.coe_add, ← EReal.coe_add, add_assoc] at h1 ⊢
    rwa [hnorm_id]
  have hmin : IsMinOn (fun x ↦ miniBatchLoss h A b x +
      (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)) Set.univ xStar :=
    isMinOn_univ_iff.2 fun x ↦ (hstrong x).trans' <| by
      rw [hloss_xStar, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [show 0 ≤ (1 / (2 * η)) * ‖x - xStar‖ ^ 2 by positivity]
  have huniq : ∀ y, IsMinOn (fun x ↦ miniBatchLoss h A b x +
      (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)) Set.univ y → y = xStar := fun y hy ↦ by
    have hle := (hstrong y).trans (isMinOn_univ_iff.1 hy xStar)
    rw [hloss_xStar, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have h0 : (1 / (2 * η)) * ‖y - xStar‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (by positivity)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      ((mul_eq_zero.1 h0).resolve_left (by positivity))))
  let τ : ℝ≥0 := ⟨η, hη.le⟩
  have hτ : 0 < τ := hη
  have hres_iff (y : EuclideanSpace ℝ (Fin d)) :
      y ∈ TauCeti.moreauYosidaResolvent (miniBatchLoss h A b) τ xₜ ↔
        IsMinOn (fun x ↦ miniBatchLoss h A b x +
          (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)) Set.univ y := by
    simp_rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ xₜ, dist_comm xₜ, dist_eq_norm,
      show ∀ r : ℝ, r / (2 * (τ : ℝ)) = (1 / (2 * η)) * r from fun r ↦ by
        change r / (2 * η) = (1 / (2 * η)) * r; ring]
  have hprox_mem := TauCeti.proximalMap_mem_of_nonempty ⟨xStar, (hres_iff xStar).2 hmin⟩
  exact ⟨huniq _ ((hres_iff _).1 hprox_mem), hmin, huniq⟩

end MiniBatchDuality

end Papers.arxiv_2205_01457

end
