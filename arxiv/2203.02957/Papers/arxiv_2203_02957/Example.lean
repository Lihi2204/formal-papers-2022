module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "A
   regularized Newton method for $\ell_q$-norm composite optimization problems",
   arXiv:2203.02957, https://arxiv.org/abs/2203.02957. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02957.Defs
public import Papers.arxiv_2203_02957.SubdiffKL
public import Papers.arxiv_2203_02957.AlgorithmProps

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Example 1 for HpgSRN (`arXiv:2203.02957`)

Formalization of Example 1 (, `HpgSRN.tex:1666-1687`) from Yuqia Wu, Shaohua Pan,
and Xiaoqi Yang, *"A regularized Newton method for $\ell_q$-norm composite optimization
problems"*, `arXiv:2203.02957`, showing that Assumption 2 (`CurveRatioCondition`) is strictly
weaker than the direction-control condition (3.7) (`DirectionControlCondition`).

## Main declarations

- `ex1Scalar`, `ex1F`, `ex1A`, `ex1F_contDiff_two`, `ex1F_bddBelow`,
  `ex1F_locallyLipschitz_hessian`, `objective_ex1_eq_of_mem_Icc`, `ex1TSeq`, `ex1Seq`, and
  `example1_curveRatio_and_not_directionControl`.
-/

public section

namespace Papers.arxiv_2203_02957

open scoped RealInnerProductSpace NNReal ENNReal
open Filter Topology Set

/-! ### Private 1D-to-`EuclideanSpace ℝ (Fin 1)` Calculus and Sequence Helpers -/

/-- Helper for 1D `Fin 1` construction `e0Fin1`. -/
@[expose] noncomputable def e0Fin1 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(1 : ℝ)]

private lemma inner_e0Fin1 (v : EuclideanSpace ℝ (Fin 1)) :
    ⟪e0Fin1, v⟫ = v.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, e0Fin1]

private lemma norm_e0Fin1 : ‖e0Fin1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e0Fin1]

/-- Helper for 1D `Fin 1` construction `norm_fin1_eq_abs`. -/
lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ = |v.ofLp 0| := by
  have hv : v = v.ofLp 0 • e0Fin1 := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp [e0Fin1]
  conv_lhs => rw [hv]
  rw [norm_smul, Real.norm_eq_abs, norm_e0Fin1, mul_one]

/-- Helper for 1D `Fin 1` construction `dist_fin1_eq_abs`. -/
lemma dist_fin1_eq_abs (u v : EuclideanSpace ℝ (Fin 1)) :
    dist u v = |u.ofLp 0 - v.ofLp 0| := by
  rw [dist_eq_norm, norm_fin1_eq_abs]; rfl

/-- Helper for 1D `Fin 1` construction `norm_sub_fin1_eq_abs`. -/
lemma norm_sub_fin1_eq_abs {S : Finset (Fin 1)} (h0 : (0 : Fin 1) ∈ S)
    (u : EuclideanSpace ℝ S) :
    ‖u‖ = |u.ofLp ⟨0, h0⟩| := by
  rw [EuclideanSpace.norm_eq]
  have huniv : (Finset.univ : Finset S) = {⟨0, h0⟩} := by
    ext ⟨i, hi⟩; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
  rw [huniv, Finset.sum_singleton, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

/-- Helper for 1D `Fin 1` construction `toEuclideanLin_one_fin1`. -/
lemma toEuclideanLin_one_fin1 (z : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z = z := by
  ext i
  change Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) z.ofLp i = z.ofLp i
  simp

/-- Helper for 1D `Fin 1` construction `gradient_fin1`. -/
lemma gradient_fin1 {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (z : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w.ofLp 0)) z = g' (z.ofLp 0) • e0Fin1 := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  refine ((hg (z.ofLp 0)).comp_hasFDerivAt z p.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [smul_apply, EuclideanSpace.coe_proj, p, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial, inner_e0Fin1]

/-- Helper for 1D `Fin 1` construction `fderiv_gradient_fin1`. -/
lemma fderiv_gradient_fin1 {g g' g'' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (z : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w.ofLp 0))) z =
      g'' (z.ofLp 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [show gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w.ofLp 0)) =
      fun w ↦ g' (w.ofLp 0) • e0Fin1 from funext (gradient_fin1 hg)]
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  refine ((hg' (z.ofLp 0)).comp_hasFDerivAt z p.hasFDerivAt |>.smul_const e0Fin1).fderiv.trans ?_
  ext v i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp [p, e0Fin1, mul_comm]

/-- Helper for 1D `Fin 1` construction `contDiff_two_fin1_of_hasDerivAt`. -/
lemma contDiff_two_fin1_of_hasDerivAt {g g' g'' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hg'' : Continuous g'') :
    ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w.ofLp 0)) := by
  have hcd1 : ContDiffOn ℝ 1 g' Set.univ := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_univ]
    exact ⟨fun t _ ↦ (hg' t).differentiableAt.differentiableWithinAt, by simp,
      (funext fun t ↦ (hg' t).deriv) ▸ (contDiff_zero.2 hg'').contDiffOn⟩
  have hcd2 : ContDiffOn ℝ 2 g Set.univ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_univ]
    exact ⟨fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt, by simp,
      (funext fun t ↦ (hg t).deriv) ▸ hcd1⟩
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  exact (contDiffOn_univ.1 hcd2).comp (p.contDiff.of_le le_top)

/-- Helper for 1D `Fin 1` construction `locallyLipschitz_fderiv_gradient_fin1`. -/
lemma locallyLipschitz_fderiv_gradient_fin1 {g g' g'' : ℝ → ℝ} {K : ℝ≥0}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hLip : LipschitzWith K g'') :
    LocallyLipschitz (fderiv ℝ (gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w.ofLp 0)))) := by
  refine LipschitzWith.locallyLipschitz (K := K) fun z₁ z₂ ↦ ?_
  rw [fderiv_gradient_fin1 hg hg' z₁, fderiv_gradient_fin1 hg hg' z₂,
    edist_dist, edist_dist, dist_eq_norm]
  have hsub : g'' (z₁.ofLp 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) -
      g'' (z₂.ofLp 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
      (g'' (z₁.ofLp 0) -
        g'' (z₂.ofLp 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext v; simp [sub_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have h1 : |g'' (z₁.ofLp 0) - g'' (z₂.ofLp 0)| *
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤ (K : ℝ) * dist z₁ z₂ := by
    calc |g'' (z₁.ofLp 0) - g'' (z₂.ofLp 0)| *
          ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖
        ≤ |g'' (z₁.ofLp 0) - g'' (z₂.ofLp 0)| * 1 := mul_le_mul_of_nonneg_left hid (abs_nonneg _)
      _ = dist (g'' (z₁.ofLp 0)) (g'' (z₂.ofLp 0)) := by rw [mul_one, Real.dist_eq]
      _ ≤ (K : ℝ) * dist (z₁.ofLp 0) (z₂.ofLp 0) := hLip.dist_le_mul _ _
      _ = (K : ℝ) * dist z₁ z₂ := by rw [dist_fin1_eq_abs, Real.dist_eq]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
  exact ENNReal.ofReal_le_ofReal h1

private lemma hasDerivAt_piecewise_1_4 {f f' p1 p1' p2 p2' p3 p3' : ℝ → ℝ}
    (hp1_eq : ∀ {t : ℝ}, t ≤ 1 → f t = p1 t)
    (hp2_eq : ∀ {t : ℝ}, 1 ≤ t → t ≤ 4 → f t = p2 t)
    (hp3_eq : ∀ {t : ℝ}, 4 ≤ t → f t = p3 t)
    (hp1'_eq : ∀ {t : ℝ}, t ≤ 1 → f' t = p1' t)
    (hp2'_eq : ∀ {t : ℝ}, 1 ≤ t → t ≤ 4 → f' t = p2' t)
    (hp3'_eq : ∀ {t : ℝ}, 4 ≤ t → f' t = p3' t)
    (hp1_d : ∀ t ≤ 1, HasDerivAt p1 (p1' t) t)
    (hp2_d : ∀ t, 1 ≤ t → t ≤ 4 → HasDerivAt p2 (p2' t) t)
    (hp3_d : ∀ t, 4 ≤ t → HasDerivAt p3 (p3' t) t) :
    ∀ t : ℝ, HasDerivAt f (f' t) t := by
  intro t
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · rw [hp1'_eq ht1.le]
    exact (hp1_d t ht1.le).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds ht1) fun s hs ↦ hp1_eq hs.le)
  · have hleft : HasDerivWithinAt f (f' 1) (Iic 1) 1 := by
      rw [hp1'_eq le_rfl]
      exact (hp1_d 1 le_rfl).hasDerivWithinAt.congr (fun s hs ↦ hp1_eq hs) (hp1_eq le_rfl)
    have hright : HasDerivWithinAt f (f' 1) (Ici 1) 1 := by
      rw [hp2'_eq le_rfl (by norm_num)]
      have hnhds : Ico (1 : ℝ) 4 ∈ 𝓝[Ici (1 : ℝ)] 1 := by
        rw [← Ici_inter_Iio]
        exact Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 4)))
      exact (hp2_d 1 le_rfl (by norm_num)).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun s hs ↦ hp2_eq hs.1 hs.2.le)
        (hp2_eq le_rfl (by norm_num))
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]; exact hleft.union hright
  · rcases lt_trichotomy t 4 with ht4 | rfl | ht4
    · rw [hp2'_eq ht1.le ht4.le]
      exact (hp2_d t ht1.le ht4.le).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds ht1 ht4) fun s hs ↦ hp2_eq hs.1.le hs.2.le)
    · have hleft : HasDerivWithinAt f (f' 4) (Iic 4) 4 := by
        rw [hp2'_eq (by norm_num) le_rfl]
        have hnhds : Ioc (1 : ℝ) 4 ∈ 𝓝[Iic (4 : ℝ)] 4 := by
          rw [← Ioi_inter_Iic]
          exact Filter.inter_mem
            (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 4)))
            self_mem_nhdsWithin
        exact (hp2_d 4 (by norm_num) le_rfl).hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun s hs ↦ hp2_eq hs.1.le hs.2)
          (hp2_eq (by norm_num) le_rfl)
      have hright : HasDerivWithinAt f (f' 4) (Ici 4) 4 := by
        rw [hp3'_eq le_rfl]
        exact (hp3_d 4 le_rfl).hasDerivWithinAt.congr (fun s hs ↦ hp3_eq hs) (hp3_eq le_rfl)
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]; exact hleft.union hright
    · rw [hp3'_eq ht4.le]
      exact (hp3_d t ht4.le).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds ht4) fun s hs ↦ hp3_eq hs.le)

private lemma lipschitzWith_of_Iic_Ici {g : ℝ → ℝ} {K : ℝ≥0} (a : ℝ)
    (hL : ∀ x ≤ a, ∀ y ≤ a, |g x - g y| ≤ (K : ℝ) * |x - y|)
    (hR : ∀ x ≥ a, ∀ y ≥ a, |g x - g y| ≤ (K : ℝ) * |x - y|) :
    LipschitzWith K g := by
  have hord : ∀ x y : ℝ, x ≤ y → |g x - g y| ≤ (K : ℝ) * (y - x) := fun x y hxy ↦ by
    by_cases hy : y ≤ a
    · have h := hL x (hxy.trans hy) y hy
      rwa [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)] at h
    · push Not at hy
      by_cases hx : a ≤ x
      · have h := hR x hx y (hx.trans hxy)
        rwa [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)] at h
      · push Not at hx
        have ha := hL x hx.le a le_rfl
        have hb := hR a le_rfl y hy.le
        rw [abs_sub_comm x a, abs_of_nonneg (sub_nonneg.2 hx.le)] at ha
        rw [abs_sub_comm a y, abs_of_nonneg (sub_nonneg.2 hy.le)] at hb
        calc |g x - g y| ≤ |g x - g a| + |g a - g y| := abs_sub_le _ _ _
          _ ≤ (K : ℝ) * (a - x) + (K : ℝ) * (y - a) := add_le_add ha hb
          _ = (K : ℝ) * (y - x) := by ring
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y; rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · have h := hord x y hxy
    rwa [← abs_of_nonneg (sub_nonneg.2 hxy), abs_sub_comm y x] at h
  · have h := hord y x hyx
    rw [abs_sub_comm (g x) (g y)]
    rwa [← abs_of_nonneg (sub_nonneg.2 hyx)] at h

private lemma minAbsNonzero_fin1_of_pos {t : ℝ} (ht : 0 < t) :
    minAbsNonzero (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1)) = t := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  have hx0 : x.ofLp 0 = t := rfl
  have hx_ne : x ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    simp only [x, Matrix.cons_val_zero] at h0
    exact ht.ne' h0
  refine le_antisymm ?_ ?_
  · exact (minAbsNonzero_le (mem_support_iff.2 (by rw [hx0]; exact ht.ne'))).trans_eq
      (by rw [hx0, abs_of_pos ht])
  · rw [le_minAbsNonzero_iff hx_ne]
    intro i _; obtain rfl : i = 0 := Subsingleton.elim i 0; rw [hx0, abs_of_pos ht]

private lemma switchingCondition_fin1_of_one_lt {μ t tBar : ℝ}
    (hμ : 1 ≤ μ) (htBar : 1 < tBar) (hlt : tBar < t) :
    SwitchingCondition (1 / 2) 1 μ
      (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 ![tBar] : EuclideanSpace ℝ (Fin 1)) := by
  have htBar_pos : 0 < tBar := zero_lt_one.trans htBar
  have ht_pos : 0 < t := htBar_pos.trans hlt
  rw [switchingCondition_def]
  refine ⟨?_, ?_⟩
  · ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [signVec_apply, signVec_apply]
    simp [Real.sign_of_pos ht_pos, Real.sign_of_pos htBar_pos]
  · rw [minAbsNonzero_fin1_of_pos ht_pos, minAbsNonzero_fin1_of_pos htBar_pos,
      show (1 / 2 : ℝ) - 2 = -(3 : ℝ) / 2 by ring]
    have hpow_le : t ^ (-(3 : ℝ) / 2) ≤ tBar ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos htBar_pos hlt.le (by norm_num)
    have hpow_le1 : tBar ^ (-(3 : ℝ) / 2) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one htBar.le (by norm_num)).trans_eq (Real.one_rpow _)
    linarith

/-- Helper for 1D `Fin 1` construction `h1D_half_global_min`. -/
lemma h1D_half_global_min {μ s tBar : ℝ}
    (hμ : 4 ≤ μ) (hs : 1 ≤ s) (htBar : 1 < tBar)
    (hderiv : μ * (tBar - s) + (1 / 2 : ℝ) * tBar ^ (-(1 : ℝ) / 2) = 0)
    (hval : (μ / 2) * (tBar - s) ^ 2 + tBar ^ ((1 : ℝ) / 2) ≤ (μ / 2) * (s - 1) ^ 2) :
    ∀ z : ℝ, (μ / 2) * (tBar - s) ^ 2 + |tBar| ^ ((1 : ℝ) / 2) ≤
      (μ / 2) * (z - s) ^ 2 + |z| ^ ((1 : ℝ) / 2) := by
  have htBar_pos : 0 < tBar := zero_lt_one.trans htBar
  rw [abs_of_pos htBar_pos]
  let φ : ℝ → ℝ := fun z ↦ (μ / 2) * (z - s) ^ 2 + z ^ ((1 : ℝ) / 2)
  let φ' : ℝ → ℝ := fun z ↦ μ * (z - s) + (1 / 2 : ℝ) * z ^ (-(1 : ℝ) / 2)
  let φ'' : ℝ → ℝ := fun z ↦ μ - (1 / 4 : ℝ) * z ^ (-(3 : ℝ) / 2)
  have hφ_d : ∀ z : ℝ, 0 < z → HasDerivAt φ (φ' z) z := fun z hz ↦ by
    have h1 := (((hasDerivAt_id z).sub_const s).pow 2).const_mul (μ / 2)
    have h2 := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hz.ne')
    refine (h1.add h2).congr_deriv ?_
    rw [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by ring]; simp only [id_eq]; ring
  have hφ'_d : ∀ z : ℝ, 0 < z → HasDerivAt φ' (φ'' z) z := fun z hz ↦ by
    have h1 := ((hasDerivAt_id z).sub_const s).const_mul μ
    have h2 := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hz.ne')).const_mul
      (1 / 2 : ℝ)
    refine (h1.add h2).congr_deriv ?_
    rw [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by ring]; dsimp [φ'']; ring
  have hφ''_pos : ∀ z : ℝ, 1 ≤ z → 0 < φ'' z := fun z hz ↦ by
    have hpow : z ^ (-(3 : ℝ) / 2) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hz (by norm_num)).trans_eq (Real.one_rpow _)
    dsimp [φ'']; linarith
  have hφ'_mono : StrictMonoOn φ' (Set.Ici 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
      (fun z hz ↦ (hφ'_d z (zero_lt_one.trans_le hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hφ'_d z (zero_lt_one.trans_le (interior_subset hz))).hasDerivWithinAt)
      (fun z hz ↦ hφ''_pos z (interior_subset hz))
  intro z
  rcases lt_or_ge z 1 with hz1 | hz1
  · have hsq : (s - 1) ^ 2 ≤ (z - s) ^ 2 := by
      rw [← sq_abs (s - 1), ← sq_abs (z - s), abs_of_nonneg (sub_nonneg.2 hs),
        abs_sub_comm z s, abs_of_nonneg (by linarith)]
      exact pow_le_pow_left₀ (sub_nonneg.2 hs) (by linarith) 2
    have hquad : (μ / 2) * (s - 1) ^ 2 ≤ (μ / 2) * (z - s) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hrpow_nn : 0 ≤ |z| ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg z) _
    linarith
  · rw [abs_of_nonneg (zero_le_one.trans hz1)]
    rcases lt_trichotomy z tBar with hzt | rfl | htz
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hzt
        (fun w hw ↦
          (hφ_d w (zero_lt_one.trans_le (hz1.trans hw.1))).continuousAt.continuousWithinAt)
        (fun w hw ↦ hφ_d w (zero_lt_one.trans_le (hz1.trans hw.1.le)))
      have hφ'_lt : φ' c < 0 := hderiv ▸ hφ'_mono (hz1.trans hc.1.le) htBar.le hc.2
      have hdiff : φ tBar - φ z = φ' c * (tBar - z) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hzt.ne')]
      have hneg : φ tBar - φ z < 0 := hdiff ▸ mul_neg_of_neg_of_pos hφ'_lt (sub_pos.2 hzt)
      dsimp [φ] at hneg; linarith
    · exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' htz
        (fun w hw ↦
          (hφ_d w (zero_lt_one.trans_le (htBar.le.trans hw.1))).continuousAt.continuousWithinAt)
        (fun w hw ↦ hφ_d w (zero_lt_one.trans_le (htBar.le.trans hw.1.le)))
      have hφ'_gt : 0 < φ' c := hderiv ▸ hφ'_mono htBar.le (htBar.le.trans hc.1.le) hc.1
      have hdiff : φ z - φ tBar = φ' c * (z - tBar) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 htz.ne')]
      have hpos : 0 < φ z - φ tBar := hdiff ▸ mul_pos hφ'_gt (sub_pos.2 htz)
      dsimp [φ] at hpos; linarith

/-- Helper for 1D `Fin 1` construction `proxMap_fin1_of_h1D_min`. -/
lemma proxMap_fin1_of_h1D_min {g g' : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (g' w) w) {μ t tBar : ℝ} (hμ : 0 < μ)
    (hmin : ∀ z : ℝ, (μ / 2) * (tBar - (t - μ⁻¹ * g' t)) ^ 2 + |tBar| ^ ((1 : ℝ) / 2) ≤
      (μ / 2) * (z - (t - μ⁻¹ * g' t)) ^ 2 + |z| ^ ((1 : ℝ) / 2)) :
    (WithLp.toLp 2 ![tBar] : EuclideanSpace ℝ (Fin 1)) ∈
      proxMap (fun z ↦ (1 : ℝ) * lqQuasiNormPow (1 / 2) z) μ⁻¹
        ((WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1)) -
          μ⁻¹ • gradient (psi (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun w ↦ g (w.ofLp 0)))
            (WithLp.toLp 2 ![t])) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ g (w.ofLp 0)
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  let xBar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![tBar]
  have hpsi : psi (1 : Matrix (Fin 1) (Fin 1) ℝ) f = f := by
    ext w; rw [psi_def, toEuclideanLin_one_fin1]
  have hgrad : gradient (psi (1 : Matrix (Fin 1) (Fin 1) ℝ) f) x = g' t • e0Fin1 := by
    rw [hpsi]; exact gradient_fin1 hg x
  rw [mem_proxMap_iff (inv_pos.2 hμ), hgrad, show (2 * μ⁻¹)⁻¹ = μ / 2 by field_simp [hμ.ne']]
  intro z
  have hy0 : (x - μ⁻¹ • (g' t • e0Fin1)).ofLp 0 = t - μ⁻¹ * g' t := by simp [x, e0Fin1]
  have hnorm_xBar : ‖xBar - (x - μ⁻¹ • (g' t • e0Fin1))‖ ^ 2 =
      (tBar - (t - μ⁻¹ * g' t)) ^ 2 := by
    rw [norm_fin1_eq_abs, PiLp.sub_apply, hy0, sq_abs]; rfl
  have hnorm_z : ‖z - (x - μ⁻¹ • (g' t • e0Fin1))‖ ^ 2 =
      (z.ofLp 0 - (t - μ⁻¹ * g' t)) ^ 2 := by
    rw [norm_fin1_eq_abs, PiLp.sub_apply, hy0, sq_abs]
  have hq_xBar : (1 : ℝ) * lqQuasiNormPow (1 / 2) xBar = |tBar| ^ ((1 : ℝ) / 2) := by
    simp [lqQuasiNormPow_def, xBar]
  have hq_z : (1 : ℝ) * lqQuasiNormPow (1 / 2) z = |z.ofLp 0| ^ ((1 : ℝ) / 2) := by
    simp [lqQuasiNormPow_def]
  rw [hnorm_xBar, hnorm_z, hq_xBar, hq_z]
  exact hmin (z.ofLp 0)

private lemma minEig_smul_id_fin1 {S : Finset (Fin 1)} (h0 : (0 : Fin 1) ∈ S) (c : ℝ) :
    minEig (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S)) = c := by
  have hzero : minEig (0 : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S) = 0 := by
    rw [minEig_def]
    have hset : {r : ℝ | ∃ v : EuclideanSpace ℝ S, ‖v‖ = 1 ∧
        r = ⟪(0 : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S) v, v⟫} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, zero_apply, inner_zero_left, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl
        refine ⟨WithLp.toLp 2 (fun _ : S ↦ (1 : ℝ)), ?_, rfl⟩
        rw [norm_sub_fin1_eq_abs h0]; simp
    rw [hset, csInf_singleton]
  have hnt : Nontrivial (EuclideanSpace ℝ S) :=
    ⟨⟨WithLp.toLp 2 (fun _ : S ↦ (1 : ℝ)), 0, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
      simpa using congrArg (fun v : EuclideanSpace ℝ S ↦ v.ofLp ⟨0, h0⟩) h)⟩⟩
  have h0eq : (0 : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S) +
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S) =
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S) := zero_add _
  rw [← h0eq, minEig_add_smul_id, hzero, zero_add]

/-- Helper for 1D `Fin 1` construction `gradient_objectiveSub_fin1`. -/
lemma gradient_objectiveSub_fin1 {g g' g'' : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (g' w) w) (hg' : ∀ w, HasDerivAt g' (g'' w) w)
    (hg'' : Continuous g'') (q lam : ℝ) (S : Finset (Fin 1)) (h0 : (0 : Fin 1) ∈ S)
    {u : EuclideanSpace ℝ S} (ht : u.ofLp ⟨0, h0⟩ ≠ 0) :
    (gradient (objectiveSub (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun w ↦ g (w.ofLp 0)) q lam S)
        u).ofLp ⟨0, h0⟩ =
      g' (u.ofLp ⟨0, h0⟩) +
        lam * q * Real.sign (u.ofLp ⟨0, h0⟩) * |u.ofLp ⟨0, h0⟩| ^ (q - 1) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ g (w.ofLp 0)
  have hf : ContDiff ℝ 2 f := contDiff_two_fin1_of_hasDerivAt hg hg' hg''
  have hu : ∀ i : S, u.ofLp i ≠ 0 := fun ⟨i, hi⟩ ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0; exact ht
  rw [gradient_objectiveSub_apply hf lam S hu ⟨0, h0⟩, gradient_psiSub_eq hf S u,
    restrictSubspace_apply]
  have hpsi : psi (1 : Matrix (Fin 1) (Fin 1) ℝ) f = f := by
    ext w; rw [psi_def, toEuclideanLin_one_fin1]
  have he0 : e0Fin1.ofLp 0 = 1 := rfl
  rw [hpsi, gradient_fin1 hg (embedSubspace S u), PiLp.smul_apply, smul_eq_mul,
    embedSubspace_apply_of_mem u h0, he0, mul_one]

/-- Helper for 1D `Fin 1` construction `regHessianSub_fin1_eq`. -/
lemma regHessianSub_fin1_eq {g g' g'' : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (g' w) w) (hg' : ∀ w, HasDerivAt g' (g'' w) w)
    (hg'' : Continuous g'') (q lam b₁ b₂ σ : ℝ) (S : Finset (Fin 1)) (h0 : (0 : Fin 1) ∈ S)
    {u : EuclideanSpace ℝ S} (ht : u.ofLp ⟨0, h0⟩ ≠ 0)
    (hpos : 0 ≤ g'' (u.ofLp ⟨0, h0⟩) + lam * q * (q - 1) * |u.ofLp ⟨0, h0⟩| ^ (q - 2)) :
    regHessianSub (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun w ↦ g (w.ofLp 0)) q lam b₁ b₂ σ S u =
      (g'' (u.ofLp ⟨0, h0⟩) + lam * q * (q - 1) * |u.ofLp ⟨0, h0⟩| ^ (q - 2) +
        b₂ * |g' (u.ofLp ⟨0, h0⟩) +
          lam * q * Real.sign (u.ofLp ⟨0, h0⟩) * |u.ofLp ⟨0, h0⟩| ^ (q - 1)| ^ σ) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ g (w.ofLp 0)
  have hf : ContDiff ℝ 2 f := contDiff_two_fin1_of_hasDerivAt hg hg' hg''
  have hu : ∀ i : S, u.ofLp i ≠ 0 := fun ⟨i, hi⟩ ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0; exact ht
  let cH : ℝ := g'' (u.ofLp ⟨0, h0⟩) + lam * q * (q - 1) * |u.ofLp ⟨0, h0⟩| ^ (q - 2)
  have hhess : hessianSub (1 : Matrix (Fin 1) (Fin 1) ℝ) f q lam S u =
      cH • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ S) := by
    ext v ⟨i, hi⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have heq_idx : (⟨0, hi⟩ : S) = ⟨0, h0⟩ := rfl
    rw [heq_idx, hessianSub_apply hf lam S hu v, hessianSub_psiSub_eq hf S u]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearIsometry.coe_toContinuousLinearMap, Matrix.transpose_one, toEuclideanLin_one_fin1,
      restrictSubspace_apply, PiLp.add_apply, smul_apply, ContinuousLinearMap.id_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [fderiv_gradient_fin1 hg hg' (embedSubspace S u), smul_apply,
      ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul,
      embedSubspace_apply_of_mem _ h0, embedSubspace_apply_of_mem _ h0]
    dsimp [cH]; ring_nf
  have hzeta : zetaSub (1 : Matrix (Fin 1) (Fin 1) ℝ) f q lam S u = 0 := by
    rw [zetaSub_def, hhess, minEig_smul_id_fin1 h0 cH]
    exact max_eq_right (neg_nonpos.2 hpos)
  have hgrad_norm : ‖gradient (objectiveSub (1 : Matrix (Fin 1) (Fin 1) ℝ) f q lam S) u‖ =
      |g' (u.ofLp ⟨0, h0⟩) +
        lam * q * Real.sign (u.ofLp ⟨0, h0⟩) * |u.ofLp ⟨0, h0⟩| ^ (q - 1)| := by
    rw [norm_sub_fin1_eq_abs h0, gradient_objectiveSub_fin1 hg hg' hg'' q lam S h0 ht]
  rw [regHessianSub_def, hhess, hzeta, mul_zero, zero_add, hgrad_norm]
  ext v i; simp [cH, add_mul]

/-- Helper for 1D `Fin 1` construction `mkFin1HpgSRNSequence`. -/
@[expose] noncomputable def mkFin1HpgSRNSequence
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {μ₀ muMax σ varrho : ℝ}
    (hmuMin : 0 < μ₀) (hmuMax : μ₀ < muMax) (hmu1 : 1 ≤ μ₀)
    (hσ : σ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hvarrho : varrho ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (tSeq tBarSeq dSeq : ℕ → ℝ)
    (ht_pos : ∀ k, 0 < tSeq k)
    (htBar_gt1 : ∀ k, 1 < tBarSeq k)
    (htBar_lt : ∀ k, tBarSeq k < tSeq k)
    (hpg_step : ∀ k,
      (WithLp.toLp 2 ![tBarSeq k] : EuclideanSpace ℝ (Fin 1)) ∈
        proxMap (fun z ↦ (1 : ℝ) * lqQuasiNormPow (1 / 2) z) μ₀⁻¹
          ((WithLp.toLp 2 ![tSeq k] : EuclideanSpace ℝ (Fin 1)) -
            μ₀⁻¹ • gradient (psi (1 : Matrix (Fin 1) (Fin 1) ℝ) f)
              (WithLp.toLp 2 ![tSeq k])) ∧
      objective (1 : Matrix (Fin 1) (Fin 1) ℝ) f (1 / 2) 1 (WithLp.toLp 2 ![tBarSeq k]) ≤
        objective (1 : Matrix (Fin 1) (Fin 1) ℝ) f (1 / 2) 1 (WithLp.toLp 2 ![tSeq k]) -
          (1 / 2 : ℝ) *
            ‖(WithLp.toLp 2 ![tBarSeq k] : EuclideanSpace ℝ (Fin 1)) -
              WithLp.toLp 2 ![tSeq k]‖ ^ 2)
    (hd_eq_step : ∀ k, ∀ h0 : (0 : Fin 1) ∈
        support (WithLp.toLp 2 ![tSeq k] : EuclideanSpace ℝ (Fin 1)),
      let S := support (WithLp.toLp 2 ![tSeq k] : EuclideanSpace ℝ (Fin 1))
      let u := restrictSubspace S (WithLp.toLp 2 ![tSeq k])
      (regHessianSub (1 : Matrix (Fin 1) (Fin 1) ℝ) f (1 / 2) 1 2 1 σ S u
        (restrictSubspace S (WithLp.toLp 2 ![dSeq k]))).ofLp ⟨0, h0⟩ =
      -(gradient (objectiveSub (1 : Matrix (Fin 1) (Fin 1) ℝ) f (1 / 2) 1 S) u).ofLp ⟨0, h0⟩)
    (harmijo_step : ∀ k, (0 : Fin 1) ∈
        support (WithLp.toLp 2 ![tSeq k] : EuclideanSpace ℝ (Fin 1)) →
      let S := support (WithLp.toLp 2 ![tSeq k] : EuclideanSpace ℝ (Fin 1))
      let u := restrictSubspace S (WithLp.toLp 2 ![tSeq k])
      let du := restrictSubspace S (WithLp.toLp 2 ![dSeq k])
      objectiveSub (1 : Matrix (Fin 1) (Fin 1) ℝ) f (1 / 2) 1 S (u + (1 / 2 : ℝ) ^ 0 • du) ≤
        objectiveSub (1 : Matrix (Fin 1) (Fin 1) ℝ) f (1 / 2) 1 S u +
          varrho * (1 / 2 : ℝ) ^ 0 *
            ⟪gradient (objectiveSub (1 : Matrix (Fin 1) (Fin 1) ℝ) f (1 / 2) 1 S) u, du⟫)
    (hsucc_step : ∀ k, tSeq (k + 1) = tSeq k + dSeq k) :
    HpgSRNSequence (1 : Matrix (Fin 1) (Fin 1) ℝ) f (1 / 2) 1 2 1 μ₀ muMax σ varrho
      (1 / 2) 2 1 where
  x k := WithLp.toLp 2 ![tSeq k]
  xBar k := WithLp.toLp 2 ![tBarSeq k]
  mu _ := μ₀
  muBar _ := μ₀
  d k := WithLp.toLp 2 ![dSeq k]
  mStep _ := 0
  htau := by norm_num
  halpha := by norm_num
  hmuMin := hmuMin
  hmuMax := hmuMax
  hσ := hσ
  hvarrho := hvarrho
  hβ := ⟨by norm_num, by norm_num⟩
  hb₁ := by norm_num
  hb₂ := by norm_num
  hmu_mem _ := ⟨le_rfl, hmuMax.le⟩
  hpg k := by
    rw [isPGBacktrackingStep_def]
    exact ⟨0, by norm_num, (hpg_step k).1, (hpg_step k).2, fun h ↦ absurd h (lt_irrefl 0)⟩
  hne k h := by
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    simp only [Matrix.cons_val_zero] at heq
    linarith [htBar_lt k]
  hstep1 k hsw := by
    exfalso; exact hsw (switchingCondition_fin1_of_one_lt hmu1 (htBar_gt1 k) (htBar_lt k))
  hd_supp k _ i _ := by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact mem_support_iff.2 (by
      simp only [Fin.isValue, Matrix.cons_val_fin_one, ne_eq]; exact (ht_pos k).ne')
  hd_eq k _ := by
    have h0 : (0 : Fin 1) ∈ support (WithLp.toLp 2 ![tSeq k] : EuclideanSpace ℝ (Fin 1)) :=
      mem_support_iff.2 (by
        simp only [Fin.isValue, Matrix.cons_val_fin_one, ne_eq]; exact (ht_pos k).ne')
    ext ⟨i, hi⟩; obtain rfl : i = 0 := Subsingleton.elim i 0
    have heq_idx : (⟨0, hi⟩ : support (WithLp.toLp 2 ![tSeq k] : EuclideanSpace ℝ (Fin 1))) =
        ⟨0, h0⟩ := rfl
    rw [heq_idx]; exact hd_eq_step k h0
  harmijo k _ := by
    dsimp only
    have h0 : (0 : Fin 1) ∈ support (WithLp.toLp 2 ![tSeq k] : EuclideanSpace ℝ (Fin 1)) :=
      mem_support_iff.2 (by
        simp only [Fin.isValue, Matrix.cons_val_fin_one, ne_eq]; exact (ht_pos k).ne')
    exact harmijo_step k h0
  harmijo_min _ _ _ hj := absurd hj (Nat.not_lt_zero _)
  hstep2 k _ := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [pow_zero, one_smul, PiLp.add_apply]; exact hsucc_step k

/-- Helper for 1D `Fin 1` construction `mkFin1_curveRatio_and_tendsto`. -/
lemma mkFin1_curveRatio_and_tendsto
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {μ₀ muMax σ varrho tStar : ℝ}
    (seq : HpgSRNSequence (1 : Matrix (Fin 1) (Fin 1) ℝ) f (1 / 2) 1 2 1 μ₀ muMax σ varrho
      (1 / 2) 2 1)
    {tSeq dSeq : ℕ → ℝ}
    (hx_eq : ∀ k, seq.x k = WithLp.toLp 2 ![tSeq k])
    (hd_eq : ∀ k, seq.d k = WithLp.toLp 2 ![dSeq k])
    (ht_pos : ∀ k, 0 < tSeq k)
    (hd_neg : ∀ k, dSeq k < 0)
    (hr_pos : ∀ k, ∀ h0 : (0 : Fin 1) ∈ seq.supp k, 0 < (seq.r k).ofLp ⟨0, h0⟩)
    (htend : Tendsto tSeq atTop (𝓝 tStar)) :
    Tendsto seq.x atTop (𝓝 (WithLp.toLp 2 ![tStar])) ∧ seq.CurveRatioCondition := by
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε; obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 htend ε hε
    refine ⟨K, fun k hk ↦ ?_⟩; rw [dist_fin1_eq_abs, hx_eq]; exact hK k hk
  · rw [HpgSRNSequence.curveRatioCondition_def]
    refine ⟨1, zero_lt_one, 0, fun k _ _ ↦ ?_⟩
    have h0 : (0 : Fin 1) ∈ seq.supp k := mem_support_iff.2 (by
      rw [hx_eq]; simp only [Fin.isValue, Matrix.cons_val_fin_one, ne_eq]; exact (ht_pos k).ne')
    have hrp := hr_pos k h0
    have hd0 : (seq.dSub k).ofLp ⟨0, h0⟩ = dSeq k := by rw [restrictSubspace_apply, hd_eq]; rfl
    have hdn : (seq.dSub k).ofLp ⟨0, h0⟩ < 0 := hd0 ▸ hd_neg k
    have hnorm_r : ‖seq.r k‖ = (seq.r k).ofLp ⟨0, h0⟩ := by
      rw [norm_sub_fin1_eq_abs h0, abs_of_pos hrp]
    have hnorm_d : ‖seq.dSub k‖ = -(seq.dSub k).ofLp ⟨0, h0⟩ := by
      rw [norm_sub_fin1_eq_abs h0, abs_of_neg hdn]
    have hinner : ⟪seq.r k, seq.dSub k⟫ =
        (seq.r k).ofLp ⟨0, h0⟩ * (seq.dSub k).ofLp ⟨0, h0⟩ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have huniv : (Finset.univ : Finset (seq.supp k)) = {⟨0, h0⟩} := by
        ext ⟨i, hi⟩; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
      simp [dotProduct, huniv, mul_comm]
    rw [one_mul, hnorm_r, hnorm_d, hinner]
    exact le_of_eq (by ring)

/-! ### Part A: Example 1 (, `HpgSRN.tex:1666-1687`) -/

/-- Scalar smooth loss function $f(t)$ in Example 1 (`HpgSRN.tex:1670-1674`). -/
noncomputable def ex1Scalar (t : ℝ) : ℝ :=
  if t < 1 then (49 / 8 : ℝ) * t ^ 2 - (67 / 4 : ℝ) * t + (85 / 8 : ℝ)
  else if t < 4 then (t - 2) ^ 4 - t ^ ((1 : ℝ) / 2)
  else (1537 / 64 : ℝ) * t ^ 2 - (5132 / 32 : ℝ) * t + (1085 / 4 : ℝ)

/-- Definitional unfolding of `ex1Scalar`. -/
theorem ex1Scalar_def (t : ℝ) :
    ex1Scalar t =
      if t < 1 then (49 / 8 : ℝ) * t ^ 2 - (67 / 4 : ℝ) * t + (85 / 8 : ℝ)
      else if t < 4 then (t - 2) ^ 4 - t ^ ((1 : ℝ) / 2)
      else (1537 / 64 : ℝ) * t ^ 2 - (5132 / 32 : ℝ) * t + (1085 / 4 : ℝ) := by rfl

/-- Smooth loss $f : \mathbb{R}^1 \to \mathbb{R}$ in Example 1. -/
noncomputable def ex1F (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ex1Scalar (z.ofLp 0)

/-- Definitional unfolding of `ex1F`. -/
theorem ex1F_def (z : EuclideanSpace ℝ (Fin 1)) :
    ex1F z = ex1Scalar (z.ofLp 0) := by rfl

/-- Evaluation of `ex1F`. -/
@[simp]
theorem ex1F_apply (z : EuclideanSpace ℝ (Fin 1)) :
    ex1F z = ex1Scalar (z.ofLp 0) := by rfl

/-- Identity design matrix $A = I_1 \in \mathbb{R}^{1 \times 1}$ in Example 1. -/
noncomputable def ex1A : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional unfolding of `ex1A`. -/
theorem ex1A_def : ex1A = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

private lemma rpow_four_half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Helper for 1D `Fin 1` construction `rpow_four_neg_half`. -/
lemma rpow_four_neg_half : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
  rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg zero_le_four, rpow_four_half]
  norm_num

/-- Helper for 1D `Fin 1` construction `rpow_four_neg_three_halves`. -/
lemma rpow_four_neg_three_halves : (4 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / 8 := by
  rw [show (-(3 : ℝ) / 2) = (-(1 : ℝ) / 2) * 3 by ring,
    Real.rpow_mul zero_le_four, rpow_four_neg_half]
  norm_num

private lemma ex1Scalar_of_le_one {t : ℝ} (ht : t ≤ 1) :
    ex1Scalar t = (49 / 8 : ℝ) * t ^ 2 - (67 / 4 : ℝ) * t + (85 / 8 : ℝ) := by
  rcases lt_or_eq_of_le ht with h | rfl
  · simp [ex1Scalar_def, h]
  · simp [ex1Scalar_def]; norm_num

private lemma ex1Scalar_of_mem_Icc {t : ℝ} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    ex1Scalar t = (t - 2) ^ 4 - t ^ ((1 : ℝ) / 2) := by
  have hn1 : ¬ (t < 1) := not_lt.2 ht1
  rcases lt_or_eq_of_le ht4 with h | rfl
  · simp [ex1Scalar_def, hn1, h]
  · simp [ex1Scalar_def, hn1]; norm_num [rpow_four_half]

private lemma ex1Scalar_of_le {t : ℝ} (ht : 4 ≤ t) :
    ex1Scalar t = (1537 / 64 : ℝ) * t ^ 2 - (5132 / 32 : ℝ) * t + (1085 / 4 : ℝ) := by
  have hn1 : ¬ (t < 1) := not_lt.2 (by linarith)
  have hn4 : ¬ (t < 4) := not_lt.2 ht
  simp [ex1Scalar_def, hn1, hn4]

private noncomputable def ex1ScalarDeriv (t : ℝ) : ℝ :=
  if t < 1 then (49 / 4 : ℝ) * t - 67 / 4
  else if t < 4 then 4 * (t - 2) ^ 3 - (1 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2)
  else (1537 / 32 : ℝ) * t - 5132 / 32

private lemma ex1ScalarDeriv_of_le_one {t : ℝ} (ht : t ≤ 1) :
    ex1ScalarDeriv t = (49 / 4 : ℝ) * t - 67 / 4 := by
  rcases lt_or_eq_of_le ht with h | rfl
  · simp [ex1ScalarDeriv, h]
  · simp [ex1ScalarDeriv]; norm_num

private lemma ex1ScalarDeriv_of_mem_Icc {t : ℝ} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    ex1ScalarDeriv t = 4 * (t - 2) ^ 3 - (1 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2) := by
  have hn1 : ¬ (t < 1) := not_lt.2 ht1
  rcases lt_or_eq_of_le ht4 with h | rfl
  · simp [ex1ScalarDeriv, hn1, h]
  · simp [ex1ScalarDeriv, hn1, rpow_four_neg_half]; norm_num

private lemma ex1ScalarDeriv_of_le {t : ℝ} (ht : 4 ≤ t) :
    ex1ScalarDeriv t = (1537 / 32 : ℝ) * t - 5132 / 32 := by
  have hn1 : ¬ (t < 1) := not_lt.2 (by linarith)
  have hn4 : ¬ (t < 4) := not_lt.2 ht
  simp [ex1ScalarDeriv, hn1, hn4]

private noncomputable def ex1ScalarDeriv2 (t : ℝ) : ℝ :=
  if t < 1 then 49 / 4
  else if t < 4 then 12 * (t - 2) ^ 2 + (1 / 4 : ℝ) * t ^ (-(3 : ℝ) / 2)
  else 1537 / 32

private lemma ex1ScalarDeriv2_of_le_one {t : ℝ} (ht : t ≤ 1) :
    ex1ScalarDeriv2 t = 49 / 4 := by
  rcases lt_or_eq_of_le ht with h | rfl
  · simp [ex1ScalarDeriv2, h]
  · simp [ex1ScalarDeriv2]; norm_num

private lemma ex1ScalarDeriv2_of_mem_Icc {t : ℝ} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    ex1ScalarDeriv2 t = 12 * (t - 2) ^ 2 + (1 / 4 : ℝ) * t ^ (-(3 : ℝ) / 2) := by
  have hn1 : ¬ (t < 1) := not_lt.2 ht1
  rcases lt_or_eq_of_le ht4 with h | rfl
  · simp [ex1ScalarDeriv2, hn1, h]
  · simp [ex1ScalarDeriv2, hn1, rpow_four_neg_three_halves]; norm_num

private lemma ex1ScalarDeriv2_of_le {t : ℝ} (ht : 4 ≤ t) :
    ex1ScalarDeriv2 t = 1537 / 32 := by
  have hn1 : ¬ (t < 1) := not_lt.2 (by linarith)
  have hn4 : ¬ (t < 4) := not_lt.2 ht
  simp [ex1ScalarDeriv2, hn1, hn4]

private lemma hasDerivAt_ex1Scalar :
    ∀ t : ℝ, HasDerivAt ex1Scalar (ex1ScalarDeriv t) t := by
  refine hasDerivAt_piecewise_1_4 ex1Scalar_of_le_one ex1Scalar_of_mem_Icc ex1Scalar_of_le
    ex1ScalarDeriv_of_le_one ex1ScalarDeriv_of_mem_Icc ex1ScalarDeriv_of_le ?_ ?_ ?_
  · intro t _
    exact (((hasDerivAt_pow 2 t).const_mul (49 / 8 : ℝ)).sub
      ((hasDerivAt_id t).const_mul (67 / 4 : ℝ)) |>.add_const (85 / 8 : ℝ)).congr_deriv
      (by simp; ring)
  · intro t ht1 _
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    refine (((((hasDerivAt_id t).sub_const 2).pow 4)).sub
      (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl ht_pos.ne'))).congr_deriv ?_
    rw [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by ring]; simp only [id_eq]; ring
  · intro t _
    exact (((hasDerivAt_pow 2 t).const_mul (1537 / 64 : ℝ)).sub
      ((hasDerivAt_id t).const_mul (5132 / 32 : ℝ)) |>.add_const (1085 / 4 : ℝ)).congr_deriv
      (by simp; ring)

private lemma hasDerivAt_ex1ScalarDeriv :
    ∀ t : ℝ, HasDerivAt ex1ScalarDeriv (ex1ScalarDeriv2 t) t := by
  refine hasDerivAt_piecewise_1_4 ex1ScalarDeriv_of_le_one ex1ScalarDeriv_of_mem_Icc
    ex1ScalarDeriv_of_le ex1ScalarDeriv2_of_le_one ex1ScalarDeriv2_of_mem_Icc
    ex1ScalarDeriv2_of_le ?_ ?_ ?_
  · intro t _
    exact (((hasDerivAt_id t).const_mul (49 / 4 : ℝ)).sub_const (67 / 4 : ℝ)).congr_deriv
      (by simp)
  · intro t ht1 _
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    refine (((((hasDerivAt_id t).sub_const 2).pow 3).const_mul (4 : ℝ)).sub
      ((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2)
        (Or.inl ht_pos.ne')).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    rw [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by ring]; simp only [id_eq]; ring
  · intro t _
    exact (((hasDerivAt_id t).const_mul (1537 / 32 : ℝ)).sub_const (5132 / 32 : ℝ)).congr_deriv
      (by simp)

private lemma lipschitzWith_ex1ScalarDeriv2 :
    LipschitzWith 49 ex1ScalarDeriv2 := by
  have hmid : ∀ x ∈ Set.Icc (1 : ℝ) 4, ∀ y ∈ Set.Icc (1 : ℝ) 4,
      |ex1ScalarDeriv2 x - ex1ScalarDeriv2 y| ≤ ((49 : ℝ≥0) : ℝ) * |x - y| := by
    intro x hx y hy
    let q2 : ℝ → ℝ := fun s ↦ 12 * (s - 2) ^ 2 + (1 / 4 : ℝ) * s ^ (-(3 : ℝ) / 2)
    let q2' : ℝ → ℝ := fun s ↦ 24 * (s - 2) - (3 / 8 : ℝ) * s ^ (-(5 : ℝ) / 2)
    have hderiv : ∀ s ∈ Set.Icc (1 : ℝ) 4, HasDerivWithinAt q2 (q2' s) (Set.Icc 1 4) s :=
      fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
        have hd : HasDerivAt q2 (q2' s) s :=
          (((((hasDerivAt_id s).sub_const 2).pow 2).const_mul (12 : ℝ)).add
            ((Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2)
              (Or.inl hs_pos.ne')).const_mul (1 / 4 : ℝ))).congr_deriv (by
            rw [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by ring]; simp only [id_eq]; ring)
        exact hd.hasDerivWithinAt
    have hbound : ∀ s ∈ Set.Icc (1 : ℝ) 4, ‖q2' s‖ ≤ ((49 : ℝ≥0) : ℝ) := fun s hs ↦ by
      rw [Real.norm_eq_abs]
      have ha : |24 * (s - 2)| ≤ 48 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have hb : |(3 / 8 : ℝ) * s ^ (-(5 : ℝ) / 2)| ≤ 3 / 8 := by
        have hpow_nn : 0 ≤ s ^ (-(5 : ℝ) / 2) := Real.rpow_nonneg (by linarith [hs.1]) _
        have hpow_le : s ^ (-(5 : ℝ) / 2) ≤ 1 :=
          (Real.rpow_le_rpow_of_nonpos zero_lt_one hs.1 (by norm_num)).trans_eq (Real.one_rpow _)
        rw [abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hpow_nn]; linarith
      have h49 : ((49 : ℝ≥0) : ℝ) = 49 := by norm_num
      calc |q2' s| ≤ |24 * (s - 2)| + |(3 / 8 : ℝ) * s ^ (-(5 : ℝ) / 2)| := abs_sub _ _
        _ ≤ 49 := by linarith
        _ = ((49 : ℝ≥0) : ℝ) := h49.symm
    have hmv := (convex_Icc (1 : ℝ) 4).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound hy hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    rwa [ex1ScalarDeriv2_of_mem_Icc hx.1 hx.2, ex1ScalarDeriv2_of_mem_Icc hy.1 hy.2]
  have hge1 : ∀ x ≥ (1 : ℝ), ∀ y ≥ (1 : ℝ),
      |ex1ScalarDeriv2 x - ex1ScalarDeriv2 y| ≤ ((49 : ℝ≥0) : ℝ) * |x - y| := by
    let gR : ℝ → ℝ := fun s ↦ ex1ScalarDeriv2 (max 1 s)
    have hLipR : LipschitzWith 49 gR := by
      refine lipschitzWith_of_Iic_Ici (K := 49) 4 ?_ ?_
      · intro x hx y hy
        calc |gR x - gR y|
            ≤ ((49 : ℝ≥0) : ℝ) * |max 1 x - max 1 y| :=
              hmid (max 1 x) ⟨le_max_left _ _, max_le (by norm_num) hx⟩
                (max 1 y) ⟨le_max_left _ _, max_le (by norm_num) hy⟩
          _ ≤ ((49 : ℝ≥0) : ℝ) * |x - y| := by
              rw [max_comm 1 x, max_comm 1 y]
              exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs x y 1) (by norm_num)
      · intro x hx y hy
        rw [show gR x = 1537 / 32 from ex1ScalarDeriv2_of_le (hx.trans (le_max_right _ _)),
          show gR y = 1537 / 32 from ex1ScalarDeriv2_of_le (hy.trans (le_max_right _ _)),
          sub_self, abs_zero]
        positivity
    intro x hx y hy
    simpa [gR, max_eq_right hx, max_eq_right hy, Real.dist_eq] using hLipR.dist_le_mul x y
  refine lipschitzWith_of_Iic_Ici (K := 49) 1 ?_ hge1
  intro x hx y hy
  rw [ex1ScalarDeriv2_of_le_one hx, ex1ScalarDeriv2_of_le_one hy, sub_self, abs_zero]; positivity

/-- Second-order continuous differentiability of `ex1F` on $\mathbb{R}^1$. -/
theorem ex1F_contDiff_two : ContDiff ℝ 2 ex1F := by
  rw [show ex1F = fun w : EuclideanSpace ℝ (Fin 1) ↦ ex1Scalar (w.ofLp 0) from rfl]
  exact contDiff_two_fin1_of_hasDerivAt hasDerivAt_ex1Scalar hasDerivAt_ex1ScalarDeriv
    lipschitzWith_ex1ScalarDeriv2.continuous

/-- Lower boundedness of `ex1F` on $\mathbb{R}^1$ (`ex1F z ≥ -2` everywhere). -/
theorem ex1F_bddBelow : BddBelow (Set.range ex1F) := by
  refine ⟨-2, ?_⟩
  rintro _ ⟨z, rfl⟩
  change -2 ≤ ex1Scalar (z.ofLp 0)
  set t : ℝ := z.ofLp 0
  rcases lt_or_ge t 1 with ht1 | ht1
  · rw [ex1Scalar_of_le_one ht1.le]; nlinarith [sq_nonneg (7 * t - 67 / 7)]
  · rcases le_or_gt t 4 with ht4 | ht4
    · rw [ex1Scalar_of_mem_Icc ht1 ht4]
      have hpow4 : 0 ≤ (t - 2) ^ 4 := by positivity
      have hsqrt : t ^ ((1 : ℝ) / 2) ≤ 2 :=
        (Real.rpow_le_rpow (by linarith) ht4 (by norm_num)).trans_eq rpow_four_half
      linarith
    · rw [ex1Scalar_of_le ht4.le]; nlinarith [sq_nonneg (t - 4)]

/-- Local Lipschitz continuity of the Hessian $\nabla^2 f$ of `ex1F` (Assumption 4.1). -/
theorem ex1F_locallyLipschitz_hessian :
    LocallyLipschitz (fderiv ℝ (gradient ex1F)) := by
  rw [show ex1F = fun w : EuclideanSpace ℝ (Fin 1) ↦ ex1Scalar (w.ofLp 0) from rfl]
  exact locallyLipschitz_fderiv_gradient_fin1 hasDerivAt_ex1Scalar hasDerivAt_ex1ScalarDeriv
    lipschitzWith_ex1ScalarDeriv2

/-- On $[1, 4]$, the composite objective of Example 1 simplifies to $(t - 2)^4$. -/
theorem objective_ex1_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 4) :
    objective ex1A ex1F (1 / 2) 1 (WithLp.toLp 2 ![t]) = (t - 2) ^ 4 := by
  rw [objective_def, psi_def, ex1A_def, toEuclideanLin_one_fin1,
    ex1F_apply, lqQuasiNormPow_def]
  have h0 : (WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1)).ofLp 0 = t := rfl
  have hsum : (∑ i : Fin 1,
    |(WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1)).ofLp i| ^ (1 / 2 : ℝ)) =
      t ^ ((1 : ℝ) / 2) := by
    simp [abs_of_nonneg (zero_le_one.trans ht.1)]
  rw [h0, hsum, ex1Scalar_of_mem_Icc ht.1 ht.2]; ring

/-- Scalar regularized Newton iterate sequence $\{t^k\}_{k \in \mathbb{N}}$ for Example 1. -/
noncomputable def ex1TSeq : ℕ → ℝ
  | 0 => 21 / 10
  | k + 1 => ex1TSeq k -
      4 * (ex1TSeq k - 2) ^ 3 /
        (12 * (ex1TSeq k - 2) ^ 2 + (4 : ℝ) ^ ((1 : ℝ) / 3) * (ex1TSeq k - 2))

/-- Initial value `ex1TSeq 0 = 21 / 10`. -/
@[simp]
theorem ex1TSeq_zero : ex1TSeq 0 = 21 / 10 := by rfl

/-- Recursive step formula for `ex1TSeq`. -/
theorem ex1TSeq_succ (k : ℕ) :
    ex1TSeq (k + 1) = ex1TSeq k -
      4 * (ex1TSeq k - 2) ^ 3 /
        (12 * (ex1TSeq k - 2) ^ 2 + (4 : ℝ) ^ ((1 : ℝ) / 3) * (ex1TSeq k - 2)) := by rfl

private lemma four_rpow_third_gt_one : (1 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 3) := by
  simpa using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 3)

private lemma four_rpow_third_lt_two : (4 : ℝ) ^ ((1 : ℝ) / 3) < 2 := by
  have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast_mul zero_le_two]
    norm_num
  exact (Real.rpow_lt_rpow zero_le_four (by norm_num) (by norm_num)).trans_eq h8

/-- Helper for 1D `Fin 1` construction `rpow_neg_half_sub_bounds`. -/
lemma rpow_neg_half_sub_bounds {a b m M : ℝ} (ha : 0 < a) (hab : a < b)
    (hc_bound : ∀ c ∈ Set.Ioo a b, m ≤ c ^ (-(3 : ℝ) / 2) ∧ c ^ (-(3 : ℝ) / 2) ≤ M) :
    (1 / 2 : ℝ) * m * (b - a) ≤ a ^ (-(1 : ℝ) / 2) - b ^ (-(1 : ℝ) / 2) ∧
      a ^ (-(1 : ℝ) / 2) - b ^ (-(1 : ℝ) / 2) ≤ (1 / 2 : ℝ) * M * (b - a) := by
  let g : ℝ → ℝ := fun s ↦ s ^ (-(1 : ℝ) / 2)
  let g' : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * s ^ (-(3 : ℝ) / 2)
  have hg_d : ∀ s : ℝ, 0 < s → HasDerivAt g (g' s) s := fun s hs ↦ by
    refine (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hs.ne')).congr_deriv ?_
    rw [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by ring]; dsimp [g']; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hab
    (fun s hs ↦ (hg_d s (ha.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg_d s (ha.trans hs.1))
  have hdiff : a ^ (-(1 : ℝ) / 2) - b ^ (-(1 : ℝ) / 2) =
      (1 / 2 : ℝ) * c ^ (-(3 : ℝ) / 2) * (b - a) := by
    have h1 : g b - g a = g' c * (b - a) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
    dsimp [g, g'] at h1; linarith
  have hba : 0 ≤ b - a := sub_nonneg.2 hab.le
  rcases hc_bound c hc with ⟨hm, hM⟩
  rw [hdiff]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma ex1_step_bounds {t : ℝ} (ht2 : 2 < t) (ht21 : t ≤ 21 / 10) :
    let t' := t - 4 * (t - 2) ^ 3 / (12 * (t - 2) ^ 2 + (4 : ℝ) ^ ((1 : ℝ) / 3) * (t - 2))
    2 < t' ∧ t' < t ∧ (t - 2) ^ 2 ≤ t - t' := by
  intro t'
  set δ : ℝ := t - 2
  have hδ_pos : 0 < δ := sub_pos.2 ht2
  have hδ_le : δ ≤ 1 / 10 := by dsimp [δ]; linarith
  have h4_1 : (1 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 3) := four_rpow_third_gt_one
  have h4_2 : (4 : ℝ) ^ ((1 : ℝ) / 3) < 2 := four_rpow_third_lt_two
  set den : ℝ := 12 * δ ^ 2 + (4 : ℝ) ^ ((1 : ℝ) / 3) * δ
  have hden_pos : 0 < den := by positivity
  have hden_lt : den < 4 * δ := by
    have h1 : 12 * δ ^ 2 ≤ (6 / 5 : ℝ) * δ := by nlinarith
    have h2 : (4 : ℝ) ^ ((1 : ℝ) / 3) * δ < 2 * δ := by gcongr
    dsimp [den]; linarith
  have hstep_pos : 0 < 4 * δ ^ 3 / den := by positivity
  have hgt2 : 2 < t' := by
    have heq : t' - 2 = (δ * (8 * δ ^ 2 + (4 : ℝ) ^ ((1 : ℝ) / 3) * δ)) / den := by
      dsimp [t', δ, den]; field_simp [hden_pos.ne']; ring
    rw [← sub_pos, heq]; positivity
  have hlt : t' < t := by
    have heq : t - t' = 4 * δ ^ 3 / den := by dsimp [t', δ, den]; ring
    linarith
  have hdiff_ge : δ ^ 2 ≤ t - t' := by
    have heq : t - t' = 4 * δ ^ 3 / den := by dsimp [t', δ, den]; ring
    rw [heq, le_div_iff₀ hden_pos]; nlinarith
  exact ⟨hgt2, hlt, hdiff_ge⟩

/-- Every iterate `ex1TSeq k` lies in `(2, 21 / 10]`. -/
theorem ex1TSeq_mem_Ioc (k : ℕ) :
    ex1TSeq k ∈ Set.Ioc (2 : ℝ) (21 / 10) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases ex1_step_bounds ih.1 ih.2 with ⟨h2, hlt, _⟩
    exact ⟨h2, hlt.le.trans ih.2⟩

/-- Convergence of the scalar iterates `ex1TSeq k` to `2`. -/
theorem tendsto_ex1TSeq :
    Tendsto ex1TSeq atTop (𝓝 (2 : ℝ)) := by
  have hanti : Antitone ex1TSeq := antitone_nat_of_succ_le fun k ↦
    (ex1_step_bounds (ex1TSeq_mem_Ioc k).1 (ex1TSeq_mem_Ioc k).2).2.1.le
  have hbdd : BddBelow (Set.range ex1TSeq) :=
    ⟨2, by rintro _ ⟨k, rfl⟩; exact (ex1TSeq_mem_Ioc k).1.le⟩
  set L : ℝ := ⨅ k, ex1TSeq k
  have hlim : Tendsto ex1TSeq atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL_ge : 2 ≤ L := le_ciInf fun k ↦ (ex1TSeq_mem_Ioc k).1.le
  have hle : (L - 2) ^ 2 ≤ L - L := le_of_tendsto_of_tendsto
    ((hlim.sub tendsto_const_nhds).pow 2) (hlim.sub (hlim.comp (tendsto_add_atTop_nat 1)))
    (Eventually.of_forall fun k ↦
      (ex1_step_bounds (ex1TSeq_mem_Ioc k).1 (ex1TSeq_mem_Ioc k).2).2.2)
  have hL_eq : L = 2 := by nlinarith
  rwa [hL_eq] at hlim

private lemma exists_ex1_pg_candidate {t : ℝ} (ht2 : 2 < t) (ht21 : t ≤ 21 / 10) :
    ∃ tBar : ℝ, 2 < tBar ∧ tBar < t ∧
      t - tBar ≤ (4 / 39 : ℝ) * (t - 2) ^ 3 ∧
      (WithLp.toLp 2 ![tBar] : EuclideanSpace ℝ (Fin 1)) ∈
        proxMap (fun z ↦ (1 : ℝ) * lqQuasiNormPow (1 / 2) z) (40 : ℝ)⁻¹
          ((WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1)) -
            (40 : ℝ)⁻¹ • gradient (psi ex1A ex1F) (WithLp.toLp 2 ![t])) := by
  have ht14 : 1 ≤ t ∧ t ≤ 4 := ⟨by linarith, by linarith⟩
  let s : ℝ := t - (40 : ℝ)⁻¹ * ex1ScalarDeriv t
  have hs_eq : s = t - (1 / 40 : ℝ) * (4 * (t - 2) ^ 3 - (1 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2)) := by
    dsimp [s]; rw [ex1ScalarDeriv_of_mem_Icc ht14.1 ht14.2]; ring
  have ht_neg_half_pos : 0 < t ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have ht_neg_half_le : t ^ (-(1 : ℝ) / 2) ≤ 1 :=
    (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)).trans_eq (Real.one_rpow _)
  have hs_gt : (1999 / 1000 : ℝ) < s := by
    have h1 : (t - 2) ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith
  have hs_le : s ≤ 21 / 10 + 1 / 80 := by
    have h1 : 0 < (t - 2) ^ 3 := pow_pos (by linarith) 3
    linarith
  let h' : ℝ → ℝ := fun z ↦ 40 * (z - s) + (1 / 2 : ℝ) * z ^ (-(1 : ℝ) / 2)
  have hh'_cont : ContinuousOn h' (Set.Icc 2 t) :=
    ContinuousOn.add (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      (ContinuousOn.mul continuousOn_const fun z hz ↦
        (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hz.1]))).continuousWithinAt)
  have hh'_t : h' t = 4 * (t - 2) ^ 3 := by dsimp [h']; rw [hs_eq]; ring
  have hh'_pos : 0 < h' t := by rw [hh'_t]; positivity
  have hh'_two : h' 2 < 0 := by
    have hrpow := (rpow_neg_half_sub_bounds (m := 0) (M := 1) (by norm_num) ht2 fun c hc ↦
      ⟨Real.rpow_nonneg (by linarith [hc.1]) _,
        (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hc.1]) (by norm_num)).trans_eq
          (Real.one_rpow _)⟩).2
    have hsq : (t - 2) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hcub : (t - 2) ^ 3 ≤ (1 / 100 : ℝ) * (t - 2) := by nlinarith
    have heq : h' 2 = 4 * ((t - 2) ^ 3 - 10 * (t - 2)) +
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 2) - t ^ (-(1 : ℝ) / 2)) := by
      dsimp [h']; rw [hs_eq]; ring
    linarith
  obtain ⟨tBar, htBar_mem, htBar_eq⟩ := intermediate_value_Ioo ht2.le hh'_cont ⟨hh'_two, hh'_pos⟩
  have htBar2 : 2 < tBar := htBar_mem.1; have htBar_t : tBar < t := htBar_mem.2
  let h'' : ℝ → ℝ := fun z ↦ 40 - (1 / 4 : ℝ) * z ^ (-(3 : ℝ) / 2)
  have hh'_deriv : ∀ z ∈ Set.Icc tBar t, HasDerivAt h' (h'' z) z := fun z hz ↦ by
    have hz_pos : 0 < z := by linarith [hz.1]
    refine (((hasDerivAt_id z).sub_const s).const_mul (40 : ℝ) |>.add
      ((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2)
        (Or.inl hz_pos.ne')).const_mul (1 / 2 : ℝ))).congr_deriv ?_
    rw [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by ring]; dsimp [h'']; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h' h'' htBar_t
    (fun z hz ↦ (hh'_deriv z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ hh'_deriv z (Ioo_subset_Icc_self hz))
  have hc_ge : (39 : ℝ) ≤ h'' c := by
    have hpow : c ^ (-(3 : ℝ) / 2) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hc.1]) (by norm_num)).trans_eq
        (Real.one_rpow _)
    dsimp [h'']; linarith
  have hdiff_eq : 4 * (t - 2) ^ 3 = h'' c * (t - tBar) := by
    have h1 : h' t - h' tBar = h'' c * (t - tBar) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 htBar_t.ne')]
    rwa [hh'_t, htBar_eq, sub_zero] at h1
  have hstep_le : t - tBar ≤ (4 / 39 : ℝ) * (t - 2) ^ 3 := by
    have h39 : 39 * (t - tBar) ≤ 4 * (t - 2) ^ 3 := by
      rw [hdiff_eq]; exact mul_le_mul_of_nonneg_right hc_ge (sub_nonneg.2 htBar_t.le)
    linarith
  have hval_le : (40 / 2 : ℝ) * (tBar - s) ^ 2 + tBar ^ ((1 : ℝ) / 2) ≤
      (40 / 2 : ℝ) * (s - 1) ^ 2 := by
    have htBar_s : |tBar - s| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
    have hsq1 : (tBar - s) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htBar_s 2
    have hrpow_le : tBar ^ ((1 : ℝ) / 2) ≤ 2 :=
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)).trans_eq rpow_four_half
    have hsq2 : (999 / 1000 : ℝ) ^ 2 ≤ (s - 1) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith
  refine ⟨tBar, htBar2, htBar_t, hstep_le, ?_⟩
  rw [ex1A_def, show ex1F = fun w : EuclideanSpace ℝ (Fin 1) ↦ ex1Scalar (w.ofLp 0) from rfl]
  exact proxMap_fin1_of_h1D_min hasDerivAt_ex1Scalar (by norm_num)
    (h1D_half_global_min (by norm_num) (by change (1 : ℝ) ≤ s; linarith)
      (by linarith) htBar_eq hval_le)

private noncomputable def ex1TBarSeq (k : ℕ) : ℝ :=
  Classical.choose (exists_ex1_pg_candidate (ex1TSeq_mem_Ioc k).1 (ex1TSeq_mem_Ioc k).2)

private lemma ex1TBarSeq_spec (k : ℕ) :
    2 < ex1TBarSeq k ∧ ex1TBarSeq k < ex1TSeq k ∧
      ex1TSeq k - ex1TBarSeq k ≤ (4 / 39 : ℝ) * (ex1TSeq k - 2) ^ 3 ∧
      (WithLp.toLp 2 ![ex1TBarSeq k] : EuclideanSpace ℝ (Fin 1)) ∈
        proxMap (fun z ↦ (1 : ℝ) * lqQuasiNormPow (1 / 2) z) (40 : ℝ)⁻¹
          ((WithLp.toLp 2 ![ex1TSeq k] : EuclideanSpace ℝ (Fin 1)) -
            (40 : ℝ)⁻¹ • gradient (psi ex1A ex1F) (WithLp.toLp 2 ![ex1TSeq k])) :=
  Classical.choose_spec (exists_ex1_pg_candidate (ex1TSeq_mem_Ioc k).1 (ex1TSeq_mem_Ioc k).2)

private noncomputable def ex1DSeq (k : ℕ) : ℝ :=
  -4 * (ex1TSeq k - 2) ^ 3 /
    (12 * (ex1TSeq k - 2) ^ 2 + (4 : ℝ) ^ ((1 : ℝ) / 3) * (ex1TSeq k - 2))

private lemma ex1TSeq_succ_eq_add_d (k : ℕ) :
    ex1TSeq (k + 1) = ex1TSeq k + ex1DSeq k := by
  rw [ex1TSeq_succ]; dsimp [ex1DSeq]; ring

private lemma ex1DSeq_neg (k : ℕ) : ex1DSeq k < 0 := by
  have h2 := (ex1TSeq_mem_Ioc k).1; have h4 := four_rpow_third_gt_one
  have hnum : 0 < 4 * (ex1TSeq k - 2) ^ 3 := by positivity
  have hden : 0 < 12 * (ex1TSeq k - 2) ^ 2 + (4 : ℝ) ^ ((1 : ℝ) / 3) * (ex1TSeq k - 2) := by
    positivity
  dsimp [ex1DSeq]; rw [neg_mul, neg_div]; exact neg_lt_zero.2 (div_pos hnum hden)

private lemma abs_ex1DSeq_ge (k : ℕ) :
    (ex1TSeq k - 2) ^ 2 ≤ |ex1DSeq k| := by
  have hmem := ex1TSeq_mem_Ioc k
  set δ : ℝ := ex1TSeq k - 2
  have hδ_pos : 0 < δ := sub_pos.2 hmem.1
  have hδ_le : δ ≤ 1 / 10 := by dsimp [δ]; linarith [hmem.2]
  have h4_1 : (1 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 3) := four_rpow_third_gt_one
  have h4_2 : (4 : ℝ) ^ ((1 : ℝ) / 3) < 2 := four_rpow_third_lt_two
  set den : ℝ := 12 * δ ^ 2 + (4 : ℝ) ^ ((1 : ℝ) / 3) * δ
  have hden_pos : 0 < den := by positivity
  have hden_lt : den < 4 * δ := by
    have h1 : 12 * δ ^ 2 ≤ (6 / 5 : ℝ) * δ := by nlinarith
    have h2 : (4 : ℝ) ^ ((1 : ℝ) / 3) * δ < 2 * δ := by gcongr
    dsimp [den]; linarith
  have heq : |ex1DSeq k| = 4 * δ ^ 3 / den := by
    rw [abs_of_neg (ex1DSeq_neg k)]; dsimp [ex1DSeq, δ, den]; ring
  rw [heq, le_div_iff₀ hden_pos]; nlinarith

/-- Explicit `HpgSRNSequence` for Example 1 (`HpgSRN.tex:1676-1686`). -/
noncomputable def ex1Seq :
    HpgSRNSequence ex1A ex1F (1 / 2) 1 2 1 40 45 (1 / 3) (1 / 10000) (1 / 2) 2 1 :=
  mkFin1HpgSRNSequence (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ex1TSeq ex1TBarSeq ex1DSeq
    (fun k ↦ by linarith [(ex1TSeq_mem_Ioc k).1])
    (fun k ↦ by linarith [(ex1TBarSeq_spec k).1])
    (fun k ↦ (ex1TBarSeq_spec k).2.1)
    (fun k ↦ by
      refine ⟨(ex1TBarSeq_spec k).2.2.2, ?_⟩
      have hk := ex1TSeq_mem_Ioc k; have hkB := ex1TBarSeq_spec k
      rw [← ex1A_def, objective_ex1_eq_of_mem_Icc ⟨by linarith [hk.1], by linarith [hk.2]⟩,
        objective_ex1_eq_of_mem_Icc ⟨by linarith [hkB.1], by linarith [hkB.2.1, hk.2]⟩]
      have hnorm : ‖(WithLp.toLp 2 ![ex1TBarSeq k] : EuclideanSpace ℝ (Fin 1)) -
          WithLp.toLp 2 ![ex1TSeq k]‖ ^ 2 = (ex1TSeq k - ex1TBarSeq k) ^ 2 := by
        rw [norm_fin1_eq_abs, PiLp.sub_apply, abs_sub_comm, sq_abs]; rfl
      rw [hnorm]
      set a : ℝ := ex1TBarSeq k - 2; set b : ℝ := ex1TSeq k - 2
      have ha : 0 < a := sub_pos.2 hkB.1
      have hab : a < b := sub_lt_sub_right hkB.2.1 2
      have hdiff : b - a ≤ (4 / 39 : ℝ) * b ^ 3 := by dsimp [a, b]; linarith [hkB.2.2.1]
      have hba4 : b ^ 4 - a ^ 4 = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by ring
      have hpoly : (1 / 2 : ℝ) * (b - a) ≤ b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 := by
        nlinarith [sq_nonneg a, sq_nonneg b]
      have hmul : (1 / 2 : ℝ) * (b - a) ^ 2 ≤
          (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by nlinarith
      linarith)
    (fun k h0 ↦ by
      have hk := ex1TSeq_mem_Ioc k
      set S : Finset (Fin 1) := support (WithLp.toLp 2 ![ex1TSeq k] : EuclideanSpace ℝ (Fin 1))
      let u : EuclideanSpace ℝ S := restrictSubspace S (WithLp.toLp 2 ![ex1TSeq k])
      have hu0 : u.ofLp ⟨0, h0⟩ = ex1TSeq k := restrictSubspace_apply S _ ⟨0, h0⟩
      have hu_pos : 0 < u.ofLp ⟨0, h0⟩ := by rw [hu0]; linarith [hk.1]
      have hIcc : u.ofLp ⟨0, h0⟩ ∈ Set.Icc (1 : ℝ) 4 := by
        rw [hu0]; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
      have hgrad_val : ex1ScalarDeriv (u.ofLp ⟨0, h0⟩) +
          (1 : ℝ) * (1 / 2) * Real.sign (u.ofLp ⟨0, h0⟩) * |u.ofLp ⟨0, h0⟩| ^ ((1 / 2 : ℝ) - 1) =
          4 * (ex1TSeq k - 2) ^ 3 := by
        rw [ex1ScalarDeriv_of_mem_Icc hIcc.1 hIcc.2, Real.sign_of_pos hu_pos, abs_of_pos hu_pos,
          show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by ring, hu0]; ring
      have hhess_val : ex1ScalarDeriv2 (u.ofLp ⟨0, h0⟩) +
          (1 : ℝ) * (1 / 2) * ((1 / 2 : ℝ) - 1) * |u.ofLp ⟨0, h0⟩| ^ ((1 / 2 : ℝ) - 2) =
          12 * (ex1TSeq k - 2) ^ 2 := by
        rw [ex1ScalarDeriv2_of_mem_Icc hIcc.1 hIcc.2, abs_of_pos hu_pos,
          show (1 / 2 : ℝ) - 2 = -(3 : ℝ) / 2 by ring, hu0]; ring
      have hhess_nn : 0 ≤ ex1ScalarDeriv2 (u.ofLp ⟨0, h0⟩) +
          (1 : ℝ) * (1 / 2) * ((1 / 2 : ℝ) - 1) * |u.ofLp ⟨0, h0⟩| ^ ((1 / 2 : ℝ) - 2) := by
        rw [hhess_val]; positivity
      have hreg := regHessianSub_fin1_eq hasDerivAt_ex1Scalar hasDerivAt_ex1ScalarDeriv
        lipschitzWith_ex1ScalarDeriv2.continuous (1 / 2) 1 2 1 (1 / 3) S h0 hu_pos.ne' hhess_nn
      have hgrad := gradient_objectiveSub_fin1 hasDerivAt_ex1Scalar hasDerivAt_ex1ScalarDeriv
        lipschitzWith_ex1ScalarDeriv2.continuous (1 / 2) 1 S h0 hu_pos.ne'
      change (regHessianSub 1 (fun w ↦ ex1Scalar (w.ofLp 0)) (1 / 2) 1 2 1 (1 / 3) S u
        (restrictSubspace S (WithLp.toLp 2 ![ex1DSeq k]))).ofLp ⟨0, h0⟩ =
        -(gradient (objectiveSub 1 (fun w ↦ ex1Scalar (w.ofLp 0)) (1 / 2) 1 S) u).ofLp ⟨0, h0⟩
      rw [hreg, hgrad, hgrad_val, hhess_val]
      simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul,
        restrictSubspace_apply, Matrix.cons_val_zero]
      have habs_cub : |4 * (ex1TSeq k - 2) ^ 3| = 4 * (ex1TSeq k - 2) ^ 3 :=
        abs_of_pos (by have := hk.1; positivity)
      have hrpow_cub : (4 * (ex1TSeq k - 2) ^ 3) ^ ((1 : ℝ) / 3) =
          (4 : ℝ) ^ ((1 : ℝ) / 3) * (ex1TSeq k - 2) := by
        rw [Real.mul_rpow zero_le_four (by have := hk.1; positivity),
          show (ex1TSeq k - 2) ^ 3 = (ex1TSeq k - 2) ^ (3 : ℕ) by ring,
          ← Real.rpow_natCast_mul (by linarith [hk.1])]
        norm_num
      rw [habs_cub, one_mul, hrpow_cub]
      have hden_ne : 12 * (ex1TSeq k - 2) ^ 2 +
          (4 : ℝ) ^ ((1 : ℝ) / 3) * (ex1TSeq k - 2) ≠ 0 := by
        have := hk.1; have := four_rpow_third_gt_one; positivity
      dsimp [ex1DSeq]
      rw [mul_div_left_comm, div_self hden_ne, mul_one]; ring)
    (fun k h0 ↦ by
      dsimp only
      have hk := ex1TSeq_mem_Ioc k; have hk1 := ex1TSeq_mem_Ioc (k + 1)
      set S : Finset (Fin 1) := support (WithLp.toLp 2 ![ex1TSeq k] : EuclideanSpace ℝ (Fin 1))
      let u : EuclideanSpace ℝ S := restrictSubspace S (WithLp.toLp 2 ![ex1TSeq k])
      let du : EuclideanSpace ℝ S := restrictSubspace S (WithLp.toLp 2 ![ex1DSeq k])
      have hu0 : u.ofLp ⟨0, h0⟩ = ex1TSeq k := restrictSubspace_apply S _ ⟨0, h0⟩
      have hu_pos : 0 < u.ofLp ⟨0, h0⟩ := by rw [hu0]; linarith [hk.1]
      have hIcc : u.ofLp ⟨0, h0⟩ ∈ Set.Icc (1 : ℝ) 4 := by
        rw [hu0]; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
      have hemb_u : embedSubspace S u = WithLp.toLp 2 ![ex1TSeq k] :=
        embedSubspace_restrictSubspace_eq Subset.rfl
      have hemb_udu : embedSubspace S (u + (1 / 2 : ℝ) ^ 0 • du) =
          WithLp.toLp 2 ![ex1TSeq (k + 1)] := by
        ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [pow_zero, one_smul, map_add, PiLp.add_apply, hemb_u,
          embedSubspace_apply_of_mem du h0, restrictSubspace_apply]
        exact (ex1TSeq_succ_eq_add_d k).symm
      rw [← objective_embedSubspace 1 ex1F (by norm_num : (0 : ℝ) < 1 / 2) 1 S
          (u + (1 / 2 : ℝ) ^ 0 • du),
        ← objective_embedSubspace 1 ex1F (by norm_num : (0 : ℝ) < 1 / 2) 1 S u,
        hemb_udu, hemb_u]
      change objective ex1A ex1F (1 / 2) 1 (WithLp.toLp 2 ![ex1TSeq (k + 1)]) ≤
        objective ex1A ex1F (1 / 2) 1 (WithLp.toLp 2 ![ex1TSeq k]) +
          (1 / 10000 : ℝ) * (1 / 2 : ℝ) ^ 0 *
            ⟪gradient (objectiveSub 1 (fun w ↦ ex1Scalar (w.ofLp 0)) (1 / 2) 1 S) u, du⟫
      rw [objective_ex1_eq_of_mem_Icc ⟨by linarith [hk1.1], by linarith [hk1.2]⟩,
        objective_ex1_eq_of_mem_Icc ⟨by linarith [hk.1], by linarith [hk.2]⟩]
      have hgrad := gradient_objectiveSub_fin1 hasDerivAt_ex1Scalar hasDerivAt_ex1ScalarDeriv
        lipschitzWith_ex1ScalarDeriv2.continuous (1 / 2) 1 S h0 hu_pos.ne'
      have hgrad_val : (gradient (objectiveSub (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (fun w ↦ ex1Scalar (w.ofLp 0)) (1 / 2) 1 S) u).ofLp ⟨0, h0⟩ =
          4 * (ex1TSeq k - 2) ^ 3 := by
        rw [hgrad, ex1ScalarDeriv_of_mem_Icc hIcc.1 hIcc.2, Real.sign_of_pos hu_pos,
          abs_of_pos hu_pos, show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by ring, hu0]; ring
      have hinner : ⟪gradient (objectiveSub (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (fun w ↦ ex1Scalar (w.ofLp 0)) (1 / 2) 1 S) u, du⟫ =
          4 * (ex1TSeq k - 2) ^ 3 * (ex1TSeq (k + 1) - ex1TSeq k) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have huniv : (Finset.univ : Finset S) = {⟨0, h0⟩} := by
          ext ⟨i, hi⟩; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
        simp only [dotProduct, star_trivial, Pi.star_apply, huniv, Finset.sum_singleton, hgrad_val,
          du, restrictSubspace_apply, Matrix.cons_val_zero]
        have hd0 : ex1DSeq k = ex1TSeq (k + 1) - ex1TSeq k := by
          linarith [ex1TSeq_succ_eq_add_d k]
        rw [hd0]; ring
      rw [pow_zero, mul_one, hinner]
      set a : ℝ := ex1TSeq (k + 1) - 2; set b : ℝ := ex1TSeq k - 2
      have ha : 0 < a := sub_pos.2 hk1.1
      have hab : a < b := sub_lt_sub_right (ex1_step_bounds hk.1 hk.2).2.1 2
      have hdiff_eq : ex1TSeq (k + 1) - ex1TSeq k = -(b - a) := by dsimp [a, b]; ring
      rw [hdiff_eq]
      have hba4 : b ^ 4 - a ^ 4 = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by ring
      have hpos_sum : (4 / 10000 : ℝ) * b ^ 3 ≤ b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 := by
        have hb0 : 0 ≤ b := by linarith
        have : 0 ≤ b ^ 2 * a + b * a ^ 2 + a ^ 3 := by positivity
        have : 0 ≤ b ^ 3 := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_left hpos_sum (sub_nonneg.2 hab.le)
      linarith)
    ex1TSeq_succ_eq_add_d

/-- Initial iterate of `ex1Seq` is `WithLp.toLp 2 ![(21 / 10 : ℝ)]`. -/
theorem ex1Seq_x_zero :
    ex1Seq.x 0 = WithLp.toLp 2 ![(21 / 10 : ℝ)] := by rfl

/-- Coordinate representation of `ex1Seq.x k`. -/
theorem ex1Seq_x_eq (k : ℕ) :
    ex1Seq.x k = WithLp.toLp 2 ![ex1TSeq k] := by rfl

@[simp] private lemma ex1Seq_xBar (k : ℕ) :
    ex1Seq.xBar k = WithLp.toLp 2 ![ex1TBarSeq k] := by rfl

@[simp] private lemma ex1Seq_d (k : ℕ) :
    ex1Seq.d k = WithLp.toLp 2 ![ex1DSeq k] := by rfl

@[simp] private lemma ex1Seq_muBar (k : ℕ) :
    ex1Seq.muBar k = 40 := by rfl

/-- Main theorem of Example 1 (`HpgSRN.tex:1678-1686`): the generated sequence converges to `2`,
satisfies Assumption 2 (`CurveRatioCondition`), and violates the ZeroFPR/BELLA direction-control
condition (`DirectionControlCondition`). -/
theorem example1_curveRatio_and_not_directionControl :
    Tendsto ex1Seq.x atTop (𝓝 (WithLp.toLp 2 ![(2 : ℝ)])) ∧
      ex1Seq.CurveRatioCondition ∧
      ¬ ex1Seq.DirectionControlCondition := by
  have hbase := mkFin1_curveRatio_and_tendsto ex1Seq ex1Seq_x_eq ex1Seq_d
    (fun k ↦ by linarith [(ex1TSeq_mem_Ioc k).1]) ex1DSeq_neg
    (fun k h0 ↦ by
      have hk := ex1TSeq_mem_Ioc k
      have hu0 : (ex1Seq.u k).ofLp ⟨0, h0⟩ = ex1TSeq k := by
        rw [restrictSubspace_apply, ex1Seq_x_eq]; rfl
      have hu_pos : 0 < (ex1Seq.u k).ofLp ⟨0, h0⟩ := by rw [hu0]; linarith [hk.1]
      have hIcc : (ex1Seq.u k).ofLp ⟨0, h0⟩ ∈ Set.Icc (1 : ℝ) 4 := by
        rw [hu0]; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
      have hgrad := gradient_objectiveSub_fin1 hasDerivAt_ex1Scalar hasDerivAt_ex1ScalarDeriv
        lipschitzWith_ex1ScalarDeriv2.continuous (1 / 2) 1 (ex1Seq.supp k) h0 hu_pos.ne'
      change 0 < (gradient (objectiveSub 1 (fun w ↦ ex1Scalar (w.ofLp 0)) (1 / 2) 1
        (ex1Seq.supp k)) (ex1Seq.u k)).ofLp ⟨0, h0⟩
      rw [hgrad, ex1ScalarDeriv_of_mem_Icc hIcc.1 hIcc.2, Real.sign_of_pos hu_pos,
        abs_of_pos hu_pos, show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by ring, hu0]
      have hsimp : 4 * (ex1TSeq k - 2) ^ 3 - (1 / 2 : ℝ) * ex1TSeq k ^ (-(1 : ℝ) / 2) +
          (1 : ℝ) * (1 / 2) * 1 * ex1TSeq k ^ (-(1 : ℝ) / 2) =
          4 * (ex1TSeq k - 2) ^ 3 := by ring
      rw [hsimp]; have := hk.1; positivity)
    tendsto_ex1TSeq
  have hnot_dir : ¬ ex1Seq.DirectionControlCondition := by
    rw [HpgSRNSequence.directionControlCondition_def]
    rintro ⟨cHat, hcHat, hbound⟩
    have hpos_eps : 0 < 39 / (4 * cHat) := by positivity
    obtain ⟨k, hk_dist⟩ := Metric.tendsto_atTop.1 tendsto_ex1TSeq (39 / (4 * cHat)) hpos_eps
    have hk := ex1TSeq_mem_Ioc k; have hkB := ex1TBarSeq_spec k
    have hδ_lt : ex1TSeq k - 2 < 39 / (4 * cHat) := by
      have h1 := hk_dist k le_rfl
      rwa [Real.dist_eq, abs_of_pos (sub_pos.2 hk.1)] at h1
    have hnorm_d : (ex1TSeq k - 2) ^ 2 ≤ ‖ex1Seq.d k‖ := by
      rw [ex1Seq_d, norm_fin1_eq_abs]; exact abs_ex1DSeq_ge k
    have hnorm_x : ‖ex1Seq.x k - ex1Seq.xBar k‖ ≤ (4 / 39 : ℝ) * (ex1TSeq k - 2) ^ 3 := by
      rw [ex1Seq_x_eq, ex1Seq_xBar, norm_fin1_eq_abs, PiLp.sub_apply]
      have heq : |(WithLp.toLp 2 ![ex1TSeq k] : EuclideanSpace ℝ (Fin 1)).ofLp 0 -
          (WithLp.toLp 2 ![ex1TBarSeq k] : EuclideanSpace ℝ (Fin 1)).ofLp 0| =
          ex1TSeq k - ex1TBarSeq k := abs_of_pos (sub_pos.2 hkB.2.1)
      rw [heq]; exact hkB.2.2.1
    have hk2 : k ∈ ex1Seq.K2 := by
      rw [ex1Seq.mem_K2_iff, ex1Seq_x_eq, ex1Seq_xBar, ex1Seq_muBar]
      exact switchingCondition_fin1_of_one_lt (by norm_num) (by linarith [hkB.1]) hkB.2.1
    have h1 : (ex1TSeq k - 2) ^ 2 ≤ cHat * ((4 / 39 : ℝ) * (ex1TSeq k - 2) ^ 3) :=
      hnorm_d.trans ((hbound k hk2).trans (mul_le_mul_of_nonneg_left hnorm_x hcHat.le))
    have h2 : 1 ≤ cHat * (4 / 39 : ℝ) * (ex1TSeq k - 2) :=
      le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos (sub_pos.2 hk.1))
    have h3 : cHat * (4 / 39 : ℝ) * (ex1TSeq k - 2) < 1 := by
      calc cHat * (4 / 39 : ℝ) * (ex1TSeq k - 2)
          < cHat * (4 / 39 : ℝ) * (39 / (4 * cHat)) := by gcongr
        _ = 1 := by field_simp [hcHat.ne']
    linarith
  exact ⟨hbase.1, hbase.2, hnot_dir⟩


end Papers.arxiv_2203_02957
