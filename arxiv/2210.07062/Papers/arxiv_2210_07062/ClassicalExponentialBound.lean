module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture",
   arXiv:2210.07062 (v1), https://arxiv.org/abs/2210.07062. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07062.ClassicalWelch

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Exponential Classical Frame Lower Bound (`arXiv:2210.07062v1`, Theorem 3.4(iv))

This module formalizes Theorem 3.4(iv) (`\label{LEVENSTEINBOUND}`, `WELCH.tex:271-275`) of
K. Mahesh Krishna, *"Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture"*
(`arXiv:2210.07062v1`): for $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and any collection of
$n \ge 2$ unit vectors $\tau_1, \dots, \tau_n \in \mathbb{K}^d$,
$$
  \max_{1 \le j, k \le n,\ j \neq k} |\langle \tau_j, \tau_k \rangle|
  \ge 1 - 2 n^{-\frac{1}{d - 1}}.
$$

The proof reduces from arbitrary `RCLike K` to `ℂ` via coordinatewise `RCLike.map K ℂ`, constructs
pairwise disjoint spherical-cap cones $C_j \subseteq B_1(0) \subset \mathbb{C}^d$ of exact
volume $(1 - c)^{d-1} \mathrm{vol}(B_1(0))$ (for $c = (1 + \mu)/2$) using an orthonormal
basis extension, `Complex.lintegral_comp_polarCoord_symm`, and
`InnerProductSpace.volume_ball_of_dim_even`, and concludes by sphere-packing volume comparison.

## Main declarations

- `Papers.arxiv_2210_07062.exponential_frame_bound`

## Source correspondence

- Theorem 3.4(iv) (`\label{LEVENSTEINBOUND}`, `WELCH.tex:271-275`):
  `Papers.arxiv_2210_07062.exponential_frame_bound`.
-/

public section

namespace Papers.arxiv_2210_07062

section ExponentialFrameBound

open MeasureTheory
open scoped Nat Real ENNReal

/-! ### 1. Reduction from `RCLike K` to `ℂ` -/

private noncomputable def mapToComplex {K : Type*} [RCLike K] {d : ℕ}
    (z : EuclideanSpace K (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ RCLike.map K ℂ (z i))

private lemma rclikeMap_re (K : Type*) [RCLike K] (a : K) :
    (RCLike.map K ℂ a).re = RCLike.re a := by
  simp [RCLike.map_apply, RCLike.I_to_complex]

private lemma rclikeMap_im (K : Type*) [RCLike K] (a : K) :
    (RCLike.map K ℂ a).im = RCLike.im a := by
  simp [RCLike.map_apply, RCLike.I_to_complex]

private lemma norm_rclikeMap (K : Type*) [RCLike K] (a : K) :
    ‖RCLike.map K ℂ a‖ = ‖a‖ := by
  have hsq : ‖RCLike.map K ℂ a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def, RCLike.re_to_complex,
      RCLike.im_to_complex, rclikeMap_re, rclikeMap_im]
  nlinarith [norm_nonneg (RCLike.map K ℂ a), norm_nonneg a]

private lemma inner_rclikeMap (K : Type*) [RCLike K] (a b : K) :
    inner ℂ (RCLike.map K ℂ a) (RCLike.map K ℂ b) = RCLike.map K ℂ (inner K a b) := by
  apply Complex.ext
  · simp [RCLike.inner_apply]
  · simp [RCLike.inner_apply]

private lemma inner_mapToComplex {K : Type*} [RCLike K] {d : ℕ}
    (z w : EuclideanSpace K (Fin d)) :
    inner ℂ (mapToComplex z) (mapToComplex w) = RCLike.map K ℂ (inner K z w) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [mapToComplex] using inner_rclikeMap K (z i) (w i)

private lemma norm_inner_mapToComplex {K : Type*} [RCLike K] {d : ℕ}
    (z w : EuclideanSpace K (Fin d)) :
    ‖inner ℂ (mapToComplex z) (mapToComplex w)‖ = ‖inner K z w‖ := by
  rw [inner_mapToComplex, norm_rclikeMap]

private lemma norm_mapToComplex {K : Type*} [RCLike K] {d : ℕ}
    (z : EuclideanSpace K (Fin d)) :
    ‖mapToComplex z‖ = ‖z‖ := by
  have hsq : ‖mapToComplex z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mapToComplex]
  nlinarith [norm_nonneg (mapToComplex z), norm_nonneg z]

/-! ### 2. Spherical-Cap Cones and Pairwise Disjointness -/

private def coneSet {d : ℕ} (c : ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    Set (EuclideanSpace ℂ (Fin d)) :=
  {z | ‖z‖ < 1 ∧ c * ‖z‖ ^ 2 < ‖inner ℂ z v‖ ^ 2}

private lemma isOpen_coneSet {d : ℕ} (c : ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    IsOpen (coneSet c v) := by
  have h1 : IsOpen {z : EuclideanSpace ℂ (Fin d) | ‖z‖ < 1} :=
    isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {z : EuclideanSpace ℂ (Fin d) | c * ‖z‖ ^ 2 < ‖inner ℂ z v‖ ^ 2} :=
    isOpen_lt (continuous_const.mul (continuous_norm.pow 2))
      (((continuous_inner.comp (continuous_id.prodMk continuous_const)).norm).pow 2)
  rw [coneSet, Set.ofPred_and]
  exact h1.inter h2

private lemma coneSet_subset_ball {d : ℕ} (c : ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    coneSet c v ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
  intro z hz
  simpa [Metric.mem_ball, dist_zero_right] using hz.1

private lemma disjoint_coneSet {d : ℕ} {c μ : ℝ} (hc_pos : 0 < c) (hc_eq : 2 * c - 1 = μ)
    {u v : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ‖inner ℂ u v‖ ≤ μ) :
    Disjoint (coneSet c u) (coneSet c v) := by
  rw [Set.disjoint_left]
  intro z hzu hzv
  have hz_ne : z ≠ 0 := by
    intro hz0
    subst hz0
    have hlt := hzu.2
    simp at hlt
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let w : EuclideanSpace ℂ (Fin d) := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos),
      inv_mul_cancel₀ hz_pos.ne']
  have hwu_sq : c < ‖inner ℂ w u‖ ^ 2 := by
    have hinner : ‖inner ℂ w u‖ = ‖z‖⁻¹ * ‖inner ℂ z u‖ := by
      rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hz_pos)]
    rw [hinner, mul_pow]
    have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
    calc
      c = (‖z‖ ^ 2)⁻¹ * (c * ‖z‖ ^ 2) := by field_simp [hsq_pos.ne']
      _ < (‖z‖ ^ 2)⁻¹ * ‖inner ℂ z u‖ ^ 2 :=
        mul_lt_mul_of_pos_left hzu.2 (inv_pos.mpr hsq_pos)
      _ = (‖z‖⁻¹) ^ 2 * ‖inner ℂ z u‖ ^ 2 := by rw [inv_pow]
  have hwv_sq : c < ‖inner ℂ w v‖ ^ 2 := by
    have hinner : ‖inner ℂ w v‖ = ‖z‖⁻¹ * ‖inner ℂ z v‖ := by
      rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hz_pos)]
    rw [hinner, mul_pow]
    have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
    calc
      c = (‖z‖ ^ 2)⁻¹ * (c * ‖z‖ ^ 2) := by field_simp [hsq_pos.ne']
      _ < (‖z‖ ^ 2)⁻¹ * ‖inner ℂ z v‖ ^ 2 :=
        mul_lt_mul_of_pos_left hzv.2 (inv_pos.mpr hsq_pos)
      _ = (‖z‖⁻¹) ^ 2 * ‖inner ℂ z v‖ ^ 2 := by rw [inv_pow]
  set s₁ : ℂ := inner ℂ w u
  set s₂ : ℂ := inner ℂ w v
  set p : ℝ := ‖s₁‖
  set q : ℝ := ‖s₂‖
  have hp_ne : p ≠ 0 := fun h ↦ by
    rw [h] at hwu_sq
    norm_num at hwu_sq
    linarith
  have hq_ne : q ≠ 0 := fun h ↦ by
    rw [h] at hwv_sq
    norm_num at hwv_sq
    linarith
  have hp_pos : 0 < p := lt_of_le_of_ne (norm_nonneg _) hp_ne.symm
  have hq_pos : 0 < q := lt_of_le_of_ne (norm_nonneg _) hq_ne.symm
  have hs₁_ne : s₁ ≠ 0 := norm_ne_zero_iff.mp hp_pos.ne'
  have hs₂_ne : s₂ ≠ 0 := norm_ne_zero_iff.mp hq_pos.ne'
  let α : ℂ := (p : ℂ) / s₁
  let β : ℂ := (q : ℂ) / s₂
  have hα_norm : ‖α‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos, div_self hp_pos.ne']
  have hβ_norm : ‖β‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos, div_self hq_pos.ne']
  let x' : EuclideanSpace ℂ (Fin d) := α • u
  let y' : EuclideanSpace ℂ (Fin d) := β • v
  have hx'_norm : ‖x'‖ = 1 := by simp [x', norm_smul, hα_norm, hu]
  have hy'_norm : ‖y'‖ = 1 := by simp [y', norm_smul, hβ_norm, hv]
  have hwx' : inner ℂ w x' = (p : ℂ) := by
    simp only [x', inner_smul_right, α]
    exact div_mul_cancel₀ (p : ℂ) hs₁_ne
  have hwy' : inner ℂ w y' = (q : ℂ) := by
    simp only [y', inner_smul_right, β]
    exact div_mul_cancel₀ (q : ℂ) hs₂_ne
  let u₀ : EuclideanSpace ℂ (Fin d) := x' - (p : ℂ) • w
  let v₀ : EuclideanSpace ℂ (Fin d) := y' - (q : ℂ) • w
  have hww : inner ℂ w w = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hw_norm]
    simp
  have hwu₀ : inner ℂ w u₀ = 0 := by
    rw [inner_sub_right, hwx', inner_smul_right, hww, mul_one, sub_self]
  have hwv₀ : inner ℂ w v₀ = 0 := by
    rw [inner_sub_right, hwy', inner_smul_right, hww, mul_one, sub_self]
  have hu₀_sq : ‖u₀‖ ^ 2 = 1 - p ^ 2 := by
    have hsplit : x' = (p : ℂ) • w + u₀ := by simp [u₀]
    have horth : inner ℂ ((p : ℂ) • w) u₀ = 0 := by
      rw [inner_smul_left, hwu₀, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (𝕜 := ℂ) ((p : ℂ) • w) u₀ horth
    have hpw_norm : ‖(p : ℂ) • w‖ = p := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos, hw_norm, mul_one]
    rw [← hsplit, hx'_norm, hpw_norm] at hpyth
    nlinarith
  have hv₀_sq : ‖v₀‖ ^ 2 = 1 - q ^ 2 := by
    have hsplit : y' = (q : ℂ) • w + v₀ := by simp [v₀]
    have horth : inner ℂ ((q : ℂ) • w) v₀ = 0 := by
      rw [inner_smul_left, hwv₀, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (𝕜 := ℂ) ((q : ℂ) • w) v₀ horth
    have hqw_norm : ‖(q : ℂ) • w‖ = q := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos, hw_norm, mul_one]
    rw [← hsplit, hy'_norm, hqw_norm] at hpyth
    nlinarith
  have hc_lt_one : 0 < 1 - c := by
    have : 0 ≤ ‖u₀‖ ^ 2 := sq_nonneg _
    linarith [hu₀_sq, hwu_sq]
  have hu₀v₀_lt : ‖u₀‖ * ‖v₀‖ < 1 - c := by
    have hsq : (‖u₀‖ * ‖v₀‖) ^ 2 < (1 - c) ^ 2 := by
      have h1 : ‖u₀‖ ^ 2 < 1 - c := by linarith [hu₀_sq, hwu_sq]
      have h2 : ‖v₀‖ ^ 2 < 1 - c := by linarith [hv₀_sq, hwv_sq]
      calc
        (‖u₀‖ * ‖v₀‖) ^ 2 = ‖u₀‖ ^ 2 * ‖v₀‖ ^ 2 := by ring
        _ ≤ (1 - c) * ‖v₀‖ ^ 2 := mul_le_mul_of_nonneg_right h1.le (sq_nonneg _)
        _ < (1 - c) * (1 - c) := mul_lt_mul_of_pos_left h2 hc_lt_one
        _ = (1 - c) ^ 2 := by ring
    nlinarith [norm_nonneg u₀, norm_nonneg v₀]
  have hpq_gt : c < p * q := by
    have hsq : c ^ 2 < (p * q) ^ 2 := by
      calc
        c ^ 2 = c * c := by ring
        _ ≤ p ^ 2 * c := mul_le_mul_of_nonneg_right hwu_sq.le hc_pos.le
        _ < p ^ 2 * q ^ 2 := mul_lt_mul_of_pos_left hwv_sq (by positivity)
        _ = (p * q) ^ 2 := by ring
    nlinarith
  have hinner_expand : inner ℂ x' y' = ((p * q : ℝ) : ℂ) + inner ℂ u₀ v₀ := by
    have hx_split : x' = (p : ℂ) • w + u₀ := by simp [u₀]
    have hy_split : y' = (q : ℂ) • w + v₀ := by simp [v₀]
    have hu₀w : inner ℂ u₀ w = 0 := by rw [← inner_conj_symm, hwu₀, map_zero]
    have hpw_qw : inner ℂ ((p : ℂ) • w) ((q : ℂ) • w) = ((p * q : ℝ) : ℂ) := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hww, mul_one,
        Complex.ofReal_mul]
    have hpw_v₀ : inner ℂ ((p : ℂ) • w) v₀ = 0 := by rw [inner_smul_left, hwv₀, mul_zero]
    have hu₀_qw : inner ℂ u₀ ((q : ℂ) • w) = 0 := by rw [inner_smul_right, hu₀w, mul_zero]
    rw [hx_split, hy_split, inner_add_left, inner_add_right, inner_add_right,
      hpw_qw, hpw_v₀, hu₀_qw]
    ring
  have hre_gt : μ < (inner ℂ x' y').re := by
    have hcs : -(‖u₀‖ * ‖v₀‖) ≤ (inner ℂ u₀ v₀).re := by
      have h1 : |(inner ℂ u₀ v₀).re| ≤ ‖inner ℂ u₀ v₀‖ := Complex.abs_re_le_norm _
      have h2 : ‖inner ℂ u₀ v₀‖ ≤ ‖u₀‖ * ‖v₀‖ := norm_inner_le_norm u₀ v₀
      linarith [neg_abs_le (inner ℂ u₀ v₀).re]
    rw [hinner_expand, Complex.add_re, Complex.ofReal_re]
    linarith
  have hre_le : (inner ℂ x' y').re ≤ μ := by
    have h1 : (inner ℂ x' y').re ≤ ‖inner ℂ x' y'‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have h2 : ‖inner ℂ x' y'‖ = ‖inner ℂ u v‖ := by
      simp [x', y', inner_smul_left, inner_smul_right, hα_norm, hβ_norm]
    linarith
  linarith

/-! ### 3. Orthonormal Basis Extension and Cone Volume -/

private lemma exists_orthonormalBasis_first {k : ℕ}
    (u : EuclideanSpace ℂ (Fin (k + 1))) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (k + 1)) ℂ (EuclideanSpace ℂ (Fin (k + 1))), b 0 = u := by
  have hcard :
      Module.finrank ℂ (EuclideanSpace ℂ (Fin (k + 1))) = Fintype.card (Fin (k + 1)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have horth : Orthonormal ℂ (({0} : Set (Fin (k + 1))).domRestrict (fun _ ↦ u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (by
      have hi : (i : Fin (k + 1)) = 0 := Set.mem_singleton_iff.mp i.2
      have hj : (j : Fin (k + 1)) = 0 := Set.mem_singleton_iff.mp j.2
      exact hi.trans hj.symm)
    subst hij
    simp [inner_self_eq_norm_sq_to_K, hu]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

private noncomputable def coneLinearEquiv {k : ℕ}
    (b : OrthonormalBasis (Fin (k + 1)) ℂ (EuclideanSpace ℂ (Fin (k + 1)))) :
    WithLp 2 (ℂ × EuclideanSpace ℂ (Fin k)) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin (k + 1)) where
  toFun x :=
    b.repr.symm (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℂ) (WithLp.ofLp x).1
      (fun i ↦ (WithLp.ofLp x).2 i)))
  invFun y := WithLp.toLp 2 (b.repr y 0, WithLp.toLp 2 (fun i : Fin k ↦ b.repr y i.succ))
  left_inv x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp [Fin.cons]
    · apply WithLp.ofLp_injective 2
      ext i
      simp [Fin.cons]
  right_inv y := by
    apply b.repr.injective
    simp only [LinearIsometryEquiv.apply_symm_apply]
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [Fin.cons]
  map_add' x y := by
    have hcons :
        Fin.cons (α := fun _ ↦ ℂ) (WithLp.ofLp (x + y)).1 (fun i ↦ (WithLp.ofLp (x + y)).2 i) =
          Fin.cons (α := fun _ ↦ ℂ) (WithLp.ofLp x).1 (fun i ↦ (WithLp.ofLp x).2 i) +
            Fin.cons (α := fun _ ↦ ℂ) (WithLp.ofLp y).1 (fun i ↦ (WithLp.ofLp y).2 i) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        simp
    rw [hcons, WithLp.toLp_add, map_add]
  map_smul' r x := by
    have hcons :
        Fin.cons (α := fun _ ↦ ℂ) (WithLp.ofLp (r • x)).1 (fun i ↦ (WithLp.ofLp (r • x)).2 i) =
          (r : ℂ) • Fin.cons (α := fun _ ↦ ℂ) (WithLp.ofLp x).1
            (fun i ↦ (WithLp.ofLp x).2 i) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        simp
    rw [hcons, WithLp.toLp_smul, b.repr.symm.map_smul, RingHom.id_apply, Complex.coe_smul]

private noncomputable def coneEquiv {k : ℕ}
    (b : OrthonormalBasis (Fin (k + 1)) ℂ (EuclideanSpace ℂ (Fin (k + 1)))) :
    WithLp 2 (ℂ × EuclideanSpace ℂ (Fin k)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (k + 1)) where
  __ := coneLinearEquiv b
  norm_map' x := by
    change ‖b.repr.symm (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℂ) (WithLp.ofLp x).1
      (fun i ↦ (WithLp.ofLp x).2 i)))‖ = ‖x‖
    rw [b.repr.symm.norm_map]
    have hsq :
        ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℂ) (WithLp.ofLp x).1
          (fun i ↦ (WithLp.ofLp x).2 i))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, WithLp.prod_norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      simp [Fin.cons]
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℂ) (WithLp.ofLp x).1
      (fun i ↦ (WithLp.ofLp x).2 i))), norm_nonneg x]

private lemma measurePreserving_coneMap {k : ℕ}
    (b : OrthonormalBasis (Fin (k + 1)) ℂ (EuclideanSpace ℂ (Fin (k + 1)))) :
    MeasurePreserving (fun p : ℂ × EuclideanSpace ℂ (Fin k) ↦ coneEquiv b (WithLp.toLp 2 p))
      volume volume :=
  (coneEquiv b).measurePreserving.comp
    (WithLp.volume_preserving_toLp ℂ (EuclideanSpace ℂ (Fin k)))

private lemma coneMap_mem_coneSet_iff {k : ℕ}
    (b : OrthonormalBasis (Fin (k + 1)) ℂ (EuclideanSpace ℂ (Fin (k + 1))))
    (c : ℝ) (w : ℂ) (v : EuclideanSpace ℂ (Fin k)) :
    coneEquiv b (WithLp.toLp 2 (w, v)) ∈ coneSet c (b 0) ↔
      ‖w‖ ^ 2 + ‖v‖ ^ 2 < 1 ∧ c * (‖w‖ ^ 2 + ‖v‖ ^ 2) < ‖w‖ ^ 2 := by
  have hnorm_sq : ‖coneEquiv b (WithLp.toLp 2 (w, v))‖ ^ 2 = ‖w‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [(coneEquiv b).norm_map, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hnorm_lt : ‖coneEquiv b (WithLp.toLp 2 (w, v))‖ < 1 ↔ ‖w‖ ^ 2 + ‖v‖ ^ 2 < 1 := by
    rw [← hnorm_sq]
    constructor <;> intro h <;> nlinarith [norm_nonneg (coneEquiv b (WithLp.toLp 2 (w, v)))]
  have hinner : ‖inner ℂ (coneEquiv b (WithLp.toLp 2 (w, v))) (b 0)‖ = ‖w‖ := by
    rw [← norm_inner_symm, ← b.repr_apply_apply]
    simp [coneEquiv, coneLinearEquiv, Fin.cons]
  simp only [coneSet, Set.mem_ofPred_eq, hnorm_lt, hnorm_sq, hinner]

private lemma finrank_real_euclideanSpace_complex (m : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) = 2 * m := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin m)),
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]

private lemma volume_coneSlice {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (w : ℂ) :
    volume {v : EuclideanSpace ℂ (Fin k) |
        ‖w‖ ^ 2 + ‖v‖ ^ 2 < 1 ∧ c * (‖w‖ ^ 2 + ‖v‖ ^ 2) < ‖w‖ ^ 2} =
      ENNReal.ofReal
        (if ‖w‖ = 0 then 0
         else if ‖w‖ ≤ Real.sqrt c then
           ((1 - c) / c) ^ k * ‖w‖ ^ (2 * k) * (π ^ k / (k : ℕ)!)
         else if ‖w‖ < 1 then
           (1 - ‖w‖ ^ 2) ^ k * (π ^ k / (k : ℕ)!)
         else 0) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin k)) = 2 * k :=
    finrank_real_euclideanSpace_complex k
  set r : ℝ := ‖w‖
  have hr0 : 0 ≤ r := norm_nonneg w
  split_ifs with hrz hrc hr1
  · have hemp :
        {v : EuclideanSpace ℂ (Fin k) |
            r ^ 2 + ‖v‖ ^ 2 < 1 ∧ c * (r ^ 2 + ‖v‖ ^ 2) < r ^ 2} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      simpa [hrz] using mul_nonneg hc0.le (sq_nonneg ‖v‖)
    rw [hemp, measure_empty, ENNReal.ofReal_zero]
  · have hrc_sq : r ^ 2 ≤ c := by
      calc
        r ^ 2 ≤ (Real.sqrt c) ^ 2 := by nlinarith
        _ = c := Real.sq_sqrt hc0.le
    have hrad_nn : 0 ≤ (1 - c) / c := div_nonneg (sub_nonneg.mpr hc1.le) hc0.le
    have hset :
        {v : EuclideanSpace ℂ (Fin k) |
            r ^ 2 + ‖v‖ ^ 2 < 1 ∧ c * (r ^ 2 + ‖v‖ ^ 2) < r ^ 2} =
          Metric.ball (0 : EuclideanSpace ℂ (Fin k)) (Real.sqrt ((1 - c) / c) * r) := by
      ext v
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨_, h2⟩
        have hv2 : ‖v‖ ^ 2 < ((1 - c) / c) * r ^ 2 := by
          have h' : c * ‖v‖ ^ 2 < (1 - c) * r ^ 2 := by linarith
          calc
            ‖v‖ ^ 2 = c⁻¹ * (c * ‖v‖ ^ 2) := by field_simp [hc0.ne']
            _ < c⁻¹ * ((1 - c) * r ^ 2) := mul_lt_mul_of_pos_left h' (inv_pos.mpr hc0)
            _ = ((1 - c) / c) * r ^ 2 := by ring
        have hsq_eq : (Real.sqrt ((1 - c) / c) * r) ^ 2 = ((1 - c) / c) * r ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hrad_nn]
        rw [← hsq_eq] at hv2
        nlinarith [norm_nonneg v, mul_nonneg (Real.sqrt_nonneg ((1 - c) / c)) hr0]
      · intro hv
        have hv2 : ‖v‖ ^ 2 < (Real.sqrt ((1 - c) / c) * r) ^ 2 := by nlinarith [norm_nonneg v]
        rw [mul_pow, Real.sq_sqrt hrad_nn] at hv2
        have hc_lt : c * (r ^ 2 + ‖v‖ ^ 2) < r ^ 2 := by
          have h1 : c * ‖v‖ ^ 2 < c * (((1 - c) / c) * r ^ 2) := mul_lt_mul_of_pos_left hv2 hc0
          have h2 : c * (((1 - c) / c) * r ^ 2) = (1 - c) * r ^ 2 := by field_simp [hc0.ne']
          linarith
        have hsum_lt : r ^ 2 + ‖v‖ ^ 2 < 1 := by
          have h1 : c * (r ^ 2 + ‖v‖ ^ 2) < c := by linarith
          nlinarith
        exact ⟨hsum_lt, hc_lt⟩
    rw [hset, InnerProductSpace.volume_ball_of_dim_even hfin, hfin]
    have hmul_nn : 0 ≤ Real.sqrt ((1 - c) / c) * r := mul_nonneg (Real.sqrt_nonneg _) hr0
    rw [← ENNReal.ofReal_pow hmul_nn, ← ENNReal.ofReal_mul (pow_nonneg hmul_nn _)]
    congr 1
    rw [mul_pow, pow_mul, Real.sq_sqrt hrad_nn]
  · have hcr : Real.sqrt c < r := lt_of_not_ge hrc
    have hc_lt_r2 : c < r ^ 2 := by
      calc
        c = (Real.sqrt c) ^ 2 := (Real.sq_sqrt hc0.le).symm
        _ < r ^ 2 := by nlinarith [Real.sqrt_nonneg c]
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    have hrad_nn : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr hr2_lt.le
    have hset :
        {v : EuclideanSpace ℂ (Fin k) |
            r ^ 2 + ‖v‖ ^ 2 < 1 ∧ c * (r ^ 2 + ‖v‖ ^ 2) < r ^ 2} =
          Metric.ball (0 : EuclideanSpace ℂ (Fin k)) (Real.sqrt (1 - r ^ 2)) := by
      ext v
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨h1, _⟩
        have hv2 : ‖v‖ ^ 2 < (Real.sqrt (1 - r ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt hrad_nn]
          linarith
        nlinarith [norm_nonneg v, Real.sqrt_nonneg (1 - r ^ 2)]
      · intro hv
        have hv2 : ‖v‖ ^ 2 < 1 - r ^ 2 := by
          calc
            ‖v‖ ^ 2 < (Real.sqrt (1 - r ^ 2)) ^ 2 := by
              nlinarith [norm_nonneg v, Real.sqrt_nonneg (1 - r ^ 2)]
            _ = 1 - r ^ 2 := Real.sq_sqrt hrad_nn
        have h1 : r ^ 2 + ‖v‖ ^ 2 < 1 := by linarith
        have h2 : c * (r ^ 2 + ‖v‖ ^ 2) < r ^ 2 := by
          have hc_mul : c * (r ^ 2 + ‖v‖ ^ 2) < c * 1 := mul_lt_mul_of_pos_left h1 hc0
          linarith
        exact ⟨h1, h2⟩
    rw [hset, InnerProductSpace.volume_ball_of_dim_even hfin, hfin]
    have hsqrt_nn : 0 ≤ Real.sqrt (1 - r ^ 2) := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_pow hsqrt_nn, ← ENNReal.ofReal_mul (pow_nonneg hsqrt_nn _)]
    congr 1
    rw [pow_mul, Real.sq_sqrt hrad_nn]
  · have h1r : 1 ≤ r := le_of_not_gt hr1
    have hemp :
        {v : EuclideanSpace ℂ (Fin k) |
            r ^ 2 + ‖v‖ ^ 2 < 1 ∧ c * (r ^ 2 + ‖v‖ ^ 2) < r ^ 2} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hlt
      exfalso
      have : 1 ≤ r ^ 2 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
      linarith
    rw [hemp, measure_empty, ENNReal.ofReal_zero]

private lemma lintegral_radial_part1 {k : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∫⁻ r in Set.Ioc (0 : ℝ) (Real.sqrt c),
      ENNReal.ofReal (r * (((1 - c) / c) ^ k * r ^ (2 * k) * (π ^ k / (k : ℕ)!))) =
        ENNReal.ofReal
          (c * (1 - c) ^ k * (π ^ k / (k : ℕ)!) / (2 * ((k : ℝ) + 1))) := by
  let B : ℝ := π ^ k / (k : ℕ)!
  let A : ℝ := ((1 - c) / c) ^ k * B
  let f : ℝ → ℝ := fun r ↦ A * r ^ (2 * k + 1)
  let F : ℝ → ℝ := fun r ↦ A * (r ^ (2 * k + 2) / (2 * ((k : ℝ) + 1)))
  have hf_eq : ∀ r : ℝ,
      r * (((1 - c) / c) ^ k * r ^ (2 * k) * (π ^ k / (k : ℕ)!)) = f r := by
    intro r
    simp only [f, A, B]
    rw [pow_succ']
    ring
  simp_rw [hf_eq]
  have hsqrt_nn : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hcont : Continuous f := continuous_const.mul (continuous_pow _)
  have hint_on : IntegrableOn f (Set.Ioc 0 (Real.sqrt c)) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (Real.sqrt c))] f := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
    have hA : 0 ≤ A := by
      dsimp [A, B]
      have h1 : 0 ≤ (1 - c) / c := div_nonneg (sub_nonneg.mpr hc1.le) hc0.le
      positivity
    exact mul_nonneg hA (pow_nonneg hr.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
    ← intervalIntegral.integral_of_le hsqrt_nn]
  have hderiv : ∀ r ∈ Set.uIcc 0 (Real.sqrt c), HasDerivAt F (f r) r := by
    intro r _
    have hpow := hasDerivAt_pow (2 * k + 2) r
    have hscaled :
        HasDerivAt (fun x ↦ A * (x ^ (2 * k + 2) / (2 * ((k : ℝ) + 1))))
          (A * (((↑(2 * k + 2) : ℝ) * r ^ (2 * k + 2 - 1)) / (2 * ((k : ℝ) + 1)))) r :=
      (hpow.div_const (2 * ((k : ℝ) + 1))).const_mul A
    convert hscaled using 1
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hnum : (↑(2 * k + 2) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
    have hpow_idx : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    rw [hnum, hpow_idx, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hk_ne)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 _)]
  congr 1
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]
  have hsqrt_pow : (Real.sqrt c) ^ (2 * k + 2) = c ^ (k + 1) := by
    have h1 : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [h1, pow_mul, Real.sq_sqrt hc0.le]
  dsimp [F, A, B]
  rw [hsqrt_pow, div_pow, pow_succ c k]
  have hck_ne : c ^ k ≠ 0 := pow_ne_zero k hc0.ne'
  field_simp [hck_ne]

private lemma lintegral_radial_part2 {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∫⁻ r in Set.Ioc (Real.sqrt c) 1,
      ENNReal.ofReal (r * ((1 - r ^ 2) ^ k * (π ^ k / (k : ℕ)!))) =
        ENNReal.ofReal
          ((1 - c) ^ (k + 1) * (π ^ k / (k : ℕ)!) / (2 * ((k : ℝ) + 1))) := by
  let B : ℝ := π ^ k / (k : ℕ)!
  let f : ℝ → ℝ := fun r ↦ r * (1 - r ^ 2) ^ k * B
  let F : ℝ → ℝ := fun r ↦ -((1 - r ^ 2) ^ (k + 1) / (2 * ((k : ℝ) + 1))) * B
  have hf_eq : ∀ r : ℝ, r * ((1 - r ^ 2) ^ k * (π ^ k / (k : ℕ)!)) = f r := by
    intro r
    simp only [f, B]
    ring
  simp_rw [hf_eq]
  have hsqrt_le : Real.sqrt c ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hc1.le
  have hcont : Continuous f :=
    (continuous_id.mul ((continuous_const.sub (continuous_pow 2)).pow k)).mul continuous_const
  have hint_on : IntegrableOn f (Set.Ioc (Real.sqrt c) 1) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (Real.sqrt c) 1)] f := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
    have hr0 : 0 ≤ r := (Real.sqrt_nonneg c).trans hr.1.le
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.2]
    have hB : 0 ≤ B := by positivity
    exact mul_nonneg (mul_nonneg hr0 (pow_nonneg (sub_nonneg.mpr hr2) k)) hB
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
    ← intervalIntegral.integral_of_le hsqrt_le]
  have hderiv : ∀ r ∈ Set.uIcc (Real.sqrt c) 1, HasDerivAt F (f r) r := by
    intro r _
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
    have hpow :
        HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (1 - r ^ 2) ^ k * (-(2 * r))) r :=
      hinner.pow (k + 1)
    have hscaled :
        HasDerivAt
          (fun x : ℝ ↦ -((1 - x ^ 2) ^ (k + 1) / (2 * ((k : ℝ) + 1))) * B)
          (-((((k + 1 : ℕ) : ℝ) * (1 - r ^ 2) ^ k * (-(2 * r))) /
            (2 * ((k : ℝ) + 1))) * B) r :=
      ((hpow.div_const (2 * ((k : ℝ) + 1))).neg).mul_const B
    convert hscaled using 1
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hnum : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    dsimp [f]
    rw [hnum]
    field_simp [hk_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ 1)]
  congr 1
  have hk_ne : k ≠ 0 := by omega
  have hF1 : F 1 = 0 := by simp [F]
  rw [hF1, zero_sub, neg_mul_eq_neg_mul, neg_neg, Real.sq_sqrt hc0.le]
  dsimp [B]
  ring

private lemma volume_coneSet {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (u : EuclideanSpace ℂ (Fin (k + 1))) (hu : ‖u‖ = 1) :
    volume (coneSet c u) =
      ENNReal.ofReal ((1 - c) ^ k * (π ^ (k + 1) / ((k + 1 : ℕ)! : ℝ))) := by
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_first u hu
  rw [← hb0]
  have hmp := measurePreserving_coneMap b
  have hmeas_cone : MeasurableSet (coneSet c (b 0)) := (isOpen_coneSet c (b 0)).measurableSet
  rw [← hmp.measure_preimage hmeas_cone.nullMeasurableSet]
  have hmeas_pre :
      MeasurableSet
        ((fun p : ℂ × EuclideanSpace ℂ (Fin k) ↦ coneEquiv b (WithLp.toLp 2 p)) ⁻¹'
          coneSet c (b 0)) :=
    hmeas_cone.preimage hmp.measurable
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas_pre]
  have hslice : ∀ w : ℂ,
      volume
          (Prod.mk w ⁻¹'
            ((fun p : ℂ × EuclideanSpace ℂ (Fin k) ↦ coneEquiv b (WithLp.toLp 2 p)) ⁻¹'
              coneSet c (b 0))) =
        ENNReal.ofReal
          (if ‖w‖ = 0 then 0
           else if ‖w‖ ≤ Real.sqrt c then
             ((1 - c) / c) ^ k * ‖w‖ ^ (2 * k) * (π ^ k / (k : ℕ)!)
           else if ‖w‖ < 1 then
             (1 - ‖w‖ ^ 2) ^ k * (π ^ k / (k : ℕ)!)
           else 0) := by
    intro w
    have hset :
        Prod.mk w ⁻¹'
            ((fun p : ℂ × EuclideanSpace ℂ (Fin k) ↦ coneEquiv b (WithLp.toLp 2 p)) ⁻¹'
              coneSet c (b 0)) =
          {v : EuclideanSpace ℂ (Fin k) |
            ‖w‖ ^ 2 + ‖v‖ ^ 2 < 1 ∧ c * (‖w‖ ^ 2 + ‖v‖ ^ 2) < ‖w‖ ^ 2} := by
      ext v
      exact coneMap_mem_coneSet_iff b c w v
    rw [hset]
    exact volume_coneSlice hk hc0 hc1 w
  simp_rw [hslice]
  let g : ℝ → ℝ := fun r ↦
    if r = 0 then 0
    else if r ≤ Real.sqrt c then
      ((1 - c) / c) ^ k * r ^ (2 * k) * (π ^ k / (k : ℕ)!)
    else if r < 1 then
      (1 - r ^ 2) ^ k * (π ^ k / (k : ℕ)!)
    else 0
  change (∫⁻ w : ℂ, ENNReal.ofReal (g ‖w‖)) = _
  rw [← Complex.lintegral_comp_polarCoord_symm (fun w ↦ ENNReal.ofReal (g ‖w‖))]
  have hpolar_eq : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • ENNReal.ofReal (g ‖Complex.polarCoord.symm p‖) =
        ENNReal.ofReal (p.1 * g p.1) := by
    intro p hp
    have hp1_pos : 0 < p.1 := (polarCoord_target ▸ hp).1
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp1_pos, smul_eq_mul,
      ← ENNReal.ofReal_mul hp1_pos.le]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_eq]
  have hg_meas : Measurable g := by
    refine Measurable.ite (isClosed_eq continuous_id continuous_const).measurableSet
      measurable_const ?_
    refine Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) ?_
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (by fun_prop) measurable_const
  have hprod_meas : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 * g p.1))
      ((volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.Ioo (-π) π)) :=
    ((measurable_fst.mul (hg_meas.comp measurable_fst)).ennreal_ofReal).aemeasurable
  rw [polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 * g p.1)) hprod_meas]
  have htheta : ∀ r : ℝ,
      (∫⁻ _θ in Set.Ioo (-π) π, ENNReal.ofReal (r * g r)) =
        ENNReal.ofReal (2 * π) * ENNReal.ofReal (r * g r) := by
    intro r
    rw [setLIntegral_const, Real.volume_Ioo]
    have h2pi : π - -π = 2 * π := by ring
    rw [h2pi, mul_comm]
  simp_rw [htheta]
  rw [lintegral_const_mul (f := fun r : ℝ ↦ ENNReal.ofReal (r * g r)) _
    ((measurable_id.mul hg_meas).ennreal_ofReal)]
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsqrt_lt : Real.sqrt c < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hc1
  have hsplit :
      Set.Ioi (0 : ℝ) = Set.Ioc 0 (Real.sqrt c) ∪ (Set.Ioc (Real.sqrt c) 1 ∪ Set.Ioi 1) := by
    ext r
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hr
      by_cases h1 : r ≤ Real.sqrt c
      · exact Or.inl ⟨hr, h1⟩
      · by_cases h2 : r ≤ 1
        · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
        · exact Or.inr (Or.inr (lt_of_not_ge h2))
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩ | hr)
      · exact hr
      · exact hsqrt_pos.trans hr
      · exact one_pos.trans hr
  have hdisj1 :
      Disjoint (Set.Ioc (0 : ℝ) (Real.sqrt c)) (Set.Ioc (Real.sqrt c) 1 ∪ Set.Ioi 1) := by
    rw [Set.disjoint_left]
    intro r hr1 hr2
    simp only [Set.mem_Ioc, Set.mem_Ioi, Set.mem_union] at hr1 hr2
    rcases hr2 with hr2 | hr2
    · linarith [hr1.2, hr2.1]
    · linarith [hr1.2, hsqrt_lt, hr2]
  have hdisj2 : Disjoint (Set.Ioc (Real.sqrt c) 1) (Set.Ioi 1) := by
    rw [Set.disjoint_left]
    intro r hr1 hr2
    simp only [Set.mem_Ioc, Set.mem_Ioi] at hr1 hr2
    linarith [hr1.2, hr2]
  rw [hsplit, MeasureTheory.lintegral_union (measurableSet_Ioc.union measurableSet_Ioi) hdisj1,
    MeasureTheory.lintegral_union measurableSet_Ioi hdisj2]
  have hp1 :
      ∫⁻ r in Set.Ioc 0 (Real.sqrt c), ENNReal.ofReal (r * g r) =
        ENNReal.ofReal
          (c * (1 - c) ^ k * (π ^ k / (k : ℕ)!) / (2 * ((k : ℝ) + 1))) := by
    have hcongr : ∀ r ∈ Set.Ioc 0 (Real.sqrt c),
        ENNReal.ofReal (r * g r) =
          ENNReal.ofReal (r * (((1 - c) / c) ^ k * r ^ (2 * k) * (π ^ k / (k : ℕ)!))) := by
      intro r hr
      have hr0 : r ≠ 0 := hr.1.ne'
      simp [g, hr0, hr.2]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
    exact lintegral_radial_part1 hc0 hc1
  have hp2 :
      ∫⁻ r in Set.Ioc (Real.sqrt c) 1, ENNReal.ofReal (r * g r) =
        ENNReal.ofReal
          ((1 - c) ^ (k + 1) * (π ^ k / (k : ℕ)!) / (2 * ((k : ℝ) + 1))) := by
    have hcongr : ∀ r ∈ Set.Ioc (Real.sqrt c) 1,
        ENNReal.ofReal (r * g r) =
          ENNReal.ofReal (r * ((1 - r ^ 2) ^ k * (π ^ k / (k : ℕ)!))) := by
      intro r hr
      have hr0 : r ≠ 0 := (hsqrt_pos.trans hr.1).ne'
      have hnle : ¬ r ≤ Real.sqrt c := not_le.mpr hr.1
      by_cases hr1 : r < 1
      · simp [g, hr0, hnle, hr1]
      · have hr_eq : r = 1 := le_antisymm hr.2 (le_of_not_gt hr1)
        subst hr_eq
        have hk0 : k ≠ 0 := by omega
        simp [g, hnle, hk0]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
    exact lintegral_radial_part2 hk hc0 hc1
  have hp3 : ∫⁻ r in Set.Ioi 1, ENNReal.ofReal (r * g r) = 0 := by
    have hcongr : ∀ r ∈ Set.Ioi (1 : ℝ), ENNReal.ofReal (r * g r) = 0 := by
      intro r hr
      have hr0 : r ≠ 0 := (one_pos.trans hr).ne'
      have hnle : ¬ r ≤ Real.sqrt c := not_le.mpr (hsqrt_lt.trans hr)
      have hnlt : ¬ r < 1 := not_lt.mpr hr.le
      simp [g, hr0, hnle, hnlt]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_zero]
  rw [hp1, hp2, hp3, add_zero]
  have hc_sub_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc1.le
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hfact : (((k + 1 : ℕ)! : ℝ)) = ((k : ℝ) + 1) * ((k : ℕ)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfact_ne : ((k : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [hfact, pow_succ π k, pow_succ (1 - c) k]
  field_simp [hfact_ne, hk_ne]
  ring

/-! ### 4. Main Theorem (`\label{LEVENSTEINBOUND}`, Theorem 3.4(iv)) -/

private theorem exponential_frame_bound_complex {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (τ : Fin n → EuclideanSpace ℂ (Fin d)) (hτ : ∀ j, ‖τ j‖ = 1) :
    exponentialLowerBound d n ≤
      offDiagMax hn (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖) := by
  set μ : ℝ := offDiagMax hn (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖)
  have hμ_nn : 0 ≤ μ := by
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact (norm_nonneg _).trans (le_offDiagMax hn (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖) hne)
  by_cases hμ1 : 1 ≤ μ
  · rw [exponentialLowerBound_def]
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) :=
      Real.rpow_nonneg (Nat.cast_nonneg n) _
    linarith
  · have hμ_lt : μ < 1 := lt_of_not_ge hμ1
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    set c : ℝ := (1 + μ) / 2
    have hc0 : 0 < c := by dsimp [c]; linarith
    have hc1 : c < 1 := by dsimp [c]; linarith
    have hc_eq : 2 * c - 1 = μ := by dsimp [c]; ring
    let C : Fin n → Set (EuclideanSpace ℂ (Fin (k + 1))) := fun j ↦ coneSet c (τ j)
    have hC_meas : ∀ j : Fin n, MeasurableSet (C j) := fun j ↦
      (isOpen_coneSet c (τ j)).measurableSet
    have hC_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (C j₁) (C j₂)) := by
      intro j₁ j₂ hne
      exact disjoint_coneSet hc0 hc_eq (hτ j₁) (hτ j₂)
        (le_offDiagMax hn (fun a b ↦ ‖inner ℂ (τ a) (τ b)‖) hne)
    have hC_sub : (⋃ j : Fin n, C j) ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 :=
      Set.iUnion_subset fun j ↦ coneSet_subset_ball c (τ j)
    have hsum_eq : (∑ j : Fin n, volume (C j)) = volume (⋃ j : Fin n, C j) := by
      rw [measure_iUnion hC_disj hC_meas, tsum_fintype]
    have hpack :
        (∑ j : Fin n, volume (C j)) ≤
          volume (Metric.ball (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) := by
      rw [hsum_eq]
      exact measure_mono hC_sub
    have hvol_C : ∀ j : Fin n,
        volume (C j) =
          ENNReal.ofReal ((1 - c) ^ k * (π ^ (k + 1) / ((k + 1 : ℕ)! : ℝ))) := fun j ↦
      volume_coneSet hk hc0 hc1 (τ j) (hτ j)
    have : Nontrivial (EuclideanSpace ℂ (Fin (k + 1))) := ⟨⟨τ ⟨0, by omega⟩, 0, by
      intro h0
      have hn1 := hτ ⟨0, by omega⟩
      rw [h0, norm_zero] at hn1
      exact zero_ne_one hn1⟩⟩
    have hfin_d : Module.finrank ℝ (EuclideanSpace ℂ (Fin (k + 1))) = 2 * (k + 1) :=
      finrank_real_euclideanSpace_complex (k + 1)
    have hvol_ball :
        volume (Metric.ball (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) =
          ENNReal.ofReal (π ^ (k + 1) / ((k + 1 : ℕ)! : ℝ)) := by
      rw [InnerProductSpace.volume_ball_of_dim_even hfin_d]
      simp
    simp_rw [hvol_C] at hpack
    rw [hvol_ball, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpack
    have hpack_real :
        (n : ℝ) * ((1 - c) ^ k * (π ^ (k + 1) / ((k + 1 : ℕ)! : ℝ))) ≤
          π ^ (k + 1) / ((k + 1 : ℕ)! : ℝ) := by
      have h1 :
          (n : ℝ≥0∞) * ENNReal.ofReal ((1 - c) ^ k * (π ^ (k + 1) / ((k + 1 : ℕ)! : ℝ))) =
            ENNReal.ofReal ((n : ℝ) * ((1 - c) ^ k * (π ^ (k + 1) / ((k + 1 : ℕ)! : ℝ)))) := by
        rw [← ENNReal.ofReal_natCast n, ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      rw [h1] at hpack
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpack
    have hB_pos : 0 < π ^ (k + 1) / ((k + 1 : ℕ)! : ℝ) := by positivity
    have hn_mul : (n : ℝ) * (1 - c) ^ k ≤ 1 :=
      le_of_mul_le_mul_right (by simpa [mul_assoc] using hpack_real) hB_pos
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hpow_le : (1 - c) ^ k ≤ (n : ℝ)⁻¹ := by
      calc
        (1 - c) ^ k = (n : ℝ)⁻¹ * ((n : ℝ) * (1 - c) ^ k) := by field_simp [hn_pos.ne']
        _ ≤ (n : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hn_mul (inv_nonneg.mpr hn_pos.le)
        _ = (n : ℝ)⁻¹ := mul_one _
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hrpow_le :
        (((1 - c) ^ k : ℝ)) ^ ((k : ℝ)⁻¹) ≤ (((n : ℝ)⁻¹ : ℝ)) ^ ((k : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hpow_le (inv_nonneg.mpr hk_pos.le)
    have hlhs : (((1 - c) ^ k : ℝ)) ^ ((k : ℝ)⁻¹) = 1 - c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1c_pos.le, mul_inv_cancel₀ hk_pos.ne',
        Real.rpow_one]
    have hrhs :
        (((n : ℝ)⁻¹ : ℝ)) ^ ((k : ℝ)⁻¹) =
          (n : ℝ) ^ (-(1 : ℝ) / (((k + 1 : ℕ) : ℝ) - 1)) := by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      have hkd : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by
        push_cast
        ring
      rw [hkd, div_eq_mul_inv]
    have h1c_eq : 1 - c = (1 - μ) / 2 := by
      dsimp [c]
      ring
    have hfin : (1 - μ) / 2 ≤ (n : ℝ) ^ (-(1 : ℝ) / (((k + 1 : ℕ) : ℝ) - 1)) := by
      linarith [hrpow_le]
    rw [exponentialLowerBound_def]
    linarith

/-- **Classical Exponential Frame Lower Bound (Theorem 3.4(iv), `\label{LEVENSTEINBOUND}`,
`WELCH.tex:271-275`)**: for $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, $d \ge 2$, and any
collection of $n \ge 2$ unit vectors $\tau_1, \dots, \tau_n \in \mathbb{K}^d$,
$$
  \max_{1 \le j, k \le n,\ j \neq k} |\langle \tau_j, \tau_k \rangle|
  \ge 1 - 2 n^{-\frac{1}{d - 1}}.
$$ -/
theorem exponential_frame_bound {K : Type*} [RCLike K] {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (τ : Fin n → EuclideanSpace K (Fin d)) (hτ : ∀ j, ‖τ j‖ = 1) :
    exponentialLowerBound d n ≤
      offDiagMax hn (fun j k ↦ ‖inner K (τ j) (τ k)‖) := by
  let τ' : Fin n → EuclideanSpace ℂ (Fin d) := fun j ↦ mapToComplex (τ j)
  have hτ' : ∀ j, ‖τ' j‖ = 1 := fun j ↦ by simp [τ', norm_mapToComplex, hτ j]
  have hmain := exponential_frame_bound_complex hd hn τ' hτ'
  refine hmain.trans_eq ?_
  congr 1
  ext j k
  exact norm_inner_mapToComplex (τ j) (τ k)

end ExponentialFrameBound

end Papers.arxiv_2210_07062
