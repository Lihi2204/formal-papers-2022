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

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Classical Frame Lower Bounds (`arXiv:2210.07062v1`)

This module formalizes parts (ii)–(iii) of Theorem 3.4 (`\label{LEVENSTEINBOUND}`,
`WELCH.tex:256-276`) and the weighted second-order Welch inequality in K. Mahesh Krishna,
*"Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture"* (`arXiv:2210.07062v1`),
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), over any
`K` with `[RCLike K]`:

1. **Orthoplex / Rankin bound (Theorem 3.4(ii))**:
   `Papers.arxiv_2210_07062.orthoplex_frame_bound`, via Rankin's strict obtuse vector bound and
   traceless Hermitian/symmetric rank-one matrices.
2. **Weighted second-order Welch bound and Levenstein bound (Theorem 3.4(iii))**:
   `Papers.arxiv_2210_07062.weighted_second_welch` and
   `Papers.arxiv_2210_07062.levenstein_frame_bound`, via positive semidefiniteness of the
   harmonic quadratic and quartic kernels `Q_1` and `Q_2`.

## Main declarations

- `Papers.arxiv_2210_07062.orthoplex_frame_bound`
- `Papers.arxiv_2210_07062.weighted_second_welch`
- `Papers.arxiv_2210_07062.levenstein_frame_bound`

## Source correspondence

- Theorem 3.4(ii) (`\label{LEVENSTEINBOUND}`, `WELCH.tex:263-266`):
  `Papers.arxiv_2210_07062.orthoplex_frame_bound`.
- Theorem 3.4(iii) (`\label{LEVENSTEINBOUND}`, `WELCH.tex:267-270`):
  `Papers.arxiv_2210_07062.levenstein_frame_bound`.
-/

public section

namespace Papers.arxiv_2210_07062

/-! ### 1. Reduction of `[RCLike K]` to `ℝ` and `ℂ` -/

section RCLikeReduction

private lemma finrank_eq_one_of_I_eq_zero {K : Type*} [RCLike K]
    (hI : (RCLike.I : K) = 0) : Module.finrank ℝ K = 1 :=
  (RCLike.realLinearIsometryEquiv hI).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)

private lemma gerzonBound_of_I_eq_zero {K : Type*} [RCLike K]
    (hI : (RCLike.I : K) = 0) (m : ℕ) :
    gerzonBound K m = m * (m + 1) / 2 := by
  rw [gerzonBound_def, finrank_eq_one_of_I_eq_zero hI]
  rfl

private noncomputable def toRealVec {K : Type*} [RCLike K] {d : ℕ}
    (x : EuclideanSpace K (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a ↦ RCLike.re (x a))

private lemma toRealVec_norm {K : Type*} [RCLike K] {d : ℕ}
    (hI : (RCLike.I : K) = 0) (x : EuclideanSpace K (Fin d)) :
    ‖toRealVec x‖ = ‖x‖ := by
  let e := RCLike.realLinearIsometryEquiv hI
  have hsq : ‖toRealVec x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ‖e (x a)‖ ^ 2 = ‖x a‖ ^ 2
    rw [e.norm_map]
  nlinarith [norm_nonneg (toRealVec x), norm_nonneg x]

private lemma toRealVec_norm_inner {K : Type*} [RCLike K] {d : ℕ}
    (hI : (RCLike.I : K) = 0) (x y : EuclideanSpace K (Fin d)) :
    ‖inner ℝ (toRealVec x) (toRealVec y)‖ = ‖inner K x y‖ := by
  let eL := RCLike.realLinearIsometryEquiv hI
  let eR := RCLike.realRingEquiv hI
  have hinner : eL (inner K x y) = inner ℝ (toRealVec x) (toRealVec y) := by
    change eR (inner K x y) = inner ℝ (toRealVec x) (toRealVec y)
    rw [PiLp.inner_apply, PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.inner_apply, map_mul]
    simp only [starRingEnd_apply]
    have hconj : star (x a) = x a := by
      rw [RCLike.star_def, RCLike.conj_eq_iff_im.mpr (RCLike.im_eq_zero hI (x a))]
    rw [hconj]
    simp [toRealVec, eR]
  rw [← hinner, eL.norm_map]

private noncomputable def toComplexEquiv {K : Type*} [RCLike K]
    (hI : RCLike.im (RCLike.I : K) = 1) : K ≃ₗ[ℝ] ℂ where
  toFun := RCLike.map K ℂ
  invFun z := (z.re : K) + (z.im : K) * RCLike.I
  left_inv x := by
    simp only [RCLike.map_apply]
    have hre : (RCLike.re x + RCLike.im x * Complex.I).re = RCLike.re x := by simp
    have him : (RCLike.re x + RCLike.im x * Complex.I).im = RCLike.im x := by simp
    change (((RCLike.re x + RCLike.im x * Complex.I).re : ℝ) : K) +
        (((RCLike.re x + RCLike.im x * Complex.I).im : ℝ) : K) * RCLike.I = x
    rw [hre, him]
    exact RCLike.re_add_im x
  right_inv z := by
    apply Complex.ext
    · simp [RCLike.I_re]
    · simp [hI]
  map_add' x y := (RCLike.map K ℂ).map_add x y
  map_smul' r x := (RCLike.map K ℂ).map_smul r x

private lemma finrank_eq_two_of_im_I_eq_one {K : Type*} [RCLike K]
    (hI : RCLike.im (RCLike.I : K) = 1) : Module.finrank ℝ K = 2 :=
  (toComplexEquiv hI).finrank_eq.trans Complex.finrank_real_complex

private lemma gerzonBound_of_im_I_eq_one {K : Type*} [RCLike K]
    (hI : RCLike.im (RCLike.I : K) = 1) (m : ℕ) :
    gerzonBound K m = m ^ 2 := by
  rw [gerzonBound_def, finrank_eq_two_of_im_I_eq_one hI]
  rfl

private lemma rclikeMap_norm {K : Type*} [RCLike K] (z : K) :
    ‖RCLike.map K ℂ z‖ = ‖z‖ := by
  have hsq : ‖RCLike.map K ℂ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, RCLike.norm_sq_eq_def]
    simp
  nlinarith [norm_nonneg (RCLike.map K ℂ z), norm_nonneg z]

private lemma rclikeMap_mul {K : Type*} [RCLike K] (z w : K) :
    RCLike.map K ℂ (z * w) = RCLike.map K ℂ z * RCLike.map K ℂ w := by
  apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]

private lemma rclikeMap_star {K : Type*} [RCLike K] (z : K) :
    RCLike.map K ℂ (star z) = star (RCLike.map K ℂ z) := by
  apply Complex.ext <;> simp [RCLike.conj_re, RCLike.conj_im]

private noncomputable def toComplexVec {K : Type*} [RCLike K] {d : ℕ}
    (x : EuclideanSpace K (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun a ↦ RCLike.map K ℂ (x a))

private lemma toComplexVec_norm {K : Type*} [RCLike K] {d : ℕ}
    (x : EuclideanSpace K (Fin d)) :
    ‖toComplexVec x‖ = ‖x‖ := by
  have hsq : ‖toComplexVec x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ‖RCLike.map K ℂ (x a)‖ ^ 2 = ‖x a‖ ^ 2
    rw [rclikeMap_norm]
  nlinarith [norm_nonneg (toComplexVec x), norm_nonneg x]

private lemma toComplexVec_norm_inner {K : Type*} [RCLike K] {d : ℕ}
    (x y : EuclideanSpace K (Fin d)) :
    ‖inner ℂ (toComplexVec x) (toComplexVec y)‖ = ‖inner K x y‖ := by
  have hinner : RCLike.map K ℂ (inner K x y) = inner ℂ (toComplexVec x) (toComplexVec y) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.inner_apply, rclikeMap_mul, ← RCLike.star_def,
      rclikeMap_star, RCLike.star_def]
    rfl
  rw [← hinner, rclikeMap_norm]

end RCLikeReduction

/-! ### 2. Rankin's Strict Obtuse Bound and the Orthoplex Bound -/

section OrthoplexBound

private lemma rankin_strict_obtuse_card_le :
    ∀ k : ℕ, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = k →
      ∀ {n : ℕ} (u : Fin n → E), (∀ i, u i ≠ 0) →
      (∀ i j, i ≠ j → inner ℝ (u i) (u j) < 0) → n ≤ k + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro E _ _ _ hk n u hu hneg
    rcases le_or_gt n 1 with hn1 | hn1
    · omega
    · have hu0 : u ⟨0, by omega⟩ ≠ 0 := hu ⟨0, by omega⟩
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq] at hk
        have : Subsingleton E := Module.finrank_zero_iff.mp hk
        exact hu0 (Subsingleton.elim _ _)
      rcases Nat.eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn2
      · omega
      · let i0 : Fin n := ⟨0, by omega⟩
        let S : Submodule ℝ E := Submodule.span ℝ {u i0}
        have hS_dim : Module.finrank ℝ S = 1 := finrank_span_singleton hu0
        have hS_orth_dim : Module.finrank ℝ Sᗮ = k - 1 := by
          have hadd := S.finrank_add_finrank_orthogonal
          omega
        have hu0_sq_pos : 0 < inner ℝ (u i0) (u i0) := by
          rw [real_inner_self_eq_norm_sq]
          exact sq_pos_of_pos (norm_pos_iff.mpr hu0)
        let c : Fin n → ℝ := fun i ↦ inner ℝ (u i) (u i0) / inner ℝ (u i0) (u i0)
        let w : Fin n → E := fun i ↦ u i - c i • u i0
        have hw_mem : ∀ i : Fin n, w i ∈ Sᗮ := fun i ↦ by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          change inner ℝ (u i0) (u i - c i • u i0) = 0
          rw [inner_sub_right, inner_smul_right, real_inner_comm (u i) (u i0)]
          dsimp [c]
          rw [div_mul_cancel₀ _ hu0_sq_pos.ne', sub_self]
        let v : Fin (n - 1) → Sᗮ := fun j ↦ ⟨w ⟨j.1 + 1, by omega⟩, hw_mem _⟩
        have hv_ne : ∀ j : Fin (n - 1), v j ≠ 0 := by
          intro j hv0
          have hw0 : w ⟨j.1 + 1, by omega⟩ = 0 := congrArg Subtype.val hv0
          have hu_eq : u ⟨j.1 + 1, by omega⟩ = c ⟨j.1 + 1, by omega⟩ • u i0 :=
            sub_eq_zero.mp hw0
          have hji0 : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i0 := by
            simp [i0, Fin.ext_iff]
          have hc_neg : c ⟨j.1 + 1, by omega⟩ < 0 :=
            div_neg_of_neg_of_pos (hneg _ _ hji0) hu0_sq_pos
          let mIdx : Fin n := if j.1 = 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩
          have hm0 : mIdx ≠ i0 := by
            dsimp [mIdx, i0]
            split_ifs <;> simp [Fin.ext_iff]
          have hmj : mIdx ≠ ⟨j.1 + 1, by omega⟩ := by
            dsimp [mIdx]
            split_ifs with hj0 <;> simp [Fin.ext_iff] <;> omega
          have hprod_pos : 0 < inner ℝ (u ⟨j.1 + 1, by omega⟩) (u mIdx) := by
            rw [hu_eq, inner_smul_left, starRingEnd_apply, star_trivial]
            exact mul_pos_of_neg_of_neg hc_neg (hneg i0 mIdx hm0.symm)
          exact (hneg _ _ hmj.symm).not_ge hprod_pos.le
        have hv_neg : ∀ a b : Fin (n - 1), a ≠ b → inner ℝ (v a) (v b) < 0 := by
          intro a b hab
          let ia : Fin n := ⟨a.1 + 1, by omega⟩
          let ib : Fin n := ⟨b.1 + 1, by omega⟩
          have hai0 : ia ≠ i0 := by simp [ia, i0, Fin.ext_iff]
          have hbi0 : ib ≠ i0 := by simp [ib, i0, Fin.ext_iff]
          have haib : ia ≠ ib := by
            intro h
            apply hab
            have hval : a.1 + 1 = b.1 + 1 := congrArg Fin.val h
            exact Fin.ext (by omega)
          have hinner_v : inner ℝ (v a) (v b) =
              inner ℝ (u ia) (u ib) -
                inner ℝ (u ia) (u i0) * inner ℝ (u ib) (u i0) / inner ℝ (u i0) (u i0) := by
            change inner ℝ (w ia) (w ib) = _
            dsimp [w]
            rw [inner_sub_left, inner_sub_right, inner_sub_right,
              inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
              starRingEnd_apply, star_trivial, real_inner_comm (u i0) (u ib)]
            dsimp [c]
            field_simp [hu0_sq_pos.ne']
            ring
          rw [hinner_v]
          have h1 : inner ℝ (u ia) (u ib) < 0 := hneg ia ib haib
          have h2 : 0 < inner ℝ (u ia) (u i0) * inner ℝ (u ib) (u i0) / inner ℝ (u i0) (u i0) :=
            div_pos (mul_pos_of_neg_of_neg (hneg ia i0 hai0) (hneg ib i0 hbi0)) hu0_sq_pos
          linarith
        have hle := ih (k - 1) (by omega) hS_orth_dim v hv_ne hv_neg
        omega

private lemma sum_prod_split_diag_lt {α : Type*} [AddCommMonoid α] (d : ℕ)
    (f : Fin d → Fin d → α) (hf : ∀ a b, f a b = f b a) :
    (∑ a : Fin d, ∑ b : Fin d, f a b) =
      (∑ a : Fin d, f a a) +
        ∑ p : {p : Fin d × Fin d // p.1 < p.2}, (f p.1.1 p.1.2 + f p.1.1 p.1.2) := by
  classical
  have hpt : ∀ p : Fin d × Fin d, f p.1 p.2 =
      (if p.1 = p.2 then f p.1 p.2 else 0) +
        ((if p.1 < p.2 then f p.1 p.2 else 0) + (if p.2 < p.1 then f p.1 p.2 else 0)) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h <;>
      simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]
  rw [← Fintype.sum_prod_type', Finset.sum_congr rfl fun p _ ↦ hpt p]
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ p : Fin d × Fin d, if p.1 = p.2 then f p.1 p.2 else 0) = ∑ a, f a a := by
    simp [Fintype.sum_prod_type]
  have h2 : (∑ p : Fin d × Fin d, if p.1 < p.2 then f p.1 p.2 else 0) =
      ∑ p : {p : Fin d × Fin d // p.1 < p.2}, f p.1.1 p.1.2 := by
    rw [← Finset.sum_filter, ← Finset.sum_coe_sort]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
  have h3 : (∑ p : Fin d × Fin d, if p.2 < p.1 then f p.1 p.2 else 0) =
      ∑ p : {p : Fin d × Fin d // p.1 < p.2}, f p.1.1 p.1.2 := by
    rw [← h2]
    refine Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun p ↦ ?_
    dsimp; rw [hf p.1 p.2]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]

private lemma card_lt_pairs (d : ℕ) :
    2 * Fintype.card {p : Fin d × Fin d // p.1 < p.2} + d = d * d := by
  have h := sum_prod_split_diag_lt d (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  omega

private lemma card_lt_pairs_real (d : ℕ) :
    d + Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d * (d + 1) / 2 := by
  have h := card_lt_pairs d
  have hmul : 2 * (d + Fintype.card {p : Fin d × Fin d // p.1 < p.2}) = d * (d + 1) := by nlinarith
  omega

private lemma card_lt_pairs_complex (d : ℕ) :
    d + 2 * Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d ^ 2 := by
  have h := card_lt_pairs d
  nlinarith

private noncomputable def tracelessMapReal (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d ⊕ {p : Fin d × Fin d // p.1 < p.2}) :=
  WithLp.toLp 2 <| Sum.elim (fun a ↦ x a ^ 2 - (1 : ℝ) / d)
    (fun p ↦ Real.sqrt 2 * (x p.1.1 * x p.1.2))

private lemma sum_sub_inv_inner {d : ℕ} (hd : 1 ≤ d) {f g : Fin d → ℝ}
    (hf : ∑ a, f a = 1) (hg : ∑ a, g a = 1) :
    (∑ a : Fin d, (g a - 1 / (d : ℝ)) * (f a - 1 / (d : ℝ))) = (∑ a, f a * g a) - 1 / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  simp_rw [show ∀ a, (g a - 1 / (d : ℝ)) * (f a - 1 / (d : ℝ)) =
    f a * g a - (1 / (d : ℝ)) * f a - (1 / (d : ℝ)) * g a + (1 / (d : ℝ)) ^ 2 from fun _ ↦ by ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hf, hg,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd0]; ring

private lemma inner_tracelessMapReal {d : ℕ} (hd : 1 ≤ d)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    inner ℝ (tracelessMapReal d x) (tracelessMapReal d y) =
      ‖inner ℝ x y‖ ^ 2 - 1 / (d : ℝ) := by
  have hxsq : ∑ a : Fin d, x a ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, hx] using (EuclideanSpace.norm_sq_eq x).symm
  have hysq : ∑ a : Fin d, y a ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, hy] using (EuclideanSpace.norm_sq_eq y).symm
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [tracelessMapReal, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr,
    RCLike.inner_apply, starRingEnd_apply, star_trivial]
  have hdiag := sum_sub_inv_inner hd hxsq hysq
  have hoff :
      (∑ p : {p : Fin d × Fin d // p.1 < p.2},
          Real.sqrt 2 * (y p.1.1 * y p.1.2) * (Real.sqrt 2 * (x p.1.1 * x p.1.2))) =
        ∑ p : {p : Fin d × Fin d // p.1 < p.2},
          (x p.1.1 * y p.1.1 * (x p.1.2 * y p.1.2) +
            x p.1.1 * y p.1.1 * (x p.1.2 * y p.1.2)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      Real.sqrt 2 * (y p.1.1 * y p.1.2) * (Real.sqrt 2 * (x p.1.1 * x p.1.2)) =
          (Real.sqrt 2 * Real.sqrt 2) * (x p.1.1 * y p.1.1 * (x p.1.2 * y p.1.2)) := by ring
      _ = _ := by rw [h2]; ring
  have hsq : ‖inner ℝ x y‖ ^ 2 =
      (∑ a : Fin d, x a ^ 2 * y a ^ 2) +
        ∑ p : {p : Fin d × Fin d // p.1 < p.2},
          (x p.1.1 * y p.1.1 * (x p.1.2 * y p.1.2) +
            x p.1.1 * y p.1.1 * (x p.1.2 * y p.1.2)) := by
    rw [Real.norm_eq_abs, sq_abs, PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [sum_prod_split_diag_lt d (fun a b : Fin d ↦ (y a * x a) * (y b * x b)) (fun _ _ ↦ by ring)]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiag, hoff, hsq]; ring

private noncomputable def tracelessMapComplex (d : ℕ) (x : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℝ (Fin d ⊕ ({p : Fin d × Fin d // p.1 < p.2} × Fin 2)) :=
  WithLp.toLp 2 <| Sum.elim (fun a ↦ ‖x a‖ ^ 2 - (1 : ℝ) / d)
    (fun q ↦ if q.2 = 0 then Real.sqrt 2 * (x q.1.1.1 * star (x q.1.1.2)).re
      else Real.sqrt 2 * (x q.1.1.1 * star (x q.1.1.2)).im)

private lemma inner_tracelessMapComplex {d : ℕ} (hd : 1 ≤ d)
    {x y : EuclideanSpace ℂ (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    inner ℝ (tracelessMapComplex d x) (tracelessMapComplex d y) =
      ‖inner ℂ x y‖ ^ 2 - 1 / (d : ℝ) := by
  have hxsq : ∑ a : Fin d, ‖x a‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, hx] using (EuclideanSpace.norm_sq_eq x).symm
  have hysq : ∑ a : Fin d, ‖y a‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, hy] using (EuclideanSpace.norm_sq_eq y).symm
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [tracelessMapComplex, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, Fin.sum_univ_two, Fin.isValue,
    ↓reduceIte, one_ne_zero]
  have hdiag := sum_sub_inv_inner hd hxsq hysq
  have hoff_term : ∀ a b : Fin d,
      Real.sqrt 2 * (y a * star (y b)).re * (Real.sqrt 2 * (x a * star (x b)).re) +
        Real.sqrt 2 * (y a * star (y b)).im * (Real.sqrt 2 * (x a * star (x b)).im) =
          ((star (x a) * y a) * star (star (x b) * y b)).re +
            ((star (x a) * y a) * star (star (x b) * y b)).re := fun a b ↦ by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hre : ((star (x a) * y a) * star (star (x b) * y b)).re =
        (y a * star (y b)).re * (x a * star (x b)).re +
          (y a * star (y b)).im * (x a * star (x b)).im := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    calc
      _ = (Real.sqrt 2 * Real.sqrt 2) * ((y a * star (y b)).re * (x a * star (x b)).re +
            (y a * star (y b)).im * (x a * star (x b)).im) := by ring
      _ = _ := by rw [h2, hre]; ring
  have hsq : ‖inner ℂ x y‖ ^ 2 =
      (∑ a : Fin d, ‖x a‖ ^ 2 * ‖y a‖ ^ 2) +
        ∑ p : {p : Fin d × Fin d // p.1 < p.2},
          (((star (x p.1.1) * y p.1.1) * star (star (x p.1.2) * y p.1.2)).re +
            ((star (x p.1.1) * y p.1.1) * star (star (x p.1.2) * y p.1.2)).re) := by
    have hre_norm : ‖inner ℂ x y‖ ^ 2 = (inner ℂ x y * star (inner ℂ x y)).re := by
      rw [← Complex.ofReal_re (‖inner ℂ x y‖ ^ 2), Complex.star_def, Complex.mul_conj,
        Complex.sq_norm]
    rw [hre_norm, PiLp.inner_apply]
    simp only [RCLike.inner_apply, ← Complex.star_def, mul_comm (y _), star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum]
    have hsym : ∀ a b : Fin d,
        ((star (x a) * y a) * star (star (x b) * y b)).re =
          ((star (x b) * y b) * star (star (x a) * y a)).re := fun a b ↦ by
      have hconj := Complex.conj_re ((star (x a) * y a) * star (star (x b) * y b))
      rw [← Complex.star_def, star_mul', star_star, mul_comm] at hconj
      exact hconj.symm
    rw [sum_prod_split_diag_lt d
      (fun a b : Fin d ↦ ((star (x a) * y a) * star (star (x b) * y b)).re) hsym]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hc : (star (x a) * y a) * star (star (x a) * y a) =
        ((‖x a‖ ^ 2 * ‖y a‖ ^ 2 : ℝ) : ℂ) := by
      have hx_c : star (x a) * x a = ((‖x a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
      have hy_c : y a * star (y a) = ((‖y a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
      calc _ = (star (x a) * x a) * (y a * star (y a)) := by rw [star_mul', star_star]; ring
        _ = _ := by rw [hx_c, hy_c, Complex.ofReal_mul]
    rw [hc, Complex.ofReal_re]
  have hoff_sum :
      (∑ p : {p : Fin d × Fin d // p.1 < p.2},
          (Real.sqrt 2 * (y p.1.1 * star (y p.1.2)).re *
              (Real.sqrt 2 * (x p.1.1 * star (x p.1.2)).re) +
            Real.sqrt 2 * (y p.1.1 * star (y p.1.2)).im *
              (Real.sqrt 2 * (x p.1.1 * star (x p.1.2)).im))) =
        ∑ p : {p : Fin d × Fin d // p.1 < p.2},
          (((star (x p.1.1) * y p.1.1) * star (star (x p.1.2) * y p.1.2)).re +
            ((star (x p.1.1) * y p.1.1) * star (star (x p.1.2) * y p.1.2)).re) :=
    Finset.sum_congr rfl fun p _ ↦ hoff_term p.1.1 p.1.2
  rw [hdiag, hoff_sum, hsq]; ring

private lemma norm_inner_dim_one {K : Type*} [RCLike K] {n : ℕ} (hn : 2 ≤ n)
    (τ : Fin n → EuclideanSpace K (Fin 1)) (hτ : ∀ j, ‖τ j‖ = 1) :
    1 ≤ offDiagMax hn (fun j k ↦ ‖inner K (τ j) (τ k)‖) := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hnorm : ∀ j, ‖τ j 0‖ = 1 := fun j ↦ by
    have hsq := EuclideanSpace.norm_sq_eq (τ j)
    rw [hτ j, one_pow, Fin.sum_univ_one] at hsq
    nlinarith [norm_nonneg (τ j 0)]
  have hinner : ‖inner K (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩)‖ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, norm_mul,
      starRingEnd_apply, norm_star, hnorm, hnorm, mul_one]
  simpa [hinner] using le_offDiagMax hn (fun j k ↦ ‖inner K (τ j) (τ k)‖) h01

private lemma orthoplex_core {d n z : ℕ} {β : Type*} [Fintype β]
    (hd2 : 2 ≤ d) (hcard : d + Fintype.card β = z) (hz : 1 ≤ z) (hn : z < n)
    {f : Fin n → Fin n → ℝ} (hf_nn : ∀ j k, 0 ≤ f j k) (hf_diag : ∀ j, f j j = 1)
    (φ : Fin n → EuclideanSpace ℝ (Fin d ⊕ β))
    (hφ_tr : ∀ j, ∑ a : Fin d, φ j (Sum.inl a) = 0)
    (hφ_inner : ∀ j k, inner ℝ (φ j) (φ k) = f j k ^ 2 - 1 / (d : ℝ)) :
    1 / Real.sqrt (d : ℝ) ≤ offDiagMax (by omega : 2 ≤ n) f := by
  classical
  have hn2 : 2 ≤ n := by omega
  by_contra hlt
  push Not at hlt
  set M := offDiagMax hn2 f
  have hM_nonneg : 0 ≤ M :=
    (hf_nn ⟨0, by omega⟩ ⟨1, by omega⟩).trans
      (le_offDiagMax hn2 f (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff]))
  have hd_pos : (0 : ℝ) < d := by positivity
  have hM_sq_lt : M ^ 2 < 1 / (d : ℝ) := by
    have hsq : M ^ 2 < (1 / Real.sqrt (d : ℝ)) ^ 2 := by nlinarith
    rwa [div_pow, one_pow, Real.sq_sqrt hd_pos.le] at hsq
  let tr : EuclideanSpace ℝ (Fin d ⊕ β) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ a : Fin d, v (Sum.inl a)
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [Finset.mul_sum] }
  have hker_dim : Module.finrank ℝ (LinearMap.ker tr) = z - 1 := by
    have hsurj : LinearMap.range tr = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨r • WithLp.toLp 2
          (fun i : Fin d ⊕ β ↦ if i = Sum.inl ⟨0, by omega⟩ then (1 : ℝ) else 0), ?_⟩
      change ∑ a : Fin d, (r * if Sum.inl a = Sum.inl (⟨0, by omega⟩ : Fin d)
        then (1 : ℝ) else 0) = r
      simp
    have hrr := LinearMap.finrank_range_add_finrank_ker tr
    rw [hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace,
      Fintype.card_sum, Fintype.card_fin, hcard] at hrr
    omega
  let u : Fin n → LinearMap.ker tr := fun j ↦ ⟨φ j, LinearMap.mem_ker.mpr (hφ_tr j)⟩
  have hu_ne : ∀ j : Fin n, u j ≠ 0 := fun j hj0 ↦ by
    have h0 : inner ℝ (u j) (u j) = 0 := by rw [hj0, inner_zero_left]
    have h1 : inner ℝ (u j) (u j) = 1 - 1 / (d : ℝ) := by
      change inner ℝ (φ j) (φ j) = _
      rw [hφ_inner j j, hf_diag j, one_pow]
    have h2_le : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have : (0 : ℝ) < 1 - 1 / (d : ℝ) := by rw [sub_pos, div_lt_one hd_pos]; linarith
    linarith
  have hu_neg : ∀ j k : Fin n, j ≠ k → inner ℝ (u j) (u k) < 0 := fun j k hjk ↦ by
    change inner ℝ (φ j) (φ k) < 0
    rw [hφ_inner j k]
    have hle : f j k ≤ M := le_offDiagMax hn2 f hjk
    have hsq : f j k ^ 2 ≤ M ^ 2 := by nlinarith [hf_nn j k]
    linarith
  have hcard_le := rankin_strict_obtuse_card_le (z - 1) hker_dim u hu_ne hu_neg
  omega

/-- **Orthoplex / Rankin frame lower bound**:
for $n > \mathcal{Z}(d, \mathbb{K})$, any family of $n$ unit vectors in $\mathbb{K}^d$ satisfies
$\max_{j \neq k} |\langle \tau_j, \tau_k \rangle| \ge 1 / \sqrt{d}$. -/
theorem orthoplex_frame_bound {K : Type*} [RCLike K] {d n : ℕ}
    (hn : gerzonBound K d < n)
    (τ : Fin n → EuclideanSpace K (Fin d)) (hτ : ∀ j, ‖τ j‖ = 1) :
    1 / Real.sqrt (d : ℝ) ≤
      offDiagMax (by
        have hd : 1 ≤ d := by
          by_contra hd0
          have hde : d = 0 := by omega
          subst hde
          have hn0 : 0 < n := (Nat.zero_le _).trans_lt hn
          have hsub : τ ⟨0, hn0⟩ = 0 := Subsingleton.elim _ _
          have h0 := hτ ⟨0, hn0⟩
          rw [hsub, norm_zero] at h0
          exact zero_ne_one h0
        have := one_le_gerzonBound K hd
        omega : 2 ≤ n)
        (fun j k ↦ ‖inner K (τ j) (τ k)‖) := by
  have hd : 1 ≤ d := by
    by_contra hd0
    have hde : d = 0 := by omega
    subst hde
    have hn0 : 0 < n := (Nat.zero_le _).trans_lt hn
    have hsub : τ ⟨0, hn0⟩ = 0 := Subsingleton.elim _ _
    have h0 := hτ ⟨0, hn0⟩
    rw [hsub, norm_zero] at h0
    exact zero_ne_one h0
  have hn2 : 2 ≤ n := by have := one_le_gerzonBound K hd; omega
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · simpa using norm_inner_dim_one hn2 τ hτ
  · have hf_diag : ∀ j : Fin n, ‖inner K (τ j) (τ j)‖ = 1 := fun j ↦ by
      rw [inner_self_eq_norm_sq_to_K, hτ j]; simp
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with hI | hI
    · have hgb : gerzonBound K d = d * (d + 1) / 2 := gerzonBound_of_I_eq_zero hI d
      refine orthoplex_core hd2 (card_lt_pairs_real d |>.trans hgb.symm)
        (one_le_gerzonBound K hd) hn (fun _ _ ↦ norm_nonneg _) hf_diag
        (fun j ↦ tracelessMapReal d (toRealVec (τ j))) ?_ ?_
      · intro j
        have hxsq : ∑ a : Fin d, (toRealVec (τ j)) a ^ 2 = 1 := by
          simpa [EuclideanSpace.norm_sq_eq, toRealVec_norm hI, hτ j] using
            (EuclideanSpace.norm_sq_eq (toRealVec (τ j))).symm
        change ∑ a : Fin d, ((toRealVec (τ j)) a ^ 2 - (1 : ℝ) / d) = 0
        rw [Finset.sum_sub_distrib, hxsq]
        simp [mul_inv_cancel₀ (by positivity : (d : ℝ) ≠ 0)]
      · intro j k
        rw [inner_tracelessMapReal hd (by rw [toRealVec_norm hI, hτ j])
          (by rw [toRealVec_norm hI, hτ k]), toRealVec_norm_inner hI]
    · have hgb : gerzonBound K d = d ^ 2 := gerzonBound_of_im_I_eq_one hI d
      refine orthoplex_core hd2
        ((by rw [Fintype.card_prod, Fintype.card_fin, mul_comm _ 2, card_lt_pairs_complex] :
          d + Fintype.card ({p : Fin d × Fin d // p.1 < p.2} × Fin 2) = d ^ 2).trans hgb.symm)
        (one_le_gerzonBound K hd) hn (fun _ _ ↦ norm_nonneg _) hf_diag
        (fun j ↦ tracelessMapComplex d (toComplexVec (τ j))) ?_ ?_
      · intro j
        have hxsq : ∑ a : Fin d, ‖(toComplexVec (τ j)) a‖ ^ 2 = 1 := by
          simpa [EuclideanSpace.norm_sq_eq, toComplexVec_norm, hτ j] using
            (EuclideanSpace.norm_sq_eq (toComplexVec (τ j))).symm
        change ∑ a : Fin d, (‖(toComplexVec (τ j)) a‖ ^ 2 - (1 : ℝ) / d) = 0
        rw [Finset.sum_sub_distrib, hxsq]
        simp [mul_inv_cancel₀ (by positivity : (d : ℝ) ≠ 0)]
      · intro j k
        rw [inner_tracelessMapComplex hd (by rw [toComplexVec_norm, hτ j])
          (by rw [toComplexVec_norm, hτ k]), toComplexVec_norm_inner]

end OrthoplexBound

/-! ### 3. Weighted Harmonic Kernels $Q_1, Q_2$ and the Levenstein Bound -/

section LevensteinBound

private lemma q1_nonneg_real {d m : ℕ} (hd : 1 ≤ d)
    {x : Fin m → EuclideanSpace ℝ (Fin d)} (hx : ∀ j, ‖x j‖ = 1) (α : Fin m → ℝ) :
    0 ≤ ∑ j : Fin m, ∑ k : Fin m, α j * α k * (‖inner ℝ (x j) (x k)‖ ^ 2 - 1 / (d : ℝ)) := by
  have hnonneg : 0 ≤ ‖∑ j : Fin m, α j • tracelessMapReal d (x j)‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, sum_inner] at hnonneg
  simp only [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial] at hnonneg
  refine hnonneg.trans_eq (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [inner_tracelessMapReal hd (hx j) (hx k)]
  ring

private lemma q1_nonneg_complex {d m : ℕ} (hd : 1 ≤ d)
    {x : Fin m → EuclideanSpace ℂ (Fin d)} (hx : ∀ j, ‖x j‖ = 1) (α : Fin m → ℝ) :
    0 ≤ ∑ j : Fin m, ∑ k : Fin m, α j * α k * (‖inner ℂ (x j) (x k)‖ ^ 2 - 1 / (d : ℝ)) := by
  have hnonneg : 0 ≤ ‖∑ j : Fin m, α j • tracelessMapComplex d (x j)‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, sum_inner] at hnonneg
  simp only [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial] at hnonneg
  refine hnonneg.trans_eq (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [inner_tracelessMapComplex hd (hx j) (hx k)]
  ring

private def kd {d : ℕ} {β : Type*} [Zero β] [One β] (a b : Fin d) : β :=
  if a = b then 1 else 0

private lemma kd_symm {d : ℕ} {β : Type*} [Zero β] [One β] (a b : Fin d) :
    (kd a b : β) = kd b a := by
  simp only [kd, eq_comm]

private lemma sum_kd_r {d : ℕ} {β : Type*} [Semiring β] (a : Fin d) (f : Fin d → β) :
    (∑ b : Fin d, (kd a b : β) * f b) = f a := by
  simp [kd, ite_mul]

private lemma sum4_reord {d : ℕ} {β : Type*} [AddCommMonoid β]
    (σ : Fin d × Fin d × Fin d × Fin d → Fin d × Fin d × Fin d × Fin d)
    (hσ : ∀ p, σ (σ p) = p) (f : Fin d → Fin d → Fin d → Fin d → β) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        f (σ (a, b, c, e)).1 (σ (a, b, c, e)).2.1
          (σ (a, b, c, e)).2.2.1 (σ (a, b, c, e)).2.2.2) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, f a b c e := by
  let e : (Fin d × Fin d × Fin d × Fin d) ≃ (Fin d × Fin d × Fin d × Fin d) :=
    { toFun := σ, invFun := σ, left_inv := hσ, right_inv := hσ }
  simp only [← Fintype.sum_prod_type']
  exact Equiv.sum_comp e (fun p ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)

private lemma sum_kd_l {d : ℕ} {β : Type*} [Semiring β] (b : Fin d) (f : Fin d → β) :
    (∑ a : Fin d, (kd a b : β) * f a) = f b := by
  simp [kd, ite_mul]

private lemma sum4_factor {d : ℕ} {β : Type*} [CommSemiring β] (f₁ f₂ f₃ f₄ : Fin d → β) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, f₁ a * f₂ b * f₃ c * f₄ e) =
      (∑ a : Fin d, f₁ a) * (∑ b : Fin d, f₂ b) * (∑ c : Fin d, f₃ c) * (∑ e : Fin d, f₄ e) := by
  have h3 : ∀ a b : Fin d, (∑ c : Fin d, ∑ e : Fin d, f₁ a * f₂ b * f₃ c * f₄ e) =
      (f₁ a * f₂ b) * ((∑ c : Fin d, f₃ c) * ∑ e : Fin d, f₄ e) := fun a b ↦ by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← mul_assoc]
  simp_rw [h3, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul]; ring

private lemma sum4_kd_factor {d : ℕ} {β : Type*} [CommSemiring β] (p q r s : Fin d → β) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        kd a b * (p a * q b * r c * s e)) =
      (∑ a : Fin d, p a * q a) * (∑ c : Fin d, r c) * (∑ e : Fin d, s e) := by
  have h1 : ∀ a b : Fin d, (∑ c : Fin d, ∑ e : Fin d, kd a b * (p a * q b * r c * s e)) =
      kd a b * (p a * q b * ((∑ c : Fin d, r c) * ∑ e : Fin d, s e)) := fun a b ↦ by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
  simp_rw [h1, sum_kd_r, ← Finset.sum_mul]; ring

private lemma sum4_kd2_factor {d : ℕ} {β : Type*} [CommSemiring β] (p q r s : Fin d → β) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        kd a b * kd c e * (p a * q b * r c * s e)) =
      (∑ a : Fin d, p a * q a) * (∑ c : Fin d, r c * s c) := by
  have hce : ∀ a b : Fin d, (∑ c : Fin d, ∑ e : Fin d,
      kd a b * kd c e * (p a * q b * r c * s e)) =
        kd a b * (p a * q b) * ∑ c : Fin d, r c * s c := fun a b ↦ by
    have he : ∀ c : Fin d, (∑ e : Fin d, kd a b * kd c e * (p a * q b * r c * s e)) =
        kd a b * (p a * q b) * (r c * s c) := fun c ↦ by
      calc ∑ e : Fin d, kd a b * kd c e * (p a * q b * r c * s e) =
            ∑ e : Fin d, kd c e * (kd a b * (p a * q b) * (r c * s e)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [sum_kd_r]
    simp_rw [he, ← Finset.mul_sum]
  simp_rw [hce, ← Finset.sum_mul, sum_kd_r]

private lemma sum4_contract_zero {d : ℕ} {β : Type*} [CommSemiring β]
    (w : Fin d → Fin d → β) (g : Fin d → Fin d → Fin d → Fin d → β)
    (hg : ∀ c e : Fin d, (∑ a : Fin d, g a a c e) = 0) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, kd a b * w c e * g a b c e) = 0 := by
  have hin : ∀ a : Fin d, (∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      kd a b * w c e * g a b c e) = ∑ c : Fin d, ∑ e : Fin d, w c e * g a a c e := fun a ↦ by
    have hb : ∀ b : Fin d, (∑ c : Fin d, ∑ e : Fin d, kd a b * w c e * g a b c e) =
        kd a b * ∑ c : Fin d, ∑ e : Fin d, w c e * g a b c e := fun b ↦ by
      simp only [mul_assoc, ← Finset.mul_sum]
    simp_rw [hb, sum_kd_r]
  simp_rw [hin]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ by rw [← Finset.mul_sum, hg c e, mul_zero]

private lemma sum4_congr {d : ℕ} {β : Type*} [AddCommMonoid β]
    {f g : Fin d → Fin d → Fin d → Fin d → β} (h : ∀ a b c e, f a b c e = g a b c e) :
    (∑ a, ∑ b, ∑ c, ∑ e, f a b c e) = ∑ a, ∑ b, ∑ c, ∑ e, g a b c e :=
  Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ h a b c e

private lemma sum4_mul_const {d : ℕ} {β : Type*} [CommSemiring β] (k : β)
    (u f : Fin d → Fin d → Fin d → Fin d → β) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, u a b c e * (k * f a b c e)) =
      k * ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, u a b c e * f a b c e := by
  calc _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, k * (u a b c e * f a b c e) :=
        sum4_congr fun _ _ _ _ ↦ by ring
    _ = k * _ := by simp only [← Finset.mul_sum]

private lemma sum4_harm_expand {d : ℕ} {β : Type*} [CommRing β]
    (t1 p1 d1 t2 p2 d2 : Fin d → Fin d → Fin d → Fin d → β) (c₁ c₂ : β)
    (hp1 : (∑ a, ∑ b, ∑ c, ∑ e,
      p1 a b c e * (t2 a b c e - c₁ * p2 a b c e + c₂ * d2 a b c e)) = 0)
    (hd1 : (∑ a, ∑ b, ∑ c, ∑ e,
      d1 a b c e * (t2 a b c e - c₁ * p2 a b c e + c₂ * d2 a b c e)) = 0) :
    (∑ a, ∑ b, ∑ c, ∑ e, (t1 a b c e - c₁ * p1 a b c e + c₂ * d1 a b c e) *
      (t2 a b c e - c₁ * p2 a b c e + c₂ * d2 a b c e)) =
    (∑ a, ∑ b, ∑ c, ∑ e, t1 a b c e * t2 a b c e) -
      c₁ * (∑ a, ∑ b, ∑ c, ∑ e, t1 a b c e * p2 a b c e) +
      c₂ * (∑ a, ∑ b, ∑ c, ∑ e, t1 a b c e * d2 a b c e) := by
  let R := fun a b c e ↦ t2 a b c e - c₁ * p2 a b c e + c₂ * d2 a b c e
  have h1 : (∑ a, ∑ b, ∑ c, ∑ e, (t1 a b c e - c₁ * p1 a b c e + c₂ * d1 a b c e) * R a b c e) =
      (∑ a, ∑ b, ∑ c, ∑ e, t1 a b c e * R a b c e) -
        c₁ * (∑ a, ∑ b, ∑ c, ∑ e, p1 a b c e * R a b c e) +
        c₂ * (∑ a, ∑ b, ∑ c, ∑ e, d1 a b c e * R a b c e) := by
    simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ e, t1 a b c e * R a b c e) =
      (∑ a, ∑ b, ∑ c, ∑ e, t1 a b c e * t2 a b c e) -
        c₁ * (∑ a, ∑ b, ∑ c, ∑ e, t1 a b c e * p2 a b c e) +
        c₂ * (∑ a, ∑ b, ∑ c, ∑ e, t1 a b c e * d2 a b c e) := by
    simp only [R, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum4_mul_const]
  dsimp only [R] at h1
  rw [h1, hp1, hd1, mul_zero, mul_zero, sub_zero, add_zero, h2]

private lemma sum4_sum2_comm {d m : ℕ} {β : Type*} [AddCommMonoid β]
    (f : Fin d → Fin d → Fin d → Fin d → Fin m → Fin m → β) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, ∑ j : Fin m, ∑ k : Fin m,
        f a b c e j k) =
      ∑ j : Fin m, ∑ k : Fin m, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        f a b c e j k := by
  have comm1 : ∀ g : Fin d → Fin d → Fin d → Fin d → Fin m → β,
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, ∑ j : Fin m, g a b c e j) =
        ∑ j : Fin m, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, g a b c e j := by
    intro g
    have h1 : ∀ a b c : Fin d, (∑ e : Fin d, ∑ j : Fin m, g a b c e j) =
        ∑ j : Fin m, ∑ e : Fin d, g a b c e j := fun _ _ _ ↦ Finset.sum_comm
    have h2 : ∀ a b : Fin d, (∑ c : Fin d, ∑ j : Fin m, ∑ e : Fin d, g a b c e j) =
        ∑ j : Fin m, ∑ c : Fin d, ∑ e : Fin d, g a b c e j := fun _ _ ↦ Finset.sum_comm
    have h3 : ∀ a : Fin d, (∑ b : Fin d, ∑ j : Fin m, ∑ c : Fin d, ∑ e : Fin d, g a b c e j) =
        ∑ j : Fin m, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, g a b c e j := fun _ ↦ Finset.sum_comm
    simp_rw [h1, h2, h3]
    exact Finset.sum_comm
  rw [comm1 (fun a b c e j ↦ ∑ k : Fin m, f a b c e j k)]
  refine Finset.sum_congr rfl fun j _ ↦ comm1 (fun a b c e k ↦ f a b c e j k)

private def pair4Real {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a b c e : Fin d) : ℝ :=
  kd a b * (x c * x e) + kd a c * (x b * x e) + kd a e * (x b * x c) +
    kd b c * (x a * x e) + kd b e * (x a * x c) + kd c e * (x a * x b)

private def diag4Real {d : ℕ} (a b c e : Fin d) : ℝ :=
  kd a b * kd c e + kd a c * kd b e + kd a e * kd b c

private noncomputable def harm4Real (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (a b c e : Fin d) : ℝ :=
  x a * x b * x c * x e - (1 / ((d : ℝ) + 4)) * pair4Real x a b c e +
    (1 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) * diag4Real a b c e

private lemma harm4Real_swap_bc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a b c e : Fin d) :
    harm4Real d x a c b e = harm4Real d x a b c e := by
  simp only [harm4Real, pair4Real, diag4Real, kd_symm b c]; ring

private lemma harm4Real_swap_be {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a b c e : Fin d) :
    harm4Real d x a e c b = harm4Real d x a b c e := by
  simp only [harm4Real, pair4Real, diag4Real, kd_symm b e, kd_symm c e, kd_symm b c]; ring

private lemma harm4Real_swap_ac {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a b c e : Fin d) :
    harm4Real d x c b a e = harm4Real d x a b c e := by
  simp only [harm4Real, pair4Real, diag4Real, kd_symm a c, kd_symm b c, kd_symm a b]; ring

private lemma harm4Real_swap_ae {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a b c e : Fin d) :
    harm4Real d x e b c a = harm4Real d x a b c e := by
  simp only [harm4Real, pair4Real, diag4Real, kd_symm a e, kd_symm b e, kd_symm c e,
    kd_symm a b, kd_symm a c]; ring

private lemma harm4Real_swap_ab_ce {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a b c e : Fin d) :
    harm4Real d x c e a b = harm4Real d x a b c e := by
  simp only [harm4Real, pair4Real, diag4Real, kd_symm a c, kd_symm a e, kd_symm b c,
    kd_symm b e]; ring

private lemma harm4Real_trace_eq_zero {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : ∑ a : Fin d, y a ^ 2 = 1) (c e : Fin d) :
    (∑ a : Fin d, harm4Real d y a a c e) = 0 := by
  have h1 : (∑ a : Fin d, y a * y a * y c * y e) = y c * y e := by
    calc ∑ a : Fin d, y a * y a * y c * y e = ∑ a : Fin d, y a ^ 2 * (y c * y e) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = y c * y e := by rw [← Finset.sum_mul, hy, one_mul]
  have h2 : (∑ a : Fin d, pair4Real y a a c e) = ((d : ℝ) + 4) * (y c * y e) + kd c e := by
    have hpt : ∀ a : Fin d, pair4Real y a a c e =
        y c * y e + (kd a c * (2 * (y a * y e))) + (kd a e * (2 * (y a * y c))) +
          y a ^ 2 * kd c e := fun a ↦ by simp only [pair4Real, kd, ↓reduceIte, one_mul]; ring
    simp_rw [hpt, Finset.sum_add_distrib, sum_kd_l, ← Finset.sum_mul, hy]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
    ring
  have h3 : (∑ a : Fin d, diag4Real a a c e) = ((d : ℝ) + 2) * kd c e := by
    have hpt : ∀ a : Fin d, diag4Real a a c e = kd c e + kd a c * kd a e + kd a e * kd a c :=
      fun a ↦ by simp only [diag4Real, kd, ↓reduceIte, one_mul]
    simp_rw [hpt, Finset.sum_add_distrib, sum_kd_l]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [kd_symm e c]; ring
  simp only [harm4Real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h1, h2, h3]
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  field_simp [hd2, hd4]; ring

private lemma sum_pair4Real_mul {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (g : Fin d → Fin d → Fin d → Fin d → ℝ)
    (hbc : ∀ a b c e, g a c b e = g a b c e) (hbe : ∀ a b c e, g a e c b = g a b c e)
    (hac : ∀ a b c e, g c b a e = g a b c e) (hae : ∀ a b c e, g e b c a = g a b c e)
    (hce : ∀ a b c e, g c e a b = g a b c e) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, pair4Real x a b c e * g a b c e) =
      6 * ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        kd a b * (x c * x e) * g a b c e := by
  let T := fun a b c e ↦ kd a b * (x c * x e) * g a b c e
  have rbc := sum4_reord (fun p : Fin d × Fin d × Fin d × Fin d ↦ (p.1, p.2.2.1, p.2.1, p.2.2.2))
    (fun ⟨_, _, _, _⟩ ↦ rfl) T
  have rbe := sum4_reord (fun p : Fin d × Fin d × Fin d × Fin d ↦ (p.1, p.2.2.2, p.2.2.1, p.2.1))
    (fun ⟨_, _, _, _⟩ ↦ rfl) T
  have rac := sum4_reord (fun p : Fin d × Fin d × Fin d × Fin d ↦ (p.2.2.1, p.2.1, p.1, p.2.2.2))
    (fun ⟨_, _, _, _⟩ ↦ rfl) T
  have rae := sum4_reord (fun p : Fin d × Fin d × Fin d × Fin d ↦ (p.2.2.2, p.2.1, p.2.2.1, p.1))
    (fun ⟨_, _, _, _⟩ ↦ rfl) T
  have rce := sum4_reord (fun p : Fin d × Fin d × Fin d × Fin d ↦ (p.2.2.1, p.2.2.2, p.1, p.2.1))
    (fun ⟨_, _, _, _⟩ ↦ rfl) T
  dsimp only [T] at rbc rbe rac rae rce
  simp_rw [hbc] at rbc; simp_rw [hce] at rce
  have t3 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      kd a e * (x b * x c) * g a b c e) = ∑ a, ∑ b, ∑ c, ∑ e, T a b c e :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [← hbe, mul_comm (x _) (x _)]).trans rbe
  have t4 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      kd b c * (x a * x e) * g a b c e) = ∑ a, ∑ b, ∑ c, ∑ e, T a b c e :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [← hac, kd_symm]).trans rac
  have t5 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      kd b e * (x a * x c) * g a b c e) = ∑ a, ∑ b, ∑ c, ∑ e, T a b c e :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [← hae, kd_symm, mul_comm (x _) (x _)]).trans rae
  simp_rw [pair4Real, add_mul, Finset.sum_add_distrib, rbc, t3, t4, t5, rce]
  dsimp only [T]; ring

private lemma sum_diag4Real_mul {d : ℕ} (g : Fin d → Fin d → Fin d → Fin d → ℝ)
    (hbc : ∀ a b c e, g a c b e = g a b c e) (hbe : ∀ a b c e, g a e c b = g a b c e) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, diag4Real a b c e * g a b c e) =
      3 * ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, kd a b * kd c e * g a b c e := by
  let T := fun a b c e ↦ kd a b * kd c e * g a b c e
  have rbc := sum4_reord (fun p : Fin d × Fin d × Fin d × Fin d ↦ (p.1, p.2.2.1, p.2.1, p.2.2.2))
    (fun ⟨_, _, _, _⟩ ↦ rfl) T
  have rbe := sum4_reord (fun p : Fin d × Fin d × Fin d × Fin d ↦ (p.1, p.2.2.2, p.2.2.1, p.2.1))
    (fun ⟨_, _, _, _⟩ ↦ rfl) T
  dsimp only [T] at rbc rbe
  simp_rw [hbc] at rbc; simp_rw [hbe, kd_symm] at rbe
  simp_rw [diag4Real, add_mul, Finset.sum_add_distrib, rbc, rbe]; ring

private lemma sum_harm4Real {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        harm4Real d x a b c e * harm4Real d y a b c e) =
      ‖inner ℝ x y‖ ^ 4 - 6 / ((d : ℝ) + 4) * ‖inner ℝ x y‖ ^ 2 +
        3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)) := by
  have hxsq : ∑ a : Fin d, x a ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, hx] using (EuclideanSpace.norm_sq_eq x).symm
  have hysq : ∑ a : Fin d, y a ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, hy] using (EuclideanSpace.norm_sq_eq y).symm
  set s := ∑ a : Fin d, x a * y a
  have hs_sq : ‖inner ℝ x y‖ ^ 2 = s ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hPair : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      pair4Real x a b c e * harm4Real d y a b c e) = 0 := by
    rw [sum_pair4Real_mul x _ (harm4Real_swap_bc y) (harm4Real_swap_be y)
      (harm4Real_swap_ac y) (harm4Real_swap_ae y) (harm4Real_swap_ab_ce y),
      sum4_contract_zero (fun c e ↦ x c * x e) _ (harm4Real_trace_eq_zero hysq), mul_zero]
  have hDiag : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      diag4Real a b c e * harm4Real d y a b c e) = 0 := by
    rw [sum_diag4Real_mul _ (harm4Real_swap_bc y) (harm4Real_swap_be y),
      sum4_contract_zero kd _ (harm4Real_trace_eq_zero hysq), mul_zero]
  have hTT : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (x a * x b * x c * x e) * (y a * y b * y c * y e)) = s ^ 4 := by
    calc _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          (x a * y a) * (x b * y b) * (x c * y c) * (x e * y e) := sum4_congr fun _ _ _ _ ↦ by ring
      _ = s ^ 4 := by rw [sum4_factor]; change s * s * s * s = s ^ 4; ring
  have hTP : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (x a * x b * x c * x e) * pair4Real y a b c e) = 6 * s ^ 2 := by
    have h := sum_pair4Real_mul y (fun a b c e ↦ x a * x b * x c * x e)
      (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
      (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    have hp : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        kd a b * (y c * y e) * (x a * x b * x c * x e)) = s ^ 2 := by
      have heq := sum4_congr (d := d) fun a b c e ↦ show
          kd a b * (y c * y e) * (x a * x b * x c * x e) =
            kd a b * (x a * x b * (x c * y c) * (x e * y e)) by ring
      rw [heq, sum4_kd_factor, show (∑ a : Fin d, x a * x a) = 1 from by simp_rw [← sq, hxsq]]
      change 1 * s * s = s ^ 2; ring
    rw [hp] at h; simpa only [mul_comm (x _ * x _ * x _ * x _)] using h
  have hTD : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (x a * x b * x c * x e) * diag4Real a b c e) = 3 := by
    have h := sum_diag4Real_mul (fun a b c e ↦ x a * x b * x c * x e)
      (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    have hp : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        kd a b * kd c e * (x a * x b * x c * x e)) = 1 := by
      rw [sum4_kd2_factor x x x x, show (∑ a : Fin d, x a * x a) = 1 from by simp_rw [← sq, hxsq],
        mul_one]
    rw [hp, mul_one] at h; exact (sum4_congr fun _ _ _ _ ↦ mul_comm _ _).trans h
  simp only [harm4Real] at hPair hDiag ⊢
  rw [sum4_harm_expand _ _ _ _ _ _ _ _ hPair hDiag, hTT, hTP, hTD,
    show ‖inner ℝ x y‖ ^ 4 = (‖inner ℝ x y‖ ^ 2) ^ 2 by ring, hs_sq]; ring

private lemma q2_nonneg_real {d m : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j, ‖x j‖ = 1) (α : Fin m → ℝ) :
    0 ≤ ∑ j : Fin m, ∑ k : Fin m, α j * α k *
      (‖inner ℝ (x j) (x k)‖ ^ 4 - 6 / ((d : ℝ) + 4) * ‖inner ℝ (x j) (x k)‖ ^ 2 +
        3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) := by
  have hnonneg : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      (∑ j : Fin m, α j * harm4Real d (x j) a b c e) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ∀ a b c e : Fin d, (∑ j : Fin m, α j * harm4Real d (x j) a b c e) ^ 2 =
      ∑ j : Fin m, ∑ k : Fin m, α j * α k *
        (harm4Real d (x j) a b c e * harm4Real d (x k) a b c e) := fun a b c e ↦ by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hsq] at hnonneg
  rw [sum4_sum2_comm (fun a b c e j k ↦
    α j * α k * (harm4Real d (x j) a b c e * harm4Real d (x k) a b c e))] at hnonneg
  refine hnonneg.trans_eq (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [← Finset.mul_sum, sum_harm4Real (hx j) (hx k)]

private def pair4 {d : ℕ} (u v : Fin d → ℂ) (a b c e : Fin d) : ℂ :=
  kd a b * (u c * v e) + kd a e * (u c * v b) + kd c b * (u a * v e) + kd c e * (u a * v b)

private def diag4Complex {d : ℕ} (a b c e : Fin d) : ℂ :=
  kd a b * kd c e + kd a e * kd c b

private noncomputable def harm4Complex (d : ℕ) (x : EuclideanSpace ℂ (Fin d))
    (a b c e : Fin d) : ℂ :=
  x a * star (x b) * x c * star (x e) -
    ((1 / ((d : ℝ) + 2) : ℝ) : ℂ) * pair4 (fun i ↦ x i) (fun i ↦ star (x i)) a b c e +
    ((1 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) : ℝ) : ℂ) * diag4Complex a b c e

private lemma harm4Complex_swap_ac {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) (a b c e : Fin d) :
    harm4Complex d x c b a e = harm4Complex d x a b c e := by
  simp only [harm4Complex, pair4, diag4Complex, kd_symm]; ring

private lemma harm4Complex_swap_be {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) (a b c e : Fin d) :
    harm4Complex d x a e c b = harm4Complex d x a b c e := by
  simp only [harm4Complex, pair4, diag4Complex, kd_symm]; ring

private lemma harm4Complex_swap_ab_ce {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) (a b c e : Fin d) :
    harm4Complex d x c e a b = harm4Complex d x a b c e := by
  simp only [harm4Complex, pair4, diag4Complex, kd_symm]; ring

private lemma sum_complex_norm_sq_eq {d : ℕ} {y : EuclideanSpace ℂ (Fin d)}
    (hy : ‖y‖ = 1) : (∑ a : Fin d, y a * star (y a)) = 1 := by
  have hysq : ∑ a : Fin d, ‖y a‖ ^ 2 = 1 := by
    simpa [EuclideanSpace.norm_sq_eq, hy] using (EuclideanSpace.norm_sq_eq y).symm
  have hc : ∀ a : Fin d, y a * star (y a) = ((‖y a‖ ^ 2 : ℝ) : ℂ) := fun a ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  simp_rw [hc, ← Complex.ofReal_sum, hysq, Complex.ofReal_one]

private lemma harm4Complex_trace_eq_zero {d : ℕ} {y : EuclideanSpace ℂ (Fin d)}
    (hy : ‖y‖ = 1) (c e : Fin d) :
    (∑ a : Fin d, harm4Complex d y a a c e) = 0 := by
  have hysum := sum_complex_norm_sq_eq hy
  have h1 : (∑ a : Fin d, y a * star (y a) * y c * star (y e)) = y c * star (y e) := by
    calc _ = (∑ a : Fin d, y a * star (y a)) * (y c * star (y e)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = y c * star (y e) := by rw [hysum, one_mul]
  have h2 : (∑ a : Fin d, pair4 (fun i ↦ y i) (fun i ↦ star (y i)) a a c e) =
      ((d : ℂ) + 2) * (y c * star (y e)) + kd c e := by
    have hpt : ∀ a : Fin d, pair4 (fun i ↦ y i) (fun i ↦ star (y i)) a a c e =
        y c * star (y e) + (kd a e * (y c * star (y a))) +
          (kd c a * (y a * star (y e))) + (y a * star (y a)) * kd c e := fun a ↦ by
      simp only [pair4, kd, ↓reduceIte, one_mul]; ring
    simp_rw [hpt, Finset.sum_add_distrib, sum_kd_l, sum_kd_r, ← Finset.sum_mul, hysum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]; ring
  have h3 : (∑ a : Fin d, diag4Complex a a c e) = ((d : ℂ) + 1) * kd c e := by
    have hpt : ∀ a : Fin d, diag4Complex a a c e = kd c e + kd a e * kd c a := fun a ↦ by
      simp only [diag4Complex, kd, ↓reduceIte, one_mul]
    simp_rw [hpt, Finset.sum_add_distrib, sum_kd_l]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp only [harm4Complex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h1, h2, h3]
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (d : ℝ) + 1 ≠ 0)
  have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by positivity : (d : ℝ) + 2 ≠ 0)
  push_cast; field_simp [hd1, hd2]; ring

private lemma sum_pair4_mul {d : ℕ} (u v : Fin d → ℂ)
    (g : Fin d → Fin d → Fin d → Fin d → ℂ)
    (hac : ∀ a b c e, g c b a e = g a b c e) (hbe : ∀ a b c e, g a e c b = g a b c e)
    (hce : ∀ a b c e, g c e a b = g a b c e) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, pair4 u v a b c e * g a b c e) =
      4 * ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        kd a b * (u c * v e) * g a b c e := by
  let T := fun a b c e ↦ kd a b * (u c * v e) * g a b c e
  have rbe := sum4_reord (fun p : Fin d × Fin d × Fin d × Fin d ↦ (p.1, p.2.2.2, p.2.2.1, p.2.1))
    (fun ⟨_, _, _, _⟩ ↦ rfl) T
  have rac := sum4_reord (fun p : Fin d × Fin d × Fin d × Fin d ↦ (p.2.2.1, p.2.1, p.1, p.2.2.2))
    (fun ⟨_, _, _, _⟩ ↦ rfl) T
  have rce := sum4_reord (fun p : Fin d × Fin d × Fin d × Fin d ↦ (p.2.2.1, p.2.2.2, p.1, p.2.1))
    (fun ⟨_, _, _, _⟩ ↦ rfl) T
  dsimp only [T] at rbe rac rce
  simp_rw [hbe] at rbe; simp_rw [hac] at rac; simp_rw [hce] at rce
  simp_rw [pair4, add_mul, Finset.sum_add_distrib, rbe, rac, rce]; ring

private lemma sum_diag4Complex_mul {d : ℕ} (g : Fin d → Fin d → Fin d → Fin d → ℂ)
    (hbe : ∀ a b c e, g a e c b = g a b c e) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, diag4Complex a b c e * g a b c e) =
      2 * ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, kd a b * kd c e * g a b c e := by
  let T := fun a b c e ↦ kd a b * kd c e * g a b c e
  have rbe := sum4_reord (fun p : Fin d × Fin d × Fin d × Fin d ↦ (p.1, p.2.2.2, p.2.2.1, p.2.1))
    (fun ⟨_, _, _, _⟩ ↦ rfl) T
  dsimp only [T] at rbe
  simp_rw [hbe] at rbe
  simp_rw [diag4Complex, add_mul, Finset.sum_add_distrib, rbe]; ring

private lemma sum_harm4Complex {d : ℕ} {x y : EuclideanSpace ℂ (Fin d)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        star (harm4Complex d x a b c e) * harm4Complex d y a b c e) =
      ((‖inner ℂ x y‖ ^ 4 - 4 / ((d : ℝ) + 2) * ‖inner ℂ x y‖ ^ 2 +
        2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) : ℝ) : ℂ) := by
  have hxsum := sum_complex_norm_sq_eq hx
  let s : ℂ := inner ℂ x y
  have hs_def : s = ∑ a : Fin d, star (x a) * y a := by
    change inner ℂ x y = _
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
  have hs_conj : star s = ∑ a : Fin d, x a * star (y a) := by
    rw [hs_def, star_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [star_mul', star_star]
  have hs_sq : ((‖inner ℂ x y‖ ^ 2 : ℝ) : ℂ) = s * star s := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have hstar_pair : ∀ a b c e : Fin d,
      star (pair4 (fun i ↦ x i) (fun i ↦ star (x i)) a b c e) =
        pair4 (fun i ↦ star (x i)) (fun i ↦ x i) a b c e := fun a b c e ↦ by
    have hkd : ∀ u v : Fin d, star (kd u v : ℂ) = kd u v := fun u v ↦ by
      simp only [kd]; split_ifs <;> simp
    simp only [pair4, star_add, star_mul', hkd, star_star]
  have hstar_diag : ∀ a b c e : Fin d, star (diag4Complex a b c e) = diag4Complex a b c e :=
    fun a b c e ↦ by simp only [diag4Complex, kd]; split_ifs <;> simp
  have hPair : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      star (pair4 (fun i ↦ x i) (fun i ↦ star (x i)) a b c e) *
        harm4Complex d y a b c e) = 0 := by
    simp_rw [hstar_pair]
    rw [sum_pair4_mul _ _ _ (harm4Complex_swap_ac y) (harm4Complex_swap_be y)
      (harm4Complex_swap_ab_ce y),
      sum4_contract_zero (fun c e ↦ star (x c) * x e) _ (harm4Complex_trace_eq_zero hy), mul_zero]
  have hDiag : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      star (diag4Complex a b c e) * harm4Complex d y a b c e) = 0 := by
    simp_rw [hstar_diag]
    rw [sum_diag4Complex_mul _ (harm4Complex_swap_be y),
      sum4_contract_zero kd _ (harm4Complex_trace_eq_zero hy), mul_zero]
  have hTT : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      star (x a * star (x b) * x c * star (x e)) * (y a * star (y b) * y c * star (y e))) =
      (s * star s) ^ 2 := by
    calc _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          (star (x a) * y a) * (x b * star (y b)) * (star (x c) * y c) * (x e * star (y e)) :=
        sum4_congr fun _ _ _ _ ↦ by simp only [star_mul', star_star]; ring
      _ = (s * star s) ^ 2 := by rw [sum4_factor, ← hs_def, ← hs_conj]; ring
  have hTP : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      star (x a * star (x b) * x c * star (x e)) *
        pair4 (fun i ↦ y i) (fun i ↦ star (y i)) a b c e) = 4 * (s * star s) := by
    have h := sum_pair4_mul (fun i ↦ y i) (fun i ↦ star (y i))
      (fun a b c e ↦ star (x a * star (x b) * x c * star (x e)))
      (fun _ _ _ _ ↦ by simp only [star_mul', star_star]; ring)
      (fun _ _ _ _ ↦ by simp only [star_mul', star_star]; ring)
      (fun _ _ _ _ ↦ by simp only [star_mul', star_star]; ring)
    have hp : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        kd a b * (y c * star (y e)) * star (x a * star (x b) * x c * star (x e))) =
        s * star s := by
      have heq := sum4_congr (d := d) fun a b c e ↦ show
          kd a b * (y c * star (y e)) * star (x a * star (x b) * x c * star (x e)) =
            kd a b * (star (x a) * x b * (star (x c) * y c) * (x e * star (y e))) by
        simp only [star_mul', star_star]; ring
      rw [heq, sum4_kd_factor, show (∑ a : Fin d, star (x a) * x a) = 1 from by
        simp_rw [mul_comm (star (x _)), hxsum], ← hs_def, ← hs_conj, one_mul]
    rw [hp] at h; simpa only [mul_comm (star (x _ * star (x _) * x _ * star (x _)))] using h
  have hTD : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      star (x a * star (x b) * x c * star (x e)) * diag4Complex a b c e) = 2 := by
    have h := sum_diag4Complex_mul (fun a b c e ↦ star (x a * star (x b) * x c * star (x e)))
      (fun _ _ _ _ ↦ by simp only [star_mul', star_star]; ring)
    have hp : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        kd a b * kd c e * star (x a * star (x b) * x c * star (x e))) = 1 := by
      have heq := sum4_congr (d := d) fun a b c e ↦ show
          kd a b * kd c e * star (x a * star (x b) * x c * star (x e)) =
            kd a b * kd c e * (star (x a) * x b * star (x c) * x e) by
        simp only [star_mul', star_star]
      rw [heq, sum4_kd2_factor, show (∑ a : Fin d, star (x a) * x a) = 1 from by
        simp_rw [mul_comm (star (x _)), hxsum], mul_one]
    rw [hp, mul_one] at h; exact (sum4_congr fun _ _ _ _ ↦ mul_comm _ _).trans h
  have hstar_harm : ∀ a b c e : Fin d, star (harm4Complex d x a b c e) =
      star (x a * star (x b) * x c * star (x e)) -
        ((1 / ((d : ℝ) + 2) : ℝ) : ℂ) *
          star (pair4 (fun i ↦ x i) (fun i ↦ star (x i)) a b c e) +
        ((1 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) : ℝ) : ℂ) * star (diag4Complex a b c e) :=
    fun a b c e ↦ by
      simp only [harm4Complex, star_add, star_sub, Complex.star_def, map_mul, Complex.conj_ofReal]
  simp_rw [hstar_harm]
  dsimp only [harm4Complex] at hPair hDiag ⊢
  rw [sum4_harm_expand _ _ _ _ _ _ _ _ hPair hDiag, hTT, hTP, hTD,
    show ‖inner ℂ x y‖ ^ 4 = (‖inner ℂ x y‖ ^ 2) ^ 2 by ring, ← hs_sq]
  push_cast; ring

private lemma q2_nonneg_complex {d m : ℕ} {x : Fin m → EuclideanSpace ℂ (Fin d)}
    (hx : ∀ j, ‖x j‖ = 1) (α : Fin m → ℝ) :
    0 ≤ ∑ j : Fin m, ∑ k : Fin m, α j * α k *
      (‖inner ℂ (x j) (x k)‖ ^ 4 - 4 / ((d : ℝ) + 2) * ‖inner ℂ (x j) (x k)‖ ^ 2 +
        2 / (((d : ℝ) + 1) * ((d : ℝ) + 2))) := by
  have hnonneg : 0 ≤ (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      star (∑ j : Fin m, (α j : ℂ) * harm4Complex d (x j) a b c e) *
        (∑ j : Fin m, (α j : ℂ) * harm4Complex d (x j) a b c e)).re := by
    simp only [Complex.re_sum]
    refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hsq : ∀ a b c e : Fin d,
      star (∑ j : Fin m, (α j : ℂ) * harm4Complex d (x j) a b c e) *
        (∑ j : Fin m, (α j : ℂ) * harm4Complex d (x j) a b c e) =
      ∑ j : Fin m, ∑ k : Fin m, ((α j * α k : ℝ) : ℂ) *
        (star (harm4Complex d (x j) a b c e) * harm4Complex d (x k) a b c e) := fun a b c e ↦ by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  simp_rw [hsq] at hnonneg
  rw [sum4_sum2_comm (fun a b c e j k ↦ ((α j * α k : ℝ) : ℂ) *
    (star (harm4Complex d (x j) a b c e) * harm4Complex d (x k) a b c e))] at hnonneg
  refine hnonneg.trans_eq ?_
  rw [Complex.re_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
      simp only [← Finset.mul_sum, sum_harm4Complex (hx j) (hx k), ← Complex.ofReal_mul,
        Complex.ofReal_re]

private lemma harmonic_kernels_nonneg {K : Type*} [RCLike K] {d m : ℕ} (hd : 1 ≤ d)
    {x : Fin m → EuclideanSpace K (Fin d)} (hx : ∀ j, ‖x j‖ = 1) (α : Fin m → ℝ) :
    let r : ℝ := (Module.finrank ℝ K : ℝ) / 2
    let A : ℝ := if (RCLike.I : K) = 0 then 6 / ((d : ℝ) + 4) else 4 / ((d : ℝ) + 2)
    let B : ℝ := if (RCLike.I : K) = 0 then 3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))
      else 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2))
    (0 ≤ ∑ j, ∑ k, α j * α k * (‖inner K (x j) (x k)‖ ^ 2 - 1 / (d : ℝ))) ∧
    (0 ≤ ∑ j, ∑ k, α j * α k *
      (‖inner K (x j) (x k)‖ ^ 4 - A * ‖inner K (x j) (x k)‖ ^ 2 + B)) ∧
    ((r + 1) / (r * (d : ℝ) + 1) ≤ A) ∧
    (A - (d : ℝ) * B = (r + 1) / (r * (d : ℝ) + 1)) ∧ (0 ≤ A) := by
  intro r A B
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with hI | hI
  · have hr : r = 1 / 2 := by dsimp only [r]; rw [finrank_eq_one_of_I_eq_zero hI]; norm_num
    have hA : A = 6 / ((d : ℝ) + 4) := ite_eq_left_iff.mpr (fun h ↦ False.elim (h hI))
    have hB : B = 3 / (((d : ℝ) + 2) * ((d : ℝ) + 4)) :=
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hI))
    rw [hr, hA, hB]
    have hq1 := q1_nonneg_real hd (x := fun j ↦ toRealVec (x j))
      (fun j ↦ by rw [toRealVec_norm hI, hx j]) α
    have hq2 := q2_nonneg_real (x := fun j ↦ toRealVec (x j))
      (fun j ↦ by rw [toRealVec_norm hI, hx j]) α
    simp_rw [toRealVec_norm_inner hI] at hq1 hq2
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
    have hd12 : (1 / 2 : ℝ) * (d : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨hq1, hq2, ?_, ?_, by positivity⟩
    · have : 6 / ((d : ℝ) + 4) - ((1 / 2 : ℝ) + 1) / ((1 / 2 : ℝ) * (d : ℝ) + 1) =
          3 * d / (((d : ℝ) + 4) * ((d : ℝ) + 2)) := by field_simp [hd2, hd4, hd12]; ring
      linarith [show 0 ≤ 3 * (d : ℝ) / (((d : ℝ) + 4) * ((d : ℝ) + 2)) by positivity]
    · field_simp [hd2, hd4, hd12]; ring
  · have hne : (RCLike.I : K) ≠ 0 := fun h0 ↦ by
      rw [h0, RCLike.zero_im] at hI; exact zero_ne_one hI
    have hr : r = 1 := by dsimp only [r]; rw [finrank_eq_two_of_im_I_eq_one hI]; norm_num
    have hA : A = 4 / ((d : ℝ) + 2) := ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))
    have hB : B = 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) :=
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))
    rw [hr, hA, hB]
    have hq1 := q1_nonneg_complex hd (x := fun j ↦ toComplexVec (x j))
      (fun j ↦ by rw [toComplexVec_norm, hx j]) α
    have hq2 := q2_nonneg_complex (x := fun j ↦ toComplexVec (x j))
      (fun j ↦ by rw [toComplexVec_norm, hx j]) α
    simp_rw [toComplexVec_norm_inner] at hq1 hq2
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    refine ⟨hq1, hq2, ?_, ?_, by positivity⟩
    · have : 4 / ((d : ℝ) + 2) - ((1 : ℝ) + 1) / ((1 : ℝ) * (d : ℝ) + 1) =
          2 * d / (((d : ℝ) + 2) * ((d : ℝ) + 1)) := by field_simp [hd1, hd2]; ring
      linarith [show 0 ≤ 2 * (d : ℝ) / (((d : ℝ) + 2) * ((d : ℝ) + 1)) by positivity]
    · field_simp [hd1, hd2]; ring

/-- **Weighted second-order Welch bound**: for $1 \le d$, unit vectors
$x_1, \dots, x_m \in \mathbb{K}^d$, and real weights $\alpha_1, \dots, \alpha_m \in \mathbb{R}$,
with $r = \dim_{\mathbb{R}}(\mathbb{K})/2$,
$\frac{r+1}{d(rd+1)} \left(\sum_j \alpha_j\right)^2 \le
\sum_{j,k} \alpha_j \alpha_k |\langle x_j, x_k \rangle|^4$. -/
theorem weighted_second_welch {K : Type*} [RCLike K] {d m : ℕ} (hd : 1 ≤ d)
    {x : Fin m → EuclideanSpace K (Fin d)} (hx : ∀ j, ‖x j‖ = 1) (α : Fin m → ℝ) :
    let r : ℝ := (Module.finrank ℝ K : ℝ) / 2
    (r + 1) / ((d : ℝ) * (r * (d : ℝ) + 1)) * (∑ j : Fin m, α j) ^ 2 ≤
      ∑ j : Fin m, ∑ k : Fin m, α j * α k * ‖inner K (x j) (x k)‖ ^ 4 := by
  intro r
  rcases harmonic_kernels_nonneg hd hx α with ⟨hq1, hq2, _, hAB, hA0⟩
  set A : ℝ := if (RCLike.I : K) = 0 then 6 / ((d : ℝ) + 4) else 4 / ((d : ℝ) + 2)
  set B : ℝ := if (RCLike.I : K) = 0 then 3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))
    else 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2))
  have hcomb := add_nonneg (mul_nonneg hA0 hq1) hq2
  rw [Finset.mul_sum] at hcomb
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib] at hcomb
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hr0 : 0 < r := by
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with hI | hI
    · dsimp only [r]; rw [finrank_eq_one_of_I_eq_zero hI]; norm_num
    · dsimp only [r]; rw [finrank_eq_two_of_im_I_eq_one hI]; norm_num
  have hrd0 : r * (d : ℝ) + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hr0.le (Nat.cast_nonneg d)) one_pos).ne'
  have hB : A / (d : ℝ) - B = (r + 1) / ((d : ℝ) * (r * (d : ℝ) + 1)) := by
    dsimp only [r] at hAB ⊢
    field_simp [hd0, hrd0] at hAB ⊢; linarith
  have hid : ∀ j k : Fin m,
      A * (α j * α k * (‖inner K (x j) (x k)‖ ^ 2 - 1 / (d : ℝ))) +
        α j * α k * (‖inner K (x j) (x k)‖ ^ 4 - A * ‖inner K (x j) (x k)‖ ^ 2 + B) =
      α j * α k * ‖inner K (x j) (x k)‖ ^ 4 -
        (r + 1) / ((d : ℝ) * (r * (d : ℝ) + 1)) * (α j * α k) := fun j k ↦ by
    rw [← hB]; field_simp [hd0]; ring
  simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcomb
  simp only [← Finset.sum_mul, ← sq] at hcomb
  linarith

private lemma levenstein_core {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d < n)
    {m A B μ : ℝ} (hm : 0 < m) (hμ0 : 0 ≤ μ) (hA : (m + 1) / (m * (d : ℝ) + 1) ≤ A)
    (hAB : A - (d : ℝ) * B = (m + 1) / (m * (d : ℝ) + 1))
    {t : Fin n → Fin n → ℝ} (ht_diag : ∀ j, t j j = 1)
    (ht_off : ∀ j k, j ≠ k → 0 ≤ t j k ∧ t j k ≤ μ ^ 2)
    (hq1 : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, (t j k - 1 / (d : ℝ)))
    (hq2 : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, (t j k ^ 2 - A * t j k + B))
    (hlt : μ < levensteinLowerBound m d n) : False := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hdn_pos : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) < n := by exact_mod_cast hdn
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmd1_pos : (0 : ℝ) < m * (d : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hm.le (Nat.cast_nonneg d)) one_pos
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  set rad : ℝ := ((n : ℝ) * (m + 1) - d * (m * d + 1)) / (((n : ℝ) - d) * (m * d + 1))
  rw [levensteinLowerBound_def] at hlt
  have hsqrt_pos : 0 < Real.sqrt rad := lt_of_le_of_lt hμ0 hlt
  have hrad_pos : 0 < rad := by
    by_contra hnp; push Not at hnp
    rw [Real.sqrt_eq_zero_of_nonpos hnp] at hsqrt_pos
    exact lt_irrefl 0 hsqrt_pos
  have hM_lt : μ ^ 2 < rad := by
    rw [← Real.sq_sqrt hrad_pos.le]; exact sq_lt_sq' (by linarith) hlt
  set M := μ ^ 2
  have hrad_lt : rad < (m + 1) / (m * (d : ℝ) + 1) := by
    rw [← sub_pos]
    have : (m + 1) / (m * (d : ℝ) + 1) - rad =
        m * d * (d - 1) / (((n : ℝ) - d) * (m * d + 1)) := by
      dsimp only [rad]; field_simp [hdn_pos.ne', hmd1_pos.ne']; ring
    rw [this]; exact div_pos (mul_pos (mul_pos hm hd_pos) (by linarith)) (mul_pos hdn_pos hmd1_pos)
  have hMA : 0 ≤ A - M := by linarith
  have hupper : (∑ j : Fin n, ∑ k : Fin n, t j k * (t j k - M)) ≤ (n : ℝ) * (1 - M) := by
    calc _ ≤ ∑ _j : Fin n, (1 - M) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ht_diag j, one_mul]
          have hrest : (∑ k ∈ Finset.univ.erase j, t j k * (t j k - M)) ≤ 0 :=
            Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos
              (ht_off j k (Finset.ne_of_mem_erase hk).symm).1
              (sub_nonpos.mpr (ht_off j k (Finset.ne_of_mem_erase hk).symm).2)
          linarith
      _ = (n : ℝ) * (1 - M) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hid : ∀ j k : Fin n, t j k * (t j k - M) =
      (t j k ^ 2 - A * t j k + B) + ((A - M) * (t j k - 1 / (d : ℝ)) +
        ((A - M) / (d : ℝ) - B)) := fun j k ↦ by field_simp [hd_pos.ne']; ring
  have hlower : (n : ℝ) ^ 2 * ((A - M) / (d : ℝ) - B) ≤
      ∑ j : Fin n, ∑ k : Fin n, t j k * (t j k - M) := by
    have hsplit : (∑ j : Fin n, ∑ k : Fin n, t j k * (t j k - M)) =
        (∑ j : Fin n, ∑ k : Fin n, (t j k ^ 2 - A * t j k + B)) +
          ((A - M) * (∑ j : Fin n, ∑ k : Fin n, (t j k - 1 / (d : ℝ))) +
            (n : ℝ) ^ 2 * ((A - M) / (d : ℝ) - B)) := by
      simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsplit]; linarith [mul_nonneg hMA hq1]
  have hdiff : (n : ℝ) * (1 - M) < (n : ℝ) ^ 2 * ((A - M) / (d : ℝ) - B) := by
    have hB : B = (A - (m + 1) / (m * (d : ℝ) + 1)) / d := by
      field_simp [hd_pos.ne', hmd1_pos.ne'] at hAB ⊢; linarith
    have heq : (n : ℝ) ^ 2 * ((A - M) / (d : ℝ) - B) - (n : ℝ) * (1 - M) =
        ((n : ℝ) * ((n : ℝ) - d) / d) * (rad - M) := by
      rw [hB]; dsimp only [rad]; field_simp [hd_pos.ne', hdn_pos.ne', hmd1_pos.ne']; ring
    have hpos : 0 < ((n : ℝ) * ((n : ℝ) - d) / d) * (rad - M) :=
      mul_pos (div_pos (mul_pos hn_pos hdn_pos) hd_pos) (by linarith)
    linarith
  linarith

private lemma levenstein_d1_eq_one {m : ℝ} {n : ℕ} (hm : 0 < m) (hn2 : 2 ≤ n) :
    levensteinLowerBound m 1 n = 1 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hm1_pos : (0 : ℝ) < m + 1 := by linarith
  rw [levensteinLowerBound_def]
  have hid : ((n : ℝ) * (m + 1) - (1 : ℕ) * (m * (1 : ℕ) + 1)) /
      (((n : ℝ) - (1 : ℕ)) * (m * (1 : ℕ) + 1)) = 1 := by
    push_cast; field_simp [hn1_pos.ne', hm1_pos.ne']
  rw [hid, Real.sqrt_one]

/-- **Levenstein frame lower bound**:
for $n > \mathcal{Z}(d, \mathbb{K})$ and $m = \dim_{\mathbb{R}}(\mathbb{K})/2$, any family of $n$
unit vectors in $\mathbb{K}^d$ satisfies
$\max_{j \neq k} |\langle \tau_j, \tau_k \rangle| \ge
\sqrt{\frac{n(m+1) - d(md+1)}{(n-d)(md+1)}}$. -/
theorem levenstein_frame_bound {K : Type*} [RCLike K] {d n : ℕ}
    (hn : gerzonBound K d < n)
    (τ : Fin n → EuclideanSpace K (Fin d)) (hτ : ∀ j, ‖τ j‖ = 1) :
    levensteinLowerBound ((Module.finrank ℝ K : ℝ) / 2) d n ≤
      offDiagMax (by
        have hd : 1 ≤ d := by
          by_contra hd0
          have hde : d = 0 := by omega
          subst hde
          have hn0 : 0 < n := (Nat.zero_le _).trans_lt hn
          have hsub : τ ⟨0, hn0⟩ = 0 := Subsingleton.elim _ _
          have h0 := hτ ⟨0, hn0⟩
          rw [hsub, norm_zero] at h0
          exact zero_ne_one h0
        have := one_le_gerzonBound K hd
        omega : 2 ≤ n)
        (fun j k ↦ ‖inner K (τ j) (τ k)‖) := by
  have hd : 1 ≤ d := by
    by_contra hd0
    have hde : d = 0 := by omega
    subst hde
    have hn0 : 0 < n := (Nat.zero_le _).trans_lt hn
    have hsub : τ ⟨0, hn0⟩ = 0 := Subsingleton.elim _ _
    have h0 := hτ ⟨0, hn0⟩
    rw [hsub, norm_zero] at h0
    exact zero_ne_one h0
  have hn2 : 2 ≤ n := by have := one_le_gerzonBound K hd; omega
  have hm : 0 < (Module.finrank ℝ K : ℝ) / 2 := by
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with hI | hI
    · rw [finrank_eq_one_of_I_eq_zero hI]; norm_num
    · rw [finrank_eq_two_of_im_I_eq_one hI]; norm_num
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · rw [levenstein_d1_eq_one hm hn2]
    exact norm_inner_dim_one hn2 τ hτ
  · have hdn : d < n := by
      rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with hI | hI
      · rw [gerzonBound_of_I_eq_zero hI] at hn
        have hmul : 2 * d ≤ d * (d + 1) := by nlinarith
        omega
      · rw [gerzonBound_of_im_I_eq_one hI] at hn
        have hsq : d ≤ d ^ 2 := by nlinarith
        omega
    by_contra hlt; push Not at hlt
    set μ := offDiagMax hn2 (fun j k ↦ ‖inner K (τ j) (τ k)‖)
    have hμ0 : 0 ≤ μ := (norm_nonneg (inner K (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩))).trans
      (le_offDiagMax hn2 (fun j k ↦ ‖inner K (τ j) (τ k)‖)
        (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff]))
    rcases harmonic_kernels_nonneg hd hτ (fun _ ↦ 1) with ⟨hq1, hq2, hA, hAB, _⟩
    simp only [one_mul] at hq1 hq2
    exact levenstein_core hd2 hdn hm hμ0 hA hAB
      (t := fun j k ↦ ‖inner K (τ j) (τ k)‖ ^ 2)
      (fun j ↦ by rw [inner_self_eq_norm_sq_to_K, hτ j]; simp)
      (fun j k hjk ↦ ⟨sq_nonneg _, sq_le_sq' (by linarith [norm_nonneg (inner K (τ j) (τ k))])
        (le_offDiagMax hn2 (fun a b ↦ ‖inner K (τ a) (τ b)‖) hjk)⟩)
      hq1 (hq2.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring))
      hlt

end LevensteinBound

end Papers.arxiv_2210_07062
