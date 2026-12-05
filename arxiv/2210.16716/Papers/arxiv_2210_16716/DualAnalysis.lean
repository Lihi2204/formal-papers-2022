module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2210_16716.DualSubspace
public import Papers.arxiv_2210_16716.EdgesAndP1
public import Papers.arxiv_2210_16716.SystemModel
public import Papers.arxiv_2210_16716.Vertices

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Realify

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu,
   "Transmit Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication,
   and Powering", arXiv:2210.16716 (v1), https://arxiv.org/abs/2210.16716. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Closed-Form Dual Maximizer, Uniqueness of `S_11^*`, and Lemma 1

Formalizes the closed-form water-filling dual maximizer, its strict subspace uniqueness, and
Lemma 1 of Section IV-A of Yilong Chen, Haocheng Hua, and Jie Xu, *"Transmit Optimization for
Multi-functional MIMO Systems Integrating Sensing, Communication, and Powering"*
(`arXiv:2210.16716v1`):

1. **Closed-Form Water-Filling Dual Maximizer (`\eqref{L_P_111}`–`\eqref{S_11}`)**:
   - `dualSubspaceOptCov` (`S_11^* = (Σ^{\overline{null}})^{-1/2} V_p \widetilde{S}_{11}^*
     V_p^H (Σ^{\overline{null}})^{-1/2}`) and `dualOptCovZeroExt`
     (`S^* = Q^{\overline{null}} S_{11}^* (Q^{\overline{null}})^H`), with positive semidefiniteness
     `posSemidef_dualSubspaceOptCov` and `posSemidef_dualOptCovZeroExt`.
   - `isMaxOn_and_unique_dualSubspaceOptCov`: global optimality and strict uniqueness of `S_11^*`
     for the whitened reduced subspace problem `\eqref{L_P_111}` via Fischer's determinant equality
     condition.
   - `isMaxOn_p1Lagrangian_dualOptCovZeroExt`: global optimality of `dualOptCovZeroExt` for the
     Lagrangian `L(·, λ, ν, Z)` over `S ⪰ 0`, showing every Lagrangian maximizer `S` satisfies
     `(Q^{\overline{null}})^H S Q^{\overline{null}} = S_11^*`.
2. **Lemma 1 (`\label{lem1}`, `\eqref{D1-constraint}`)**:
   - `dualFunc_bddAbove_iff`: `BddAbove (L(·, λ, ν, Z) '' {S | S ⪰ 0}) ↔ D ⪰ 0 ∧ R(H_ID^H) ⊆ R(D)`.
   - `weak_duality_p1_of_mem_p1DualDomain` and `p1OptVal_le_p1DualOptVal`: weak duality `R(S) ≤
     g(λ, ν, Z)` on `p1DualDomain` and `p1OptVal ≤ p1DualOptVal`.

## Main declarations

- `Papers.arxiv_2210_16716.dualSubspaceOptCov`,
  `Papers.arxiv_2210_16716.dualOptCovZeroExt`,
  `Papers.arxiv_2210_16716.posSemidef_dualSubspaceOptCov`,
  `Papers.arxiv_2210_16716.posSemidef_dualOptCovZeroExt`,
  `Papers.arxiv_2210_16716.isMaxOn_and_unique_dualSubspaceOptCov`,
  `Papers.arxiv_2210_16716.isMaxOn_p1Lagrangian_dualOptCovZeroExt`,
  `Papers.arxiv_2210_16716.dualFunc_bddAbove_iff`,
  `Papers.arxiv_2210_16716.weak_duality_p1_of_mem_p1DualDomain`,
  `Papers.arxiv_2210_16716.p1OptVal_le_p1DualOptVal`.

## Source correspondence

Anchored to `ISACSWIPT.tex` (`arXiv:2210.16716v1`, Sections IV and
IV-A):
- Lemma 1 (`\label{lem1}`, `\eqref{D1-constraint}`): `dualFunc_bddAbove_iff`.
- Equations `\eqref{L_P_111}`–`\eqref{S_11}`: `dualSubspaceOptCov`, `dualOptCovZeroExt`,
  `isMaxOn_and_unique_dualSubspaceOptCov`, `isMaxOn_p1Lagrangian_dualOptCovZeroExt`.

## Formalization Notes

None in Section IV-A (see `DualSubgradients.lean` and `README.md` for Section IV-B).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2210_16716

section DualMaximizerAndLemma1

private lemma re_eq_of_isHermitian_diag'' {n : Type*}
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    ((A i i).re : ℂ) = A i i := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [← Complex.star_def]
  exact hA.apply i i

private lemma re_mul_conj_self' (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma star_mul_self_eq_normSq (z : ℂ) :
    star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.normSq_eq_norm_sq]

private lemma posSemidef_offDiag_eq_zero_of_diag_re_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {i : Fin n} (hii : (A i i).re = 0)
    (j : Fin n) : A i j = 0 ∧ A j i = 0 := by
  have hAii : A i i = 0 := by
    rw [← re_eq_of_isHermitian_diag'' hA.isHermitian i, hii, Complex.ofReal_zero]
  have hji_eq : A j i = star (A i j) := (hA.isHermitian.apply j i).symm
  rcases eq_or_ne j i with rfl | hji
  · exact ⟨hAii, hAii⟩
  · have hij0 : A i j = 0 := by
      by_contra hij
      have hnsq : 0 < Complex.normSq (A i j) := Complex.normSq_pos.mpr hij
      have hjj_nn : 0 ≤ (A j j).re := (RCLike.nonneg_iff.mp (hA.diag_nonneg (i := j))).1
      let t : ℝ := ((A j j).re + 1) / Complex.normSq (A i j)
      let v : Fin n → ℂ := Pi.single i ((t : ℂ) * A i j) + Pi.single j (-1)
      have hv_nn : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re := hA.re_dotProduct_nonneg v
      have hmulVec_i : (A *ᵥ v) i = -A i j := by
        simp only [Matrix.mulVec, dotProduct, v, Pi.add_apply]
        rw [Finset.sum_eq_add i j hji.symm]
        · simp [hAii, hji]
        · intro k _ ⟨hki, hkj⟩; simp [hki, hkj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hmulVec_j : (A *ᵥ v) j = (t : ℂ) * ((Complex.normSq (A i j) : ℝ) : ℂ) - A j j := by
        simp only [Matrix.mulVec, dotProduct, v, Pi.add_apply]
        rw [Finset.sum_eq_add i j hji.symm]
        · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hji.symm, Pi.single_eq_of_ne hji,
            add_zero, zero_add, hji_eq]
          have hconj : star (A i j) * ((t : ℂ) * A i j) =
              (t : ℂ) * ((Complex.normSq (A i j) : ℝ) : ℂ) := by
            rw [mul_left_comm, star_mul_self_eq_normSq]
          rw [hconj]
          ring
        · intro k _ ⟨hki, hkj⟩; simp [hki, hkj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hquad : star v ⬝ᵥ (A *ᵥ v) =
          ((-2 * t * Complex.normSq (A i j) : ℝ) : ℂ) + A j j := by
        simp only [dotProduct, Pi.star_apply]
        rw [Finset.sum_eq_add i j hji.symm]
        · rw [hmulVec_i, hmulVec_j]
          simp only [v, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji.symm,
            Pi.single_eq_of_ne hji, add_zero, zero_add, star_neg, star_one, star_mul,
            RCLike.star_def, Complex.conj_ofReal]
          have hconj : (starRingEnd ℂ) (A i j) * (t : ℂ) * -A i j =
              -(t : ℂ) * ((Complex.normSq (A i j) : ℝ) : ℂ) := by
            calc (starRingEnd ℂ) (A i j) * (t : ℂ) * -A i j
                = -(t : ℂ) * (star (A i j) * A i j) := by
                  rw [Complex.star_def]
                  ring
              _ = -(t : ℂ) * ((Complex.normSq (A i j) : ℝ) : ℂ) := by
                  rw [star_mul_self_eq_normSq]
          rw [hconj]
          push_cast
          ring
        · intro k _ ⟨hki, hkj⟩; simp [v, hki, hkj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hquad, Complex.add_re, Complex.ofReal_re] at hv_nn
      have hcancel : t * Complex.normSq (A i j) = (A j j).re + 1 :=
        div_mul_cancel₀ _ hnsq.ne'
      linarith
    exact ⟨hij0, by rw [hji_eq, hij0, star_zero]⟩

private lemma eq_diagonal_of_posDef_det_eq_prod {N : ℕ}
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.PosDef)
    (hdet : X.det.re = ∏ j : Fin N, (X j j).re) :
    X = Matrix.diagonal (fun j ↦ ((X j j).re : ℂ)) := by
  have hdiag_pos : ∀ j : Fin N, 0 < (X j j).re := by
    intro j
    let e_j : Fin N → ℂ := Pi.single j 1
    have he : e_j ≠ 0 := by
      intro h0
      have hj := congrFun h0 j
      simp [e_j] at hj
    have hp := hX.re_dotProduct_pos he
    have hv : star e_j ⬝ᵥ (X *ᵥ e_j) = X j j := by
      simp [e_j, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hv] at hp
    exact hp
  let d_inv : Fin N → ℝ := fun j ↦ 1 / Real.sqrt (X j j).re
  let d_sq : Fin N → ℝ := fun j ↦ Real.sqrt (X j j).re
  let D_inv : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun j ↦ (d_inv j : ℂ))
  let D_sq : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun j ↦ (d_sq j : ℂ))
  have hD_inv_herm : D_invᴴ = D_inv := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D_inv, Matrix.conjTranspose_apply]
    · simp [D_inv, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]
  have hD_inv_inj : Function.Injective (fun v : Fin N → ℂ ↦ v ᵥ* D_inv) := by
    intro v w hvw
    ext j
    have hj := congrFun hvw j
    simp only [Matrix.vecMul, dotProduct, D_inv, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    have hd_ne : (d_inv j : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (hdiag_pos j)))
    exact mul_right_cancel₀ hd_ne hj
  let Y : Matrix (Fin N) (Fin N) ℂ := D_inv * X * D_inv
  have hY : Y.PosDef := by
    simpa [Y, hD_inv_herm, Matrix.mul_assoc] using
      hX.mul_mul_conjTranspose_same (B := D_inv) hD_inv_inj
  have hY_diag : ∀ j : Fin N, Y j j = 1 := by
    intro j
    simp only [Y, D_inv, Matrix.mul_apply, Matrix.diagonal_apply, Finset.mem_univ, ↓reduceIte,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq']
    have hXjj : X j j = ((X j j).re : ℂ) := (re_eq_of_isHermitian_diag'' hX.isHermitian j).symm
    rw [hXjj, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    dsimp only [d_inv]
    have hsq : Real.sqrt (X j j).re ≠ 0 := Real.sqrt_ne_zero'.mpr (hdiag_pos j)
    field_simp [hsq]
    exact (Real.sq_sqrt (hdiag_pos j).le).symm
  have hY_tr : Y.trace = (N : ℂ) := by
    simp [Matrix.trace, hY_diag]
  have hX_det_re : ((X.det.re : ℝ) : ℂ) = X.det :=
    Complex.conj_eq_iff_re.mp (by
      rw [← Complex.star_def, ← Matrix.det_conjTranspose, hX.isHermitian.eq])
  have hY_det : Y.det = 1 := by
    simp only [Y, D_inv, Matrix.det_mul, Matrix.det_diagonal]
    rw [← hX_det_re, hdet, Complex.ofReal_prod, mul_comm (∏ i, (d_inv i : ℂ)), mul_assoc,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    dsimp only [d_inv]
    have hsq : Real.sqrt (X j j).re ≠ 0 := Real.sqrt_ne_zero'.mpr (hdiag_pos j)
    field_simp [hsq]
    exact (Real.sq_sqrt (hdiag_pos j).le).symm
  have hYr : Y.realify.PosDef := Matrix.posDef_realify_iff.mpr hY
  have hYr_eq_one : Y.realify = (1 : Matrix (Fin N) (Fin N) ℂ).realify := by
    rw [Matrix.realify_one]
    refine (Matrix.log_det_eq_trace_sub_card_iff hYr).mp ?_
    have hdet_r : Y.realify.det = 1 := by
      rw [Matrix.det_realify, hY_det]
      simp
    have htr_r : Y.realify.trace = (Fintype.card (Fin N ⊕ Fin N) : ℝ) := by
      have htr_eq : Y.realify.trace = 2 * Y.trace.re := by
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
          Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inr, RCLike.re_eq_complex_re,
          Complex.re_sum, two_mul]
      rw [htr_eq, hY_tr]
      simp [two_mul]
    rw [hdet_r, Real.log_one, htr_r, sub_self]
  have hY_eq_one : Y = 1 := by
    ext i j
    have hre := congrFun (congrFun hYr_eq_one (Sum.inl i)) (Sum.inl j)
    have him := congrFun (congrFun hYr_eq_one (Sum.inr i)) (Sum.inl j)
    simp only [Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inl,
      RCLike.re_eq_complex_re, RCLike.im_eq_complex_im] at hre him
    exact Complex.ext hre him
  have hD_prod : D_sq * D_inv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D_sq, D_inv, Matrix.mul_apply, Matrix.diagonal_apply, Finset.mem_univ, ↓reduceIte,
        ite_mul, zero_mul, Finset.sum_ite_eq, Matrix.one_apply_eq]
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp only [d_sq, d_inv]
      have hsq : Real.sqrt (X i i).re ≠ 0 := Real.sqrt_ne_zero'.mpr (hdiag_pos i)
      field_simp [hsq]
    · simp [D_sq, D_inv, Matrix.mul_apply, Matrix.diagonal_apply, hij]
  have hD_prod' : D_inv * D_sq = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D_sq, D_inv, Matrix.mul_apply, Matrix.diagonal_apply, Finset.mem_univ, ↓reduceIte,
        ite_mul, zero_mul, Finset.sum_ite_eq, Matrix.one_apply_eq]
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp only [d_sq, d_inv]
      have hsq : Real.sqrt (X i i).re ≠ 0 := Real.sqrt_ne_zero'.mpr (hdiag_pos i)
      field_simp [hsq]
    · simp [D_sq, D_inv, Matrix.mul_apply, Matrix.diagonal_apply, hij]
  calc X = 1 * X * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (D_sq * D_inv) * X * (D_inv * D_sq) := by rw [hD_prod, hD_prod']
    _ = D_sq * Y * D_sq := by simp only [Y, Matrix.mul_assoc]
    _ = D_sq * D_sq := by rw [hY_eq_one, Matrix.mul_one]
    _ = Matrix.diagonal (fun j ↦ ((X j j).re : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [D_sq, Matrix.mul_apply, Matrix.diagonal_apply, Finset.mem_univ, ↓reduceIte,
            ite_mul, zero_mul, Finset.sum_ite_eq]
          rw [← Complex.ofReal_mul]
          congr 1
          exact Real.mul_self_sqrt (hdiag_pos i).le
        · simp [D_sq, Matrix.mul_apply, Matrix.diagonal_apply, hij]

private lemma logb_one_add_mul_sub_le_and_eq_iff {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    let p_opt : ℝ := if 0 < a then max 0 (1 / Real.log 2 - 1 / a) else 0
    Real.logb 2 (1 + a * x) - x ≤ Real.logb 2 (1 + a * p_opt) - p_opt ∧
      (Real.logb 2 (1 + a * x) - x = Real.logb 2 (1 + a * p_opt) - p_opt ↔ x = p_opt) := by
  intro p_opt
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hp0 : p_opt = 0 := by simp [p_opt]
    rw [hp0]
    simp only [zero_mul, add_zero, Real.logb_one, zero_sub]
    exact ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ by rw [h, neg_zero]⟩⟩
  · by_cases hthresh : a ≤ Real.log 2
    · have hp0 : p_opt = 0 := by
        dsimp only [p_opt]
        simp only [ha_pos, ↓reduceIte, max_eq_left_iff]
        rw [sub_nonpos, one_div_le_one_div hlog2 ha_pos]
        exact hthresh
      rw [hp0]
      simp only [mul_zero, add_zero, Real.logb_one, sub_zero]
      have h1ax : 0 < 1 + a * x := by positivity
      have hle : Real.logb 2 (1 + a * x) - x ≤ 0 := by
        rw [Real.logb, sub_nonpos, div_le_iff₀ hlog2]
        calc Real.log (1 + a * x)
            ≤ (1 + a * x) - 1 := Real.log_le_sub_one_of_pos h1ax
          _ = a * x := by ring
          _ ≤ Real.log 2 * x := mul_le_mul_of_nonneg_right hthresh hx
          _ = x * Real.log 2 := mul_comm _ _
      refine ⟨hle, ⟨fun heq ↦ ?_, fun h0 ↦ by simp [h0]⟩⟩
      by_contra hx_ne
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx_ne)
      have h1ax_ne : 1 + a * x ≠ 1 := by nlinarith
      have hlt : Real.log (1 + a * x) < (1 + a * x) - 1 :=
        Real.log_lt_sub_one_of_pos h1ax h1ax_ne
      have hlt2 : Real.logb 2 (1 + a * x) < x := by
        rw [Real.logb, div_lt_iff₀ hlog2]
        have hax : a * x ≤ x * Real.log 2 := by
          calc a * x ≤ Real.log 2 * x := mul_le_mul_of_nonneg_right hthresh hx
            _ = x * Real.log 2 := mul_comm _ _
        linarith
      linarith
    · push Not at hthresh
      have hp_val : p_opt = 1 / Real.log 2 - 1 / a := by
        dsimp only [p_opt]
        simp only [ha_pos, ↓reduceIte, max_eq_right_iff]
        rw [sub_nonneg, one_div_le_one_div ha_pos hlog2]
        exact hthresh.le
      have hp_pos : 0 < p_opt := by
        rw [hp_val, sub_pos, one_div_lt_one_div ha_pos hlog2]
        exact hthresh
      have h1ap : 1 + a * p_opt = a / Real.log 2 := by
        rw [hp_val]
        field_simp [ha_pos.ne', hlog2.ne']
        ring
      have h1ap_pos : 0 < 1 + a * p_opt := by positivity
      have h1ax_pos : 0 < 1 + a * x := by positivity
      let u : ℝ := (1 + a * x) / (1 + a * p_opt)
      have hu_pos : 0 < u := div_pos h1ax_pos h1ap_pos
      have hlog_diff : Real.log (1 + a * x) - Real.log (1 + a * p_opt) = Real.log u :=
        (Real.log_div h1ax_pos.ne' h1ap_pos.ne').symm
      have hu_sub : u - 1 = Real.log 2 * (x - p_opt) := by
        dsimp only [u]
        rw [h1ap, hp_val]
        field_simp [ha_pos.ne', hlog2.ne']
        ring
      have hle : Real.logb 2 (1 + a * x) - x ≤ Real.logb 2 (1 + a * p_opt) - p_opt := by
        have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
        rw [← hlog_diff, hu_sub] at h1
        rw [Real.logb, Real.logb]
        have hdiv : (Real.log (1 + a * x) - Real.log (1 + a * p_opt)) / Real.log 2 ≤ x - p_opt := by
          rw [div_le_iff₀ hlog2]
          linarith
        rw [sub_div] at hdiv
        linarith
      refine ⟨hle, ⟨fun heq ↦ ?_, fun hxp ↦ by rw [hxp]⟩⟩
      have hlog_eq : Real.log u = u - 1 := by
        rw [← hlog_diff, hu_sub]
        have heq' : (Real.log (1 + a * x) - Real.log (1 + a * p_opt)) / Real.log 2 = x - p_opt := by
          rw [sub_div, ← Real.logb, ← Real.logb]
          linarith
        linarith [(div_eq_iff hlog2.ne').mp heq']
      have hu_eq : u = 1 := by
        by_contra hu_ne
        exact (Real.log_lt_sub_one_of_pos hu_pos hu_ne).ne hlog_eq
      have h1ax_eq : 1 + a * x = 1 + a * p_opt := (div_eq_one_iff_eq h1ap_pos.ne').mp hu_eq
      exact mul_left_cancel₀ ha_pos.ne' (by linarith)

/-- Closed-form optimal subspace covariance
`S_11^* = (Σ^{\overline{null}})^{-1/2} V_p \widetilde{S}_{11}^* V_p^H (Σ^{\overline{null}})^{-1/2}`
on the positive-eigenvalue subspace of `D`. -/
noncomputable def dualSubspaceOptCov {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (sigmaIDSq : ℝ)
    {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    Matrix (Fin (compositeRank hD)) (Fin (compositeRank hD)) ℂ :=
  let H_bar : Matrix (Fin NID) (Fin (compositeRank hD)) ℂ :=
    H_ID * compositeQNonnull hD * compositeSigmaNonnullInvSqrt hD
  let V_p : Matrix (Fin (compositeRank hD)) (Fin (compositeRank hD)) ℂ :=
    (exists_unitary_rect_svd H_bar).choose_spec.choose
  let σ_p : Fin (compositeRank hD) → ℝ :=
    fun k ↦ (Matrix.toEuclideanLin H_bar).singularValues (k : ℕ)
  let p_tilde : Fin (compositeRank hD) → ℝ := fun k ↦
    if 0 < σ_p k then max 0 (1 / Real.log 2 - sigmaIDSq / σ_p k ^ 2) else 0
  compositeSigmaNonnullInvSqrt hD *
    ((V_p : Matrix (Fin (compositeRank hD)) (Fin (compositeRank hD)) ℂ) *
      Matrix.diagonal (fun k ↦ (p_tilde k : ℂ)) *
      (V_p : Matrix (Fin (compositeRank hD)) (Fin (compositeRank hD)) ℂ)ᴴ) *
    compositeSigmaNonnullInvSqrt hD

/-- Canonical zero-extended dual maximizer
`S^* = Q^{\overline{null}} S_{11}^* (Q^{\overline{null}})^H`
obtained by setting the nullspace blocks `S_{10}^*` and `S_{00}^*` to zero. -/
noncomputable def dualOptCovZeroExt {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (sigmaIDSq : ℝ)
    {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    Matrix (Fin M) (Fin M) ℂ :=
  compositeQNonnull hD * dualSubspaceOptCov H_ID sigmaIDSq hD * (compositeQNonnull hD)ᴴ

/-- Positive semidefiniteness of `dualSubspaceOptCov`. -/
theorem posSemidef_dualSubspaceOptCov {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (sigmaIDSq : ℝ)
    {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    (dualSubspaceOptCov H_ID sigmaIDSq hD).PosSemidef := by
  dsimp only [dualSubspaceOptCov]
  let H_bar : Matrix (Fin NID) (Fin (compositeRank hD)) ℂ :=
    H_ID * compositeQNonnull hD * compositeSigmaNonnullInvSqrt hD
  let V_u : Matrix (Fin (compositeRank hD)) (Fin (compositeRank hD)) ℂ :=
    (exists_unitary_rect_svd H_bar).choose_spec.choose
  let σ_p : Fin (compositeRank hD) → ℝ :=
    fun k ↦ (Matrix.toEuclideanLin H_bar).singularValues (k : ℕ)
  let p_tilde : Fin (compositeRank hD) → ℝ := fun k ↦
    if 0 < σ_p k then max 0 (1 / Real.log 2 - sigmaIDSq / σ_p k ^ 2) else 0
  have hp_nn : ∀ k : Fin (compositeRank hD), 0 ≤ p_tilde k := by
    intro k
    dsimp only [p_tilde]
    split_ifs
    · exact le_max_left 0 _
    · exact le_rfl
  let D_p : Matrix (Fin (compositeRank hD)) (Fin (compositeRank hD)) ℂ :=
    Matrix.diagonal (fun k ↦ (p_tilde k : ℂ))
  have hdiag : D_p.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k ↦ RCLike.ofReal_nonneg.mpr (hp_nn k)
  have hmid : (V_u * D_p * V_uᴴ).PosSemidef := by
    simpa [Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same V_u
  have hinv_herm : (compositeSigmaNonnullInvSqrt hD)ᴴ = compositeSigmaNonnullInvSqrt hD := by
    ext i j
    rw [Matrix.conjTranspose_apply, compositeSigmaNonnullInvSqrt_apply,
      compositeSigmaNonnullInvSqrt_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    · simp only [hij, Ne.symm hij, ↓reduceIte, star_zero]
  have hrew : compositeSigmaNonnullInvSqrt hD * (V_u * D_p * V_uᴴ) *
      compositeSigmaNonnullInvSqrt hD =
      compositeSigmaNonnullInvSqrt hD * (V_u * D_p * V_uᴴ) *
      (compositeSigmaNonnullInvSqrt hD)ᴴ := by
    rw [hinv_herm]
  change (compositeSigmaNonnullInvSqrt hD * (V_u * D_p * V_uᴴ) *
    compositeSigmaNonnullInvSqrt hD).PosSemidef
  rw [hrew]
  simpa [Matrix.mul_assoc] using hmid.mul_mul_conjTranspose_same (compositeSigmaNonnullInvSqrt hD)

/-- Positive semidefiniteness of `dualOptCovZeroExt`. -/
theorem posSemidef_dualOptCovZeroExt {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (sigmaIDSq : ℝ)
    {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.IsHermitian) :
    (dualOptCovZeroExt H_ID sigmaIDSq hD).PosSemidef := by
  simpa [dualOptCovZeroExt, Matrix.mul_assoc] using
    (posSemidef_dualSubspaceOptCov H_ID sigmaIDSq hD).mul_mul_conjTranspose_same
      (compositeQNonnull hD)

/-- Global optimality and strict uniqueness of `dualSubspaceOptCov` for the reduced positive
subspace rate-minus-trace objective. -/
theorem isMaxOn_and_unique_dualSubspaceOptCov {NID M : ℕ}
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) {sigmaIDSq : ℝ} (hsigmaID : 0 < sigmaIDSq)
    {D : Matrix (Fin M) (Fin M) ℂ} (hD : D.PosSemidef)
    {S11 : Matrix (Fin (compositeRank hD.isHermitian)) (Fin (compositeRank hD.isHermitian)) ℂ}
    (hS11 : S11.PosSemidef) :
    let hDh := hD.isHermitian
    let H_red := H_ID * compositeQNonnull hDh
    let Sigma := compositeSigmaNonnull hDh
    let S11_opt := dualSubspaceOptCov H_ID sigmaIDSq hDh
    achievableRate H_red sigmaIDSq S11 - ((Sigma * S11).trace).re ≤
      achievableRate H_red sigmaIDSq S11_opt - ((Sigma * S11_opt).trace).re ∧
    (achievableRate H_red sigmaIDSq S11 - ((Sigma * S11).trace).re =
      achievableRate H_red sigmaIDSq S11_opt - ((Sigma * S11_opt).trace).re ↔ S11 = S11_opt) := by
  intro hDh H_red Sigma S11_opt
  let rp := compositeRank hDh
  let Sigma_sqrt := compositeSigmaNonnullSqrt hDh
  let Sigma_inv := compositeSigmaNonnullInvSqrt hDh
  let H_bar : Matrix (Fin NID) (Fin rp) ℂ := H_red * Sigma_inv
  have hsqrt_inv : Sigma_sqrt * Sigma_inv = 1 := by
    dsimp only [Sigma_sqrt, Sigma_inv]
    rw [compositeSigmaNonnullSqrt_def, compositeSigmaNonnullInvSqrt_def,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← Complex.ofReal_mul]
      congr 1
      have hpos : 0 < hDh.eigenvalues (posEigEquiv hDh i).1 :=
        (Finset.mem_filter.mp (posEigEquiv hDh i).2).2
      have hsq : Real.sqrt (hDh.eigenvalues (posEigEquiv hDh i).1) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr hpos
      field_simp [hsq]
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hinv_sqrt : Sigma_inv * Sigma_sqrt = 1 := by
    dsimp only [Sigma_sqrt, Sigma_inv]
    rw [compositeSigmaNonnullInvSqrt_def, compositeSigmaNonnullSqrt_def,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← Complex.ofReal_mul]
      congr 1
      have hpos : 0 < hDh.eigenvalues (posEigEquiv hDh i).1 :=
        (Finset.mem_filter.mp (posEigEquiv hDh i).2).2
      have hsq : Real.sqrt (hDh.eigenvalues (posEigEquiv hDh i).1) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr hpos
      field_simp [hsq]
    · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hsqrt_sq : Sigma_sqrt * Sigma_sqrt = Sigma := by
    dsimp only [Sigma_sqrt, Sigma]
    rw [compositeSigmaNonnullSqrt_def, compositeSigmaNonnull_def, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      rw [← Complex.ofReal_mul]
      congr 1
      have hpos : 0 < hDh.eigenvalues (posEigEquiv hDh i).1 :=
        (Finset.mem_filter.mp (posEigEquiv hDh i).2).2
      exact Real.mul_self_sqrt hpos.le
    · simp only [Matrix.diagonal_apply_ne _ hij]
  have hsqrt_herm : Sigma_sqrtᴴ = Sigma_sqrt := by
    ext i j
    dsimp only [Sigma_sqrt]
    rw [Matrix.conjTranspose_apply, compositeSigmaNonnullSqrt_apply,
      compositeSigmaNonnullSqrt_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    · simp only [hij, Ne.symm hij, ↓reduceIte, star_zero]
  have hinv_herm : Sigma_invᴴ = Sigma_inv := by
    ext i j
    dsimp only [Sigma_inv]
    rw [Matrix.conjTranspose_apply, compositeSigmaNonnullInvSqrt_apply,
      compositeSigmaNonnullInvSqrt_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    · simp only [hij, Ne.symm hij, ↓reduceIte, star_zero]
  let S_hat : Matrix (Fin rp) (Fin rp) ℂ := Sigma_sqrt * S11 * Sigma_sqrt
  have hS_hat : S_hat.PosSemidef := by
    have hrew : S_hat = Sigma_sqrt * S11 * Sigma_sqrtᴴ := by simp only [S_hat, hsqrt_herm]
    rw [hrew]
    simpa [Matrix.mul_assoc] using hS11.mul_mul_conjTranspose_same Sigma_sqrt
  have hS11_recover : S11 = Sigma_inv * S_hat * Sigma_inv := by
    calc S11 = (1 : Matrix (Fin rp) (Fin rp) ℂ) * S11 * (1 : Matrix (Fin rp) (Fin rp) ℂ) := by
          rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Sigma_inv * Sigma_sqrt) * S11 * (Sigma_sqrt * Sigma_inv) := by
          rw [hinv_sqrt, hsqrt_inv]
      _ = Sigma_inv * S_hat * Sigma_inv := by simp only [S_hat, Matrix.mul_assoc]
  have hHbar_conj : H_barᴴ = Sigma_invᴴ * H_redᴴ := Matrix.conjTranspose_mul H_red Sigma_inv
  have hrate_S11 : achievableRate H_red sigmaIDSq S11 = achievableRate H_bar sigmaIDSq S_hat := by
    have hquad : H_red * S11 * H_redᴴ = H_bar * S_hat * H_barᴴ := by
      calc H_red * S11 * H_redᴴ
          = (H_red * (1 : Matrix (Fin rp) (Fin rp) ℂ)) * S11 *
              ((1 : Matrix (Fin rp) (Fin rp) ℂ) * H_redᴴ) := by
            rw [Matrix.mul_one, Matrix.one_mul]
        _ = (H_red * (Sigma_inv * Sigma_sqrt)) * S11 * ((Sigma_sqrt * Sigma_inv) * H_redᴴ) := by
            rw [hinv_sqrt, hsqrt_inv]
        _ = (H_red * Sigma_inv) * (Sigma_sqrt * S11 * Sigma_sqrt) *
              (Sigma_invᴴ * H_redᴴ) := by
            rw [hinv_herm]
            simp only [Matrix.mul_assoc]
        _ = H_bar * S_hat * H_barᴴ := by
            rw [hHbar_conj]
    rw [achievableRate_def, achievableRate_def, idNoisePlusSignal_def, idNoisePlusSignal_def,
      hquad]
  have htr_S11 : (Sigma * S11).trace = S_hat.trace := by
    calc (Sigma * S11).trace
        = ((Sigma_sqrt * Sigma_sqrt) * (Sigma_inv * S_hat * Sigma_inv)).trace := by
          rw [hsqrt_sq, hS11_recover]
      _ = (Sigma_sqrt * (Sigma_sqrt * Sigma_inv) * S_hat * Sigma_inv).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Sigma_sqrt * S_hat) * Sigma_inv).trace := by
          rw [hsqrt_inv, Matrix.mul_one]
      _ = (Sigma_inv * (Sigma_sqrt * S_hat)).trace := Matrix.trace_mul_comm _ _
      _ = ((Sigma_inv * Sigma_sqrt) * S_hat).trace := by rw [← Matrix.mul_assoc]
      _ = S_hat.trace := by rw [hinv_sqrt, Matrix.one_mul]
  let U_p := (exists_unitary_rect_svd H_bar).choose
  let V_p := (exists_unitary_rect_svd H_bar).choose_spec.choose
  have hsvd := (exists_unitary_rect_svd H_bar).choose_spec.choose_spec
  let σ_p : Fin rp → ℝ := fun k ↦ (Matrix.toEuclideanLin H_bar).singularValues (k : ℕ)
  have hσ_zero : ∀ k : Fin rp, NID ≤ (k : ℕ) → σ_p k = 0 := by
    intro k hk
    apply (Matrix.toEuclideanLin H_bar).singularValues_of_finrank_le_right
    simpa [finrank_euclideanSpace_fin] using hk
  let p_tilde : Fin rp → ℝ := fun k ↦
    if 0 < σ_p k then max 0 (1 / Real.log 2 - sigmaIDSq / σ_p k ^ 2) else 0
  have hp_tilde_nn : ∀ k : Fin rp, 0 ≤ p_tilde k := by
    intro k; dsimp only [p_tilde]; split_ifs
    · exact le_max_left 0 _
    · exact le_rfl
  let S_hat_opt : Matrix (Fin rp) (Fin rp) ℂ :=
    (V_p : Matrix (Fin rp) (Fin rp) ℂ) * Matrix.diagonal (fun k ↦ (p_tilde k : ℂ)) *
      (V_p : Matrix (Fin rp) (Fin rp) ℂ)ᴴ
  have hopt_def : S11_opt = Sigma_inv * S_hat_opt * Sigma_inv := rfl
  have hrate_opt : achievableRate H_red sigmaIDSq S11_opt =
      ∑ k : Fin rp, Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * p_tilde k) := by
    have h1 : achievableRate H_red sigmaIDSq S11_opt =
        achievableRate H_bar sigmaIDSq S_hat_opt := by
      have hquad : H_red * S11_opt * H_redᴴ = H_bar * S_hat_opt * H_barᴴ := by
        calc H_red * S11_opt * H_redᴴ
            = (H_red * Sigma_inv) * S_hat_opt * (Sigma_invᴴ * H_redᴴ) := by
              rw [hinv_herm]
              simp only [hopt_def, Matrix.mul_assoc]
          _ = H_bar * S_hat_opt * H_barᴴ := by rw [hHbar_conj]
      rw [achievableRate_def, achievableRate_def, idNoisePlusSignal_def, idNoisePlusSignal_def,
        hquad]
    rw [h1]
    exact achievableRate_unitary_diagonal hσ_zero hsvd hsigmaID hp_tilde_nn
  have htr_opt : (Sigma * S11_opt).trace.re = ∑ k : Fin rp, p_tilde k := by
    have hV_left : (V_p : Matrix (Fin rp) (Fin rp) ℂ)ᴴ * (V_p : Matrix (Fin rp) (Fin rp) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V_p.property
    have htr1 : (Sigma * S11_opt).trace = S_hat_opt.trace := by
      calc (Sigma * S11_opt).trace
          = ((Sigma_sqrt * Sigma_sqrt) * (Sigma_inv * S_hat_opt * Sigma_inv)).trace := by
            rw [hsqrt_sq, hopt_def]
        _ = (Sigma_sqrt * (Sigma_sqrt * Sigma_inv) * S_hat_opt * Sigma_inv).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Sigma_sqrt * S_hat_opt) * Sigma_inv).trace := by rw [hsqrt_inv, Matrix.mul_one]
        _ = (Sigma_inv * (Sigma_sqrt * S_hat_opt)).trace := Matrix.trace_mul_comm _ _
        _ = ((Sigma_inv * Sigma_sqrt) * S_hat_opt).trace := by rw [← Matrix.mul_assoc]
        _ = S_hat_opt.trace := by rw [hinv_sqrt, Matrix.one_mul]
    have htr2 : S_hat_opt.trace = ∑ k : Fin rp, (p_tilde k : ℂ) := by
      dsimp only [S_hat_opt]
      calc ((V_p : Matrix _ _ ℂ) * Matrix.diagonal (fun k ↦ (p_tilde k : ℂ)) *
              (V_p : Matrix _ _ ℂ)ᴴ).trace
          = ((V_p : Matrix _ _ ℂ)ᴴ * ((V_p : Matrix _ _ ℂ) *
              Matrix.diagonal (fun k ↦ (p_tilde k : ℂ)))).trace := Matrix.trace_mul_comm _ _
        _ = (((V_p : Matrix _ _ ℂ)ᴴ * (V_p : Matrix _ _ ℂ)) *
              Matrix.diagonal (fun k ↦ (p_tilde k : ℂ))).trace := by rw [← Matrix.mul_assoc]
        _ = ∑ k : Fin rp, (p_tilde k : ℂ) := by
            rw [hV_left, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr1, htr2, ← Complex.ofReal_sum, Complex.ofReal_re]
  let S_tilde : Matrix (Fin rp) (Fin rp) ℂ :=
    (V_p : Matrix (Fin rp) (Fin rp) ℂ)ᴴ * S_hat * (V_p : Matrix (Fin rp) (Fin rp) ℂ)
  have hS_tilde : S_tilde.PosSemidef := by
    simpa [S_tilde, Matrix.mul_assoc] using
      hS_hat.conjTranspose_mul_mul_same (V_p : Matrix (Fin rp) (Fin rp) ℂ)
  have htr_tilde : (S_tilde.trace).re = ∑ k : Fin rp, (S_tilde k k).re := by
    simp [Matrix.trace, Complex.re_sum]
  have htr_hat_eq : S_hat.trace = S_tilde.trace := by
    have hV_right : (V_p : Matrix (Fin rp) (Fin rp) ℂ) * (V_p : Matrix (Fin rp) (Fin rp) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp V_p.property
    calc S_hat.trace
        = (S_hat * ((V_p : Matrix _ _ ℂ) * (V_p : Matrix _ _ ℂ)ᴴ)).trace := by
          rw [hV_right, Matrix.mul_one]
      _ = ((S_hat * (V_p : Matrix _ _ ℂ)) * (V_p : Matrix _ _ ℂ)ᴴ).trace := by
          rw [← Matrix.mul_assoc]
      _ = ((V_p : Matrix _ _ ℂ)ᴴ * (S_hat * (V_p : Matrix _ _ ℂ))).trace :=
          Matrix.trace_mul_comm _ _
      _ = S_tilde.trace := by simp only [S_tilde, Matrix.mul_assoc]
  have hfischer := achievableRate_le_sum_logb_diag_unitary hσ_zero hsvd hsigmaID hS_hat
  have hterm_le : ∀ k : Fin rp,
      Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re) - (S_tilde k k).re ≤
        Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * p_tilde k) - p_tilde k := by
    intro k
    have ha_nn : 0 ≤ σ_p k ^ 2 / sigmaIDSq := div_nonneg (sq_nonneg _) hsigmaID.le
    have hx_nn : 0 ≤ (S_tilde k k).re := (RCLike.nonneg_iff.mp hS_tilde.diag_nonneg).1
    have h1d := (logb_one_add_mul_sub_le_and_eq_iff ha_nn hx_nn).1
    have hp_match : (if 0 < σ_p k ^ 2 / sigmaIDSq then
        max 0 (1 / Real.log 2 - 1 / (σ_p k ^ 2 / sigmaIDSq)) else 0) = p_tilde k := by
      dsimp only [p_tilde]
      by_cases hσ : 0 < σ_p k
      · have hdiv_pos : 0 < σ_p k ^ 2 / sigmaIDSq := div_pos (sq_pos_of_pos hσ) hsigmaID
        simp only [hdiv_pos, hσ, ↓reduceIte, one_div_div]
      · have hσ0 : σ_p k = 0 :=
          le_antisymm (not_lt.mp hσ) ((Matrix.toEuclideanLin H_bar).singularValues_nonneg k)
        simp [hσ0]
    rwa [hp_match] at h1d
  have hsum_le : (∑ k : Fin rp,
      (Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re) - (S_tilde k k).re)) ≤
      ∑ k : Fin rp,
        (Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * p_tilde k) - p_tilde k) :=
    Finset.sum_le_sum fun k _ ↦ hterm_le k
  have hval_S11 : achievableRate H_red sigmaIDSq S11 - (Sigma * S11).trace.re ≤
      ∑ k : Fin rp,
        (Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re) - (S_tilde k k).re) := by
    rw [hrate_S11, htr_S11, htr_hat_eq, htr_tilde, Finset.sum_sub_distrib]
    exact sub_le_sub_right hfischer _
  have hval_opt : achievableRate H_red sigmaIDSq S11_opt - (Sigma * S11_opt).trace.re =
      ∑ k : Fin rp,
        (Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * p_tilde k) - p_tilde k) := by
    rw [hrate_opt, htr_opt, Finset.sum_sub_distrib]
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h_eq ↦ by rw [h_eq]⟩⟩
  have hsum_eq : (∑ k : Fin rp,
      (Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re) - (S_tilde k k).re)) =
      ∑ k : Fin rp,
        (Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * p_tilde k) - p_tilde k) := by
    linarith
  have hterm_eq : ∀ k : Fin rp,
      Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re) - (S_tilde k k).re =
        Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * p_tilde k) - p_tilde k := by
    intro k
    by_contra hne
    have hlt : Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re) - (S_tilde k k).re <
        Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * p_tilde k) - p_tilde k :=
      lt_of_le_of_ne (hterm_le k) hne
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨k, Finset.mem_univ k, hlt⟩
    linarith
  have hdiag_eq : ∀ k : Fin rp, (S_tilde k k).re = p_tilde k := by
    intro k
    have ha_nn : 0 ≤ σ_p k ^ 2 / sigmaIDSq := div_nonneg (sq_nonneg _) hsigmaID.le
    have hx_nn : 0 ≤ (S_tilde k k).re := (RCLike.nonneg_iff.mp hS_tilde.diag_nonneg).1
    have h1d := (logb_one_add_mul_sub_le_and_eq_iff ha_nn hx_nn).2
    have hp_match : (if 0 < σ_p k ^ 2 / sigmaIDSq then
        max 0 (1 / Real.log 2 - 1 / (σ_p k ^ 2 / sigmaIDSq)) else 0) = p_tilde k := by
      dsimp only [p_tilde]
      by_cases hσ : 0 < σ_p k
      · have hdiv_pos : 0 < σ_p k ^ 2 / sigmaIDSq := div_pos (sq_pos_of_pos hσ) hsigmaID
        simp only [hdiv_pos, hσ, ↓reduceIte, one_div_div]
      · have hσ0 : σ_p k = 0 :=
          le_antisymm (not_lt.mp hσ) ((Matrix.toEuclideanLin H_bar).singularValues_nonneg k)
        simp [hσ0]
    rw [hp_match] at h1d
    exact h1d.mp (hterm_eq k)
  have hfischer_eq : achievableRate H_bar sigmaIDSq S_hat =
      ∑ k : Fin rp, Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re) := by
    rw [← hrate_S11]
    have h1 : achievableRate H_red sigmaIDSq S11 =
        (∑ k : Fin rp, Real.logb 2 (1 + (σ_p k ^ 2 / sigmaIDSq) * p_tilde k)) -
        (∑ k : Fin rp, p_tilde k) + (Sigma * S11).trace.re := by
      linarith [hval_opt]
    rw [h1, htr_S11, htr_hat_eq, htr_tilde]
    simp_rw [hdiag_eq]
    ring
  let D_p : Matrix (Fin NID) (Fin rp) ℂ :=
    Matrix.of fun j i ↦ if (j : ℕ) = (i : ℕ) then (σ_p i : ℂ) else 0
  let Um : Matrix (Fin NID) (Fin NID) ℂ := U_p
  let Vm : Matrix (Fin rp) (Fin rp) ℂ := V_p
  have hU_left : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U_p.property
  have hU_right : Um * Umᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U_p.property
  have hV_right : Vm * Vmᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V_p.property
  have hV_left : Vmᴴ * Vm = 1 := Matrix.mem_unitaryGroup_iff'.mp V_p.property
  let X : Matrix (Fin NID) (Fin NID) ℂ :=
    1 + ((1 / sigmaIDSq : ℝ) : ℂ) • (D_p * S_tilde * D_pᴴ)
  have hX_pd : X.PosDef := by
    have hgram : (D_p * S_tilde * D_pᴴ).PosSemidef := by
      simpa [Matrix.mul_assoc] using hS_tilde.mul_mul_conjTranspose_same D_p
    exact Matrix.PosDef.one.add_posSemidef
      (hgram.smul (RCLike.ofReal_nonneg.mpr (one_div_nonneg.mpr hsigmaID.le)))
  have hconj_X : idNoisePlusSignal H_bar sigmaIDSq S_hat = Um * X * Umᴴ := by
    rw [idNoisePlusSignal_def, hsvd]
    have hShat_eq : S_hat = Vm * S_tilde * Vmᴴ := by
      calc S_hat = (Vm * Vmᴴ) * S_hat * (Vm * Vmᴴ) := by
            rw [hV_right, Matrix.one_mul, Matrix.mul_one]
        _ = Vm * S_tilde * Vmᴴ := by simp only [S_tilde, Vm, Matrix.mul_assoc]
    have hmul : (Um * D_p * Vmᴴ) * S_hat * (Um * D_p * Vmᴴ)ᴴ =
        Um * (D_p * S_tilde * D_pᴴ) * Umᴴ := by
      rw [hShat_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      calc (Um * D_p * Vmᴴ) * (Vm * S_tilde * Vmᴴ) * (Vm * (D_pᴴ * Umᴴ))
          = Um * D_p * (Vmᴴ * Vm) * S_tilde * (Vmᴴ * Vm) * D_pᴴ * Umᴴ := by
            simp only [Matrix.mul_assoc]
        _ = Um * (D_p * S_tilde * D_pᴴ) * Umᴴ := by
            rw [hV_left, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_right,
      Matrix.mul_smul, Matrix.smul_mul]
  have hX_det_eq : (idNoisePlusSignal H_bar sigmaIDSq S_hat).det.re = X.det.re := by
    rw [hconj_X, Matrix.det_mul, mul_comm, ← Matrix.det_mul, ← Matrix.mul_assoc,
      hU_left, Matrix.one_mul]
  have hX_diag : ∀ j : Fin NID, (X j j).re =
      if h : (j : ℕ) < rp then 1 + (σ_p ⟨j, h⟩ ^ 2 / sigmaIDSq) * (S_tilde ⟨j, h⟩ ⟨j, h⟩).re
      else 1 := by
    intro j
    have hDSD : (D_p * S_tilde * D_pᴴ) j j =
        if h : (j : ℕ) < rp then ((σ_p ⟨j, h⟩ ^ 2 : ℝ) : ℂ) * S_tilde ⟨j, h⟩ ⟨j, h⟩ else 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D_p, Matrix.of_apply]
      by_cases hlt : (j : ℕ) < rp
      · simp only [hlt, ↓reduceDIte]
        have hrow : ∀ x : Fin rp,
            (∑ x_1 : Fin rp,
              (if (j : ℕ) = (x_1 : ℕ) then (σ_p x_1 : ℂ) else 0) * S_tilde x_1 x) *
              star (if (j : ℕ) = (x : ℕ) then (σ_p x : ℂ) else 0) =
            if x = ⟨j, hlt⟩ then
              ((σ_p ⟨j, hlt⟩ ^ 2 : ℝ) : ℂ) * S_tilde ⟨j, hlt⟩ ⟨j, hlt⟩
            else 0 := by
          intro x
          rw [Finset.sum_eq_single ⟨j, hlt⟩]
          · simp only [↓reduceIte]
            by_cases hx : x = ⟨j, hlt⟩
            · subst hx
              simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
              ring
            · have hx_ne : (j : ℕ) ≠ (x : ℕ) := fun heq ↦ hx (Fin.ext heq.symm)
              simp [hx, hx_ne]
          · intro b _ hb
            have hb_ne : (j : ℕ) ≠ (b : ℕ) := fun heq ↦ hb (Fin.ext heq.symm)
            simp [hb_ne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [Finset.sum_congr rfl fun x _ ↦ hrow x, Finset.sum_ite_eq']
        simp
      · simp only [hlt, ↓reduceDIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hx_ne : (j : ℕ) ≠ (x : ℕ) := fun heq ↦ hlt (heq ▸ x.isLt)
        simp [hx_ne]
    simp only [X, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, hDSD]
    by_cases hlt : (j : ℕ) < rp
    · simp only [hlt, ↓reduceDIte, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    · simp [hlt]
  have hprod_match : (∏ j : Fin NID, (X j j).re) =
      ∏ k : Fin rp, (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re) := by
    have hbij : (∏ j ∈ Finset.univ.filter (fun j : Fin NID ↦ (j : ℕ) < rp), (X j j).re) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin rp ↦ (k : ℕ) < NID),
          (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re) := by
      refine Finset.prod_bij (fun j hj ↦ ⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun j₁ _ j₂ _ heq ↦ Fin.ext (Fin.mk.inj heq))
        (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
        (fun j hj ↦ ?_)
      simp [hX_diag j, (Finset.mem_filter.mp hj).2]
    have hN_split : (∏ j : Fin NID, (X j j).re) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin NID ↦ (j : ℕ) < rp), (X j j).re := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
      have hge : ¬ (j : ℕ) < rp :=
        fun hlt ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp [hX_diag j, hge]
    have hM_split : (∏ k : Fin rp, (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re)) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin rp ↦ (k : ℕ) < NID),
          (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re) := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
      have hge : NID ≤ (k : ℕ) :=
        not_lt.mp fun hlt ↦ hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp [hσ_zero k hge]
    rw [hN_split, hM_split, hbij]
  have hterm_pos : ∀ k : Fin rp, 0 < 1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re := by
    intro k
    have hk_nn : 0 ≤ (S_tilde k k).re := (RCLike.nonneg_iff.mp hS_tilde.diag_nonneg).1
    positivity
  have hprod_pos : 0 < ∏ k : Fin rp, (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re) :=
    Finset.prod_pos fun k _ ↦ hterm_pos k
  have hX_det_pos : 0 < X.det.re := by
    have h := hX_pd.det_pos
    have hre : ((X.det.re : ℝ) : ℂ) = X.det := Complex.conj_eq_iff_re.mp (by
      rw [← Complex.star_def, ← Matrix.det_conjTranspose, hX_pd.isHermitian.eq])
    rw [← hre] at h
    exact_mod_cast h
  have hX_det_prod : X.det.re = ∏ j : Fin NID, (X j j).re := by
    have hlog_eq : Real.log X.det.re =
        Real.log (∏ k : Fin rp, (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re)) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have heq_div : Real.log X.det.re / Real.log 2 =
          Real.log (∏ k : Fin rp, (1 + (σ_p k ^ 2 / sigmaIDSq) * (S_tilde k k).re)) /
            Real.log 2 := by
        rw [← Real.logb, ← hX_det_eq, ← achievableRate_def, hfischer_eq,
          Real.log_prod fun k _ ↦ (hterm_pos k).ne', Finset.sum_div]
        rfl
      exact (div_left_inj₀ hlog2_pos.ne').mp heq_div
    rw [hprod_match]
    exact (Real.log_injOn_pos hX_det_pos hprod_pos) hlog_eq
  have hX_diag_mat := eq_diagonal_of_posDef_det_eq_prod hX_pd hX_det_prod
  have hStilde_diag : S_tilde = Matrix.diagonal (fun k ↦ (p_tilde k : ℂ)) := by
    ext k j
    by_cases hkj : k = j
    · subst hkj
      rw [← re_eq_of_isHermitian_diag'' hS_tilde.isHermitian k, hdiag_eq k,
        Matrix.diagonal_apply_eq]
    · simp only [Matrix.diagonal_apply_ne _ hkj]
      by_cases hσk : 0 < σ_p k
      · by_cases hσj : 0 < σ_p j
        · have hk_lt : (k : ℕ) < NID := by
            by_contra hge
            exact hσk.ne' (hσ_zero k (not_lt.mp hge))
          have hj_lt : (j : ℕ) < NID := by
            by_contra hge
            exact hσj.ne' (hσ_zero j (not_lt.mp hge))
          let k' : Fin NID := ⟨k, hk_lt⟩
          let j' : Fin NID := ⟨j, hj_lt⟩
          have hkj' : k' ≠ j' := fun h ↦ hkj (Fin.ext (Fin.mk.inj h))
          have hXkj : X k' j' = 0 := by
            rw [hX_diag_mat, Matrix.diagonal_apply_ne _ hkj']
          have hDSD_kj : (D_p * S_tilde * D_pᴴ) k' j' =
              (σ_p k : ℂ) * S_tilde k j * (σ_p j : ℂ) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D_p, Matrix.of_apply, k', j']
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
              rw [Finset.sum_eq_single k]
              · simp
              · intro b _ hb
                have hb_ne : (k : ℕ) ≠ (b : ℕ) := fun heq ↦ hb (Fin.ext heq.symm)
                simp [hb_ne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · intro b _ hb
              have hb_ne : (j : ℕ) ≠ (b : ℕ) := fun heq ↦ hb (Fin.ext heq.symm)
              simp [hb_ne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          simp only [X, Matrix.add_apply, Matrix.one_apply_ne hkj', zero_add, Matrix.smul_apply,
            smul_eq_mul, hDSD_kj] at hXkj
          have h1 : ((1 / sigmaIDSq : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (one_div_ne_zero hsigmaID.ne')
          have h2 : (σ_p k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσk.ne'
          have h3 : (σ_p j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσj.ne'
          rcases mul_eq_zero.mp hXkj with h10 | hrest
          · exact absurd h10 h1
          · rcases mul_eq_zero.mp hrest with h23 | h30
            · rcases mul_eq_zero.mp h23 with h20 | hs0
              · exact absurd h20 h2
              · exact hs0
            · exact absurd h30 h3
        · have hσj0 : σ_p j = 0 :=
            le_antisymm (not_lt.mp hσj) ((Matrix.toEuclideanLin H_bar).singularValues_nonneg j)
          have hpj0 : (S_tilde j j).re = 0 := by rw [hdiag_eq j]; simp [p_tilde, hσj0]
          exact (posSemidef_offDiag_eq_zero_of_diag_re_eq_zero hS_tilde hpj0 k).2
      · have hσk0 : σ_p k = 0 :=
          le_antisymm (not_lt.mp hσk) ((Matrix.toEuclideanLin H_bar).singularValues_nonneg k)
        have hpk0 : (S_tilde k k).re = 0 := by rw [hdiag_eq k]; simp [p_tilde, hσk0]
        exact (posSemidef_offDiag_eq_zero_of_diag_re_eq_zero hS_tilde hpk0 j).1
  have hShat_eq : S_hat = S_hat_opt := by
    calc S_hat = (Vm * Vmᴴ) * S_hat * (Vm * Vmᴴ) := by
          rw [hV_right, Matrix.one_mul, Matrix.mul_one]
      _ = Vm * S_tilde * Vmᴴ := by simp only [S_tilde, Vm, Matrix.mul_assoc]
      _ = S_hat_opt := by rw [hStilde_diag]
  rw [hS11_recover, hShat_eq, hopt_def]

/-- Global optimality of `dualOptCovZeroExt`
(`S^* = Q^{\overline{null}} S_{11}^* (Q^{\overline{null}})^H`)
and characterization of all maximizers of `L(·, λ, ν, Z)` over `S ⪰ 0` when
`(λ, ν, Z) ∈ p1DualDomain`. -/
theorem isMaxOn_p1Lagrangian_dualOptCovZeroExt {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) (sigmaSSq : ℝ) {sigmaIDSq : ℝ} (hsigmaID : 0 < sigmaIDSq)
    (P GammaEH GammaS : ℝ) {lam nu : ℝ} {Z : Matrix (Fin 2) (Fin 2) ℂ}
    (hZ : Z.IsHermitian)
    (hD : (compositeMatrix NS H_EH theta lam nu Z).PosSemidef)
    (hrange : LinearMap.range H_IDᴴ.mulVecLin ≤
      LinearMap.range (compositeMatrix NS H_EH theta lam nu Z).mulVecLin) :
    let hDh := isHermitian_compositeMatrix NS H_EH theta lam nu hZ
    let S_star := dualOptCovZeroExt H_ID sigmaIDSq hDh
    IsMaxOn (fun S ↦ p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS S lam nu Z) {S | S.PosSemidef} S_star ∧
    ∀ {S : Matrix (Fin M) (Fin M) ℂ}, S.PosSemidef →
      (p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS S lam nu Z =
        p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS S_star
          lam nu Z ↔
        (compositeQNonnull hDh)ᴴ * S * compositeQNonnull hDh =
          dualSubspaceOptCov H_ID sigmaIDSq hDh) := by
  intro hDh S_star
  let D := compositeMatrix NS H_EH theta lam nu Z
  let Q1 := compositeQNonnull hDh
  let Q0 := compositeQNull hDh
  let Sigma := compositeSigmaNonnull hDh
  have hQ1_orth : Q1ᴴ * Q1 = 1 := conjTranspose_compositeQNonnull_mul_self hDh
  have hcomp : Q1 * Q1ᴴ + Q0 * Q0ᴴ = 1 := compositeQNonnull_outer_add_compositeQNull_outer hDh
  have hD_spec : D = Q1 * Sigma * Q1ᴴ := eq_compositeQNonnull_mul_sigma_mul_conjTranspose hD
  have hHQ0 : H_ID * Q0 = 0 := mul_compositeQNull_eq_zero_of_range_le hD hrange
  have hQ0H : Q0ᴴ * H_IDᴴ = 0 := by
    rw [← Matrix.conjTranspose_mul, hHQ0, Matrix.conjTranspose_zero]
  have hred_eval : ∀ S : Matrix (Fin M) (Fin M) ℂ,
      let S11 := Q1ᴴ * S * Q1
      p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS S lam nu Z =
        (achievableRate (H_ID * Q1) sigmaIDSq S11 - ((Sigma * S11).trace).re) +
          (-lam * GammaEH + nu * P - (Z 0 0).re *
            (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS))) := by
    intro S S11
    rw [p1Lagrangian_def]
    change achievableRate H_ID sigmaIDSq S - ((D * S).trace).re - lam * GammaEH + nu * P -
      (Z 0 0).re * (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS)) = _
    have hS_decomp : S = Q1 * S11 * Q1ᴴ + Q1 * (Q1ᴴ * S * Q0) * Q0ᴴ +
        Q0 * (Q0ᴴ * S * Q1) * Q1ᴴ + Q0 * (Q0ᴴ * S * Q0) * Q0ᴴ := by
      calc S = 1 * S * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Q1 * Q1ᴴ + Q0 * Q0ᴴ) * S * (Q1 * Q1ᴴ + Q0 * Q0ᴴ) := by rw [hcomp]
        _ = Q1 * S11 * Q1ᴴ + Q1 * (Q1ᴴ * S * Q0) * Q0ᴴ +
              Q0 * (Q0ᴴ * S * Q1) * Q1ᴴ + Q0 * (Q0ᴴ * S * Q0) * Q0ᴴ := by
            simp only [S11, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
            abel
    have hHSH : H_ID * S * H_IDᴴ = (H_ID * Q1) * S11 * (H_ID * Q1)ᴴ := by
      conv_lhs => rw [hS_decomp]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      have ht1 : H_ID * (Q1 * (Q1ᴴ * (S * (Q0 * (Q0ᴴ * H_IDᴴ))))) = 0 := by
        rw [hQ0H, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero,
          Matrix.mul_zero, Matrix.mul_zero]
      have ht2 : H_ID * (Q0 * (Q0ᴴ * (S * (Q1 * (Q1ᴴ * H_IDᴴ))))) = 0 := by
        rw [← Matrix.mul_assoc H_ID Q0, hHQ0, Matrix.zero_mul]
      have ht3 : H_ID * (Q0 * (Q0ᴴ * (S * (Q0 * (Q0ᴴ * H_IDᴴ))))) = 0 := by
        rw [← Matrix.mul_assoc H_ID Q0, hHQ0, Matrix.zero_mul]
      rw [ht1, ht2, ht3, add_zero, add_zero, add_zero, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hDS : (D * S).trace = (Sigma * S11).trace := by
      calc (D * S).trace
          = ((Q1 * Sigma * Q1ᴴ) * S).trace := by rw [hD_spec]
        _ = (Q1 * (Sigma * (Q1ᴴ * S))).trace := by simp only [Matrix.mul_assoc]
        _ = ((Sigma * (Q1ᴴ * S)) * Q1).trace := Matrix.trace_mul_comm _ _
        _ = (Sigma * S11).trace := by simp only [S11, Matrix.mul_assoc]
    have hrate_eq : achievableRate H_ID sigmaIDSq S = achievableRate (H_ID * Q1) sigmaIDSq S11 := by
      rw [achievableRate_def, achievableRate_def, idNoisePlusSignal_def, idNoisePlusSignal_def,
        hHSH]
    rw [hrate_eq, hDS]
    ring
  have hS_star_11 : Q1ᴴ * S_star * Q1 = dualSubspaceOptCov H_ID sigmaIDSq hDh := by
    calc Q1ᴴ * (Q1 * dualSubspaceOptCov H_ID sigmaIDSq hDh * Q1ᴴ) * Q1
        = (Q1ᴴ * Q1) * dualSubspaceOptCov H_ID sigmaIDSq hDh * (Q1ᴴ * Q1) := by
          simp only [Matrix.mul_assoc]
      _ = dualSubspaceOptCov H_ID sigmaIDSq hDh := by
          rw [hQ1_orth, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fun S hS ↦ ?_, fun {S} hS ↦ ?_⟩
  · change p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS S lam nu Z ≤
      p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS S_star lam nu Z
    rw [hred_eval S, hred_eval S_star, hS_star_11]
    have hS11 : (Q1ᴴ * S * Q1).PosSemidef := by
      simpa [Matrix.mul_assoc] using hS.conjTranspose_mul_mul_same Q1
    linarith [(isMaxOn_and_unique_dualSubspaceOptCov H_ID hsigmaID hD hS11).1]
  · rw [hred_eval S, hred_eval S_star, hS_star_11]
    have hS11 : (Q1ᴴ * S * Q1).PosSemidef := by
      simpa [Matrix.mul_assoc] using hS.conjTranspose_mul_mul_same Q1
    have hiff := (isMaxOn_and_unique_dualSubspaceOptCov H_ID hsigmaID hD hS11).2
    constructor
    · intro heq; exact hiff.mp (by linarith)
    · intro heq; rw [heq]

private lemma det_one_add_smul_vecMulVec_self {N : ℕ} (c : ℂ) (u : Fin N → ℂ) :
    (1 + c • Matrix.vecMulVec u (star u)).det = 1 + c * (star u ⬝ᵥ u) := by
  have hrep : c • Matrix.vecMulVec u (star u) =
      Matrix.replicateCol Unit (c • u) * Matrix.replicateRow Unit (star u) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.mul_apply]
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hrep, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]

/-- Under `0 < σ_ID²` and Hermitian `Z`, the dual Lagrangian `L(S, λ, ν, Z)` is bounded above
over `S ⪰ 0` if and only if `D ⪰ 0` and `R(H_ID^H) ⊆ R(D)`. -/
theorem dualFunc_bddAbove_iff {NID NEH M : ℕ} (NS : ℕ)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (theta : ℝ) (alpha : ℂ) (L : ℕ) {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaID : 0 < sigmaIDSq) {lam nu : ℝ} {Z : Matrix (Fin 2) (Fin 2) ℂ}
    (hZ : Z.IsHermitian) :
    BddAbove ((fun S ↦ p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
      GammaEH GammaS S lam nu Z) '' {S | S.PosSemidef}) ↔
    (compositeMatrix NS H_EH theta lam nu Z).PosSemidef ∧
      LinearMap.range H_IDᴴ.mulVecLin ≤
        LinearMap.range (compositeMatrix NS H_EH theta lam nu Z).mulVecLin := by
  let D := compositeMatrix NS H_EH theta lam nu Z
  have hDh : D.IsHermitian := isHermitian_compositeMatrix NS H_EH theta lam nu hZ
  let constTerm : ℝ := -lam * GammaEH + nu * P -
    (Z 0 0).re * (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ) * GammaS))
  constructor
  · rintro ⟨B, hB⟩
    have hD_psd : D.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hDh, fun v ↦ RCLike.nonneg_iff.mpr ⟨?_, ?_⟩⟩
      · by_contra hneg
        rw [not_le] at hneg
        set c : ℝ := (star v ⬝ᵥ (D *ᵥ v)).re
        have hc_neg : c < 0 := hneg
        let t : ℝ := (|B - constTerm| + 1) / (-c)
        have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hc_neg)
        let S_t : Matrix (Fin M) (Fin M) ℂ := (t : ℂ) • Matrix.vecMulVec v (star v)
        have hS_t : S_t.PosSemidef :=
          (Matrix.posSemidef_vecMulVec_self_star v).smul (RCLike.ofReal_nonneg.mpr ht_pos.le)
        have hrate_nn : 0 ≤ achievableRate H_ID sigmaIDSq S_t :=
          achievableRate_nonneg H_ID hsigmaID hS_t
        have htr_eq : ((D * S_t).trace).re = t * c := by
          dsimp only [S_t]
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
            Matrix.trace_mul_comm D, trace_vecMulVec_mul]
        have hL_ge : B + 1 ≤
            p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
              GammaEH GammaS S_t lam nu Z := by
          have hrew : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
              GammaEH GammaS S_t lam nu Z =
              achievableRate H_ID sigmaIDSq S_t - ((D * S_t).trace).re + constTerm := by
            rw [p1Lagrangian_def]
            dsimp only [D, constTerm]
            ring
          rw [hrew, htr_eq]
          have hcancel : -(t * c) = |B - constTerm| + 1 := by
            have h1 : t * (-c) = |B - constTerm| + 1 :=
              div_mul_cancel₀ _ (neg_pos.mpr hc_neg).ne'
            linarith
          linarith [le_abs_self (B - constTerm)]
        have hle_B : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
            S_t lam nu Z ≤ B := hB ⟨S_t, hS_t, rfl⟩
        linarith
      · exact Complex.conj_eq_iff_im.mp (hDh.star_dotProduct_mulVec_comm v v)
    have hker : ∀ w : Fin M → ℂ, D *ᵥ w = 0 → H_ID *ᵥ w = 0 := by
      intro w hDw
      let u : Fin NID → ℂ := H_ID *ᵥ w
      by_contra hu_ne
      have hu_norm_pos : 0 < (star u ⬝ᵥ u).re := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
        have hsum : (star u ⬝ᵥ u).re = ∑ i : Fin NID, Complex.normSq (u i) := by
          simp [dotProduct, Complex.normSq_apply]
        rw [hsum]
        exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
      have hu_norm_real : ((star u ⬝ᵥ u).re : ℂ) = star u ⬝ᵥ u := by
        have hsum : star u ⬝ᵥ u = ((∑ i : Fin NID, Complex.normSq (u i) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.star_apply, star_mul_self_eq_normSq]
        rw [hsum, Complex.ofReal_re]
      let alpha_rate : ℝ := (star u ⬝ᵥ u).re / sigmaIDSq
      have halpha_pos : 0 < alpha_rate := div_pos hu_norm_pos hsigmaID
      let M_val : ℝ := max 1 (|B - constTerm| + 1)
      let t : ℝ := (2 ^ M_val) / alpha_rate
      have ht_pos : 0 < t := div_pos (Real.rpow_pos_of_pos zero_lt_two M_val) halpha_pos
      let S_t : Matrix (Fin M) (Fin M) ℂ := (t : ℂ) • Matrix.vecMulVec w (star w)
      have hS_t : S_t.PosSemidef :=
        (Matrix.posSemidef_vecMulVec_self_star w).smul (RCLike.ofReal_nonneg.mpr ht_pos.le)
      have htr0 : ((D * S_t).trace).re = 0 := by
        dsimp only [S_t]
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
          Matrix.trace_mul_comm D, trace_vecMulVec_mul, hDw, dotProduct_zero, Complex.zero_re,
          mul_zero]
      have hHSH : H_ID * S_t * H_IDᴴ = (t : ℂ) • Matrix.vecMulVec u (star u) := by
        ext i j
        simp only [S_t, u, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
          dotProduct, Pi.star_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      have hdet_eq : (idNoisePlusSignal H_ID sigmaIDSq S_t).det.re = 1 + t * alpha_rate := by
        rw [idNoisePlusSignal_def, hHSH, smul_smul, det_one_add_smul_vecMulVec_self,
          ← hu_norm_real, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.add_re,
          Complex.one_re, Complex.ofReal_re]
        dsimp only [alpha_rate]
        ring
      have hrate_ge : M_val ≤ achievableRate H_ID sigmaIDSq S_t := by
        rw [achievableRate_def, hdet_eq]
        have h2pow : (2 : ℝ) ^ M_val ≤ 1 + t * alpha_rate := by
          have hcancel : t * alpha_rate = (2 : ℝ) ^ M_val := div_mul_cancel₀ _ halpha_pos.ne'
          linarith
        calc M_val = Real.logb 2 ((2 : ℝ) ^ M_val) :=
              (Real.logb_rpow zero_lt_two (by norm_num)).symm
          _ ≤ Real.logb 2 (1 + t * alpha_rate) :=
              (Real.logb_le_logb one_lt_two (Real.rpow_pos_of_pos zero_lt_two M_val)
                (by positivity)).mpr h2pow
      have hle_B : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          S_t lam nu Z ≤ B := hB ⟨S_t, hS_t, rfl⟩
      have hL_eq : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
          S_t lam nu Z = achievableRate H_ID sigmaIDSq S_t + constTerm := by
        have hrew : p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P
            GammaEH GammaS S_t lam nu Z =
            achievableRate H_ID sigmaIDSq S_t - ((D * S_t).trace).re + constTerm := by
          rw [p1Lagrangian_def]
          dsimp only [D, constTerm]
          ring
        rw [hrew, htr0, sub_zero]
      have hM_ge : |B - constTerm| + 1 ≤ M_val := le_max_right 1 _
      linarith [le_abs_self (B - constTerm)]
    have hrange : LinearMap.range H_IDᴴ.mulVecLin ≤ LinearMap.range D.mulVecLin := by
      rintro _ ⟨y, rfl⟩
      change ∃ x : Fin M → ℂ, D *ᵥ x = H_IDᴴ *ᵥ y
      let z : Fin M → ℂ := H_IDᴴ *ᵥ y
      let U : Matrix (Fin M) (Fin M) ℂ := hDh.eigenvectorUnitary
      have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hDh.eigenvectorUnitary.property
      have hU_right : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hDh.eigenvectorUnitary.property
      let d_eig : Fin M → ℝ := hDh.eigenvalues
      let d_pinv : Fin M → ℂ := fun i ↦ if d_eig i = 0 then 0 else ((1 / d_eig i : ℝ) : ℂ)
      let x : Fin M → ℂ := (U * Matrix.diagonal d_pinv * Uᴴ) *ᵥ z
      refine ⟨x, ?_⟩
      have hspec : D = U * Matrix.diagonal (fun i ↦ (d_eig i : ℂ)) * Uᴴ := by
        have hs := hDh.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hs
        exact hs
      have hDx : D *ᵥ x = (U * Matrix.diagonal (fun i ↦ (d_eig i : ℂ) * d_pinv i) * Uᴴ) *ᵥ z := by
        dsimp only [x]
        rw [Matrix.mulVec_mulVec]
        congr 1
        calc D * (U * Matrix.diagonal d_pinv * Uᴴ)
            = U * Matrix.diagonal (fun i ↦ (d_eig i : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal d_pinv * Uᴴ := by
              rw [hspec]; simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i ↦ (d_eig i : ℂ)) * Matrix.diagonal d_pinv) * Uᴴ := by
              rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i ↦ (d_eig i : ℂ) * d_pinv i) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
      have hUz : ∀ i : Fin M, ((d_eig i : ℂ) * d_pinv i) * (Uᴴ *ᵥ z) i = (Uᴴ *ᵥ z) i := by
        intro i
        by_cases hdi : d_eig i = 0
        · let qi : Fin M → ℂ := ⇑(hDh.eigenvectorBasis i)
          have hDqi : D *ᵥ qi = 0 := by
            rw [hDh.mulVec_eigenvectorBasis i]
            change (d_eig i : ℂ) • qi = 0
            rw [hdi]; simp
          have hHqi : H_ID *ᵥ qi = 0 := hker qi hDqi
          have hUzi : (Uᴴ *ᵥ z) i = 0 := by
            have hcol : ∀ r : Fin M, U r i = qi r := fun r ↦
              Matrix.IsHermitian.eigenvectorUnitary_apply hDh r i
            have h1 : (Uᴴ *ᵥ z) i = star qi ⬝ᵥ (H_IDᴴ *ᵥ y) := by
              simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hcol, z]
            have h2 : star qi ⬝ᵥ (H_IDᴴ *ᵥ y) = star (H_ID *ᵥ qi) ⬝ᵥ y :=
              (dotProduct_mulVec_conjTranspose H_ID qi y).symm
            rw [h1, h2, hHqi, star_zero, zero_dotProduct]
          rw [hUzi, mul_zero]
        · dsimp only [d_pinv]
          simp only [hdi, ↓reduceIte]
          rw [← Complex.ofReal_mul, mul_one_div_cancel hdi, Complex.ofReal_one, one_mul]
      rw [hDx]
      calc (U * Matrix.diagonal (fun i ↦ (d_eig i : ℂ) * d_pinv i) * Uᴴ) *ᵥ z
          = U *ᵥ (Matrix.diagonal (fun i ↦ (d_eig i : ℂ) * d_pinv i) *ᵥ (Uᴴ *ᵥ z)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U *ᵥ (Uᴴ *ᵥ z) := by
            congr 1
            ext i
            rw [Matrix.mulVec_diagonal, hUz i]
        _ = (U * Uᴴ) *ᵥ z := Matrix.mulVec_mulVec z U Uᴴ
        _ = z := by rw [hU_right, Matrix.one_mulVec]
    exact ⟨hD_psd, hrange⟩
  · rintro ⟨hD_psd, hrange⟩
    have hmax := (isMaxOn_p1Lagrangian_dualOptCovZeroExt NS H_ID H_EH theta alpha L sigmaSSq
      hsigmaID P GammaEH GammaS hZ hD_psd hrange).1
    refine ⟨p1Lagrangian NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS
      (dualOptCovZeroExt H_ID sigmaIDSq hDh) lam nu Z, ?_⟩
    rintro _ ⟨S, hS, rfl⟩
    exact hmax hS

/-- Weak duality between Problem `(P1)` and Dual Problem `(D1)` on `p1DualDomain`:
for every `S ∈ p1Feasible` and `(λ, ν, Z) ∈ p1DualDomain`, `R(S) ≤ g(λ, ν, Z)`. -/
theorem weak_duality_p1_of_mem_p1DualDomain {NID NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hsigmaID : 0 < sigmaIDSq) (hGammaS : 0 < GammaS)
    {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S ∈ p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS)
    {lam nu : ℝ} {Z : Matrix (Fin 2) (Fin 2) ℂ}
    (hd : (lam, nu, Z) ∈ p1DualDomain NS H_ID H_EH theta) :
    achievableRate H_ID sigmaIDSq S ≤
      p1DualFunc NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS lam nu Z :=
  weak_duality_p1 NS hNS hL H_ID H_EH hcos halpha hsigmaS hGammaS hS hd.1 hd.2.1 hd.2.2.1
    ((dualFunc_bddAbove_iff NS H_ID H_EH theta alpha L hsigmaID hd.2.2.1.isHermitian).mpr
      ⟨hd.2.2.2.1, hd.2.2.2.2⟩)

/-- Weak duality between optimal values of Problem `(P1)` and Dual Problem `(D1)`:
whenever both primal and dual feasible sets are nonempty, `p1OptVal ≤ p1DualOptVal`. -/
theorem p1OptVal_le_p1DualOptVal {NID NEH M L : ℕ} (NS : ℕ)
    (hNS : 1 < NS) (hL : 0 < L)
    (H_ID : Matrix (Fin NID) (Fin M) ℂ) (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq sigmaIDSq P GammaEH GammaS : ℝ}
    (hsigmaS : 0 < sigmaSSq) (hsigmaID : 0 < sigmaIDSq) (hGammaS : 0 < GammaS)
    (hP_ne : (p1Feasible NS H_EH theta alpha L sigmaSSq P GammaEH GammaS).Nonempty)
    (hD_ne : (p1DualDomain NS H_ID H_EH theta).Nonempty) :
    p1OptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS ≤
      p1DualOptVal NS H_ID H_EH theta alpha L sigmaSSq sigmaIDSq P GammaEH GammaS := by
  refine csSup_le (hP_ne.image _) ?_
  rintro _ ⟨S, hS, rfl⟩
  refine le_csInf (hD_ne.image _) ?_
  rintro _ ⟨⟨lam, nu, Z⟩, hd, rfl⟩
  exact weak_duality_p1_of_mem_p1DualDomain NS hNS hL H_ID H_EH hcos halpha
    hsigmaS hsigmaID hGammaS hS hd

end DualMaximizerAndLemma1

end Papers.arxiv_2210_16716
