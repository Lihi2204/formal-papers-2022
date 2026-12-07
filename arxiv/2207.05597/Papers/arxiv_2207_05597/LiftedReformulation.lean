module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Yong Xia, Jinyang Zheng, "On
   globally solving nonconvex trust region subproblem via projected gradient method",
   arXiv:2207.05597, https://arxiv.org/abs/2207.05597. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05597.Optimality

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convex Reformulation (C), Lifted $2n$-Dimensional Reformulation (D), and Second-Order Optimality

Equivalence of `(TRS)` with the eigenvalue-shifted convex relaxation `(C)` and recovery formula
(Lemma 3.1), equivalence of `(TRS)` with the lifted $2n$-dimensional `(TRS)` reformulation `(D)`
and explicit recovery in both `ỹ = 0` and `ỹ ≠ 0` regimes (Theorem 3.2), and absence of
non-global second-order stationary points for `(D)` (Proposition 3.3).

## Main declarations

- **Convex relaxation `(C)` (Lemma 3.1)**: `trsOptVal_eq_convexReformOptVal`,
  `isTrsGlobalMin_recovery_of_convexReform`,
  `isTrsGlobalMin_recovery_of_convexReform_unaligned_false`.
- **Lifted spectral & norm properties**: `liftMat_isHermitian`, `minEig_liftMat`,
  `opNormMat_liftMat`.
- **Lifted reformulation `(D)` & solution recovery (Theorem 3.2)**:
  `trsOptVal_eq_liftedOptVal`, `isTrsGlobalMin_recoverTrsSol`.
- **Second-order stationary points of `(D)` (Proposition 3.3)**:
  `isLiftedGlobalMin_of_isLiftedSecondOrderStationary`.

## Source correspondence

- `TRS_Solving_0711.tex` (`arXiv:2207.05597v1`):
  - Lemma 3.1 (lines 302–308, Equation `(3.1)`): `trsOptVal_eq_convexReformOptVal`,
    `isTrsGlobalMin_recovery_of_convexReform`,
    `isTrsGlobalMin_recovery_of_convexReform_unaligned_false`.
  - Theorem 3.2 (lines 343–354, Equation `(3.3)`): `trsOptVal_eq_liftedOptVal`,
    `isTrsGlobalMin_recoverTrsSol`.
  - Proposition 3.3 (lines 407–409): `isLiftedGlobalMin_of_isLiftedSecondOrderStationary`.

## Formalization Notes

- In Lemma 3.1 (`TRS_Solving_0711.tex:302-308`), the recovery formula `(3.1)` is printed for an
  arbitrary `λ₁`-eigenvector `v₁`, which fails when `cᵀ v₁ > 0` and `‖x̃‖ = 1` with positive
  multiplier. `isTrsGlobalMin_recovery_of_convexReform` adds the necessary sign-alignment
  hypothesis `dotProduct c v1 ≤ 0` (always achievable by replacing `v₁` with `-v₁`, without
  excluding any `(TRS)` instance), and `isTrsGlobalMin_recovery_of_convexReform_unaligned_false`
  formalizes the 1D counterexample (`H = (-1)`, `c = (1)`, `x̃ = (-1)`, `v₁ = (1)`).
-/

public section

open Matrix Set
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2207_05597

/-! ### Recovery Algebra and Lemma 3.1 (Convex Relaxation (C)) -/

section ConvexReformulation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma recoverTrsSol_norm_eq_one {x y : EuclideanSpace ℝ ι} (hx : ‖x‖ ≤ 1) (hy : y ≠ 0) :
    ‖recoverTrsSol x y‖ = 1 := by
  rw [recoverTrsSol_of_ne_zero hy]
  set xy := inner ℝ x y
  set yy := inner ℝ y y
  set xx := inner ℝ x x
  have hyy_pos : 0 < yy := real_inner_self_pos.mpr hy
  have hxx_le1 : xx ≤ 1 := by
    rw [show xx = ‖x‖ ^ 2 from real_inner_self_eq_norm_sq x]
    nlinarith [norm_nonneg x]
  have hdisc_nn : 0 ≤ xy ^ 2 + yy * (1 - xx) := by positivity
  set θ := (Real.sqrt (xy ^ 2 + yy * (1 - xx)) - xy) / yy
  have hθ_quad : θ ^ 2 * yy + 2 * θ * xy = 1 - xx := by
    dsimp [θ]
    have hsq : Real.sqrt (xy ^ 2 + yy * (1 - xx)) ^ 2 = xy ^ 2 + yy * (1 - xx) :=
      Real.sq_sqrt hdisc_nn
    field_simp [hyy_pos.ne']
    linarith
  have hnorm_sq : ‖x + θ • y‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h1 : ‖x‖ ^ 2 = xx := (real_inner_self_eq_norm_sq x).symm
    have h2 : ‖y‖ ^ 2 = yy := (real_inner_self_eq_norm_sq y).symm
    rw [h1, h2]
    linarith
  nlinarith [norm_nonneg (x + θ • y)]

omit [DecidableEq ι] in
lemma recoverTrsSol_mem_unitBall {x y : EuclideanSpace ℝ ι} (hx : x ∈ unitBall ι) :
    recoverTrsSol x y ∈ unitBall ι := by
  by_cases hy : y = 0
  · rwa [recoverTrsSol_of_eq_zero hy]
  · simp only [mem_unitBall_iff] at hx ⊢
    exact (recoverTrsSol_norm_eq_one hx hy).le

lemma convexReformObj_eq_shifted_trsObj {H : Matrix ι ι ℝ} (_hH : H.IsHermitian)
    (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    convexReformObj H c x =
      trsObj (H - (2 * min (minEig H / 2) 0) • 1) c x + min (minEig H / 2) 0 := by
  rw [convexReformObj_def, trsObj_def, trsObj_def]
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    norm_euclidean_sq]
  ring

lemma convexReformObj_le_trsObj (H : Matrix ι ι ℝ) (c : ι → ℝ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ unitBall ι) :
    convexReformObj H c x ≤ trsObj H c x := by
  simp only [mem_unitBall_iff] at hx
  rw [convexReformObj_def]
  have hmin : min (minEig H / 2) 0 ≤ 0 := min_le_right _ _
  have hball : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  nlinarith

lemma convexReformObj_eq_trsObj_of_norm_eq_one (H : Matrix ι ι ℝ) (c : ι → ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1) :
    convexReformObj H c x = trsObj H c x := by
  simp [convexReformObj_def, hx]

/-- **Lemma 3.1, part 1**: explicit recovery of a global minimizer of
`(TRS)` from any optimal solution `x̃` of `(C)` when `λ₁ < 0` and `v₁` is a `λ₁`-eigenvector
aligned with `-c` (`cᵀ v₁ ≤ 0`). -/
theorem isTrsGlobalMin_recovery_of_convexReform [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) {c : ι → ℝ} (hlam1 : minEig H < 0)
    {xTilde : EuclideanSpace ℝ ι} (hxTilde : IsConvexReformGlobalMin H c xTilde)
    {v1 : ι → ℝ} (hv1_ne : v1 ≠ 0) (hv1_eig : H.mulVec v1 = minEig H • v1)
    (hv1_align : dotProduct c v1 ≤ 0) :
    IsTrsGlobalMin H c (recoverTrsSol xTilde (WithLp.toLp 2 v1)) ∧
      trsObj H c (recoverTrsSol xTilde (WithLp.toLp 2 v1)) ≤ convexReformObj H c xTilde := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 v1
  have hv_ne : v ≠ 0 := by
    intro h0; apply hv1_ne; ext i; exact congrFun (congrArg WithLp.ofLp h0) i
  let xStar := recoverTrsSol xTilde v
  have hxTilde_norm : ‖xTilde‖ ≤ 1 := (mem_unitBall_iff ι xTilde).mp hxTilde.1
  have hxStar_norm : ‖xStar‖ = 1 := recoverTrsSol_norm_eq_one hxTilde_norm hv_ne
  have hmin_eq : min (minEig H / 2) 0 = minEig H / 2 := min_eq_left (by linarith)
  let Hshift := H - minEig H • 1
  have hHshift : Hshift.IsHermitian := by
    simpa [Hshift, sub_eq_add_neg, neg_smul] using shifted_isHermitian hH (-minEig H)
  have hconv_id : ∀ z : EuclideanSpace ℝ ι,
      convexReformObj H c z = trsObj Hshift c z + minEig H / 2 := by
    intro z
    have hc := convexReformObj_eq_shifted_trsObj hH c z
    rw [hmin_eq] at hc
    convert hc using 3
    ext i j
    by_cases hij : i = j
    · simp [Hshift, hij]; ring
    · simp [Hshift, hij]
  have hxTilde_shift : IsTrsGlobalMin Hshift c xTilde := by
    refine ⟨hxTilde.1, fun y hy ↦ ?_⟩
    have h1 := hxTilde.2 y hy
    rw [hconv_id, hconv_id] at h1
    linarith
  obtain ⟨lam, hKKT, _⟩ := exists_kkt_ge_neg_minEig_of_isTrsGlobalMin hHshift hxTilde_shift
  have hobj_le : trsObj H c xStar ≤ convexReformObj H c xTilde := by
    rcases lt_or_eq_of_le hxTilde_norm with hx_lt | hx_eq
    · have hlam0 : lam = 0 :=
        (mul_eq_zero.mp hKKT.compl).resolve_right (by linarith)
      have hstat := hKKT.stationarity
      rw [hlam0, zero_smul, add_zero] at hstat
      have hgrad_xTilde : trsGrad H c xTilde = minEig H • xTilde := by
        ext i
        have hi := congrFun hstat i
        simp only [Hshift, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Pi.neg_apply] at hi
        rw [trsGrad_apply]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        linarith
      dsimp [xStar]
      rw [recoverTrsSol_of_ne_zero hv_ne]
      set θ := (Real.sqrt ((inner ℝ xTilde v) ^ 2 + inner ℝ v v * (1 - inner ℝ xTilde xTilde)) -
        inner ℝ xTilde v) / inner ℝ v v
      have hsub := trsObj_sub_eq hH c xTilde (xTilde + θ • v)
      have hxStar_sub : (xTilde + θ • v) - xTilde = θ • v := add_sub_cancel_left xTilde (θ • v)
      have hxStar_ofLp : (xTilde + θ • v).ofLp - xTilde.ofLp = θ • v1 := by
        ext i; simp [v]
      rw [hxStar_sub, hgrad_xTilde, real_inner_smul_left, real_inner_smul_right, hxStar_ofLp,
        mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1_eig,
        dotProduct_smul, smul_eq_mul, ← norm_euclidean_sq] at hsub
      have hnorm_diff : 1 - ‖xTilde‖ ^ 2 = 2 * θ * inner ℝ xTilde v + θ ^ 2 * ‖v‖ ^ 2 := by
        have h1 : ‖xStar‖ ^ 2 = ‖xTilde + θ • v‖ ^ 2 := by
          simp [xStar, recoverTrsSol_of_ne_zero hv_ne, θ]
        rw [hxStar_norm, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs] at h1
        linarith
      rw [convexReformObj_def, hmin_eq, hnorm_diff]
      linarith
    · -- Boundary minimizer `‖xTilde‖ = 1`
      have hxx : inner ℝ xTilde xTilde = 1 := by
        rw [real_inner_self_eq_norm_sq, hx_eq, one_pow]
      have hstat := hKKT.stationarity
      have hv1_ker : (Hshift + lam • 1).mulVec v1 = lam • v1 := by
        ext i
        have hi := congrFun hv1_eig i
        simp only [Hshift, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
          Pi.sub_apply] at hi ⊢
        linarith
      have hlam_inner : lam * inner ℝ xTilde v = -dotProduct c v1 := by
        have h1 : dotProduct v1 ((Hshift + lam • 1).mulVec xTilde.ofLp) = dotProduct v1 (-c) :=
          congrArg (dotProduct v1) hstat
        have hsym := dotProduct_mulVec_comm (shifted_isHermitian hHshift lam) v1 xTilde.ofLp
        rw [hsym, hv1_ker, dotProduct_smul, smul_eq_mul, dotProduct_neg, dotProduct_comm v1 c,
          dotProduct_comm xTilde.ofLp v1, ← inner_euclidean_eq_dotProduct, real_inner_comm] at h1
        exact h1
      have hlam_inner_nn : 0 ≤ lam * inner ℝ xTilde v := by linarith
      dsimp [xStar]
      rw [recoverTrsSol_of_ne_zero hv_ne, hxx, sub_self, mul_zero, add_zero,
        Real.sqrt_sq_eq_abs]
      rcases le_total 0 (inner ℝ xTilde v) with hpos_in | hneg_in
      · rw [abs_of_nonneg hpos_in, sub_self, zero_div, zero_smul, add_zero,
          convexReformObj_eq_trsObj_of_norm_eq_one H c hx_eq]
      · by_cases hlam0 : lam = 0
        · -- When `lam = 0`, `(H - minEig H • 1) xTilde = -c`, so `trsObj H c` is constant along `v`
          rw [hlam0, zero_smul, add_zero] at hstat
          set θ := (|inner ℝ xTilde v| - inner ℝ xTilde v) / inner ℝ v v
          have hsub := trsObj_sub_eq hH c xTilde (xTilde + θ • v)
          have hxStar_sub : (xTilde + θ • v) - xTilde = θ • v := add_sub_cancel_left xTilde (θ • v)
          have hxStar_ofLp : (xTilde + θ • v).ofLp - xTilde.ofLp = θ • v1 := by
            ext i; simp [v]
          have hgrad_xTilde : trsGrad H c xTilde = minEig H • xTilde := by
            ext i
            have hi := congrFun hstat i
            simp only [Hshift, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul, Pi.neg_apply] at hi
            rw [trsGrad_apply]
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            linarith
          rw [hxStar_sub, hgrad_xTilde, real_inner_smul_left, real_inner_smul_right, hxStar_ofLp,
            mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1_eig,
            dotProduct_smul, smul_eq_mul, ← norm_euclidean_sq] at hsub
          have hnorm_diff : 1 - ‖xTilde‖ ^ 2 = 2 * θ * inner ℝ xTilde v + θ ^ 2 * ‖v‖ ^ 2 := by
            have h1 : ‖xStar‖ ^ 2 = ‖xTilde + θ • v‖ ^ 2 := by
              simp [xStar, recoverTrsSol_of_ne_zero hv_ne, hx_eq, Real.sqrt_sq_eq_abs, θ]
            rw [hxStar_norm, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
              mul_pow, sq_abs] at h1
            linarith
          rw [hx_eq, one_pow, sub_self] at hnorm_diff
          rw [convexReformObj_eq_trsObj_of_norm_eq_one H c hx_eq]
          by_contra hlt
          push Not at hlt
          dsimp [v] at hsub hnorm_diff hlt
          have hzero : minEig H * (θ * inner ℝ xTilde (WithLp.toLp 2 v1)) +
              1 / 2 * (θ * (θ * (minEig H * ‖WithLp.toLp 2 v1‖ ^ 2))) = 0 := by
            linear_combination (minEig H / 2) * hnorm_diff.symm
          linarith
        · have hlam_pos : 0 < lam := lt_of_le_of_ne hKKT.lam_nonneg (Ne.symm hlam0)
          have h_in_nn : 0 ≤ inner ℝ xTilde v := nonneg_of_mul_nonneg_right hlam_inner_nn hlam_pos
          have heq0 : inner ℝ xTilde v = 0 := le_antisymm hneg_in h_in_nn
          have hθ0 : (|inner ℝ xTilde v| - inner ℝ xTilde v) / inner ℝ v v = 0 := by simp [heq0]
          rw [hθ0, zero_smul, add_zero, convexReformObj_eq_trsObj_of_norm_eq_one H c hx_eq]
  refine ⟨⟨(mem_unitBall_iff ι xStar).mpr hxStar_norm.le, fun y hy ↦ ?_⟩, hobj_le⟩
  have h1 := hxTilde.2 y hy
  have h2 := convexReformObj_le_trsObj H c hy
  linarith

/-- Counterexample showing that without the eigenvector sign-alignment condition `cᵀ v₁ ≤ 0`,
formula `(3.1)` in Lemma 3.1 (`TRS_Solving_0711.tex:305-307`) can fail to recover a global
minimizer of `(TRS)`: for `n = 1`, `H = (-1)`, `c = (1)`, `x̃ = (-1)` is the unique optimal
solution of `(C)` and `v₁ = (1)` is a `(-1)`-eigenvector of `H` with `cᵀ v₁ = 1 > 0`, yet
formula `(3.1)` yields `x* = (1)` which is not a global minimizer of `(TRS)`. -/
theorem isTrsGlobalMin_recovery_of_convexReform_unaligned_false :
    let H : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
    let c : Fin 1 → ℝ := ![1]
    let xTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    let v1 : Fin 1 → ℝ := ![1]
    H.IsHermitian ∧ minEig H < 0 ∧ IsConvexReformGlobalMin H c xTilde ∧
      v1 ≠ 0 ∧ H.mulVec v1 = minEig H • v1 ∧
      ¬ IsTrsGlobalMin H c (recoverTrsSol xTilde (WithLp.toLp 2 v1)) := by
  intro H c xTilde v1
  have hH : H.IsHermitian := by
    ext i j; fin_cases i; fin_cases j; simp [H]
  have hv1_ne : v1 ≠ 0 := by
    intro h0; have := congrFun h0 0; simp [v1] at this
  have hHv1 : H.mulVec v1 = (-1 : ℝ) • v1 := by
    ext i; fin_cases i; simp [H, v1, mulVec, dotProduct]
  have hH00 : H 0 0 = -1 := rfl
  have hc0 : c 0 = 1 := rfl
  have hx0 : xTilde.ofLp 0 = -1 := rfl
  have hv0 : v1 0 = 1 := rfl
  have hminEig : minEig H = -1 := by
    have hpsd1 : (H + (1 : ℝ) • 1).PosSemidef := by
      have hzero : H + (1 : ℝ) • 1 = 0 := by
        ext i j; fin_cases i; fin_cases j; simp [H]
      rw [hzero]; exact Matrix.PosSemidef.zero
    have hge : -1 ≤ minEig H := by
      have h1 := (shifted_posSemidef_iff_ge_neg_minEig hH 1).mp hpsd1
      linarith
    have hle : minEig H ≤ -1 := by
      have hpsd2 : (H + (-minEig H) • 1).PosSemidef :=
        (shifted_posSemidef_iff_ge_neg_minEig hH (-minEig H)).mpr (le_refl _)
      have hdot := hpsd2.dotProduct_mulVec_nonneg v1
      rw [add_mulVec, smul_mulVec, one_mulVec, hHv1, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
      have hvv : star v1 ⬝ᵥ v1 = 1 := by
        simp only [star_trivial, dotProduct, Fin.sum_univ_one, Fin.isValue, hv0, mul_one]
      rw [hvv] at hdot
      linarith
    exact le_antisymm hle hge
  have hxTilde_mem : xTilde ∈ unitBall (Fin 1) := by
    rw [mem_unitBall_iff]
    have hsq : ‖xTilde‖ ^ 2 = 1 := by
      rw [norm_euclidean_sq]
      simp only [dotProduct, Fin.sum_univ_one, Fin.isValue, hx0]
      norm_num
    nlinarith [norm_nonneg xTilde]
  have hxTilde_conv : IsConvexReformGlobalMin H c xTilde := by
    refine ⟨hxTilde_mem, fun y hy ↦ ?_⟩
    rw [mem_unitBall_iff] at hy
    have hy_sq : y.ofLp 0 ^ 2 ≤ 1 := by
      have hnsq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      rw [norm_euclidean_sq] at hnsq
      have hdot : dotProduct y.ofLp y.ofLp = y.ofLp 0 ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_one, Fin.isValue]; ring
      linarith
    have hy_ge : -1 ≤ y.ofLp 0 := by nlinarith
    rw [convexReformObj_def, convexReformObj_def, hminEig]
    have hmin_eq : min ((-1 : ℝ) / 2) 0 = -1 / 2 := min_eq_left (by norm_num)
    rw [hmin_eq, trsObj_def, trsObj_def, norm_euclidean_sq, norm_euclidean_sq]
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, hH00, hc0, hx0]
    linarith
  have hv_ne : WithLp.toLp 2 v1 ≠ 0 := by
    intro h0; apply hv1_ne; ext i; exact congrFun (congrArg WithLp.ofLp h0) i
  have hrec : recoverTrsSol xTilde (WithLp.toLp 2 v1) = WithLp.toLp 2 ![1] := by
    rw [recoverTrsSol_of_ne_zero hv_ne]
    have hin1 : inner ℝ xTilde (WithLp.toLp 2 v1) = -1 := by
      rw [inner_euclidean_eq_dotProduct]
      simp only [dotProduct, Fin.sum_univ_one, Fin.isValue, hx0, hv0]
      norm_num
    have hin2 : inner ℝ (WithLp.toLp 2 v1) (WithLp.toLp 2 v1) = 1 := by
      rw [inner_euclidean_eq_dotProduct]
      simp only [dotProduct, Fin.sum_univ_one, Fin.isValue, hv0]
      norm_num
    have hin3 : inner ℝ xTilde xTilde = 1 := by
      rw [inner_euclidean_eq_dotProduct]
      simp only [dotProduct, Fin.sum_univ_one, Fin.isValue, hx0]
      norm_num
    rw [hin1, hin2, hin3]
    ext i; fin_cases i
    dsimp [xTilde, v1]
    norm_num
  refine ⟨hH, by linarith, hxTilde_conv, hv1_ne, by rwa [hminEig], fun hgmin ↦ ?_⟩
  have hle := hgmin.2 xTilde hxTilde_mem
  rw [hrec, trsObj_def, trsObj_def] at hle
  simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, hH00, hc0, hx0] at hle
  norm_num at hle

/-- **Lemma 3.1, part 2**: `v(TRS) = v(C)`. -/
theorem trsOptVal_eq_convexReformOptVal [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) :
    trsOptVal H c = convexReformOptVal H c := by
  have hcont_trs : Continuous (trsObj H c) := continuous_trsObj H c
  have hcont_conv : Continuous (convexReformObj H c) := by
    rw [funext fun x ↦ convexReformObj_def H c x]
    exact hcont_trs.add (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2)))
  obtain ⟨xTrs, hxTrs_mem, hxTrs_min⟩ :=
    (isCompact_unitBall ι).exists_isMinOn (nonempty_unitBall ι) hcont_trs.continuousOn
  obtain ⟨xConv, hxConv_mem, hxConv_min⟩ :=
    (isCompact_unitBall ι).exists_isMinOn (nonempty_unitBall ι) hcont_conv.continuousOn
  have htrs_val : trsOptVal H c = trsObj H c xTrs :=
    le_antisymm
      (csInf_le ((isCompact_unitBall ι).image hcont_trs).bddBelow ⟨xTrs, hxTrs_mem, rfl⟩)
      (le_csInf ((nonempty_unitBall ι).image _) (by rintro _ ⟨y, hy, rfl⟩; exact hxTrs_min hy))
  have hconv_val : convexReformOptVal H c = convexReformObj H c xConv :=
    le_antisymm
      (csInf_le ((isCompact_unitBall ι).image hcont_conv).bddBelow ⟨xConv, hxConv_mem, rfl⟩)
      (le_csInf ((nonempty_unitBall ι).image _) (by rintro _ ⟨y, hy, rfl⟩; exact hxConv_min hy))
  rw [htrs_val, hconv_val]
  refine le_antisymm ?_ ?_
  · rcases le_or_gt 0 (minEig H) with hnn | hneg
    · have hmin0 : min (minEig H / 2) 0 = 0 := min_eq_right (by linarith)
      have heq : convexReformObj H c xConv = trsObj H c xConv := by
        simp [convexReformObj_def, hmin0]
      rw [heq]
      exact hxTrs_min hxConv_mem
    · obtain ⟨v0, hv0_ne, hv0_eig⟩ := exists_eigenvector_minEig hH
      have hex_aligned :
          ∃ v1 : ι → ℝ, v1 ≠ 0 ∧ H.mulVec v1 = minEig H • v1 ∧ dotProduct c v1 ≤ 0 := by
        rcases le_total (dotProduct c v0) 0 with hle | hge
        · exact ⟨v0, hv0_ne, hv0_eig, hle⟩
        · refine ⟨-v0, neg_ne_zero.mpr hv0_ne, ?_, ?_⟩
          · rw [mulVec_neg, hv0_eig, smul_neg]
          · rw [dotProduct_neg]; linarith
      obtain ⟨v1, hv1_ne, hv1_eig, hv1_align⟩ := hex_aligned
      have hxConv_gmin : IsConvexReformGlobalMin H c xConv :=
        ⟨hxConv_mem, fun y hy ↦ hxConv_min hy⟩
      obtain ⟨hxStar, hle_conv⟩ :=
        isTrsGlobalMin_recovery_of_convexReform hH hneg hxConv_gmin hv1_ne hv1_eig hv1_align
      exact le_trans (hxTrs_min hxStar.1) hle_conv
  · exact le_trans (hxConv_min hxTrs_mem) (convexReformObj_le_trsObj H c hxTrs_mem)

end ConvexReformulation

/-! ### Lifted Spectral Properties, Theorem 3.2, and Proposition 3.3 -/

section LiftedReformulationResults

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma liftMat_isHermitian {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (liftMat H).IsHermitian := by
  have hHt : ∀ i j, H j i = H i j := fun i j ↦ by
    simpa using congrFun (congrFun hH.eq i) j
  ext s t
  rcases s with i | i <;> rcases t with j | j <;> simp [liftMat_def, hHt]

omit [DecidableEq ι] in
private lemma liftMat_mulVec (H : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (liftMat H).mulVec (Sum.elim u v) = Sum.elim (H.mulVec u) (H.mulVec v) := by
  ext s
  rcases s with i | i <;>
    simp [liftMat_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

lemma minEig_liftMat [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    minEig (liftMat H) = minEig H := by
  have hA := liftMat_isHermitian hH
  refine le_antisymm ?_ ?_
  · rw [← neg_le_neg_iff, ← shifted_posSemidef_iff_ge_neg_minEig hH (-minEig (liftMat H))]
    have hpsdA : (liftMat H + (-minEig (liftMat H)) • 1).PosSemidef :=
      (shifted_posSemidef_iff_ge_neg_minEig hA (-minEig (liftMat H))).mpr (le_refl _)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (shifted_isHermitian hH _) fun x ↦ ?_
    have hq := hpsdA.dotProduct_mulVec_nonneg (Sum.elim x 0)
    simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, liftMat_mulVec, mulVec_zero,
      dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero] at hq ⊢
    exact hq
  · rw [← neg_le_neg_iff, ← shifted_posSemidef_iff_ge_neg_minEig hA (-minEig H)]
    have hpsdH : (H + (-minEig H) • 1).PosSemidef :=
      (shifted_posSemidef_iff_ge_neg_minEig hH (-minEig H)).mpr (le_refl _)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (shifted_isHermitian hA _) fun z ↦ ?_
    have h1 := hpsdH.dotProduct_mulVec_nonneg (fun i ↦ z (Sum.inl i))
    have h2 := hpsdH.dotProduct_mulVec_nonneg (fun i ↦ z (Sum.inr i))
    have hz_eq : z = Sum.elim (fun i ↦ z (Sum.inl i)) (fun i ↦ z (Sum.inr i)) := by
      ext s; cases s <;> rfl
    rw [hz_eq]
    simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, liftMat_mulVec, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h1 h2 ⊢
    linarith

lemma opNormMat_liftMat (H : Matrix ι ι ℝ) : opNormMat (liftMat H) = opNormMat H := by
  rw [opNormMat_def, opNormMat_def]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg H) fun z ↦ ?_
    have hmul : (EuclideanSpace.equiv (ι ⊕ ι) ℝ).symm ((liftMat H).mulVec z.ofLp) =
        pairToLifted ((EuclideanSpace.equiv ι ℝ).symm (H.mulVec (liftedFst z).ofLp))
          ((EuclideanSpace.equiv ι ℝ).symm (H.mulVec (liftedSnd z).ofLp)) := by
      have hz_eq : z.ofLp = Sum.elim (liftedFst z).ofLp (liftedSnd z).ofLp := by
        ext s; cases s <;> rfl
      ext s
      rw [hz_eq]
      rcases s with i | i <;>
        simp [liftMat_mulVec, pairToLifted_def]
    have hsq : ‖(EuclideanSpace.equiv (ι ⊕ ι) ℝ).symm ((liftMat H).mulVec z.ofLp)‖ ^ 2 ≤
        (‖H‖ * ‖z‖) ^ 2 := by
      rw [hmul, norm_pairToLifted_sq]
      have h1 := H.l2_opNorm_mulVec (liftedFst z)
      have h2 := H.l2_opNorm_mulVec (liftedSnd z)
      have hz := norm_lifted_sq z
      have hsq1 : ‖(EuclideanSpace.equiv ι ℝ).symm (H.mulVec (liftedFst z).ofLp)‖ ^ 2 ≤
          (‖H‖ * ‖liftedFst z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq2 : ‖(EuclideanSpace.equiv ι ℝ).symm (H.mulVec (liftedSnd z).ofLp)‖ ^ 2 ≤
          (‖H‖ * ‖liftedSnd z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have hprod : (‖H‖ * ‖liftedFst z‖) ^ 2 + (‖H‖ * ‖liftedSnd z‖) ^ 2 =
          (‖H‖ * ‖z‖) ^ 2 := by
        calc
          (‖H‖ * ‖liftedFst z‖) ^ 2 + (‖H‖ * ‖liftedSnd z‖) ^ 2
              = ‖H‖ ^ 2 * (‖liftedFst z‖ ^ 2 + ‖liftedSnd z‖ ^ 2) := by ring
          _ = ‖H‖ ^ 2 * ‖z‖ ^ 2 := by rw [hz]
          _ = (‖H‖ * ‖z‖) ^ 2 := by ring
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg H) (norm_nonneg z))).mp hsq
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (liftMat H)) fun x ↦ ?_
    have h1 := (liftMat H).l2_opNorm_mulVec (pairToLifted x 0)
    have hnorm_in : ‖pairToLifted x 0‖ = ‖x‖ := by
      have hsq : ‖pairToLifted x 0‖ ^ 2 = ‖x‖ ^ 2 := by simp [norm_pairToLifted_sq]
      nlinarith [norm_nonneg (pairToLifted x 0), norm_nonneg x]
    have hnorm_out : ‖(EuclideanSpace.equiv (ι ⊕ ι) ℝ).symm
        ((liftMat H).mulVec (pairToLifted x 0).ofLp)‖ =
        ‖(EuclideanSpace.equiv ι ℝ).symm (H.mulVec x.ofLp)‖ := by
      have heq : (EuclideanSpace.equiv (ι ⊕ ι) ℝ).symm
          ((liftMat H).mulVec (pairToLifted x 0).ofLp) =
          pairToLifted ((EuclideanSpace.equiv ι ℝ).symm (H.mulVec x.ofLp)) 0 := by
        ext s
        rcases s with i | i <;>
          simp [pairToLifted_def, liftMat_mulVec]
      rw [heq]
      have hsq : ‖pairToLifted ((EuclideanSpace.equiv ι ℝ).symm (H.mulVec x.ofLp)) 0‖ ^ 2 =
          ‖(EuclideanSpace.equiv ι ℝ).symm (H.mulVec x.ofLp)‖ ^ 2 := by simp [norm_pairToLifted_sq]
      nlinarith [norm_nonneg (pairToLifted ((EuclideanSpace.equiv ι ℝ).symm (H.mulVec x.ofLp)) 0),
        norm_nonneg ((EuclideanSpace.equiv ι ℝ).symm (H.mulVec x.ofLp))]
    rw [hnorm_in, hnorm_out] at h1
    exact h1

omit [DecidableEq ι] in
/-- **Theorem 3.2, part 1**: `v(TRS) = v(D)`. -/
theorem trsOptVal_eq_liftedOptVal [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) :
    trsOptVal H c = liftedOptVal H c := by
  classical
  rw [trsOptVal_eq_convexReformOptVal hH c]
  have hcont_lift : Continuous (liftedObj H c) := by
    rw [funext fun z ↦ liftedObj_def H c z]
    exact continuous_trsObj (liftMat H) (liftVec c)
  have hcont_conv : Continuous (convexReformObj H c) := by
    rw [funext fun x ↦ convexReformObj_def H c x]
    exact (continuous_trsObj H c).add
      (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2)))
  obtain ⟨xConv, hxConv_mem, hxConv_min⟩ :=
    (isCompact_unitBall ι).exists_isMinOn (nonempty_unitBall ι) hcont_conv.continuousOn
  obtain ⟨zLift, hzLift_mem, hzLift_min⟩ :=
    (isCompact_unitBall (ι ⊕ ι)).exists_isMinOn (nonempty_unitBall (ι ⊕ ι))
      hcont_lift.continuousOn
  have hconv_val : convexReformOptVal H c = convexReformObj H c xConv :=
    le_antisymm
      (csInf_le ((isCompact_unitBall ι).image hcont_conv).bddBelow ⟨xConv, hxConv_mem, rfl⟩)
      (le_csInf ((nonempty_unitBall ι).image _) (by rintro _ ⟨y, hy, rfl⟩; exact hxConv_min hy))
  have hlift_val : liftedOptVal H c = liftedObj H c zLift :=
    le_antisymm
      (csInf_le ((isCompact_unitBall (ι ⊕ ι)).image hcont_lift).bddBelow
        ⟨zLift, hzLift_mem, rfl⟩)
      (le_csInf ((nonempty_unitBall (ι ⊕ ι)).image _)
        (by rintro _ ⟨w, hw, rfl⟩; exact hzLift_min hw))
  rw [hconv_val, hlift_val]
  refine le_antisymm ?_ ?_
  · let x := liftedFst zLift
    let y := liftedSnd zLift
    have hz_ball : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 1 := by
      have hz1 : ‖zLift‖ ≤ 1 := by simpa [mem_unitBall_iff] using hzLift_mem
      rw [← norm_lifted_sq]
      nlinarith [norm_nonneg zLift]
    have hx_ball : x ∈ unitBall ι := by
      simp only [mem_unitBall_iff]
      nlinarith [norm_nonneg x, sq_nonneg ‖y‖]
    have hy_quad : min (minEig H / 2) 0 * (1 - ‖x‖ ^ 2) ≤ trsObj H 0 y := by
      have hpsd : (H + (-minEig H) • 1).PosSemidef :=
        (shifted_posSemidef_iff_ge_neg_minEig hH (-minEig H)).mpr (le_refl _)
      have hq := hpsd.dotProduct_mulVec_nonneg y.ofLp
      simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, ← norm_euclidean_sq] at hq
      have htr : trsObj H 0 y = (1 / 2) * dotProduct y.ofLp (H.mulVec y.ofLp) := by
        simp [trsObj_def]
      have hmin_le : min (minEig H / 2) 0 ≤ minEig H / 2 := min_le_left _ _
      have hmin_le0 : min (minEig H / 2) 0 ≤ 0 := min_le_right _ _
      have hy_le : ‖y‖ ^ 2 ≤ 1 - ‖x‖ ^ 2 := by linarith
      nlinarith [sq_nonneg ‖y‖]
    have hsplit : liftedObj H c zLift = trsObj H c x + trsObj H 0 y := by
      conv_lhs => rw [← pairToLifted_liftedFst_liftedSnd zLift]
      exact liftedObj_pairToLifted H c x y
    have hxConv_norm : ‖xConv‖ ≤ 1 := (mem_unitBall_iff ι xConv).mp hxConv_mem
    have hxConv_rem : min (minEig H / 2) 0 * (1 - ‖xConv‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (by nlinarith [norm_nonneg xConv])
    have h1 : convexReformObj H c xConv ≤ convexReformObj H c x := hxConv_min hx_ball
    rw [convexReformObj_def, convexReformObj_def] at h1
    by_contra hlt
    push Not at hlt
    rw [convexReformObj_def] at hlt
    linarith
  · rw [← hconv_val, ← trsOptVal_eq_convexReformOptVal hH c]
    obtain ⟨xTrs, hxTrs_mem, hxTrs_min⟩ :=
      (isCompact_unitBall ι).exists_isMinOn (nonempty_unitBall ι)
        (continuous_trsObj H c).continuousOn
    have htrs_val : trsOptVal H c = trsObj H c xTrs :=
      le_antisymm
        (csInf_le ((isCompact_unitBall ι).image (continuous_trsObj H c)).bddBelow
          ⟨xTrs, hxTrs_mem, rfl⟩)
        (le_csInf ((nonempty_unitBall ι).image _) (by rintro _ ⟨y, hy, rfl⟩; exact hxTrs_min hy))
    rw [htrs_val]
    have hp_mem : pairToLifted xTrs 0 ∈ unitBall (ι ⊕ ι) := by
      simp only [mem_unitBall_iff]
      have hsq : ‖pairToLifted xTrs 0‖ ^ 2 ≤ 1 := by
        rw [norm_pairToLifted_sq, norm_zero, zero_pow two_ne_zero, add_zero]
        have hx1 : ‖xTrs‖ ≤ 1 := (mem_unitBall_iff ι xTrs).mp hxTrs_mem
        nlinarith [norm_nonneg xTrs]
      nlinarith [norm_nonneg (pairToLifted xTrs 0)]
    have h1 : liftedObj H c zLift ≤ liftedObj H c (pairToLifted xTrs 0) := hzLift_min hp_mem
    rw [liftedObj_pairToLifted, trsObj_zero, add_zero] at h1
    exact h1

omit [DecidableEq ι] in
/-- Orthogonal-projection contraction `‖M† M x‖ ≤ ‖x‖` over `ℝ`. -/
private lemma norm_pinv_mul_self_mulVec_le (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 ((M.pinv * M).mulVec x.ofLp)‖ ≤ ‖x‖ := by
  classical
  let P := M.pinv * M
  have hmp := Matrix.isMoorePenroseInverse_pinv M
  have hidem : P * P = P := by
    calc
      P * P = M.pinv * (M * M.pinv * M) := by simp [P, Matrix.mul_assoc]
      _ = P := by rw [hmp.1]
  have hsym : Pᵀ = P := by
    have hh := hmp.2.2.2
    simpa [P, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have horth : dotProduct (P.mulVec x.ofLp) (x.ofLp - P.mulVec x.ofLp) = 0 := by
    calc
      dotProduct (P.mulVec x.ofLp) (x.ofLp - P.mulVec x.ofLp)
          = dotProduct (x.ofLp ᵥ* Pᵀ) (x.ofLp - P.mulVec x.ofLp) := by
            rw [← mulVec_transpose, transpose_transpose]
      _ = dotProduct x.ofLp (P.mulVec (x.ofLp - P.mulVec x.ofLp)) := by
            rw [hsym, ← dotProduct_mulVec]
      _ = dotProduct x.ofLp ((P - P * P).mulVec x.ofLp) := by
            rw [sub_mulVec, mulVec_sub, mulVec_mulVec]
      _ = 0 := by rw [hidem, sub_self, zero_mulVec, dotProduct_zero]
  have hpyth : dotProduct x.ofLp x.ofLp =
      dotProduct (P.mulVec x.ofLp) (P.mulVec x.ofLp) +
        dotProduct (x.ofLp - P.mulVec x.ofLp) (x.ofLp - P.mulVec x.ofLp) := by
    have hdecomp : x.ofLp = P.mulVec x.ofLp + (x.ofLp - P.mulVec x.ofLp) := by abel
    conv_lhs => rw [hdecomp]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, horth,
      dotProduct_comm (x.ofLp - P.mulVec x.ofLp) (P.mulVec x.ofLp), horth]
    ring
  have hrem_nn : 0 ≤ dotProduct (x.ofLp - P.mulVec x.ofLp) (x.ofLp - P.mulVec x.ofLp) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hsq : ‖WithLp.toLp 2 (P.mulVec x.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_euclidean_sq, norm_euclidean_sq]
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 (P.mulVec x.ofLp)), norm_nonneg x]

/-- **Theorem 3.2, part 2**: recovery of a global minimizer `x*` of `(TRS)`
from any global minimizer `(x̃, ỹ)` of `(D)`, showing `x* = x̃` if `ỹ = 0`, and otherwise proving
that hard case (ii) holds and formula `(3.3)` produces a global minimizer of `(TRS)`. -/
theorem isTrsGlobalMin_recoverTrsSol [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {xTilde yTilde : EuclideanSpace ℝ ι}
    (hgmin : IsLiftedGlobalMin H c (pairToLifted xTilde yTilde)) :
    IsTrsGlobalMin H c (recoverTrsSol xTilde yTilde) ∧
      (yTilde ≠ 0 → IsHardCaseII H c) := by
  have hA := liftMat_isHermitian hH
  obtain ⟨lamTilde, ⟨hKKT, hlam_ge⟩, _⟩ :=
    (isTrsGlobalMin_iff_existsUnique_kkt hA (liftVec c) (pairToLifted xTilde yTilde)).mp hgmin
  rw [minEig_liftMat hH] at hlam_ge
  rw [isTrsKKT_iff] at hKKT
  rcases hKKT with ⟨hlam_nn, hstat, hnorm_le, hcompl⟩
  have hstat_x : (H + lamTilde • 1).mulVec xTilde.ofLp = -c := by
    ext i
    have hi := congrFun hstat (Sum.inl i)
    rw [liftVec_def, pairToLifted_def, add_mulVec, smul_mulVec, one_mulVec, liftMat_mulVec] at hi
    simpa [add_mulVec, smul_mulVec, one_mulVec] using hi
  have hstat_y : (H + lamTilde • 1).mulVec yTilde.ofLp = 0 := by
    ext i
    have hi := congrFun hstat (Sum.inr i)
    rw [liftVec_def, pairToLifted_def, add_mulVec, smul_mulVec, one_mulVec, liftMat_mulVec] at hi
    simpa [add_mulVec, smul_mulVec, one_mulVec] using hi
  have hsum_sq : ‖xTilde‖ ^ 2 + ‖yTilde‖ ^ 2 ≤ 1 := by
    rw [← norm_pairToLifted_sq]
    nlinarith [norm_nonneg (pairToLifted xTilde yTilde)]
  have hx_le1 : ‖xTilde‖ ≤ 1 := by nlinarith [norm_nonneg xTilde, sq_nonneg ‖yTilde‖]
  by_cases hy0 : yTilde = 0
  · refine ⟨?_, fun hne ↦ (hne hy0).elim⟩
    rw [recoverTrsSol_of_eq_zero hy0]
    refine isTrsGlobalMin_of_kkt_ge_neg_minEig hH ?_ hlam_ge
    rw [isTrsKKT_iff]
    refine ⟨hlam_nn, hstat_x, hx_le1, ?_⟩
    have hnorm_eq : ‖pairToLifted xTilde yTilde‖ = ‖xTilde‖ := by
      have h1 : ‖pairToLifted xTilde yTilde‖ ^ 2 = ‖xTilde‖ ^ 2 := by
        rw [norm_pairToLifted_sq, hy0, norm_zero, zero_pow two_ne_zero, add_zero]
      nlinarith [norm_nonneg (pairToLifted xTilde yTilde), norm_nonneg xTilde]
    rwa [hnorm_eq] at hcompl
  · have hlam_eq : lamTilde = -minEig H := by
      refine le_antisymm ?_ hlam_ge
      by_contra hlt
      push Not at hlt
      have hpd := (shifted_posDef_iff_gt_neg_minEig hH lamTilde).mpr hlt
      have hy_of_ne : yTilde.ofLp ≠ 0 := by
        intro h0; apply hy0; ext i; exact congrFun h0 i
      have hpos := hpd.dotProduct_mulVec_pos hy_of_ne
      rw [hstat_y, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hstat_min : (H - minEig H • 1).mulVec xTilde.ofLp = -c := by
      convert hstat_x using 2
      rw [hlam_eq, sub_eq_add_neg, neg_smul]
    have hhard : IsHardCase H c := by
      refine ⟨-xTilde.ofLp, ?_⟩
      rw [mulVec_neg, hstat_min, neg_neg]
    have hx_lt1 : ‖xTilde‖ < 1 := by
      have hy_pos : 0 < ‖yTilde‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
      nlinarith [norm_nonneg xTilde]
    have hpinv_lt1 : ‖WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c)‖ < 1 := by
      let M := H - minEig H • 1
      have hc_eq : c = M.mulVec (-xTilde.ofLp) := by
        dsimp [M]; rw [mulVec_neg, hstat_min, neg_neg]
      have hpinv_eq : WithLp.toLp 2 (M.pinv.mulVec c) =
          -WithLp.toLp 2 ((M.pinv * M).mulVec xTilde.ofLp) := by
        ext i
        simp [hc_eq, mulVec_neg, mulVec_mulVec]
      rw [hpinv_eq, norm_neg]
      exact (norm_pinv_mul_self_mulVec_le M xTilde).trans_lt hx_lt1
    have hxStar_norm : ‖recoverTrsSol xTilde yTilde‖ = 1 :=
      recoverTrsSol_norm_eq_one hx_le1 hy0
    have hxStar_stat : (H + lamTilde • 1).mulVec (recoverTrsSol xTilde yTilde).ofLp = -c := by
      rw [recoverTrsSol_of_ne_zero hy0]
      set θ := (Real.sqrt ((inner ℝ xTilde yTilde) ^ 2 +
        inner ℝ yTilde yTilde * (1 - inner ℝ xTilde xTilde)) -
        inner ℝ xTilde yTilde) / inner ℝ yTilde yTilde
      have hof : (xTilde + θ • yTilde).ofLp = xTilde.ofLp + θ • yTilde.ofLp := rfl
      rw [hof, mulVec_add, mulVec_smul, hstat_x, hstat_y, smul_zero, add_zero]
    have hxStar_kkt : IsTrsKKT H c (recoverTrsSol xTilde yTilde) lamTilde := by
      rw [isTrsKKT_iff]
      exact ⟨hlam_nn, hxStar_stat, hxStar_norm.le, by simp [hxStar_norm]⟩
    have hxStar_gmin : IsTrsGlobalMin H c (recoverTrsSol xTilde yTilde) :=
      isTrsGlobalMin_of_kkt_ge_neg_minEig hH hxStar_kkt hlam_ge
    refine ⟨hxStar_gmin, fun _ ↦ ?_⟩
    exact ⟨hhard, ⟨recoverTrsSol xTilde yTilde, lamTilde, hxStar_gmin, hxStar_kkt, hlam_eq⟩,
      hpinv_lt1⟩

/-- **Proposition 3.3**: any second-order stationary point `(x*, y*)` of `(D)` is
globally optimal for `(D)`. -/
theorem isLiftedGlobalMin_of_isLiftedSecondOrderStationary [Nonempty ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {c : ι → ℝ} {x y : EuclideanSpace ℝ ι}
    (hsosp : IsLiftedSecondOrderStationary H c x y) :
    IsLiftedGlobalMin H c (pairToLifted x y) := by
  rcases hsosp with ⟨lam, hKKT, h_int, h_bdry⟩
  have hA := liftMat_isHermitian hH
  refine isTrsGlobalMin_of_kkt_ge_neg_minEig hA hKKT ?_
  rw [minEig_liftMat hH]
  have hnorm_sq : ‖pairToLifted x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := norm_pairToLifted_sq x y
  have hnorm_le : ‖pairToLifted x y‖ ≤ 1 := hKKT.norm_le
  have hsum_le1 : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 1 := by
    rw [← hnorm_sq]; nlinarith [norm_nonneg (pairToLifted x y)]
  rcases lt_or_eq_of_le hsum_le1 with hlt | heq
  · have hnorm_lt1 : ‖pairToLifted x y‖ < 1 := by
      by_contra hge
      push Not at hge
      have hge1 : 1 ≤ ‖pairToLifted x y‖ ^ 2 := by nlinarith
      linarith
    have hlam0 : lam = 0 := (mul_eq_zero.mp hKKT.compl).resolve_right (by linarith)
    have hpsd := h_int hlt
    have hge0 : -minEig H ≤ 0 := by
      have hiff := (shifted_posSemidef_iff_ge_neg_minEig hH 0).mp (by simpa using hpsd)
      linarith
    linarith
  · by_contra hlam_lt
    push Not at hlam_lt
    obtain ⟨w, hw_ne, hw_eig⟩ := exists_eigenvector_minEig hH
    have hBw : (H + lam • 1).mulVec w = (minEig H + lam) • w := by
      rw [add_mulVec, smul_mulVec, one_mulVec, hw_eig, add_smul]
    have hww_pos : 0 < dotProduct w w := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)) ?_
      intro h0; apply hw_ne; ext i
      have hi : w i * w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (w j)).mp h0.symm i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    let wx := dotProduct w x.ofLp
    let wy := dotProduct w y.ofLp
    by_cases horth : wx = 0 ∧ wy = 0
    · have h2 := h_bdry heq w w (by simp [wx, wy, horth.1, horth.2])
      rw [hBw, dotProduct_smul, smul_eq_mul] at h2
      have hneg : 2 * ((minEig H + lam) * dotProduct w w) < 0 := by
        nlinarith [hww_pos]
      linarith
    · let u := (-wy) • w
      let v := wx • w
      have horth_uv : dotProduct u x.ofLp + dotProduct v y.ofLp = 0 := by
        simp only [u, v, smul_dotProduct, smul_eq_mul]
        dsimp [wx, wy]
        ring
      have h2 := h_bdry heq u v horth_uv
      rw [show (H + lam • 1).mulVec u = (-wy) • ((H + lam • 1).mulVec w) from mulVec_smul _ _ _,
        show (H + lam • 1).mulVec v = wx • ((H + lam • 1).mulVec w) from mulVec_smul _ _ _,
        hBw, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h2
      simp only [dotProduct_smul, smul_eq_mul] at h2
      have hsum_pos : 0 < wy ^ 2 + wx ^ 2 := by
        by_cases hwy0 : wy = 0
        · have hwx0 : wx ≠ 0 := fun h ↦ horth ⟨h, hwy0⟩
          positivity
        · positivity
      have hid : -wy * (-wy * ((minEig H + lam) * dotProduct w w)) +
          wx * (wx * ((minEig H + lam) * dotProduct w w)) =
          (wy ^ 2 + wx ^ 2) * dotProduct w w * (minEig H + lam) := by ring
      rw [hid] at h2
      have hneg : (wy ^ 2 + wx ^ 2) * dotProduct w w * (minEig H + lam) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hsum_pos hww_pos) (by linarith)
      linarith

end LiftedReformulationResults

end Papers.arxiv_2207_05597
