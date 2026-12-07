module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu, Derrick
   Wing Kwan Ng, "ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing,
   Communication, and Powering", arXiv:2211.10605 (v2), https://arxiv.org/abs/2211.10605v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10605.SystemModel

/-!
# Optimal Solution to Problem (P1) with Point Target

This module formalizes Section III-A (point-target C-min optimality), Section IV (Optimal
Solution to Problem (P1) with Point Target), and Appendix A of Yilong Chen, Haocheng Hua, Jie
Xu, and Derrick Wing Kwan Ng, *"ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating
Sensing, Communication, and Powering"* (`arXiv:2211.10605v2`) in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2211_10605.sum_ulaPhaseOffset_sq_eq`, `sum_ulaPhaseOffset_sq_mul_le`,
  `posSemidef_proj_sum_ulaSteering_le_one`, `pointCMinValue_le_pointTargetCRB`: general
  point-target C-min optimality over all positive semidefinite transmit covariance matrices
  $\boldsymbol{S} \succeq \boldsymbol{0}$ with $\mathrm{tr}(\boldsymbol{S}) \le P$ when
  $1 < M \le N_{\mathrm{S}}$ and $\cos\theta \neq 0$.
* `Papers.arxiv_2211_10605.Γ_S1`, `Γ_S1_def`, `pointCRBSchurMatrix`,
  `posSemidef_pointCRBSchurMatrix_iff`, `pointTargetCRB_le_iff_posSemidef_schurMatrix`,
  `crb1TraceAA_pos_of_posDef_schurMatrix`, `isAffine_pointCRBSchurMatrix`: scaled CRB
  threshold and $2 \times 2$ Schur complement reformulation of the point-target CRB constraint.
* `Papers.arxiv_2211_10605.dualZMatrix`, `posSemidef_dualZMatrix_iff`, `pointDualD`,
  `pointDualD_ula`, `pointLagrangian`, `pointLagrangian_eq_trace_Z`,
  `le_pointLagrangian_of_isFeasibleP1`: dual matrix $\boldsymbol{Z}$, composite matrix
  $\boldsymbol{D}$ (including its ULA expansion), Lagrangian, and weak duality.
* `Papers.arxiv_2211_10605.posSemidef_and_ker_le_of_bddAbove`,
  `range_conjTranspose_le_range_iff_ker_le`, `pointDualD_posSemidef_and_range_of_bddAbove`:
  necessary boundedness conditions $\boldsymbol{D} \succeq \boldsymbol{0}$ and
  $\mathcal{R}(\boldsymbol{H}_{\mathrm{ID}}^H) \subseteq \mathcal{R}(\boldsymbol{D})$.

## Source correspondence

* Section III-A: `sum_ulaPhaseOffset_sq_eq`,
  `sum_ulaPhaseOffset_sq_mul_le`, `posSemidef_proj_sum_ulaSteering_le_one`,
  `pointCMinValue_le_pointTargetCRB`
* Section IV, eq. (12): `Γ_S1`, `pointCRBSchurMatrix`,
  `posSemidef_pointCRBSchurMatrix_iff`, `pointTargetCRB_le_iff_posSemidef_schurMatrix`,
  `crb1TraceAA_pos_of_posDef_schurMatrix`, `isAffine_pointCRBSchurMatrix`
* Section IV, eqs. (13)–(16):
  `dualZMatrix`, `pointDualD`, `pointDualD_ula`, `pointLagrangian`, `pointLagrangian_eq_trace_Z`,
  `posSemidef_and_ker_le_of_bddAbove`, `range_conjTranspose_le_range_iff_ker_le`,
  `pointDualD_posSemidef_and_range_of_bddAbove`

## Formalization Notes

* Section IV-B, lines 300, 305, 310: the complex entries of the printed subgradient vectors omit
  the outer imaginary unit $j$ on the imaginary derivative component, collapsing to real scalars
  and failing the subgradient inequality when the off-diagonal trace has nonzero imaginary part.
* Section IV-D1 & IV-D2, lines 354–370, eqs. (25)–(26): when the optimal dual matrix
  $\boldsymbol{D}^*$ is singular along $\boldsymbol{\dot{a}}_t^\dag$, problem $(\mathrm{P}1)$
  admits rank-two optimal solutions that strictly outperform the rank-one reductions (25)–(26).
-/

public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder

/-! ### Helper Lemmas on Hermitian $2 \times 2$ Matrices and Traces -/

/-- Canonical $2 \times 2$ Hermitian matrix $\begin{bmatrix} a & b \\ b^\dag & d \end{bmatrix}$
parametrized by real diagonal entries $a, d \in \mathbb{R}$ and off-diagonal $b \in \mathbb{C}$. -/
def hermitianTwoByTwo (a d : ℝ) (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), b; star b, (d : ℂ)]

theorem hermitianTwoByTwo_def (a d : ℝ) (b : ℂ) :
    hermitianTwoByTwo a d b = !![(a : ℂ), b; star b, (d : ℂ)] := by rfl

@[simp, grind =]
theorem hermitianTwoByTwo_apply (a d : ℝ) (b : ℂ) (i j : Fin 2) :
    hermitianTwoByTwo a d b i j = !![(a : ℂ), b; star b, (d : ℂ)] i j := by rfl

/-- `hermitianTwoByTwo a d b` is always Hermitian. -/
theorem isHermitian_hermitianTwoByTwo (a d : ℝ) (b : ℂ) :
    (hermitianTwoByTwo a d b).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitianTwoByTwo]

private theorem re_dotProduct_mulVec_hermitianTwoByTwo (a d : ℝ) (b : ℂ) (x : Fin 2 → ℂ) :
    RCLike.re (star x ⬝ᵥ (hermitianTwoByTwo a d b *ᵥ x)) =
      a * ‖x 0‖ ^ 2 + 2 * RCLike.re (star (x 0) * b * x 1) + d * ‖x 1‖ ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, hermitianTwoByTwo_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.re_to_complex,
    Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem mul_re_dotProduct_mulVec_hermitianTwoByTwo (a d : ℝ) (b : ℂ) (x : Fin 2 → ℂ) :
    d * RCLike.re (star x ⬝ᵥ (hermitianTwoByTwo a d b *ᵥ x)) =
      (a * d - ‖b‖ ^ 2) * ‖x 0‖ ^ 2 + ‖(d : ℂ) * x 1 + star b * x 0‖ ^ 2 := by
  rw [re_dotProduct_mulVec_hermitianTwoByTwo]
  simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.re_to_complex, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- A $2 \times 2$ Hermitian matrix `hermitianTwoByTwo a d b` is positive semidefinite iff
$0 \le a$, $0 \le d$, and $\|b\|^2 \le a d$. -/
theorem posSemidef_hermitianTwoByTwo_iff (a d : ℝ) (b : ℂ) :
    (hermitianTwoByTwo a d b).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ d ∧ ‖b‖ ^ 2 ≤ a * d := by
  constructor
  · intro h
    have ha : 0 ≤ a := by
      have h0 := h.re_dotProduct_nonneg ![1, 0]
      rw [re_dotProduct_mulVec_hermitianTwoByTwo] at h0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, one_pow, mul_one,
        norm_zero, zero_pow two_ne_zero, mul_zero, map_zero, add_zero] at h0
      exact h0
    have hd : 0 ≤ d := by
      have h1 := h.re_dotProduct_nonneg ![0, 1]
      rw [re_dotProduct_mulVec_hermitianTwoByTwo] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, zero_pow two_ne_zero,
        mul_zero, star_zero, zero_mul, map_zero, zero_add, norm_one, one_pow, mul_one] at h1
      exact h1
    refine ⟨ha, hd, ?_⟩
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · rw [mul_zero]
      by_contra! hb_pos
      have hb_norm_ne : ‖b‖ ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero] at hb_pos; exact lt_irrefl 0 hb_pos
      let t : ℝ := (a + 1) / (2 * ‖b‖ ^ 2)
      let x : Fin 2 → ℂ := ![1, -((t : ℝ) : ℂ) * star b]
      have hx := h.re_dotProduct_nonneg x
      have hre : RCLike.re (star x ⬝ᵥ (hermitianTwoByTwo a 0 b *ᵥ x)) =
          a - 2 * t * ‖b‖ ^ 2 := by
        rw [re_dotProduct_mulVec_hermitianTwoByTwo]
        have h1 : RCLike.re (star (x 0) * b * x 1) = -t * ‖b‖ ^ 2 := by
          have hmul : star (x 0) * b * x 1 = ((-t * ‖b‖ ^ 2 : ℝ) : ℂ) := by
            simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, star_one, one_mul]
            have hb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
              rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
            calc
              b * (-((t : ℝ) : ℂ) * star b) = -((t : ℝ) : ℂ) * (b * star b) := by ring
              _ = ((-t * ‖b‖ ^ 2 : ℝ) : ℂ) := by rw [hb]; push_cast; ring
          rw [hmul, RCLike.re_to_complex, Complex.ofReal_re]
        rw [h1]; simp [x]; ring
      rw [hre] at hx
      have ht : 2 * t * ‖b‖ ^ 2 = a + 1 := by dsimp [t]; field_simp [hb_norm_ne]
      linarith
    · let x : Fin 2 → ℂ := ![(d : ℂ), -star b]
      have hx := h.re_dotProduct_nonneg x
      have hmul := mul_re_dotProduct_mulVec_hermitianTwoByTwo a d b x
      have hx0 : ‖x 0‖ ^ 2 = d ^ 2 := by simp [x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hx1 : (d : ℂ) * x 1 + star b * x 0 = 0 := by simp [x]; ring
      rw [hx0, hx1, norm_zero, zero_pow two_ne_zero, add_zero] at hmul
      have hnonneg : 0 ≤ (a * d - ‖b‖ ^ 2) * d ^ 2 := by rw [← hmul]; exact mul_nonneg hd_pos.le hx
      have hsub : 0 ≤ a * d - ‖b‖ ^ 2 := nonneg_of_mul_nonneg_left hnonneg (sq_pos_of_pos hd_pos)
      linarith
  · rintro ⟨ha, hd, hdet⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_hermitianTwoByTwo a d b) fun x ↦ ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, ((isHermitian_hermitianTwoByTwo a d b).im_star_dotProduct_mulVec_self x).symm⟩
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · have hb : b = 0 := by
        rw [mul_zero] at hdet
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg b])
      change 0 ≤ RCLike.re (star x ⬝ᵥ (hermitianTwoByTwo a 0 b *ᵥ x))
      rw [re_dotProduct_mulVec_hermitianTwoByTwo, hb]
      simp only [zero_mul, mul_zero, RCLike.zero_re, add_zero]
      exact mul_nonneg ha (sq_nonneg _)
    · have hmul := mul_re_dotProduct_mulVec_hermitianTwoByTwo a d b x
      have hrhs : 0 ≤ (a * d - ‖b‖ ^ 2) * ‖x 0‖ ^ 2 + ‖(d : ℂ) * x 1 + star b * x 0‖ ^ 2 :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _)) (sq_nonneg _)
      rw [← hmul] at hrhs
      change 0 ≤ RCLike.re (star x ⬝ᵥ (hermitianTwoByTwo a d b *ᵥ x))
      exact nonneg_of_mul_nonneg_right hrhs hd_pos

/-- A $2 \times 2$ Hermitian matrix `hermitianTwoByTwo a d b` is positive definite iff
$0 < d$ and $\|b\|^2 < a d$ (equivalently $0 < a$, $0 < d$, and $\|b\|^2 < a d$). -/
theorem posDef_hermitianTwoByTwo_iff (a d : ℝ) (b : ℂ) :
    (hermitianTwoByTwo a d b).PosDef ↔ 0 < d ∧ ‖b‖ ^ 2 < a * d := by
  constructor
  · intro h
    have hd : 0 < d := by
      have h1 := h.re_dotProduct_pos (x := ![0, 1]) (by simp [funext_iff])
      rw [re_dotProduct_mulVec_hermitianTwoByTwo] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, zero_pow two_ne_zero,
        mul_zero, star_zero, zero_mul, map_zero, zero_add, norm_one, one_pow, mul_one] at h1
      exact h1
    refine ⟨hd, ?_⟩
    let x : Fin 2 → ℂ := ![(d : ℂ), -star b]
    have hx_ne : x ≠ 0 := fun hx0 ↦ by have h0 := congrFun hx0 0; simp [x, hd.ne'] at h0
    have hx := h.re_dotProduct_pos hx_ne
    have hmul := mul_re_dotProduct_mulVec_hermitianTwoByTwo a d b x
    have hx0 : ‖x 0‖ ^ 2 = d ^ 2 := by simp [x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hx1 : (d : ℂ) * x 1 + star b * x 0 = 0 := by simp [x]; ring
    rw [hx0, hx1, norm_zero, zero_pow two_ne_zero, add_zero] at hmul
    have hpos : 0 < (a * d - ‖b‖ ^ 2) * d ^ 2 := by rw [← hmul]; exact mul_pos hd hx
    linarith [pos_of_mul_pos_left hpos (sq_nonneg d)]
  · rintro ⟨hd, hdet⟩
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_hermitianTwoByTwo a d b) fun x hx ↦ ?_
    rw [Complex.pos_iff]
    refine ⟨?_, ((isHermitian_hermitianTwoByTwo a d b).im_star_dotProduct_mulVec_self x).symm⟩
    have hmul := mul_re_dotProduct_mulVec_hermitianTwoByTwo a d b x
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hcon; push Not at hcon
      apply hx; ext i; fin_cases i <;> simp [hcon.1, hcon.2]
    have hrhs : 0 < (a * d - ‖b‖ ^ 2) * ‖x 0‖ ^ 2 + ‖(d : ℂ) * x 1 + star b * x 0‖ ^ 2 := by
      rcases hx01 with hx0 | hx1
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr hdet) (sq_pos_of_pos (norm_pos_iff.mpr hx0))) (sq_nonneg _)
      · by_cases hx0 : x 0 = 0
        · have hnorm_pos : 0 < ‖(d : ℂ) * x 1 + star b * x 0‖ ^ 2 := by
            rw [hx0, mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
            exact sq_pos_of_pos (mul_pos hd (norm_pos_iff.mpr hx1))
          exact add_pos_of_nonneg_of_pos
            (mul_nonneg (sub_nonneg.mpr hdet.le) (sq_nonneg _)) hnorm_pos
        · exact add_pos_of_pos_of_nonneg
            (mul_pos (sub_pos.mpr hdet) (sq_pos_of_pos (norm_pos_iff.mpr hx0))) (sq_nonneg _)
    rw [← hmul] at hrhs
    exact pos_of_mul_pos_right hrhs hd.le

private theorem star_trace_conjTranspose_mul_mul {m n : ℕ}
    (A Adot : Matrix (Fin m) (Fin n) ℂ) {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.IsHermitian) :
    star (Adotᴴ * A * S).trace = (Aᴴ * Adot * S).trace := by
  rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hS.eq, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-! ### Section IV: Schur Complement Reformulation and Lagrangian Duality for (P1) -/

/-- Scaled point-target CRB threshold
$\Gamma_{\mathrm{S},1} = \frac{2|\alpha|^2 L}{\sigma_{\mathrm{S}}^2} \Gamma_{\mathrm{S}}$. -/
noncomputable def Γ_S1 (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (Γ_S : ℝ) : ℝ :=
  (2 * ‖α‖ ^ 2 * (L : ℝ) / σ_S_sq) * Γ_S
theorem Γ_S1_def (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (Γ_S : ℝ) :
    Γ_S1 σ_S_sq α L Γ_S = (2 * ‖α‖ ^ 2 * (L : ℝ) / σ_S_sq) * Γ_S := by rfl
@[simp, grind =]
theorem Γ_S1_apply (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (Γ_S : ℝ) :
    Γ_S1 σ_S_sq α L Γ_S = (2 * ‖α‖ ^ 2 * (L : ℝ) / σ_S_sq) * Γ_S := by rfl

/-- Positivity of the scaled threshold $\Gamma_{\mathrm{S},1}$ under positive noise variance,
nonzero reflection coefficient, positive snapshot count, and positive CRB threshold. -/
theorem Γ_S1_pos {σ_S_sq : ℝ} {α : ℂ} {L : ℕ} {Γ_S : ℝ}
    (hσ : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S) :
    0 < Γ_S1 σ_S_sq α L Γ_S := by
  rw [Γ_S1_def]
  have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  positivity

/-- The $2 \times 2$ Hermitian Schur-complement matrix for the point-target CRB constraint:
$\begin{bmatrix} \mathrm{tr}(\boldsymbol{\dot{A}}^H\boldsymbol{\dot{A}}\boldsymbol{S}) -
\frac{1}{\Gamma_{\mathrm{S},1}} &
\mathrm{tr}(\boldsymbol{\dot{A}}^H\boldsymbol{A}\boldsymbol{S})^\dag \\
\mathrm{tr}(\boldsymbol{\dot{A}}^H\boldsymbol{A}\boldsymbol{S}) &
\mathrm{tr}(\boldsymbol{A}^H\boldsymbol{A}\boldsymbol{S}) \end{bmatrix}$. -/
noncomputable def pointCRBSchurMatrix {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (Γ_S1 : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermitianTwoByTwo (crb1TraceAdotAdot Adot S - 1 / Γ_S1) (crb1TraceAA A S)
    (star (crb1TraceAdotA A Adot S))
theorem pointCRBSchurMatrix_def {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (Γ_S1 : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    pointCRBSchurMatrix A Adot Γ_S1 S =
      hermitianTwoByTwo (crb1TraceAdotAdot Adot S - 1 / Γ_S1) (crb1TraceAA A S)
        (star (crb1TraceAdotA A Adot S)) := by rfl
@[simp, grind =]
theorem pointCRBSchurMatrix_apply {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (Γ_S1 : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) (i j : Fin 2) :
    pointCRBSchurMatrix A Adot Γ_S1 S i j =
      !![((crb1TraceAdotAdot Adot S - 1 / Γ_S1 : ℝ) : ℂ), star (crb1TraceAdotA A Adot S);
        crb1TraceAdotA A Adot S, (crb1TraceAA A S : ℂ)] i j := by
  fin_cases i <;> fin_cases j <;> simp [pointCRBSchurMatrix_def, hermitianTwoByTwo_apply]

/-- `pointCRBSchurMatrix A Adot Γ_S1 S` is always Hermitian. -/
theorem isHermitian_pointCRBSchurMatrix {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (Γ_S1 : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    (pointCRBSchurMatrix A Adot Γ_S1 S).IsHermitian :=
  isHermitian_hermitianTwoByTwo _ _ _

/-- For $\boldsymbol{S} \succeq \boldsymbol{0}$, positive CRB denominator
`0 < crb1Denom A Adot S` forces `0 < crb1TraceAA A S`. -/
theorem crb1TraceAA_pos_of_posSemidef_of_crb1Denom_pos {M N_S : ℕ}
    {A Adot : Matrix (Fin N_S) (Fin M) ℂ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) (hDen : 0 < crb1Denom A Adot S) :
    0 < crb1TraceAA A S := by
  have hAA_nonneg : 0 ≤ crb1TraceAA A S := by
    have h := (RCLike.nonneg_iff.mp (hS.mul_mul_conjTranspose_same A).trace_nonneg).1
    rw [crb1TraceAA_def]
    rwa [Matrix.trace_mul_cycle] at h
  rcases eq_or_lt_of_le hAA_nonneg with h0 | hpos
  · rw [crb1Denom_def, ← h0, mul_zero, zero_sub] at hDen
    linarith [sq_nonneg ‖crb1TraceAdotA A Adot S‖]
  · exact hpos

/-- Exact Schur-complement equivalence: when `0 < crb1TraceAA A S`,
`pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) S` is positive semidefinite iff
`0 < crb1Denom A Adot S` and `pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S`. -/
theorem posSemidef_pointCRBSchurMatrix_iff {M N_S : ℕ} {σ_S_sq : ℝ} {α : ℂ} {L : ℕ} {Γ_S : ℝ}
    {A Adot : Matrix (Fin N_S) (Fin M) ℂ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hσ : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S)
    (hAA : 0 < crb1TraceAA A S) :
    (pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) S).PosSemidef ↔
      0 < crb1Denom A Adot S ∧ pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S := by
  have hΓ1 : 0 < Γ_S1 σ_S_sq α L Γ_S := Γ_S1_pos hσ hα hL hΓ
  have hc_pos : 0 < σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ)) := by
    have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    positivity
  have hc_eq : (σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ))) / Γ_S = 1 / Γ_S1 σ_S_sq α L Γ_S := by
    rw [Γ_S1_def]; field_simp [hσ.ne', hα, hΓ.ne']
  rw [pointCRBSchurMatrix_def, posSemidef_hermitianTwoByTwo_iff, norm_star]
  constructor
  · rintro ⟨_, _, hdet⟩
    have hden_ge : (1 / Γ_S1 σ_S_sq α L Γ_S) * crb1TraceAA A S ≤ crb1Denom A Adot S := by
      rw [crb1Denom_def]
      linarith
    have hden_pos : 0 < crb1Denom A Adot S :=
      lt_of_lt_of_le (mul_pos (one_div_pos.mpr hΓ1) hAA) hden_ge
    refine ⟨hden_pos, ?_⟩
    rw [pointTargetCRB_def, div_le_iff₀ hden_pos]
    calc
      (σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ))) * crb1TraceAA A S
        = Γ_S * ((1 / Γ_S1 σ_S_sq α L Γ_S) * crb1TraceAA A S) := by
          rw [← hc_eq, ← mul_assoc, mul_div_cancel₀ _ hΓ.ne']
      _ ≤ Γ_S * crb1Denom A Adot S := mul_le_mul_of_nonneg_left hden_ge hΓ.le
  · rintro ⟨hden_pos, hCRB⟩
    rw [pointTargetCRB_def, div_le_iff₀ hden_pos] at hCRB
    have hden_ge : (1 / Γ_S1 σ_S_sq α L Γ_S) * crb1TraceAA A S ≤ crb1Denom A Adot S := by
      have hmul : Γ_S * ((1 / Γ_S1 σ_S_sq α L Γ_S) * crb1TraceAA A S) ≤
          Γ_S * crb1Denom A Adot S := by
        calc
          Γ_S * ((1 / Γ_S1 σ_S_sq α L Γ_S) * crb1TraceAA A S)
            = (σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ))) * crb1TraceAA A S := by
              rw [← hc_eq, ← mul_assoc, mul_div_cancel₀ _ hΓ.ne']
          _ ≤ Γ_S * crb1Denom A Adot S := hCRB
      exact le_of_mul_le_mul_left hmul hΓ
    have hdet : ‖crb1TraceAdotA A Adot S‖ ^ 2 ≤
        (crb1TraceAdotAdot Adot S - 1 / Γ_S1 σ_S_sq α L Γ_S) * crb1TraceAA A S := by
      rw [crb1Denom_def] at hden_ge
      linarith
    have h00 : 0 ≤ crb1TraceAdotAdot Adot S - 1 / Γ_S1 σ_S_sq α L Γ_S := by
      have hmul : 0 ≤ (crb1TraceAdotAdot Adot S - 1 / Γ_S1 σ_S_sq α L Γ_S) * crb1TraceAA A S :=
        (sq_nonneg _).trans hdet
      exact nonneg_of_mul_nonneg_left hmul hAA
    exact ⟨h00, hAA.le, hdet⟩

/-- Symmetric version of `posSemidef_pointCRBSchurMatrix_iff` with the CRB bound on the left. -/
theorem pointTargetCRB_le_iff_posSemidef_schurMatrix {M N_S : ℕ} {σ_S_sq : ℝ} {α : ℂ} {L : ℕ}
    {Γ_S : ℝ} {A Adot : Matrix (Fin N_S) (Fin M) ℂ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hσ : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S) (hAA : 0 < crb1TraceAA A S) :
    (0 < crb1Denom A Adot S ∧ pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S) ↔
      (pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) S).PosSemidef :=
  (posSemidef_pointCRBSchurMatrix_iff hσ hα hL hΓ hAA).symm

/-- Any feasible transmit covariance matrix `S` for problem $(\mathrm{P}1)$ satisfies the
$2 \times 2$ Schur-complement LMI constraint `pointCRBSchurMatrix`. -/
theorem posSemidef_pointCRBSchurMatrix_of_isFeasibleP1 {M N_S N_EH : ℕ} {σ_S_sq : ℝ} {α : ℂ}
    {L : ℕ} {A Adot : Matrix (Fin N_S) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {Γ_EH Γ_S P : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hFeas : IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S)
    (hσ : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S) :
    (pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) S).PosSemidef := by
  rcases hFeas with ⟨hS, _, hDen, hCRB, _⟩
  have hAA := crb1TraceAA_pos_of_posSemidef_of_crb1Denom_pos hS hDen
  exact (posSemidef_pointCRBSchurMatrix_iff hσ hα hL hΓ hAA).mpr ⟨hDen, hCRB⟩

/-- Dual variable matrix $\boldsymbol{Z} = \begin{bmatrix} z_1 & z_2 \\ z_2^\dag & z_3
\end{bmatrix} \in \mathbb{H}^2$ associated with the Schur-complement CRB constraint. -/
def dualZMatrix (z₁ : ℝ) (z₂ : ℂ) (z₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermitianTwoByTwo z₁ z₃ z₂
theorem dualZMatrix_def (z₁ : ℝ) (z₂ : ℂ) (z₃ : ℝ) :
    dualZMatrix z₁ z₂ z₃ = hermitianTwoByTwo z₁ z₃ z₂ := by rfl
@[simp, grind =]
theorem dualZMatrix_apply (z₁ : ℝ) (z₂ : ℂ) (z₃ : ℝ) (i j : Fin 2) :
    dualZMatrix z₁ z₂ z₃ i j = !![(z₁ : ℂ), z₂; star z₂, (z₃ : ℂ)] i j := by
  rw [dualZMatrix_def, hermitianTwoByTwo_apply]

/-- `dualZMatrix z₁ z₂ z₃` is always Hermitian. -/
theorem isHermitian_dualZMatrix (z₁ : ℝ) (z₂ : ℂ) (z₃ : ℝ) :
    (dualZMatrix z₁ z₂ z₃).IsHermitian :=
  isHermitian_hermitianTwoByTwo z₁ z₃ z₂

/-- Positive-semidefiniteness characterization for `dualZMatrix z₁ z₂ z₃`:
`0 ≤ z₁ ∧ 0 ≤ z₃ ∧ ‖z₂‖ ^ 2 ≤ z₁ * z₃`. -/
theorem posSemidef_dualZMatrix_iff (z₁ : ℝ) (z₂ : ℂ) (z₃ : ℝ) :
    (dualZMatrix z₁ z₂ z₃).PosSemidef ↔ 0 ≤ z₁ ∧ 0 ≤ z₃ ∧ ‖z₂‖ ^ 2 ≤ z₁ * z₃ :=
  posSemidef_hermitianTwoByTwo_iff z₁ z₃ z₂

/-- Composite dual matrix $\boldsymbol{D} = \nu \boldsymbol{I}_M -
\lambda \boldsymbol{H}_{\mathrm{EH}}^H \boldsymbol{H}_{\mathrm{EH}} -
z_1 \boldsymbol{\dot{A}}^H \boldsymbol{\dot{A}} - z_2 \boldsymbol{\dot{A}}^H \boldsymbol{A} -
z_2^\dag \boldsymbol{A}^H \boldsymbol{\dot{A}} - z_3 \boldsymbol{A}^H \boldsymbol{A}$. -/
noncomputable def pointDualD (M N_S N_EH : ℕ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (lam nu z₁ z₃ : ℝ) (z₂ : ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  (nu : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - (lam : ℂ) • (H_EHᴴ * H_EH) -
    (z₁ : ℂ) • (Adotᴴ * Adot) - z₂ • (Adotᴴ * A) - star z₂ • (Aᴴ * Adot) -
    (z₃ : ℂ) • (Aᴴ * A)
theorem pointDualD_def (M N_S N_EH : ℕ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (lam nu z₁ z₃ : ℝ) (z₂ : ℂ) :
    pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂ =
      (nu : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - (lam : ℂ) • (H_EHᴴ * H_EH) -
        (z₁ : ℂ) • (Adotᴴ * Adot) - z₂ • (Adotᴴ * A) - star z₂ • (Aᴴ * Adot) -
        (z₃ : ℂ) • (Aᴴ * A) := by rfl
@[simp, grind =]
theorem pointDualD_apply (M N_S N_EH : ℕ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (lam nu z₁ z₃ : ℝ) (z₂ : ℂ) (i j : Fin M) :
    pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂ i j =
      ((nu : ℂ) * (1 : Matrix (Fin M) (Fin M) ℂ) i j -
        (lam : ℂ) * (H_EHᴴ * H_EH) i j -
        (z₁ : ℂ) * (Adotᴴ * Adot) i j -
        z₂ * (Adotᴴ * A) i j -
        star z₂ * (Aᴴ * Adot) i j -
        (z₃ : ℂ) * (Aᴴ * A) i j) := by rfl

/-- `pointDualD` is always Hermitian. -/
theorem isHermitian_pointDualD (M N_S N_EH : ℕ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (lam nu z₁ z₃ : ℝ) (z₂ : ℂ) :
    (pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂).IsHermitian := by
  have smul_herm : ∀ (r : ℝ) {X : Matrix (Fin M) (Fin M) ℂ},
      X.IsHermitian → ((r : ℂ) • X).IsHermitian := by
    intro r X hX
    rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
  have h1 : ((nu : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).IsHermitian :=
    smul_herm nu isHermitian_one
  have h2 : ((lam : ℂ) • (H_EHᴴ * H_EH)).IsHermitian :=
    smul_herm lam (isHermitian_conjTranspose_mul_self H_EH)
  have h3 : ((z₁ : ℂ) • (Adotᴴ * Adot)).IsHermitian :=
    smul_herm z₁ (isHermitian_conjTranspose_mul_self Adot)
  have h4 : ((z₃ : ℂ) • (Aᴴ * A)).IsHermitian :=
    smul_herm z₃ (isHermitian_conjTranspose_mul_self A)
  have h5 : (z₂ • (Adotᴴ * A) + star z₂ • (Aᴴ * Adot)).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, star_star, add_comm]
  have hsum : pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂ =
      (nu : ℂ) • 1 - (lam : ℂ) • (H_EHᴴ * H_EH) - (z₁ : ℂ) • (Adotᴴ * Adot) -
        (z₂ • (Adotᴴ * A) + star z₂ • (Aᴴ * Adot)) - (z₃ : ℂ) • (Aᴴ * A) := by
    rw [pointDualD_def]; abel
  rw [hsum]
  exact (((h1.sub h2).sub h3).sub h5).sub h4

/-- ULA specialization of the composite dual matrix $\boldsymbol{D}$ using the steering-vector
Gram identities and $\boldsymbol{a}^H\boldsymbol{\dot{a}} = 0$. -/
theorem pointDualD_ula (M N_S N_EH : ℕ) (θ : ℝ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (lam nu z₁ z₃ : ℝ) (z₂ : ℂ) :
    let a := ulaSteeringVec M θ
    let adot := ulaSteeringDerivVec M θ
    let adotr := ulaSteeringDerivVec N_S θ
    pointDualD M N_S N_EH (pointTargetSteeringMatrix M N_S θ) (pointTargetDerivMatrix M N_S θ)
        H_EH lam nu z₁ z₃ z₂ =
      (nu : ℂ) • 1 - (lam : ℂ) • (H_EHᴴ * H_EH) -
        (N_S : ℂ) • ((z₁ : ℂ) • vecMulVec (star adot) adot +
          z₂ • vecMulVec (star adot) a + star z₂ • vecMulVec (star a) adot +
          (z₃ : ℂ) • vecMulVec (star a) a) -
        (z₁ : ℂ) • ((star adotr ⬝ᵥ adotr) • vecMulVec (star a) a) := by
  dsimp only
  rw [pointDualD_def, conjTranspose_mul_pointTargetDerivMatrix,
    conjTranspose_pointTargetDerivMatrix_mul_pointTargetSteeringMatrix,
    conjTranspose_pointTargetSteeringMatrix_mul_pointTargetDerivMatrix,
    conjTranspose_mul_pointTargetSteeringMatrix]
  simp only [smul_add, smul_smul]
  rw [mul_comm (z₁ : ℂ) (N_S : ℂ), mul_comm z₂ (N_S : ℂ),
    mul_comm (star z₂) (N_S : ℂ), mul_comm (z₃ : ℂ) (N_S : ℂ)]
  abel

/-- Lagrangian $\mathcal{L}(\boldsymbol{S}, \lambda, \nu, \boldsymbol{Z})$ of problem
$(\mathrm{P}1)$ after the Schur-complement reformulation. -/
noncomputable def pointLagrangian {M N_ID N_S N_EH : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ) (z₂ : ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  achievableRate σ_ID_sq H_ID S -
    RCLike.re (pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂ * S).trace -
    lam * Γ_EH + nu * P - z₁ / Γ_S1
theorem pointLagrangian_def {M N_ID N_S N_EH : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ) (z₂ : ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S =
      achievableRate σ_ID_sq H_ID S -
        RCLike.re (pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂ * S).trace -
        lam * Γ_EH + nu * P - z₁ / Γ_S1 := by rfl
@[simp, grind =]
theorem pointLagrangian_apply {M N_ID N_S N_EH : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ) (z₂ : ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S =
      achievableRate σ_ID_sq H_ID S -
        RCLike.re (pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂ * S).trace -
        lam * Γ_EH + nu * P - z₁ / Γ_S1 := by rfl

private theorem re_ofReal_mul_trace {M : ℕ} (c : ℝ) (X : Matrix (Fin M) (Fin M) ℂ) :
    RCLike.re ((c : ℂ) * X.trace) = c * RCLike.re X.trace := by
  rw [RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl

/-- Expanded form of `pointLagrangian` separating the rate, energy, power, and CRB dual terms. -/
theorem pointLagrangian_eq_expanded {M N_ID N_S N_EH : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ) (z₂ : ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S =
      achievableRate σ_ID_sq H_ID S + lam * (harvestedEnergy H_EH S - Γ_EH) +
        nu * (P - RCLike.re S.trace) + z₁ * (crb1TraceAdotAdot Adot S - 1 / Γ_S1) +
        RCLike.re (z₂ * (Adotᴴ * A * S).trace + star z₂ * (Aᴴ * Adot * S).trace) +
        z₃ * crb1TraceAA A S := by
  rw [pointLagrangian_def, pointDualD_def]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, map_sub,
    Matrix.trace_smul, smul_eq_mul, re_ofReal_mul_trace, map_add]
  rw [← harvestedEnergy_eq_trace_conjTranspose_mul H_EH S, ← crb1TraceAdotAdot_def,
    ← crb1TraceAA_def]
  ring

/-- For any Hermitian matrix `S`, `pointLagrangian` equals the sum of `achievableRate` and the
primal constraint violations weighted by $(\lambda, \nu, \boldsymbol{Z})$. -/
theorem pointLagrangian_eq_trace_Z {M N_ID N_S N_EH : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ) (z₂ : ℂ)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.IsHermitian) :
    pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S =
      achievableRate σ_ID_sq H_ID S + lam * (harvestedEnergy H_EH S - Γ_EH) +
        nu * (P - RCLike.re S.trace) +
        RCLike.re (dualZMatrix z₁ z₂ z₃ * pointCRBSchurMatrix A Adot Γ_S1 S).trace := by
  have htr : (dualZMatrix z₁ z₂ z₃ * pointCRBSchurMatrix A Adot Γ_S1 S).trace =
      (z₁ : ℂ) * ((crb1TraceAdotAdot Adot S - 1 / Γ_S1 : ℝ) : ℂ) +
        z₂ * crb1TraceAdotA A Adot S +
        star z₂ * star (crb1TraceAdotA A Adot S) +
        (z₃ : ℂ) * (crb1TraceAA A S : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      dualZMatrix_apply, pointCRBSchurMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have h00 : RCLike.re ((z₁ : ℂ) * ((crb1TraceAdotAdot Adot S - 1 / Γ_S1 : ℝ) : ℂ)) =
      z₁ * (crb1TraceAdotAdot Adot S - 1 / Γ_S1) := by
    rw [← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  have h11 : RCLike.re ((z₃ : ℂ) * (crb1TraceAA A S : ℂ)) = z₃ * crb1TraceAA A S := by
    rw [← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  have hcross : star (crb1TraceAdotA A Adot S) = (Aᴴ * Adot * S).trace := by
    rw [crb1TraceAdotA_def, star_trace_conjTranspose_mul_mul A Adot hS]
  rw [pointLagrangian_eq_expanded, htr]
  simp only [map_add]
  rw [h00, h11, hcross, crb1TraceAdotA_def]
  ring

/-- Weak duality for problem $(\mathrm{P}1)$: for any feasible `S` and dual feasible multipliers
$\lambda \ge 0$, $\nu \ge 0$, $\boldsymbol{Z} \succeq \boldsymbol{0}$,
`achievableRate σ_ID_sq H_ID S ≤ pointLagrangian ... S`. -/
theorem le_pointLagrangian_of_isFeasibleP1 {M N_ID N_S N_EH : ℕ} {σ_S_sq σ_ID_sq : ℝ} {α : ℂ}
    {L : ℕ} {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {A Adot : Matrix (Fin N_S) (Fin M) ℂ}
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {Γ_EH Γ_S P lam nu z₁ z₃ : ℝ} {z₂ : ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ}
    (hFeas : IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S)
    (hσ : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (hZ : (dualZMatrix z₁ z₂ z₃).PosSemidef) :
    achievableRate σ_ID_sq H_ID S ≤
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH (Γ_S1 σ_S_sq α L Γ_S) P lam nu z₁ z₃ z₂ S := by
  have hSchur := posSemidef_pointCRBSchurMatrix_of_isFeasibleP1 hFeas hσ hα hL hΓ
  rcases hFeas with ⟨hS, hEH, _, _, hTr⟩
  rw [pointLagrangian_eq_trace_Z _ _ _ _ _ _ _ _ _ _ _ _ _ hS.isHermitian]
  have h1 : 0 ≤ lam * (harvestedEnergy H_EH S - Γ_EH) := mul_nonneg hlam (sub_nonneg.mpr hEH)
  have h2 : 0 ≤ nu * (P - RCLike.re S.trace) := mul_nonneg hnu (sub_nonneg.mpr hTr)
  have h3 : 0 ≤ RCLike.re (dualZMatrix z₁ z₂ z₃ *
      pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) S).trace :=
    re_trace_mul_nonneg_of_posSemidef hZ hSchur
  linarith

/-! ### Schur-Complement LMI Helpers -/

/-- If the $2 \times 2$ Schur-complement matrix `pointCRBSchurMatrix A Adot Γ_S1 S` is positive
definite, then `0 < crb1TraceAA A S`. -/
theorem crb1TraceAA_pos_of_posDef_schurMatrix {M N_S : ℕ}
    {A Adot : Matrix (Fin N_S) (Fin M) ℂ} {Γ_S1 : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hPD : (pointCRBSchurMatrix A Adot Γ_S1 S).PosDef) :
    0 < crb1TraceAA A S := by
  rw [pointCRBSchurMatrix_def, posDef_hermitianTwoByTwo_iff] at hPD
  exact hPD.1

/-- Affine linearity of `pointCRBSchurMatrix` under affine combinations with `a + b = 1`. -/
theorem isAffine_pointCRBSchurMatrix {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (Γ_S1 : ℝ) {a b : ℝ} (hab : a + b = 1) (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ) :
    pointCRBSchurMatrix A Adot Γ_S1 (a • S₁ + b • S₂) =
      a • pointCRBSchurMatrix A Adot Γ_S1 S₁ +
        b • pointCRBSchurMatrix A Adot Γ_S1 S₂ := by
  have hre : ∀ (B : Matrix (Fin N_S) (Fin M) ℂ) (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ),
      RCLike.re (Bᴴ * B * (a • S₁ + b • S₂)).trace =
        a * RCLike.re (Bᴴ * B * S₁).trace + b * RCLike.re (Bᴴ * B * S₂).trace := fun B S₁ S₂ ↦ by
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, map_add,
      RCLike.smul_re]
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  all_goals
    simp only [pointCRBSchurMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, crb1TraceAA_def, crb1TraceAdotAdot_def,
      crb1TraceAdotA_def, Complex.real_smul]
  · rw [hre]
    calc
      ((a * RCLike.re (Adotᴴ * Adot * S₁).trace +
          b * RCLike.re (Adotᴴ * Adot * S₂).trace - 1 / Γ_S1 : ℝ) : ℂ)
        = ((a * RCLike.re (Adotᴴ * Adot * S₁).trace +
            b * RCLike.re (Adotᴴ * Adot * S₂).trace - (a + b) * (1 / Γ_S1) : ℝ) : ℂ) := by
          rw [hab, one_mul]
      _ = _ := by push_cast; ring
  · simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Complex.real_smul, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  · simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Complex.real_smul]
  · rw [hre]; push_cast; rfl

/-! ### Lemma 1: Necessary Conditions for Dual Boundedness -/

private theorem trace_mul_vecMulVec_self_star {M : ℕ} (D : Matrix (Fin M) (Fin M) ℂ)
    (v : Fin M → ℂ) : (D * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ (D *ᵥ v) := by
  have h := trace_vecMulVec_star_mul (star v) (star v) D
  rw [star_star] at h
  rw [Matrix.trace_mul_comm, h]

private theorem mul_vecMulVec_self_star_conjTranspose {M N_ID : ℕ}
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (x : Fin M → ℂ) :
    H_ID * Matrix.vecMulVec x (star x) * H_IDᴴ =
      Matrix.vecMulVec (H_ID *ᵥ x) (star (H_ID *ᵥ x)) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Lemma 1 (general Hermitian form)**: if $S \mapsto R(\boldsymbol{S}) -
\mathrm{Re}\,\mathrm{tr}(\boldsymbol{D}\boldsymbol{S})$ is bounded above on $\boldsymbol{S} \succeq
\boldsymbol{0}$ for a Hermitian matrix $\boldsymbol{D}$ and $\sigma_{\mathrm{ID}}^2 > 0$, then
$\boldsymbol{D} \succeq \boldsymbol{0}$ and $\ker(\boldsymbol{D}) \subseteq
\ker(\boldsymbol{H}_{\mathrm{ID}})$. -/
theorem posSemidef_and_ker_le_of_bddAbove {M N_ID : ℕ} {σ_ID_sq : ℝ}
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) {D : Matrix (Fin M) (Fin M) ℂ}
    (hσ : 0 < σ_ID_sq) (hD : D.IsHermitian)
    (hbdd : ∃ B : ℝ, ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      achievableRate σ_ID_sq H_ID S - RCLike.re (D * S).trace ≤ B) :
    D.PosSemidef ∧ ∀ x : Fin M → ℂ, D *ᵥ x = 0 → H_ID *ᵥ x = 0 := by
  rcases hbdd with ⟨B, hB⟩
  have hD_psd : D.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hD fun v ↦ ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, (hD.im_star_dotProduct_mulVec_self v).symm⟩
    by_contra! hneg
    set r : ℝ := RCLike.re (star v ⬝ᵥ (D *ᵥ v))
    set t : ℝ := (max B 0 + 1) / (-r)
    have ht_pos : 0 < t := div_pos (by linarith [le_max_right B 0]) (neg_pos.mpr hneg)
    let S : Matrix (Fin M) (Fin M) ℂ := t • Matrix.vecMulVec v (star v)
    have hS_psd : S.PosSemidef := (posSemidef_vecMulVec_self_star v).smul ht_pos.le
    have hrate : 0 ≤ achievableRate σ_ID_sq H_ID S := achievableRate_nonneg H_ID hS_psd hσ
    have htr : RCLike.re (D * S).trace = t * r := by
      simp only [S, r, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
        RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, trace_mul_vecMulVec_self_star]
    have hr_ne : r ≠ 0 := hneg.ne
    have htr_val : -RCLike.re (D * S).trace = max B 0 + 1 := by
      rw [htr]; dsimp [t]; field_simp [hr_ne]
    have hbound := hB S hS_psd
    linarith [le_max_left B 0]
  refine ⟨hD_psd, fun x hx ↦ ?_⟩
  by_contra hx_ne
  set u : Fin N_ID → ℂ := H_ID *ᵥ x
  have hu_pos : 0 < RCLike.re (star u ⬝ᵥ u) := by
    have h0 : star u ⬝ᵥ u ≠ 0 := mt dotProduct_star_self_eq_zero.mp hx_ne
    have hnonneg : 0 ≤ star u ⬝ᵥ u := dotProduct_star_self_nonneg u
    have him : (star u ⬝ᵥ u).im = 0 := (Complex.nonneg_iff.mp hnonneg).2.symm
    rcases eq_or_lt_of_le (Complex.nonneg_iff.mp hnonneg).1 with hre0 | hre_pos
    · exact absurd (Complex.ext hre0.symm him) h0
    · exact hre_pos
  set unorm : ℝ := RCLike.re (star u ⬝ᵥ u)
  set M₀ : ℝ := max B 0 + 1
  set t : ℝ := σ_ID_sq * (2 ^ M₀ - 1) / unorm
  have hpow_gt : (1 : ℝ) < 2 ^ M₀ :=
    Real.one_lt_rpow (by norm_num) (by dsimp [M₀]; linarith [le_max_right B 0])
  have ht_pos : 0 < t := div_pos (mul_pos hσ (sub_pos.mpr hpow_gt)) hu_pos
  let S : Matrix (Fin M) (Fin M) ℂ := t • Matrix.vecMulVec x (star x)
  have hS_psd : S.PosSemidef := (posSemidef_vecMulVec_self_star x).smul ht_pos.le
  have hDS : D * S = 0 := by
    dsimp [S]
    rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hx, Matrix.zero_vecMulVec, smul_zero]
  have htr : RCLike.re (D * S).trace = 0 := by rw [hDS, Matrix.trace_zero, map_zero]
  have hHS : H_ID * S * H_IDᴴ = t • Matrix.vecMulVec u (star u) := by
    dsimp [S, u]
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_self_star_conjTranspose]
  have hdet_eq : (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)).det =
      ((1 + (t / σ_ID_sq) * unorm : ℝ) : ℂ) := by
    have hsmul : ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ) =
        Matrix.replicateCol Unit ((t / σ_ID_sq : ℝ) • u) *
          Matrix.replicateRow Unit (star u) := by
      rw [hHS]
      ext i j
      simp only [Matrix.smul_apply, vecMulVec_apply, Matrix.mul_apply, Finset.univ_unique,
        Finset.sum_singleton, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul]
      push_cast; ring
    rw [hsmul, Matrix.det_one_add_replicateCol_mul_replicateRow]
    have hdot : star u ⬝ᵥ ((t / σ_ID_sq : ℝ) • u) =
        ((t / σ_ID_sq : ℝ) : ℂ) * (unorm : ℂ) := by
      rw [dotProduct_smul, Complex.real_smul]
      have him : (star u ⬝ᵥ u).im = 0 :=
        (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg u)).2.symm
      congr 1; exact Complex.ext rfl him
    rw [hdot]; push_cast; ring
  have hrate : achievableRate σ_ID_sq H_ID S = M₀ := by
    rw [achievableRate_def, hdet_eq, RCLike.re_to_complex, Complex.ofReal_re]
    have hexpr : 1 + (t / σ_ID_sq) * unorm = 2 ^ M₀ := by
      dsimp [t]; field_simp [hσ.ne', hu_pos.ne']; ring
    rw [hexpr, Real.logb_rpow (by norm_num) (by norm_num)]
  have hbound := hB S hS_psd
  rw [hrate, htr, sub_zero] at hbound
  dsimp [M₀] at hbound; linarith [le_max_left B 0]

/-- Orthogonal-complement range characterization for a Hermitian matrix $\boldsymbol{D}$:
$\mathcal{R}(\boldsymbol{H}_{\mathrm{ID}}^H) \subseteq \mathcal{R}(\boldsymbol{D})$ iff
$\ker(\boldsymbol{D}) \subseteq \ker(\boldsymbol{H}_{\mathrm{ID}})$. -/
theorem range_conjTranspose_le_range_iff_ker_le {M N_ID : ℕ}
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) {D : Matrix (Fin M) (Fin M) ℂ}
    (hD : D.IsHermitian) :
    LinearMap.range H_IDᴴ.mulVecLin ≤ LinearMap.range D.mulVecLin ↔
      ∀ x : Fin M → ℂ, D *ᵥ x = 0 → H_ID *ᵥ x = 0 := by
  constructor
  · intro hrange x hx
    refine dotProduct_star_self_eq_zero.mp ?_
    obtain ⟨y, hy⟩ := hrange (LinearMap.mem_range_self H_IDᴴ.mulVecLin (H_ID *ᵥ x))
    rw [Matrix.mulVecLin_apply] at hy
    calc
      star (H_ID *ᵥ x) ⬝ᵥ (H_ID *ᵥ x)
        = star x ⬝ᵥ (H_IDᴴ *ᵥ (H_ID *ᵥ x)) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      _ = star x ⬝ᵥ (D *ᵥ y) := by rw [← Matrix.mulVecLin_apply, hy]
      _ = star (D *ᵥ x) ⬝ᵥ y := by
          conv_lhs => rw [Matrix.dotProduct_mulVec, ← hD.eq, ← Matrix.star_mulVec]
      _ = 0 := by rw [hx, star_zero, zero_dotProduct]
  · intro hker z hz
    rcases hz with ⟨w, hw⟩
    rw [← hw, Matrix.mulVecLin_apply]
    let U : Matrix (Fin M) (Fin M) ℂ := hD.eigenvectorUnitary
    let σ : Fin M → ℝ := hD.eigenvalues
    have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hD.eigenvectorUnitary
    have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self hD.eigenvectorUnitary
    have hD_eq : D = U * Matrix.diagonal (RCLike.ofReal ∘ σ) * star U := by
      simpa only [Unitary.conjStarAlgAut_apply] using hD.spectral_theorem
    let b : Fin M → ℂ := star U *ᵥ (H_IDᴴ *ᵥ w)
    let c : Fin M → ℂ := fun i ↦ if σ i = 0 then 0 else b i / (σ i : ℂ)
    refine ⟨U *ᵥ c, ?_⟩
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ σ) *ᵥ c = b := by
      ext i
      rw [Matrix.mulVec_diagonal, Function.comp_apply]
      by_cases hσi : σ i = 0
      · simp only [c, hσi, ↓reduceIte, mul_zero, RCLike.ofReal_zero]
        have hcol_eig : D *ᵥ U.col i = 0 := by
          dsimp [σ] at hσi
          rw [hD.eigenvectorUnitary_col_eq, hD.mulVec_eigenvectorBasis, hσi, zero_smul]
        have hHid_col : H_ID *ᵥ U.col i = 0 := hker (U.col i) hcol_eig
        have hrow : Uᴴ.row i = star (U.col i) := by
          ext j; simp [Matrix.row_apply, Matrix.conjTranspose_apply, Matrix.col_apply]
        have hbi : b i = 0 := by
          dsimp [b]
          rw [Matrix.star_eq_conjTranspose, Matrix.mulVec_apply, hrow, Matrix.dotProduct_mulVec,
            ← Matrix.star_mulVec, hHid_col, star_zero, zero_dotProduct]
        exact hbi.symm
      · simp only [c, hσi, ↓reduceIte, RCLike.ofReal_eq_complex_ofReal]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hσi)
    calc
      D.mulVecLin (U *ᵥ c)
        = (U * Matrix.diagonal (RCLike.ofReal ∘ σ) * star U) *ᵥ (U *ᵥ c) := by
          rw [Matrix.mulVecLin_apply, hD_eq]
      _ = ((U * Matrix.diagonal (RCLike.ofReal ∘ σ)) * star U * U) *ᵥ c := by
          rw [Matrix.mulVec_mulVec]
      _ = (U * Matrix.diagonal (RCLike.ofReal ∘ σ)) *ᵥ c := by
          rw [Matrix.mul_assoc, hU_mul', Matrix.mul_one]
      _ = U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ σ) *ᵥ c) := by
          rw [← Matrix.mulVec_mulVec]
      _ = U *ᵥ b := by rw [hdiag]
      _ = H_IDᴴ *ᵥ w := by dsimp [b]; rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]

/-- **Lemma 1** (`\label{lem1}`, eq. (15)): if the Lagrangian dual objective $g(\lambda, \nu,
\boldsymbol{Z}) = \sup_{\boldsymbol{S} \succeq \boldsymbol{0}} \mathcal{L}(\boldsymbol{S},
\lambda, \nu, \boldsymbol{Z})$ is bounded above, then $\boldsymbol{D} \succeq \boldsymbol{0}$
and $\mathcal{R}(\boldsymbol{H}_{\mathrm{ID}}^H) \subseteq \mathcal{R}(\boldsymbol{D})$. -/
theorem pointDualD_posSemidef_and_range_of_bddAbove {M N_ID N_S N_EH : ℕ} {σ_ID_sq : ℝ}
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ) (z₂ : ℂ)
    (hσ : 0 < σ_ID_sq)
    (hbdd : ∃ B : ℝ, ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S ≤ B) :
    (pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂).PosSemidef ∧
      LinearMap.range H_IDᴴ.mulVecLin ≤
        LinearMap.range (pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂).mulVecLin := by
  let D := pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂
  have hD_herm := isHermitian_pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂
  rcases hbdd with ⟨B, hB⟩
  have hbdd' : ∃ B' : ℝ, ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      achievableRate σ_ID_sq H_ID S - RCLike.re (D * S).trace ≤ B' :=
    ⟨B + lam * Γ_EH - nu * P + z₁ / Γ_S1, fun S hS ↦ by
      have hL := hB S hS; rw [pointLagrangian_def] at hL; linarith⟩
  obtain ⟨hD_psd, hker⟩ := posSemidef_and_ker_le_of_bddAbove H_ID hσ hD_herm hbdd'
  exact ⟨hD_psd, (range_conjTranspose_le_range_iff_ker_le H_ID hD_herm).mpr hker⟩

/-! ### Section III-A: General Point-Target C-min Optimality -/

/-- Closed form for the sum of squared centered ULA phase offsets:
$\sum_{k=0}^{N-1} \phi_{N,k}^2 = \frac{\pi^2 N(N^2 - 1)}{12}$. -/
theorem sum_ulaPhaseOffset_sq_eq (N : ℕ) :
    ∑ k : Fin N, (ulaPhaseOffset N k) ^ 2 =
      Real.pi ^ 2 * ((N : ℝ) * ((N : ℝ) ^ 2 - 1)) / 12 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ k : Fin N,
        ulaPhaseOffset (N + 1) k.castSucc = ulaPhaseOffset N k - Real.pi / 2 := fun k ↦ by
      simp only [ulaPhaseOffset_apply, Fin.val_castSucc, Nat.cast_succ]; ring
    have hlast : ulaPhaseOffset (N + 1) (Fin.last N) = (N : ℝ) * Real.pi / 2 := by
      simp only [ulaPhaseOffset_apply, Fin.val_last, Nat.cast_succ]; ring
    have hsum_cast : ∑ k : Fin N, (ulaPhaseOffset (N + 1) k.castSucc) ^ 2 =
        (∑ k : Fin N, (ulaPhaseOffset N k) ^ 2) -
          Real.pi * (∑ k : Fin N, ulaPhaseOffset N k) + (N : ℝ) * (Real.pi / 2) ^ 2 := by
      simp_rw [hcast, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul : ∑ k : Fin N, 2 * ulaPhaseOffset N k * (Real.pi / 2) =
          Real.pi * ∑ k : Fin N, ulaPhaseOffset N k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul]
    rw [hsum_cast, sum_ulaPhaseOffset_eq_zero, mul_zero, sub_zero, hlast, ih]
    push_cast; ring

/-- Monotonicity of scaled squared ULA phase-offset sums for $M \le N_{\mathrm{S}}$. -/
theorem sum_ulaPhaseOffset_sq_mul_le {M N_S : ℕ} (h : M ≤ N_S) :
    (N_S : ℝ) * ∑ k : Fin M, (ulaPhaseOffset M k) ^ 2 ≤
      (M : ℝ) * ∑ k : Fin N_S, (ulaPhaseOffset N_S k) ^ 2 := by
  rw [sum_ulaPhaseOffset_sq_eq, sum_ulaPhaseOffset_sq_eq]
  have hMN : (M : ℝ) ^ 2 ≤ (N_S : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg M) (Nat.cast_le.mpr h) 2
  have hcoeff : 0 ≤ Real.pi ^ 2 * (M : ℝ) * (N_S : ℝ) / 12 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hMN 1) hcoeff]

/-- Strict monotonicity of scaled squared ULA phase-offset sums for $0 < M < N_{\mathrm{S}}$. -/
theorem sum_ulaPhaseOffset_sq_lt_of_lt {M N_S : ℕ} (hM : 0 < M) (h : M < N_S) :
    (N_S : ℝ) * ∑ k : Fin M, (ulaPhaseOffset M k) ^ 2 <
      (M : ℝ) * ∑ k : Fin N_S, (ulaPhaseOffset N_S k) ^ 2 := by
  rw [sum_ulaPhaseOffset_sq_eq, sum_ulaPhaseOffset_sq_eq]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNS_pos : (0 : ℝ) < (N_S : ℝ) := Nat.cast_pos.mpr (hM.trans h)
  have hMN : (M : ℝ) ^ 2 < (N_S : ℝ) ^ 2 := by
    have hlt : (M : ℝ) < (N_S : ℝ) := Nat.cast_lt.mpr h
    nlinarith
  have hcoeff : 0 < Real.pi ^ 2 * (M : ℝ) * (N_S : ℝ) / 12 := by positivity
  nlinarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hMN 1) hcoeff]

/-- For $M \le N_{\mathrm{S}}$, $N_{\mathrm{S}}\|\boldsymbol{\dot{a}}_t(\theta)\|^2 \le
M\|\boldsymbol{\dot{a}}_r(\theta)\|^2$. -/
theorem sum_ulaPhaseOffset_mul_cos_sq_le {M N_S : ℕ} (h : M ≤ N_S) (θ : ℝ) :
    (N_S : ℝ) * ∑ k : Fin M, (ulaPhaseOffset M k * Real.cos θ) ^ 2 ≤
      (M : ℝ) * ∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2 := by
  have hfact : ∀ N : ℕ, ∑ k : Fin N, (ulaPhaseOffset N k * Real.cos θ) ^ 2 =
      (Real.cos θ) ^ 2 * ∑ k : Fin N, (ulaPhaseOffset N k) ^ 2 := fun N ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfact M, hfact N_S, mul_left_comm, mul_left_comm (M : ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_ulaPhaseOffset_sq_mul_le h) (sq_nonneg _)

/-- Positivity of $\|\boldsymbol{\dot{a}}(\theta)\|^2$ when $1 < M$ and $\cos\theta \neq 0$. -/
theorem sum_ulaPhaseOffset_mul_cos_sq_pos {M : ℕ} {θ : ℝ}
    (hM : 1 < M) (hcos : Real.cos θ ≠ 0) :
    0 < ∑ k : Fin M, (ulaPhaseOffset M k * Real.cos θ) ^ 2 := by
  have hfact : ∑ k : Fin M, (ulaPhaseOffset M k * Real.cos θ) ^ 2 =
      (Real.cos θ) ^ 2 * ∑ k : Fin M, (ulaPhaseOffset M k) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfact, sum_ulaPhaseOffset_sq_eq]
  have hM_gt : (1 : ℝ) < (M : ℝ) := Nat.one_lt_cast.mpr hM
  have hcos_pos : 0 < (Real.cos θ) ^ 2 := sq_pos_iff.mpr hcos
  have hsq_sub : 0 < (M : ℝ) ^ 2 - 1 := by nlinarith
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  positivity

private theorem vecMulVec_star_mul_vecMulVec_star {M : ℕ} (u v : Fin M → ℂ) :
    Matrix.vecMulVec (star u) u * Matrix.vecMulVec (star v) v =
      (u ⬝ᵥ star v) • Matrix.vecMulVec (star u) v := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    smul_eq_mul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem conjTranspose_vecMulVec_star_self {M : ℕ} (u : Fin M → ℂ) :
    (Matrix.vecMulVec (star u) u)ᴴ = Matrix.vecMulVec (star u) u := by
  ext i j; simp [vecMulVec_apply, mul_comm]

/-- When $1 < M$ and $\cos\theta \neq 0$, the orthogonal rank-two projector sum onto
$\boldsymbol{a}_t^\dag(\theta)$ and $\boldsymbol{\dot{a}}_t^\dag(\theta)$ satisfies
$\frac{1}{M}\boldsymbol{a}_t^\dag \boldsymbol{a}_t^T +
\frac{1}{\|\boldsymbol{\dot{a}}_t\|^2}\boldsymbol{\dot{a}}_t^\dag \boldsymbol{\dot{a}}_t^T
\preceq \boldsymbol{I}_M$. -/
theorem posSemidef_proj_sum_ulaSteering_le_one {M : ℕ} {θ : ℝ}
    (hM : 1 < M) (hcos : Real.cos θ ≠ 0) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) -
      ((((M : ℝ)⁻¹ : ℝ) : ℂ) •
          Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) +
        (((∑ k : Fin M, (ulaPhaseOffset M k * Real.cos θ) ^ 2)⁻¹ : ℝ) : ℂ) •
          Matrix.vecMulVec (star (ulaSteeringDerivVec M θ))
            (ulaSteeringDerivVec M θ))).PosSemidef := by
  set a := ulaSteeringVec M θ
  set adot := ulaSteeringDerivVec M θ
  set ct : ℝ := ∑ k : Fin M, (ulaPhaseOffset M k * Real.cos θ) ^ 2
  have hct_pos : 0 < ct := sum_ulaPhaseOffset_mul_cos_sq_pos hM hcos
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set P₁ : Matrix (Fin M) (Fin M) ℂ := (M : ℝ)⁻¹ • Matrix.vecMulVec (star a) a
  set P₂ : Matrix (Fin M) (Fin M) ℂ := ct⁻¹ • Matrix.vecMulVec (star adot) adot
  set Q : Matrix (Fin M) (Fin M) ℂ := 1 - (P₁ + P₂)
  have hP₁_sq : P₁ * P₁ = P₁ := by
    dsimp [P₁]
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_star_mul_vecMulVec_star,
      dotProduct_ulaSteeringVec_star_self]
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; field_simp [hM_ne]
  have hP₂_sq : P₂ * P₂ = P₂ := by
    have hdot : adot ⬝ᵥ star adot = (ct : ℂ) :=
      dotProduct_ulaSteeringDerivVec_star_self M θ
    dsimp [P₂]
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_star_mul_vecMulVec_star, hdot]
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hct_pos.ne']
  have hP₁₂ : P₁ * P₂ = 0 := by
    dsimp [P₁, P₂]
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_star_mul_vecMulVec_star,
      dotProduct_ulaSteeringVec_star_ulaSteeringDerivVec, zero_smul, smul_zero, smul_zero]
  have hP₂₁ : P₂ * P₁ = 0 := by
    dsimp [P₁, P₂]
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_star_mul_vecMulVec_star,
      dotProduct_ulaSteeringDerivVec_star_ulaSteeringVec, zero_smul, smul_zero, smul_zero]
  have hQ_herm : Qᴴ = Q := by
    have h1 : P₁ᴴ = P₁ := by
      dsimp [P₁]; rw [conjTranspose_smul, star_trivial, conjTranspose_vecMulVec_star_self]
    have h2 : P₂ᴴ = P₂ := by
      dsimp [P₂]; rw [conjTranspose_smul, star_trivial, conjTranspose_vecMulVec_star_self]
    dsimp [Q]; rw [conjTranspose_sub, conjTranspose_one, conjTranspose_add, h1, h2]
  have hQ_sq : Qᴴ * Q = Q := by
    rw [hQ_herm]
    dsimp [Q]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, Matrix.mul_add, hP₁_sq, hP₁₂, hP₂₁, hP₂_sq, add_zero, zero_add]
    abel
  change Q.PosSemidef
  exact hQ_sq ▸ posSemidef_conjTranspose_mul_self Q

/-- General point-target C-min optimality (Section III-A): for $1 < M \le N_{\mathrm{S}}$,
$\cos\theta \neq 0$, and **any** positive semidefinite transmit covariance matrix
$\boldsymbol{S} \succeq \boldsymbol{0}$ satisfying $\mathrm{tr}(\boldsymbol{S}) \le P$ and
positive CRB denominator, $\mathrm{CRB}_{\mathrm{min},1} \le \mathrm{CRB}_1(\boldsymbol{S})$. -/
theorem pointCMinValue_le_pointTargetCRB {M N_S : ℕ} {σ_S_sq : ℝ} {α : ℂ} {L : ℕ}
    {P θ : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hM : 1 < M) (hMNS : M ≤ N_S) (hσ : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L)
    (hP : 0 < P) (hcos : Real.cos θ ≠ 0)
    (hS : S.PosSemidef) (hTr : RCLike.re S.trace ≤ P)
    (hDen : 0 < crb1Denom (pointTargetSteeringMatrix M N_S θ)
      (pointTargetDerivMatrix M N_S θ) S) :
    pointCMinValue M N_S σ_S_sq α L P θ ≤
      pointTargetCRB σ_S_sq α L (pointTargetSteeringMatrix M N_S θ)
        (pointTargetDerivMatrix M N_S θ) S := by
  set A := pointTargetSteeringMatrix M N_S θ
  set Adot := pointTargetDerivMatrix M N_S θ
  set ct : ℝ := ∑ k : Fin M, (ulaPhaseOffset M k * Real.cos θ) ^ 2
  set cr : ℝ := ∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2
  set x : ℝ := RCLike.re (Matrix.vecMulVec (star (ulaSteeringVec M θ))
    (ulaSteeringVec M θ) * S).trace
  set y : ℝ := RCLike.re (Matrix.vecMulVec (star (ulaSteeringDerivVec M θ))
    (ulaSteeringDerivVec M θ) * S).trace
  have hNS_gt : 1 < N_S := lt_of_lt_of_le hM hMNS
  have hct_pos : 0 < ct := sum_ulaPhaseOffset_mul_cos_sq_pos hM hcos
  have hcr_pos : 0 < cr := sum_ulaPhaseOffset_mul_cos_sq_pos hNS_gt hcos
  have hy_nonneg : 0 ≤ y :=
    re_trace_mul_nonneg_of_posSemidef (posSemidef_vecMulVec_star_self _) hS
  have hAA_eq : crb1TraceAA A S = (N_S : ℝ) * x := by
    rw [crb1TraceAA_def, conjTranspose_mul_pointTargetSteeringMatrix, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_natCast, re_ofReal_mul_trace]
  have hAdotAdot_eq : crb1TraceAdotAdot Adot S = (N_S : ℝ) * y + cr * x := by
    rw [crb1TraceAdotAdot_def, conjTranspose_mul_pointTargetDerivMatrix, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      dotProduct_star_ulaSteeringDerivVec_self, smul_eq_mul, smul_eq_mul, map_add,
      ← Complex.ofReal_natCast, re_ofReal_mul_trace, re_ofReal_mul_trace]
  have hx_pos : 0 < x := by
    have hAA_pos := crb1TraceAA_pos_of_posSemidef_of_crb1Denom_pos hS hDen
    rw [hAA_eq] at hAA_pos
    exact pos_of_mul_pos_right hAA_pos (Nat.cast_nonneg N_S)
  have hproj := re_trace_mul_nonneg_of_posSemidef
    (posSemidef_proj_sum_ulaSteering_le_one hM hcos) hS
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, map_sub, map_add, re_ofReal_mul_trace, re_ofReal_mul_trace, sub_nonneg] at hproj
  have hxy_le : (M : ℝ)⁻¹ * x + ct⁻¹ * y ≤ P := hproj.trans hTr
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (N_S : ℝ) * ct ≤ (M : ℝ) * cr := sum_ulaPhaseOffset_mul_cos_sq_le hMNS θ
  have hcomb : cr * x + (N_S : ℝ) * y ≤ (M : ℝ) * cr * P := by
    have h1 : (M : ℝ) * cr * ((M : ℝ)⁻¹ * x) = cr * x := by field_simp [hM_ne]
    have h2 : (N_S : ℝ) * ct * (ct⁻¹ * y) = (N_S : ℝ) * y := by field_simp [hct_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_right hmul (mul_nonneg (inv_nonneg.mpr hct_pos.le) hy_nonneg),
      mul_le_mul_of_nonneg_left hxy_le (by positivity : 0 ≤ (M : ℝ) * cr)]
  have hden_le : crb1Denom A Adot S ≤ ((N_S : ℝ) * x) * ((M : ℝ) * cr * P) := by
    calc
      crb1Denom A Adot S
        = crb1TraceAdotAdot Adot S * crb1TraceAA A S - ‖crb1TraceAdotA A Adot S‖ ^ 2 :=
          crb1Denom_def A Adot S
      _ ≤ crb1TraceAdotAdot Adot S * crb1TraceAA A S := sub_le_self _ (sq_nonneg _)
      _ = ((N_S : ℝ) * x) * (cr * x + (N_S : ℝ) * y) := by rw [hAA_eq, hAdotAdot_eq]; ring
      _ ≤ ((N_S : ℝ) * x) * ((M : ℝ) * cr * P) := mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hNS_pos : (0 : ℝ) < (N_S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_nonneg : 0 ≤ (σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ))) * ((N_S : ℝ) * x) := by positivity
  rw [pointCMinValue_def, pointTargetCRB_def, hAA_eq]
  calc
    σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ) * cr * P * (M : ℝ))
      = ((σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ))) * ((N_S : ℝ) * x)) /
          (((N_S : ℝ) * x) * ((M : ℝ) * cr * P)) := by
        field_simp [hα_pos.ne', hL_pos.ne', hcr_pos.ne', hP.ne', hM_pos.ne', hNS_pos.ne',
          hx_pos.ne']
    _ ≤ ((σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ))) * ((N_S : ℝ) * x)) / crb1Denom A Adot S :=
        div_le_div_of_nonneg_left hnum_nonneg hDen hden_le

end Papers.arxiv_2211_10605
