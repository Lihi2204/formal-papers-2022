module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Adrien Taylor, Aymeric
   Dieuleveut, "Quadratic minimization: from conjugate gradient to an adaptive Heavy-ball method
   with Polyak step-sizes", arXiv:2210.06367 (v1), https://arxiv.org/abs/2210.06367. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_06367.SpectralInnerProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonal Residual Polynomials and Three-Term Recurrence

Construction and properties of the $\langle \cdot, \cdot \rangle_{XQ}$-orthogonal residual
polynomials $(P_t)_{t \in \mathbb{N}}$, their three-term recurrence, and finite-step
annihilation at $r = |\mathrm{Sp}_{e_0}(H)|$ from `main.tex`
(`arXiv:2210.06367v1`, lines 406–476).

## Main declarations

- `Papers.arxiv_2210_06367.orthoResidualPoly`: three-term orthogonal residual polynomial
  sequence $(P_t)_{t \in \mathbb{N}}$.
- `Papers.arxiv_2210_06367.orthoResidualPoly_one_eq`,
  `Papers.arxiv_2210_06367.orthoResidualPoly_recurrence`: non-vanishing denominator and explicit
  recurrence formulas.
- `Papers.arxiv_2210_06367.orthoResidualPoly_eval_zero`,
  `Papers.arxiv_2210_06367.orthoResidualPoly_natDegree_eq`,
  `Papers.arxiv_2210_06367.orthoResidualPoly_orthog`: normalization $P_t(0) = 1$, exact degree
  $\deg P_t = t$ for $t \le r$, and orthogonality $P_t \perp_{XQ} \mathbb{R}_{t-1}[X]$.
- `Papers.arxiv_2210_06367.polyInnerXQ_orthoResidualPoly_rank_eq_zero`,
  `Papers.arxiv_2210_06367.orthoResidualPoly_rank_eval_eq_zero`: annihilation at step
  $r = |\mathrm{Sp}_{e_0}(H)|$.

## Source correspondence

- Eqs. (9)–(10), Section 3 (`main.tex` lines 393–430).
- Eqs. (11)–(12), Section 3 (`main.tex` lines 436–475).

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2210_06367

open scoped InnerProductSpace Matrix

section OrthogonalResidualPolynomials

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Three-term orthogonal residual polynomial sequence $(P_t)_{t \in \mathbb{N}}$ generated
by the recurrence for
$t < |\mathrm{Sp}_{e_0}(H)|$ and frozen at $P_{t+1} = P_t$ once
$t \ge |\mathrm{Sp}_{e_0}(H)|$. -/
noncomputable def orthoResidualPoly (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (Q : ℝ[X])
    (e₀ : EuclideanSpace ℝ ι) : ℕ → ℝ[X]
  | 0 => 1
  | 1 =>
    if 0 < (activeEigenvalues H hH e₀).card then
      let a0 := polyInnerXQ H Q e₀ X 1 / polyInnerXQ H Q e₀ 1 1
      1 - C a0⁻¹ * X
    else
      1
  | t + 2 =>
    if t + 1 < (activeEigenvalues H hH e₀).card then
      let pCurr := orthoResidualPoly H hH Q e₀ (t + 1)
      let pPrev := orthoResidualPoly H hH Q e₀ t
      let aTilde := polyInnerXQ H Q e₀ (X * pCurr) pCurr / polyInnerXQ H Q e₀ pCurr pCurr
      let bTilde := polyInnerXQ H Q e₀ (X * pCurr) pPrev / polyInnerXQ H Q e₀ pPrev pPrev
      C (aTilde + bTilde)⁻¹ * ((C aTilde - X) * pCurr + C bTilde * pPrev)
    else
      orthoResidualPoly H hH Q e₀ (t + 1)

/-- Initial polynomial `orthoResidualPoly H hH Q e₀ 0 = 1`. -/
@[simp] theorem orthoResidualPoly_zero (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (Q : ℝ[X])
    (e₀ : EuclideanSpace ℝ ι) :
    orthoResidualPoly H hH Q e₀ 0 = 1 := by
  simp [orthoResidualPoly]

/-- Explicit step-1 formula ( at $t = 0$) when
$0 < |\mathrm{Sp}_{e_0}(H)|$. -/
theorem orthoResidualPoly_one_eq {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι)
    (hr : 0 < (activeEigenvalues H hH e₀).card) :
    let a0 := polyInnerXQ H Q e₀ X 1 / polyInnerXQ H Q e₀ 1 1
    a0 ≠ 0 ∧ orthoResidualPoly H hH Q e₀ 1 = 1 - C a0⁻¹ * X := by
  have hden : 0 < polyInnerXQ H Q e₀ 1 1 := by
    apply polyInnerXQ_self_pos_of_natDegree_lt hH hQ e₀ one_ne_zero
    simpa using hr
  have hnum_eq : polyInnerXQ H Q e₀ X 1 = polyInnerQ H Q e₀ (X * 1) (X * 1) := by
    have hpoly : X * X * Q * 1 = (X * 1) * Q * (X * 1) := by ring
    simp only [polyInnerXQ_def, polyInnerQ_def, hpoly]
  have hnum_pos : 0 < polyInnerXQ H Q e₀ X 1 := by
    rw [hnum_eq]
    refine lt_of_le_of_ne (polyInnerQ_X_mul_self_nonneg hH hQ e₀ 1) ?_
    intro hzero
    have hzero' : polyInnerQ H Q e₀ (X * 1) (X * 1) = 0 := hzero.symm
    rw [polyInnerQ_X_mul_self_eq_zero_iff hH hQ, mul_one] at hzero'
    have h1 : polyInnerXQ H Q e₀ 1 1 = 0 := by
      rw [polyInnerXQ_self_eq_zero_iff hH hQ]
      simpa using hzero'
    linarith
  have ha0 : polyInnerXQ H Q e₀ X 1 / polyInnerXQ H Q e₀ 1 1 ≠ 0 :=
    div_ne_zero hnum_pos.ne' hden.ne'
  refine ⟨ha0, ?_⟩
  simp [orthoResidualPoly, hr]

/-- When `(activeEigenvalues H hH e₀).card = 0`, `orthoResidualPoly H hH Q e₀ 1 = 1`. -/
theorem orthoResidualPoly_one_of_rank_zero (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (Q : ℝ[X])
    (e₀ : EuclideanSpace ℝ ι) (hr : ¬ 0 < (activeEigenvalues H hH e₀).card) :
    orthoResidualPoly H hH Q e₀ 1 = 1 := by
  simp [orthoResidualPoly, hr]

/-- When `¬ t + 1 < (activeEigenvalues H hH e₀).card`, `orthoResidualPoly` repeats `t + 1`. -/
theorem orthoResidualPoly_succ_succ_of_ge (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (Q : ℝ[X])
    (e₀ : EuclideanSpace ℝ ι) {t : ℕ} (ht : ¬ t + 1 < (activeEigenvalues H hH e₀).card) :
    orthoResidualPoly H hH Q e₀ (t + 2) = orthoResidualPoly H hH Q e₀ (t + 1) := by
  simp [orthoResidualPoly, ht]

private lemma eq_C_coeff_zero_of_mem_degreeLT_one {R : ℝ[X]}
    (hR : R ∈ Polynomial.degreeLT ℝ 1) :
    R = C (R.coeff 0) := by
  rw [Polynomial.mem_degreeLT] at hR
  exact Polynomial.eq_C_of_degree_le_zero (Order.le_of_lt_succ hR)

private lemma sub_leadingCoeff_div_mem_degreeLT {P R : ℝ[X]} {d : ℕ}
    (hP0 : P ≠ 0) (hP_deg : P.natDegree = d) (hR_deg : R.degree ≤ d) :
    R - C (R.coeff d / P.leadingCoeff) * P ∈ Polynomial.degreeLT ℝ d := by
  rw [Polynomial.mem_degreeLT]
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  refine (Polynomial.degree_lt_iff_coeff_zero _ d).mpr fun n hn ↦ ?_
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hPd : P.coeff d = P.leadingCoeff := by
      rw [← hP_deg, Polynomial.coeff_natDegree]
    rw [hPd, div_mul_cancel₀ _ hlc, sub_self]
  · have hRm : R.coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hR_deg (WithBot.coe_lt_coe.mpr hgt))
    have hPm : P.coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.symm ▸ hgt)
    simp [hRm, hPm]

private lemma degreeLT_succ_decomp {pCurr pPrev R : ℝ[X]} {t : ℕ}
    (ht : 1 ≤ t) (hpCurr_ne : pCurr ≠ 0) (hpPrev_ne : pPrev ≠ 0)
    (hCurr_deg : pCurr.natDegree = t) (hPrev_deg : pPrev.natDegree = t - 1)
    (hR : R ∈ Polynomial.degreeLT ℝ (t + 1)) :
    ∃ (c₁ c₂ : ℝ) (R₀ : ℝ[X]),
      R₀ ∈ Polynomial.degreeLT ℝ (t - 1) ∧ R = c₁ • pCurr + c₂ • pPrev + R₀ := by
  rw [Polynomial.mem_degreeLT] at hR
  have hR_le : R.degree ≤ (t : WithBot ℕ) := by
    have h1 : (((t + 1 : ℕ) : WithBot ℕ)) = (t : WithBot ℕ) + 1 := by push_cast; rfl
    rw [h1] at hR
    exact Order.le_of_lt_succ hR
  let c₁ := R.coeff t / pCurr.leadingCoeff
  let R₁ := R - C c₁ * pCurr
  have hR₁_lt : R₁ ∈ Polynomial.degreeLT ℝ t :=
    sub_leadingCoeff_div_mem_degreeLT hpCurr_ne hCurr_deg hR_le
  rw [Polynomial.mem_degreeLT] at hR₁_lt
  have hR₁_le : R₁.degree ≤ ((t - 1 : ℕ) : WithBot ℕ) := by
    have htsucc : (t : WithBot ℕ) = ((t - 1 : ℕ) : WithBot ℕ) + 1 := by
      have : (t - 1) + 1 = t := Nat.sub_add_cancel ht
      exact_mod_cast this.symm
    rw [htsucc] at hR₁_lt
    exact Order.le_of_lt_succ hR₁_lt
  let c₂ := R₁.coeff (t - 1) / pPrev.leadingCoeff
  let R₀ := R₁ - C c₂ * pPrev
  have hR₀_lt : R₀ ∈ Polynomial.degreeLT ℝ (t - 1) :=
    sub_leadingCoeff_div_mem_degreeLT hpPrev_ne hPrev_deg hR₁_le
  refine ⟨c₁, c₂, R₀, hR₀_lt, ?_⟩
  simp only [R₀, R₁, Polynomial.smul_eq_C_mul]
  ring

private lemma X_mul_mem_degreeLT {R : ℝ[X]} {k : ℕ}
    (hR : R ∈ Polynomial.degreeLT ℝ k) :
    X * R ∈ Polynomial.degreeLT ℝ (k + 1) := by
  rw [Polynomial.mem_degreeLT] at hR ⊢
  calc (X * R).degree
      ≤ X.degree + R.degree := Polynomial.degree_mul_le X R
    _ = 1 + R.degree := by simp
    _ < 1 + (k : WithBot ℕ) := WithBot.add_lt_add_left (by simp) hR
    _ = ((k + 1 : ℕ) : WithBot ℕ) := by push_cast; ring

private lemma polyInnerXQ_step_orthog {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι)
    {pCurr pPrev : ℝ[X]} {t : ℕ} (ht : 1 ≤ t) (htr : t < (activeEigenvalues H hH e₀).card)
    (hCurr_deg : pCurr.natDegree = t) (hPrev_deg : pPrev.natDegree = t - 1)
    (hCurr_eval0 : pCurr.eval 0 = 1) (hPrev_eval0 : pPrev.eval 0 = 1)
    (hCurr_orth : ∀ R ∈ Polynomial.degreeLT ℝ t, polyInnerXQ H Q e₀ pCurr R = 0)
    (hPrev_orth : ∀ R ∈ Polynomial.degreeLT ℝ (t - 1), polyInnerXQ H Q e₀ pPrev R = 0) :
    let aTilde := polyInnerXQ H Q e₀ (X * pCurr) pCurr / polyInnerXQ H Q e₀ pCurr pCurr
    let bTilde := polyInnerXQ H Q e₀ (X * pCurr) pPrev / polyInnerXQ H Q e₀ pPrev pPrev
    let W := (C aTilde - X) * pCurr + C bTilde * pPrev
    ∀ R ∈ Polynomial.degreeLT ℝ (t + 1), polyInnerXQ H Q e₀ W R = 0 := by
  intro aTilde bTilde W R hR
  have hpCurr_ne : pCurr ≠ 0 := by
    intro h0; rw [h0] at hCurr_eval0; simp at hCurr_eval0
  have hpPrev_ne : pPrev ≠ 0 := by
    intro h0; rw [h0] at hPrev_eval0; simp at hPrev_eval0
  have hpCurr_pos : 0 < polyInnerXQ H Q e₀ pCurr pCurr :=
    polyInnerXQ_self_pos_of_natDegree_lt hH hQ e₀ hpCurr_ne (hCurr_deg.symm ▸ htr)
  have hpPrev_pos : 0 < polyInnerXQ H Q e₀ pPrev pPrev :=
    polyInnerXQ_self_pos_of_natDegree_lt hH hQ e₀ hpPrev_ne
      (hPrev_deg.symm ▸ lt_of_le_of_lt (Nat.sub_le t 1) htr)
  have hpPrev_mem : pPrev ∈ Polynomial.degreeLT ℝ t := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hpPrev_ne, hPrev_deg]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt ht zero_lt_one)
  have h_orth_curr_prev : polyInnerXQ H Q e₀ pCurr pPrev = 0 := hCurr_orth pPrev hpPrev_mem
  have h_orth_prev_curr : polyInnerXQ H Q e₀ pPrev pCurr = 0 := by
    rw [polyInnerXQ_symm]; exact h_orth_curr_prev
  have hW_expand : ∀ S : ℝ[X],
      polyInnerXQ H Q e₀ W S =
        aTilde * polyInnerXQ H Q e₀ pCurr S - polyInnerXQ H Q e₀ (X * pCurr) S +
          bTilde * polyInnerXQ H Q e₀ pPrev S := by
    intro S
    have hW_eq : W = aTilde • pCurr - X * pCurr + bTilde • pPrev := by
      simp only [W, Polynomial.smul_eq_C_mul]
      ring
    rw [hW_eq, polyInnerXQ_add_left, polyInnerXQ_sub_left, polyInnerXQ_smul_left,
      polyInnerXQ_smul_left]
  have hW_curr : polyInnerXQ H Q e₀ W pCurr = 0 := by
    rw [hW_expand, h_orth_prev_curr]
    simp only [aTilde, div_mul_cancel₀ _ hpCurr_pos.ne', sub_self, mul_zero, add_zero]
  have hW_prev : polyInnerXQ H Q e₀ W pPrev = 0 := by
    rw [hW_expand, h_orth_curr_prev]
    simp only [bTilde, div_mul_cancel₀ _ hpPrev_pos.ne', mul_zero, zero_sub, neg_add_cancel]
  rcases degreeLT_succ_decomp ht hpCurr_ne hpPrev_ne hCurr_deg hPrev_deg hR with
    ⟨c₁, c₂, R₀, hR₀_lt, rfl⟩
  rw [polyInnerXQ_add_right, polyInnerXQ_add_right, polyInnerXQ_smul_right,
    polyInnerXQ_smul_right, hW_curr, hW_prev, mul_zero, mul_zero, zero_add, zero_add]
  rw [hW_expand]
  have hR₀_lt_t : R₀ ∈ Polynomial.degreeLT ℝ t :=
    Polynomial.degreeLT_mono (Nat.sub_le t 1) hR₀_lt
  have hXR₀_lt_t : X * R₀ ∈ Polynomial.degreeLT ℝ t := by
    have h1 := X_mul_mem_degreeLT hR₀_lt
    rwa [Nat.sub_add_cancel ht] at h1
  rw [hCurr_orth R₀ hR₀_lt_t, hPrev_orth R₀ hR₀_lt, polyInnerXQ_mul_X_comm,
    hCurr_orth (X * R₀) hXR₀_lt_t]
  ring

private lemma polyInnerXQ_step_well_defined {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι)
    {pCurr pPrev : ℝ[X]} {t : ℕ} (ht : 1 ≤ t) (htr : t < (activeEigenvalues H hH e₀).card)
    (hCurr_deg : pCurr.natDegree = t) (hPrev_deg : pPrev.natDegree = t - 1)
    (hCurr_eval0 : pCurr.eval 0 = 1) (hPrev_eval0 : pPrev.eval 0 = 1)
    (hCurr_orth : ∀ R ∈ Polynomial.degreeLT ℝ t, polyInnerXQ H Q e₀ pCurr R = 0)
    (hPrev_orth : ∀ R ∈ Polynomial.degreeLT ℝ (t - 1), polyInnerXQ H Q e₀ pPrev R = 0) :
    let aTilde := polyInnerXQ H Q e₀ (X * pCurr) pCurr / polyInnerXQ H Q e₀ pCurr pCurr
    let bTilde := polyInnerXQ H Q e₀ (X * pCurr) pPrev / polyInnerXQ H Q e₀ pPrev pPrev
    let pNext := C (aTilde + bTilde)⁻¹ * ((C aTilde - X) * pCurr + C bTilde * pPrev)
    aTilde + bTilde ≠ 0 ∧ pNext.eval 0 = 1 ∧ pNext.natDegree = t + 1 ∧
      ∀ R ∈ Polynomial.degreeLT ℝ (t + 1), polyInnerXQ H Q e₀ pNext R = 0 := by
  intro aTilde bTilde pNext
  set W := (C aTilde - X) * pCurr + C bTilde * pPrev
  have hpCurr_ne : pCurr ≠ 0 := by
    intro h0; rw [h0] at hCurr_eval0; simp at hCurr_eval0
  have hW_deg : W.natDegree = t + 1 := by
    have hW_eq : W = (C aTilde * pCurr + C bTilde * pPrev) - X * pCurr := by
      simp only [W]; ring
    rw [hW_eq]
    have hXp_deg : (X * pCurr).natDegree = t + 1 := by
      rw [Polynomial.natDegree_X_mul hpCurr_ne, hCurr_deg]
    have hlow_deg : (C aTilde * pCurr + C bTilde * pPrev).natDegree < t + 1 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (hXp_deg.symm ▸ hlow_deg), hXp_deg]
  have hW_ne : W ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hW_deg; omega
  have hW_orth : ∀ R ∈ Polynomial.degreeLT ℝ (t + 1), polyInnerXQ H Q e₀ W R = 0 :=
    polyInnerXQ_step_orthog hH hQ e₀ ht htr hCurr_deg hPrev_deg hCurr_eval0 hPrev_eval0
      hCurr_orth hPrev_orth
  have hW_eval0 : W.eval 0 = aTilde + bTilde := by
    simp [W, hCurr_eval0, hPrev_eval0]
  have hab_ne : aTilde + bTilde ≠ 0 := by
    intro hab0
    have hW0 : W.eval 0 = 0 := hW_eval0.trans hab0
    have hW_coeff0 : W.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact hW0
    rcases Polynomial.X_dvd_iff.mpr hW_coeff0 with ⟨U, hWU⟩
    have hU_ne : U ≠ 0 := by
      intro hU0; rw [hU0, mul_zero] at hWU; exact hW_ne hWU
    have hU_deg : U.natDegree = t := by
      have h1 : (X * U).natDegree = t + 1 := hWU ▸ hW_deg
      rw [Polynomial.natDegree_X_mul hU_ne] at h1
      omega
    have hU_mem : U ∈ Polynomial.degreeLT ℝ (t + 1) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hU_ne, hU_deg]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self t)
    have hWU_orth : polyInnerXQ H Q e₀ W U = 0 := hW_orth U hU_mem
    have hWU_sq : polyInnerQ H Q e₀ (X * U) (X * U) = 0 := by
      rw [polyInnerQ_mul_X_right, ← hWU]
      exact hWU_orth
    rw [polyInnerQ_X_mul_self_eq_zero_iff hH hQ] at hWU_sq
    have hU_zero : polyInnerXQ H Q e₀ U U = 0 := by
      rw [polyInnerXQ_self_eq_zero_iff hH hQ]
      simpa [map_mul] using hWU_sq
    have hU_pos : 0 < polyInnerXQ H Q e₀ U U :=
      polyInnerXQ_self_pos_of_natDegree_lt hH hQ e₀ hU_ne (hU_deg.symm ▸ htr)
    linarith
  have hpNext_eval0 : pNext.eval 0 = 1 := by
    simp only [pNext, Polynomial.eval_mul, Polynomial.eval_C]
    change (aTilde + bTilde)⁻¹ * W.eval 0 = 1
    rw [hW_eval0, inv_mul_cancel₀ hab_ne]
  have hpNext_deg : pNext.natDegree = t + 1 := by
    simp only [pNext]
    change (C (aTilde + bTilde)⁻¹ * W).natDegree = t + 1
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hab_ne), hW_deg]
  have hpNext_orth : ∀ R ∈ Polynomial.degreeLT ℝ (t + 1), polyInnerXQ H Q e₀ pNext R = 0 := by
    intro R hR
    have hpNext_eq : pNext = (aTilde + bTilde)⁻¹ • W := by
      simp only [pNext, W, Polynomial.smul_eq_C_mul]
    rw [hpNext_eq, polyInnerXQ_smul_left, hW_orth R hR, mul_zero]
  exact ⟨hab_ne, hpNext_eval0, hpNext_deg, hpNext_orth⟩

private lemma orthoResidualPoly_main_inv {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι) :
    ∀ t : ℕ,
      (orthoResidualPoly H hH Q e₀ t).eval 0 = 1 ∧
      (t ≤ (activeEigenvalues H hH e₀).card →
        (orthoResidualPoly H hH Q e₀ t).natDegree = t ∧
        ∀ R ∈ Polynomial.degreeLT ℝ t,
          polyInnerXQ H Q e₀ (orthoResidualPoly H hH Q e₀ t) R = 0) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 =>
      refine ⟨by simp, fun _ ↦ ⟨by simp, fun R hR ↦ ?_⟩⟩
      rw [Polynomial.mem_degreeLT] at hR
      have hR0 : R = 0 := by
        by_contra hne
        rw [Polynomial.degree_eq_natDegree hne] at hR
        exact not_lt_of_ge (Nat.zero_le _) (WithBot.coe_lt_coe.mp hR)
      simp [hR0]
    | 1 =>
      by_cases hr : 0 < (activeEigenvalues H hH e₀).card
      · rcases orthoResidualPoly_one_eq hH hQ e₀ hr with ⟨ha0, hP1⟩
        set a0 := polyInnerXQ H Q e₀ X 1 / polyInnerXQ H Q e₀ 1 1
        refine ⟨by simp [hP1], fun _ ↦ ⟨?_, fun R hR ↦ ?_⟩⟩
        · rw [hP1]
          have hdegX : (C a0⁻¹ * X).natDegree = 1 :=
            Polynomial.natDegree_C_mul_X _ (inv_ne_zero ha0)
          have hlt : (1 : ℝ[X]).natDegree < (C a0⁻¹ * X).natDegree := by simp [hdegX]
          rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, hdegX]
        · rw [eq_C_coeff_zero_of_mem_degreeLT_one hR, hP1]
          have hsub_eq : (1 - C a0⁻¹ * X : ℝ[X]) = 1 - a0⁻¹ • X := by
            simp [Polynomial.smul_eq_C_mul]
          have hC_eq : (C (R.coeff 0) : ℝ[X]) = (R.coeff 0) • (1 : ℝ[X]) := by
            simp [Polynomial.smul_eq_C_mul]
          rw [hsub_eq, hC_eq, polyInnerXQ_sub_left, polyInnerXQ_smul_left,
            polyInnerXQ_smul_right, polyInnerXQ_smul_right]
          have hnum_ne : polyInnerXQ H Q e₀ X 1 ≠ 0 := by
            intro h0
            apply ha0
            simp [a0, h0]
          have hcancel :
              a0⁻¹ * (R.coeff 0 * polyInnerXQ H Q e₀ X 1) =
                R.coeff 0 * polyInnerXQ H Q e₀ 1 1 := by
            calc a0⁻¹ * (R.coeff 0 * polyInnerXQ H Q e₀ X 1)
                = R.coeff 0 * (a0⁻¹ * polyInnerXQ H Q e₀ X 1) := by ring
              _ = R.coeff 0 * polyInnerXQ H Q e₀ 1 1 := by
                  simp only [a0, inv_div]
                  rw [div_mul_cancel₀ _ hnum_ne]
          rw [hcancel, sub_self]
      · have hP1 : orthoResidualPoly H hH Q e₀ 1 = 1 := by simp [orthoResidualPoly, hr]
        refine ⟨by simp [hP1], fun hle ↦ absurd (lt_of_lt_of_le zero_lt_one hle) hr⟩
    | s + 2 =>
      by_cases hsr : s + 1 < (activeEigenvalues H hH e₀).card
      · have ihCurr := ih (s + 1) (Nat.lt_succ_self (s + 1))
        have ihPrev := ih s (Nat.lt_succ_of_lt (Nat.lt_succ_self s))
        rcases ihCurr with ⟨hCurr_eval0, hCurr_le⟩
        rcases ihPrev with ⟨hPrev_eval0, hPrev_le⟩
        rcases hCurr_le (Nat.le_of_lt hsr) with ⟨hCurr_deg, hCurr_orth⟩
        rcases hPrev_le (Nat.le_of_lt (Nat.lt_of_succ_lt hsr)) with ⟨hPrev_deg, hPrev_orth⟩
        have hstep := polyInnerXQ_step_well_defined hH hQ e₀
          (Nat.succ_pos s) hsr hCurr_deg hPrev_deg hCurr_eval0 hPrev_eval0 hCurr_orth hPrev_orth
        rcases hstep with ⟨_, hNext_eval0, hNext_deg, hNext_orth⟩
        have hPnext : orthoResidualPoly H hH Q e₀ (s + 2) =
            let pCurr := orthoResidualPoly H hH Q e₀ (s + 1)
            let pPrev := orthoResidualPoly H hH Q e₀ s
            let aTilde := polyInnerXQ H Q e₀ (X * pCurr) pCurr / polyInnerXQ H Q e₀ pCurr pCurr
            let bTilde := polyInnerXQ H Q e₀ (X * pCurr) pPrev / polyInnerXQ H Q e₀ pPrev pPrev
            C (aTilde + bTilde)⁻¹ * ((C aTilde - X) * pCurr + C bTilde * pPrev) := by
          simp [orthoResidualPoly, hsr]
        refine ⟨hPnext ▸ hNext_eval0, fun _ ↦ ⟨hPnext ▸ hNext_deg, hPnext ▸ hNext_orth⟩⟩
      · have hPnext : orthoResidualPoly H hH Q e₀ (s + 2) =
            orthoResidualPoly H hH Q e₀ (s + 1) := by
          simp [orthoResidualPoly, hsr]
        have ihCurr := ih (s + 1) (Nat.lt_succ_self (s + 1))
        refine ⟨hPnext ▸ ihCurr.1, fun hle ↦ absurd (Nat.lt_of_succ_le hle) hsr⟩

/-- Three-term orthogonal polynomial recurrence for $1 \le t < |\mathrm{Sp}_{e_0}(H)|$. -/
theorem orthoResidualPoly_recurrence {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι)
    {t : ℕ} (ht : 1 ≤ t) (htr : t < (activeEigenvalues H hH e₀).card) :
    let pCurr := orthoResidualPoly H hH Q e₀ t
    let pPrev := orthoResidualPoly H hH Q e₀ (t - 1)
    let aTilde := polyInnerXQ H Q e₀ (X * pCurr) pCurr / polyInnerXQ H Q e₀ pCurr pCurr
    let bTilde := polyInnerXQ H Q e₀ (X * pCurr) pPrev / polyInnerXQ H Q e₀ pPrev pPrev
    aTilde + bTilde ≠ 0 ∧
      orthoResidualPoly H hH Q e₀ (t + 1) =
        C (aTilde + bTilde)⁻¹ * ((C aTilde - X) * pCurr + C bTilde * pPrev) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  have ihCurr := orthoResidualPoly_main_inv hH hQ e₀ (s + 1)
  have ihPrev := orthoResidualPoly_main_inv hH hQ e₀ s
  rcases ihCurr.2 (Nat.le_of_lt htr) with ⟨hCurr_deg, hCurr_orth⟩
  rcases ihPrev.2 (Nat.le_of_lt (Nat.lt_of_succ_lt htr)) with ⟨hPrev_deg, hPrev_orth⟩
  have hstep := polyInnerXQ_step_well_defined hH hQ e₀
    (Nat.succ_pos s) htr hCurr_deg hPrev_deg ihCurr.1 ihPrev.1 hCurr_orth hPrev_orth
  refine ⟨hstep.1, ?_⟩
  simp [orthoResidualPoly, htr]

/-- Every orthogonal residual polynomial evaluates to $1$ at $0$: $P_t(0) = 1$. -/
theorem orthoResidualPoly_eval_zero {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    (orthoResidualPoly H hH Q e₀ t).eval 0 = 1 :=
  (orthoResidualPoly_main_inv hH hQ e₀ t).1

/-- For $t \le |\mathrm{Sp}_{e_0}(H)|$, $\deg P_t = t$. -/
theorem orthoResidualPoly_natDegree_eq {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι)
    {t : ℕ} (ht : t ≤ (activeEigenvalues H hH e₀).card) :
    (orthoResidualPoly H hH Q e₀ t).natDegree = t :=
  ((orthoResidualPoly_main_inv hH hQ e₀ t).2 ht).1

/-- For $t \le |\mathrm{Sp}_{e_0}(H)|$, $P_t$ is orthogonal to $\mathbb{R}_{t-1}[X]$ with
respect to $\langle \cdot, \cdot \rangle_{XQ}$. -/
theorem orthoResidualPoly_orthog {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι)
    {t : ℕ} (ht : t ≤ (activeEigenvalues H hH e₀).card)
    {R : ℝ[X]} (hR : R ∈ Polynomial.degreeLT ℝ t) :
    polyInnerXQ H Q e₀ (orthoResidualPoly H hH Q e₀ t) R = 0 :=
  ((orthoResidualPoly_main_inv hH hQ e₀ t).2 ht).2 R hR

/-- Once $t \ge |\mathrm{Sp}_{e_0}(H)|$, the polynomial sequence stabilizes: $P_t = P_r$. -/
theorem orthoResidualPoly_eq_of_ge (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (Q : ℝ[X])
    (e₀ : EuclideanSpace ℝ ι) {t : ℕ} (ht : (activeEigenvalues H hH e₀).card ≤ t) :
    orthoResidualPoly H hH Q e₀ t =
      orthoResidualPoly H hH Q e₀ (activeEigenvalues H hH e₀).card := by
  set r := (activeEigenvalues H hH e₀).card
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : orthoResidualPoly H hH Q e₀ (r + (k + 1)) =
        orthoResidualPoly H hH Q e₀ (r + k) := by
      cases h : r + k with
      | zero =>
        have hr0 : r = 0 := by omega
        have hk0 : k = 0 := by omega
        rw [hr0, hk0, Nat.zero_add, Nat.zero_add]
        have hnotlt : ¬ (0 < (activeEigenvalues H hH e₀).card) := by omega
        rw [orthoResidualPoly.eq_2, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt hnotlt),
          orthoResidualPoly_zero]
      | succ m =>
        have hnotlt : ¬ (m + 1 < (activeEigenvalues H hH e₀).card) := by omega
        have hrew : r + (k + 1) = m + 2 := by omega
        rw [hrew, orthoResidualPoly.eq_3, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt hnotlt)]
    rw [hstep, ih (Nat.le_add_right r k)]

/-- `(orthoResidualPoly H hH Q e₀)` is a stepwise residual polynomial sequence
(`IsStepwiseResidualPolySeq`). -/
theorem orthoResidualPoly_isStepwise {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι) :
    IsStepwiseResidualPolySeq (orthoResidualPoly H hH Q e₀) := by
  rw [isStepwiseResidualPolySeq_def]
  refine ⟨by rw [orthoResidualPoly_zero, Polynomial.natDegree_one], fun t ↦ ?_,
    fun t ↦ orthoResidualPoly_eval_zero hH hQ e₀ t⟩
  set r := (activeEigenvalues H hH e₀).card
  by_cases htr : t < r
  · have hdeg1 : (orthoResidualPoly H hH Q e₀ (t + 1)).natDegree = t + 1 :=
      orthoResidualPoly_natDegree_eq hH hQ e₀ (Nat.succ_le_of_lt htr)
    have hdegt : (orthoResidualPoly H hH Q e₀ t).natDegree = t :=
      orthoResidualPoly_natDegree_eq hH hQ e₀ (Nat.le_of_lt htr)
    have hle_sup : (orthoResidualPoly H hH Q e₀ t).natDegree ≤ (Finset.range (t + 1)).sup
        (fun i ↦ (orthoResidualPoly H hH Q e₀ i).natDegree) :=
      Finset.le_sup (f := fun i ↦ (orthoResidualPoly H hH Q e₀ i).natDegree)
        (Finset.mem_range.mpr (Nat.lt_succ_self t))
    omega
  · have hnotlt : ¬ (t < (activeEigenvalues H hH e₀).card) := htr
    have hst : orthoResidualPoly H hH Q e₀ (t + 1) = orthoResidualPoly H hH Q e₀ t := by
      cases t with
      | zero =>
        rw [orthoResidualPoly.eq_2, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt hnotlt),
          orthoResidualPoly_zero]
      | succ m =>
        rw [orthoResidualPoly.eq_3, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt hnotlt)]
    rw [hst]
    have hle_sup : (orthoResidualPoly H hH Q e₀ t).natDegree ≤ (Finset.range (t + 1)).sup
        (fun i ↦ (orthoResidualPoly H hH Q e₀ i).natDegree) :=
      Finset.le_sup (f := fun i ↦ (orthoResidualPoly H hH Q e₀ i).natDegree)
        (Finset.mem_range.mpr (Nat.lt_succ_self t))
    omega

/-- Finite-step annihilation: at step
$r = |\mathrm{Sp}_{e_0}(H)|$, $\langle P_r, P_r \rangle_{XQ} = 0$. -/
theorem polyInnerXQ_orthoResidualPoly_rank_eq_zero {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    {Q : ℝ[X]} (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι) :
    let r := (activeEigenvalues H hH e₀).card
    polyInnerXQ H Q e₀ (orthoResidualPoly H hH Q e₀ r) (orthoResidualPoly H hH Q e₀ r) = 0 := by
  dsimp only
  set r := (activeEigenvalues H hH e₀).card
  set Pr := orthoResidualPoly H hH Q e₀ r
  set M0 := annihilatingResidualPoly H hH e₀
  have hM0_self : polyInnerXQ H Q e₀ M0 M0 = 0 :=
    polyInnerXQ_annihilatingResidualPoly_self hH Q e₀
  have hPr_M0 : polyInnerXQ H Q e₀ Pr M0 = 0 := by
    rw [polyInnerXQ_self_eq_sum hH, Finset.sum_eq_zero_iff_of_nonneg] at hM0_self
    · rw [polyInnerXQ_eq_sum hH]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := hM0_self i (Finset.mem_univ i)
      by_cases hμ : hH.isHermitian.eigenvalues i = 0
      · simp [hμ]
      · by_cases hc : hH.isHermitian.eigenvectorBasis.repr e₀ i = 0
        · simp [hc]
        · have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
            lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ)
          have hQ_ne : Q.eval (hH.isHermitian.eigenvalues i) ≠ 0 := (hQ _ hμ_pos).ne'
          have hM0_eval : M0.eval (hH.isHermitian.eigenvalues i) = 0 := by
            rcases mul_eq_zero.mp hi with h1 | hc2
            · rcases mul_eq_zero.mp h1 with h2 | hM2
              · rcases mul_eq_zero.mp h2 with hμ0 | hQ0
                · exact absurd hμ0 hμ
                · exact absurd hQ0 hQ_ne
              · exact sq_eq_zero_iff.mp hM2
            · exact absurd (sq_eq_zero_iff.mp hc2) hc
          simp [hM0_eval]
    · intro i _
      by_cases hμ : hH.isHermitian.eigenvalues i = 0
      · simp [hμ]
      · have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
          lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ)
        have hQ_pos : 0 < Q.eval (hH.isHermitian.eigenvalues i) := hQ _ hμ_pos
        positivity
  have hM0_deg : M0.natDegree = r := annihilatingResidualPoly_natDegree H hH e₀
  have hPr_deg : Pr.natDegree = r := orthoResidualPoly_natDegree_eq hH hQ e₀ (le_refl r)
  have hM0_ne : M0 ≠ 0 := by
    intro h0
    have : M0.eval 0 = 1 := annihilatingResidualPoly_eval_zero H hH e₀
    simp [h0] at this
  have hPr_ne : Pr ≠ 0 := by
    intro h0
    have : Pr.eval 0 = 1 := orthoResidualPoly_eval_zero hH hQ e₀ r
    simp [h0] at this
  let c := M0.leadingCoeff / Pr.leadingCoeff
  have hc_ne : c ≠ 0 :=
    div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hM0_ne)
      (Polynomial.leadingCoeff_ne_zero.mpr hPr_ne)
  have hD_lt : M0 - C c * Pr ∈ Polynomial.degreeLT ℝ r := by
    have hM0_le : M0.degree ≤ r := by
      rw [Polynomial.degree_eq_natDegree hM0_ne, hM0_deg]
    have hM0_lc : M0.coeff r = M0.leadingCoeff := by
      rw [← hM0_deg, Polynomial.coeff_natDegree]
    have hsub := sub_leadingCoeff_div_mem_degreeLT hPr_ne hPr_deg hM0_le
    rwa [hM0_lc] at hsub
  have horth_D : polyInnerXQ H Q e₀ Pr (M0 - C c * Pr) = 0 :=
    orthoResidualPoly_orthog hH hQ e₀ (le_refl r) hD_lt
  have hD_eq : M0 - C c * Pr = M0 - c • Pr := by
    simp [Polynomial.smul_eq_C_mul]
  rw [hD_eq, polyInnerXQ_sub_right, polyInnerXQ_smul_right, hPr_M0, zero_sub, neg_eq_zero,
    mul_eq_zero] at horth_D
  exact horth_D.resolve_left hc_ne

/-- At and after step $r = |\mathrm{Sp}_{e_0}(H)|$, $P_t$ annihilates every active spectral
component: $H P_t(H) e_0 = 0$ and $P_t(\lambda_i) (e_0)_i = 0$ whenever $\lambda_i \neq 0$. -/
theorem orthoResidualPoly_rank_eval_eq_zero {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι) {t : ℕ}
    (ht : (activeEigenvalues H hH e₀).card ≤ t) :
    H.toEuclideanLin ((Polynomial.aeval H.toEuclideanLin (orthoResidualPoly H hH Q e₀ t)) e₀) =
        0 ∧
      ∀ i : ι, hH.isHermitian.eigenvalues i ≠ 0 →
        (orthoResidualPoly H hH Q e₀ t).eval (hH.isHermitian.eigenvalues i) *
          hH.isHermitian.eigenvectorBasis.repr e₀ i = 0 := by
  rw [orthoResidualPoly_eq_of_ge H hH Q e₀ ht]
  have hzero :
      polyInnerXQ H Q e₀
          (orthoResidualPoly H hH Q e₀ (activeEigenvalues H hH e₀).card)
          (orthoResidualPoly H hH Q e₀ (activeEigenvalues H hH e₀).card) = 0 :=
    polyInnerXQ_orthoResidualPoly_rank_eq_zero hH hQ e₀
  have hH0 : H.toEuclideanLin
      ((Polynomial.aeval H.toEuclideanLin
        (orthoResidualPoly H hH Q e₀ (activeEigenvalues H hH e₀).card)) e₀) = 0 :=
    (polyInnerXQ_self_eq_zero_iff hH hQ e₀ _).mp hzero
  refine ⟨hH0, fun i hμ ↦ ?_⟩
  rw [polyInnerXQ_self_eq_sum hH, Finset.sum_eq_zero_iff_of_nonneg] at hzero
  · have hi := hzero i (Finset.mem_univ i)
    have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
      lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ)
    have hQ_ne : Q.eval (hH.isHermitian.eigenvalues i) ≠ 0 := (hQ _ hμ_pos).ne'
    rcases mul_eq_zero.mp hi with h1 | hc2
    · rcases mul_eq_zero.mp h1 with h2 | hP2
      · rcases mul_eq_zero.mp h2 with hμ0 | hQ0
        · exact absurd hμ0 hμ
        · exact absurd hQ0 hQ_ne
      · simp [sq_eq_zero_iff.mp hP2]
    · simp [sq_eq_zero_iff.mp hc2]
  · intro j _
    by_cases hμj : hH.isHermitian.eigenvalues j = 0
    · simp [hμj]
    · have hμj_pos : 0 < hH.isHermitian.eigenvalues j :=
        lt_of_le_of_ne (hH.eigenvalues_nonneg j) (Ne.symm hμj)
      have hQ_pos : 0 < Q.eval (hH.isHermitian.eigenvalues j) := hQ _ hμj_pos
      positivity

end OrthogonalResidualPolynomials

end Papers.arxiv_2210_06367
