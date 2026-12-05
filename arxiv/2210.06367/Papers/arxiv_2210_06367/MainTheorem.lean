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

public import Papers.arxiv_2210_06367.Defs
public import Papers.arxiv_2210_06367.KrylovPolynomials
public import Papers.arxiv_2210_06367.OrthogonalPolynomials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Main Theorem and Algorithmic Equivalences

Main equivalence between general $Q$-weighted quadratic minimization (
/ ) and the adaptive Heavy-ball recursion, specialization to $Q(X) = 1$ (Theorem 1.1 ,
Algorithm 1 ), and specialization to $Q(X) = X$ (conjugate gradient) from
`main.tex` (`arXiv:2210.06367v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_06367.qHeavyBallSeq_sub_xStar_eq`: polynomial trajectory identity
  $x_t - x_\star = P_t(H)(x_0 - x_\star)$ for `qHeavyBallSeq`.
- `Papers.arxiv_2210_06367.qHeavyBallSeq_eq_of_rank_le`,
  `Papers.arxiv_2210_06367.quadMinGrad_qHeavyBallSeq_eq_zero_of_rank_le`: stabilization and
  exact stationarity once $t \ge |\mathrm{Sp}_{e_0}(H)|$.
- `Papers.arxiv_2210_06367.qHeavyBallSeq_isQMinIterateSeq`,
  `Papers.arxiv_2210_06367.eq_qHeavyBallSeq_of_isQMinIterateSeq`,
  `Papers.arxiv_2210_06367.existsUnique_isQMinIterateSeq`: Main Theorem.
- `Papers.arxiv_2210_06367.qHeavyBallSeq_one_eq_polyakHeavyBallSeq`,
  `Papers.arxiv_2210_06367.thm_main_polyak_heavyBall`: equivalence with Algorithm 1.
- `Papers.arxiv_2210_06367.cg_special_case_isQMinIterateSeq`: conjugate gradient specialization
  $Q(X) = X$.

## Source correspondence

- Section 1, Eqs. (3)–(4), Theorem 1.1, and Algorithm 1,
  `main.tex` lines 148–221.
- Section 3, Main Theorem and CG specialization,
  `main.tex` lines 334–495.

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2210_06367

open scoped InnerProductSpace Matrix

section PolynomialTrajectory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma qHeavyBallStepSize_aeval_eq {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {Q : ℝ[X]}
    (xStar e₀ : EuclideanSpace ℝ ι) (P : ℝ[X]) :
    qHeavyBallStepSize H Q xStar (xStar + (Polynomial.aeval H.toEuclideanLin P) e₀) =
      polyInnerXQ H Q e₀ P P / polyInnerXQ H Q e₀ (X * P) P := by
  rw [qHeavyBallStepSize_def, add_sub_cancel_left]
  have hnum :
      ⟪(Polynomial.aeval H.toEuclideanLin P) e₀,
          (Polynomial.aeval H.toEuclideanLin (X * Q))
            ((Polynomial.aeval H.toEuclideanLin P) e₀)⟫_ℝ =
        polyInnerXQ H Q e₀ P P := by
    rw [inner_aeval_symm hH, polyInnerXQ_def]
    have hmul : P * (X * Q) * P = P * X * Q * P := by ring
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, hmul]
  have hden :
      ⟪(Polynomial.aeval H.toEuclideanLin P) e₀,
          (Polynomial.aeval H.toEuclideanLin (X ^ 2 * Q))
            ((Polynomial.aeval H.toEuclideanLin P) e₀)⟫_ℝ =
        polyInnerXQ H Q e₀ (X * P) P := by
    rw [inner_aeval_symm hH, polyInnerXQ_def]
    have hmul : P * (X ^ 2 * Q) * P = (X * P) * X * Q * P := by ring
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, hmul]
  rw [hnum, hden]

private lemma qHeavyBallBeta_aeval_eq {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {Q : ℝ[X]}
    (xStar e₀ : EuclideanSpace ℝ ι) (pPrev pCurr : ℝ[X]) :
    qHeavyBallBeta H Q xStar
        (xStar + (Polynomial.aeval H.toEuclideanLin pPrev) e₀)
        (xStar + (Polynomial.aeval H.toEuclideanLin pCurr) e₀) =
      polyInnerXQ H Q e₀ (X * pCurr) pPrev / polyInnerXQ H Q e₀ pPrev pPrev := by
  rw [qHeavyBallBeta_def, add_sub_cancel_left, add_sub_cancel_left]
  have hnum :
      ⟪(Polynomial.aeval H.toEuclideanLin pCurr) e₀,
          (Polynomial.aeval H.toEuclideanLin (X ^ 2 * Q))
            ((Polynomial.aeval H.toEuclideanLin pPrev) e₀)⟫_ℝ =
        polyInnerXQ H Q e₀ (X * pCurr) pPrev := by
    rw [inner_aeval_symm hH, polyInnerXQ_def]
    have hmul : pCurr * (X ^ 2 * Q) * pPrev = (X * pCurr) * X * Q * pPrev := by ring
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, hmul]
  have hden :
      ⟪(Polynomial.aeval H.toEuclideanLin pPrev) e₀,
          (Polynomial.aeval H.toEuclideanLin (X * Q))
            ((Polynomial.aeval H.toEuclideanLin pPrev) e₀)⟫_ℝ =
        polyInnerXQ H Q e₀ pPrev pPrev := by
    rw [inner_aeval_symm hH, polyInnerXQ_def]
    have hmul : pPrev * (X * Q) * pPrev = pPrev * X * Q * pPrev := by ring
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, hmul]
  rw [hnum, hden]

private lemma polyInnerXQ_X_mul_self_pos {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι) {P : ℝ[X]}
    (hP_pos : 0 < polyInnerXQ H Q e₀ P P) :
    0 < polyInnerXQ H Q e₀ (X * P) P := by
  have heq : polyInnerXQ H Q e₀ (X * P) P = polyInnerQ H Q e₀ (X * P) (X * P) := by
    have hpoly : (X * P) * X * Q * P = (X * P) * Q * (X * P) := by ring
    simp only [polyInnerXQ_def, polyInnerQ_def, hpoly]
  rw [heq]
  refine lt_of_le_of_ne (polyInnerQ_X_mul_self_nonneg hH hQ e₀ P) ?_
  intro hzero
  have h0 := (polyInnerQ_X_mul_self_eq_zero_iff hH hQ e₀ P).mp hzero.symm
  rw [map_mul, mul_apply_eq_comp, Polynomial.aeval_X] at h0
  have hP0 := (polyInnerXQ_self_eq_zero_iff hH hQ e₀ P).mpr h0
  linarith

private lemma qHeavyBallSeq_sub_xStar_inv {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (xStar x₀ : EuclideanSpace ℝ ι) :
    ∀ t : ℕ,
      qHeavyBallSeq H Q xStar x₀ t - xStar =
        (Polynomial.aeval H.toEuclideanLin
          (orthoResidualPoly H hH Q (x₀ - xStar) t)) (x₀ - xStar) := by
  set e₀ := x₀ - xStar
  set r := (activeEigenvalues H hH e₀).card
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 =>
      simp [qHeavyBallSeq_zero, e₀]
    | 1 =>
      rw [qHeavyBallSeq_one]
      by_cases hr : 0 < r
      · have h1 := (orthoResidualPoly_one_eq hH hQ e₀ hr).2
        set a0 := polyInnerXQ H Q e₀ X 1 / polyInnerXQ H Q e₀ 1 1
        have hx0 : x₀ = xStar + (Polynomial.aeval H.toEuclideanLin (1 : ℝ[X])) e₀ := by
          simp [e₀]
        have hh0 : qHeavyBallStepSize H Q xStar x₀ = a0⁻¹ := by
          calc qHeavyBallStepSize H Q xStar x₀
              = qHeavyBallStepSize H Q xStar
                  (xStar + (Polynomial.aeval H.toEuclideanLin (1 : ℝ[X])) e₀) := by
                rw [← hx0]
            _ = polyInnerXQ H Q e₀ 1 1 / polyInnerXQ H Q e₀ (X * 1) 1 :=
                qHeavyBallStepSize_aeval_eq hH.isHermitian xStar e₀ 1
            _ = a0⁻¹ := by simp [a0, inv_div]
        rw [hh0, h1, quadMinGrad_def]
        simp only [e₀, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
          Module.algebraMap_end_apply]
        module
      · have hr0 : r ≤ 0 := Nat.le_of_not_lt hr
        have hgrad0 : H.toEuclideanLin ((Polynomial.aeval H.toEuclideanLin (1 : ℝ[X])) e₀) = 0 := by
          simpa using (orthoResidualPoly_rank_eval_eq_zero hH hQ e₀ hr0).1
        have hP1 : orthoResidualPoly H hH Q e₀ 1 = 1 :=
          orthoResidualPoly_one_of_rank_zero H hH Q e₀ hr
        have hgrad : quadMinGrad H xStar x₀ = 0 := by
          simpa [quadMinGrad_def, e₀] using hgrad0
        rw [hP1, hgrad, smul_zero, sub_zero]
        simp [e₀]
    | s + 2 =>
      set xCurr := qHeavyBallSeq H Q xStar x₀ (s + 1)
      set xPrev := qHeavyBallSeq H Q xStar x₀ s
      set pCurr := orthoResidualPoly H hH Q e₀ (s + 1)
      set pPrev := orthoResidualPoly H hH Q e₀ s
      have ihCurr : xCurr - xStar = (Polynomial.aeval H.toEuclideanLin pCurr) e₀ :=
        ih (s + 1) (Nat.lt_succ_self (s + 1))
      have ihPrev : xPrev - xStar = (Polynomial.aeval H.toEuclideanLin pPrev) e₀ :=
        ih s (Nat.lt_succ_of_lt (Nat.lt_succ_self s))
      have hxCurr : xCurr = xStar + (Polynomial.aeval H.toEuclideanLin pCurr) e₀ :=
        eq_add_of_sub_eq' ihCurr
      have hxPrev : xPrev = xStar + (Polynomial.aeval H.toEuclideanLin pPrev) e₀ :=
        eq_add_of_sub_eq' ihPrev
      rw [qHeavyBallSeq_succ_succ]
      by_cases hsr : s + 1 < r
      · have hrec := orthoResidualPoly_recurrence hH hQ e₀ (Nat.succ_pos s) hsr
        rcases hrec with ⟨hab_ne, hPnext⟩
        set aTilde := polyInnerXQ H Q e₀ (X * pCurr) pCurr / polyInnerXQ H Q e₀ pCurr pCurr
        set bTilde := polyInnerXQ H Q e₀ (X * pCurr) pPrev / polyInnerXQ H Q e₀ pPrev pPrev
        change aTilde + bTilde ≠ 0 at hab_ne
        have hpCurr_ne : pCurr ≠ 0 := by
          intro h0
          have hev := orthoResidualPoly_eval_zero hH hQ e₀ (s + 1)
          change pCurr.eval 0 = 1 at hev
          rw [h0] at hev
          simp at hev
        have hpCurr_deg : pCurr.natDegree = s + 1 :=
          orthoResidualPoly_natDegree_eq hH hQ e₀ (Nat.le_of_lt hsr)
        have hpCurr_pos : 0 < polyInnerXQ H Q e₀ pCurr pCurr :=
          polyInnerXQ_self_pos_of_natDegree_lt hH hQ e₀ hpCurr_ne (hpCurr_deg.symm ▸ hsr)
        have hXpCurr_pos : 0 < polyInnerXQ H Q e₀ (X * pCurr) pCurr :=
          polyInnerXQ_X_mul_self_pos hH hQ e₀ hpCurr_pos
        have ha_ne : aTilde ≠ 0 := div_ne_zero hXpCurr_pos.ne' hpCurr_pos.ne'
        have hh_eq : qHeavyBallStepSize H Q xStar xCurr = aTilde⁻¹ := by
          rw [hxCurr, qHeavyBallStepSize_aeval_eq hH.isHermitian xStar e₀ pCurr]
          simp [aTilde, inv_div]
        have hb_eq : qHeavyBallBeta H Q xStar xPrev xCurr = bTilde := by
          rw [hxPrev, hxCurr, qHeavyBallBeta_aeval_eq hH.isHermitian xStar e₀ pPrev pCurr]
        have hden_ne : 1 + bTilde * aTilde⁻¹ ≠ 0 := by
          have : 1 + bTilde * aTilde⁻¹ = (aTilde + bTilde) / aTilde := by
            field_simp [ha_ne]
          rw [this]
          exact div_ne_zero hab_ne ha_ne
        have hm_eq : qHeavyBallMomentum H Q xStar xPrev xCurr = -(aTilde + bTilde)⁻¹ * bTilde := by
          rw [qHeavyBallMomentum_def, hh_eq, hb_eq]
          field_simp [ha_ne, hden_ne, hab_ne]
        have h1m_eq : 1 + qHeavyBallMomentum H Q xStar xPrev xCurr =
            (aTilde + bTilde)⁻¹ * aTilde := by
          rw [hm_eq]
          field_simp [hab_ne]
          ring
        have hmh_eq : (1 + qHeavyBallMomentum H Q xStar xPrev xCurr) *
            qHeavyBallStepSize H Q xStar xCurr = (aTilde + bTilde)⁻¹ := by
          rw [h1m_eq, hh_eq]
          field_simp [ha_ne, hab_ne]
        have hsub_eq :
            xCurr -
                ((1 + qHeavyBallMomentum H Q xStar xPrev xCurr) *
                    qHeavyBallStepSize H Q xStar xCurr) •
                  quadMinGrad H xStar xCurr +
                qHeavyBallMomentum H Q xStar xPrev xCurr • (xCurr - xPrev) - xStar =
              (1 + qHeavyBallMomentum H Q xStar xPrev xCurr) • (xCurr - xStar) -
                ((1 + qHeavyBallMomentum H Q xStar xPrev xCurr) *
                    qHeavyBallStepSize H Q xStar xCurr) •
                  H.toEuclideanLin (xCurr - xStar) -
                qHeavyBallMomentum H Q xStar xPrev xCurr • (xPrev - xStar) := by
          rw [quadMinGrad_def]
          module
        rw [hsub_eq, hmh_eq, h1m_eq, hm_eq, ihCurr, ihPrev]
        have hPnext' : orthoResidualPoly H hH Q e₀ (s + 2) =
            C (aTilde + bTilde)⁻¹ * ((C aTilde - X) * pCurr + C bTilde * pPrev) := hPnext
        rw [hPnext']
        simp only [map_mul, map_add, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
          mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
          Module.algebraMap_end_apply, smul_smul]
        module
      · have hsr_le : r ≤ s + 1 := Nat.le_of_not_lt hsr
        have hH_zero := (orthoResidualPoly_rank_eval_eq_zero hH hQ e₀ hsr_le).1
        have hgrad0 : quadMinGrad H xStar xCurr = 0 := by
          rw [quadMinGrad_def, ihCurr]
          exact hH_zero
        have hb0 : qHeavyBallBeta H Q xStar xPrev xCurr = 0 := by
          rw [qHeavyBallBeta_def]
          have hnum0 :
              ⟪xCurr - xStar, (Polynomial.aeval H.toEuclideanLin (X ^ 2 * Q)) (xPrev - xStar)⟫_ℝ =
                0 := by
            have hpoly : X ^ 2 * Q = X * (X * Q) := by ring
            rw [hpoly, map_mul, mul_apply_eq_comp, Polynomial.aeval_X,
              ← inner_toEuclideanLin_symm_aux hH.isHermitian, ← quadMinGrad_def, hgrad0,
              inner_zero_left]
          rw [hnum0, zero_div]
        have hm0 : qHeavyBallMomentum H Q xStar xPrev xCurr = 0 := by
          simp [qHeavyBallMomentum_def, hb0]
        rw [hgrad0, hm0, smul_zero, sub_zero, zero_smul, add_zero]
        rw [orthoResidualPoly_succ_succ_of_ge H hH Q e₀ hsr]
        exact ihCurr
  where
    inner_toEuclideanLin_symm_aux {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
        (u v : EuclideanSpace ℝ ι) :
        ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := by
      simpa using (inner_aeval_symm hM X u v)

/-- Polynomial trajectory identity for the $Q$-adaptive Heavy-ball sequence:
$x_t - x_\star = P_t(H)(x_0 - x_\star)$ where $P_t$ is `orthoResidualPoly`. -/
theorem qHeavyBallSeq_sub_xStar_eq {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (xStar x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    qHeavyBallSeq H Q xStar x₀ t - xStar =
      (Polynomial.aeval H.toEuclideanLin
        (orthoResidualPoly H hH Q (x₀ - xStar) t)) (x₀ - xStar) :=
  qHeavyBallSeq_sub_xStar_inv hH hQ xStar x₀ t

/-- Once $t \ge |\mathrm{Sp}_{e_0}(H)|$, `qHeavyBallSeq` freezes at $x_r$ and its gradient
vanishes. -/
theorem qHeavyBallSeq_eq_of_rank_le {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (xStar x₀ : EuclideanSpace ℝ ι) {t : ℕ}
    (ht : (activeEigenvalues H hH (x₀ - xStar)).card ≤ t) :
    qHeavyBallSeq H Q xStar x₀ t =
      qHeavyBallSeq H Q xStar x₀ (activeEigenvalues H hH (x₀ - xStar)).card := by
  have hdiff :
      qHeavyBallSeq H Q xStar x₀ t - xStar =
        qHeavyBallSeq H Q xStar x₀ (activeEigenvalues H hH (x₀ - xStar)).card - xStar := by
    rw [qHeavyBallSeq_sub_xStar_eq hH hQ, qHeavyBallSeq_sub_xStar_eq hH hQ,
      orthoResidualPoly_eq_of_ge H hH Q (x₀ - xStar) ht]
  exact sub_left_injective hdiff

/-- At and after step $r = |\mathrm{Sp}_{e_0}(H)|$, $\nabla f(x_t) = 0$ along `qHeavyBallSeq`. -/
theorem quadMinGrad_qHeavyBallSeq_eq_zero_of_rank_le {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    {Q : ℝ[X]} (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (xStar x₀ : EuclideanSpace ℝ ι) {t : ℕ}
    (ht : (activeEigenvalues H hH (x₀ - xStar)).card ≤ t) :
    quadMinGrad H xStar (qHeavyBallSeq H Q xStar x₀ t) = 0 := by
  rw [quadMinGrad_def, qHeavyBallSeq_sub_xStar_eq hH hQ]
  exact (orthoResidualPoly_rank_eval_eq_zero hH hQ (x₀ - xStar) ht).1

end PolynomialTrajectory

section MainEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma residualPoly_sub_eq_X_mul {P R : ℝ[X]} {s : ℕ}
    (hP_deg : P.natDegree = s + 1) (hP_eval : P.eval 0 = 1)
    (hR : R ∈ Polynomial.residualPolySet ℝ (s + 1)) :
    ∃ W ∈ Polynomial.degreeLT ℝ (s + 1), R - P = X * W := by
  rcases Polynomial.mem_residualPolySet_iff.mp hR with ⟨hR_mem, hR_eval⟩
  have hR_deg : R.natDegree ≤ s + 1 :=
    Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hR_mem)
  let W : ℝ[X] := (R - P).divX
  have hfac : X * W = R - P := by
    have hc0 : (R - P).coeff 0 = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_zero_eq_eval_zero, hR_eval, hP_eval, sub_self]
    have hdiv := Polynomial.X_mul_divX_add (R - P)
    rwa [hc0, map_zero, add_zero] at hdiv
  have hW_mem : W ∈ Polynomial.degreeLT ℝ (s + 1) := by
    rw [Polynomial.mem_degreeLT]
    rcases eq_or_ne (R - P) 0 with h0 | hne
    · simp [W, h0]
    · have hlt := Polynomial.degree_divX_lt hne
      have hsub_nat : (R - P).natDegree ≤ s + 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hR_deg (le_of_eq hP_deg))
      have hle : (R - P).degree ≤ (((s + 1 : ℕ) : WithBot ℕ)) :=
        Polynomial.natDegree_le_iff_degree_le.mp hsub_nat
      exact lt_of_lt_of_le hlt hle
  exact ⟨W, hW_mem, hfac.symm⟩

private lemma qHeavyBall_firstOrderSubspace_eq_rank {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    {Q : ℝ[X]} (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (xStar x₀ : EuclideanSpace ℝ ι)
    {t : ℕ} (ht : (activeEigenvalues H hH (x₀ - xStar)).card ≤ t) :
    firstOrderSubspace H xStar (qHeavyBallSeq H Q xStar x₀) t =
      firstOrderSubspace H xStar (qHeavyBallSeq H Q xStar x₀)
        (activeEigenvalues H hH (x₀ - xStar)).card := by
  set r := (activeEigenvalues H hH (x₀ - xStar)).card
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, firstOrderSubspace_succ_eq_self_of_quadMinGrad_eq_zero
      (quadMinGrad_qHeavyBallSeq_eq_zero_of_rank_le hH hQ xStar x₀ (Nat.le_add_right r k)),
      ih (Nat.le_add_right r k)]

private lemma firstOrderSubspace_congr_prefix {H : Matrix ι ι ℝ} (xStar : EuclideanSpace ℝ ι)
    {x y : ℕ → EuclideanSpace ℝ ι} {t : ℕ} (hxy : ∀ k < t, y k = x k) :
    firstOrderSubspace H xStar y t = firstOrderSubspace H xStar x t := by
  rw [firstOrderSubspace_def, firstOrderSubspace_def]
  congr 1
  ext v
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, by rw [hxy i.1 i.2]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, by rw [hxy i.1 i.2]⟩

private lemma qHeavyBall_mem_firstOrderSubspace_step_reduction {H : Matrix ι ι ℝ}
    (hH : H.PosSemidef) {Q : ℝ[X]} (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam)
    (xStar x₀ : EuclideanSpace ℝ ι) {t : ℕ}
    (hr_pos : 0 < (activeEigenvalues H hH (x₀ - xStar)).card) :
    let r := (activeEigenvalues H hH (x₀ - xStar)).card
    let s := min t (r - 1)
    s < r ∧
      firstOrderSubspace H xStar (qHeavyBallSeq H Q xStar x₀) (t + 1) =
        firstOrderSubspace H xStar (qHeavyBallSeq H Q xStar x₀) (s + 1) ∧
      qHeavyBallSeq H Q xStar x₀ (t + 1) = qHeavyBallSeq H Q xStar x₀ (s + 1) := by
  dsimp only
  set r := (activeEigenvalues H hH (x₀ - xStar)).card
  set s := min t (r - 1)
  have hsr : s < r := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hr_pos zero_lt_one)
  refine ⟨hsr, ?_, ?_⟩
  · by_cases htr : t < r
    · have hs : s = t := min_eq_left (by omega)
      rw [hs]
    · have hs : s + 1 = r := by
        have hs' : s = r - 1 := min_eq_right (by omega)
        omega
      rw [qHeavyBall_firstOrderSubspace_eq_rank hH hQ xStar x₀ (by omega), hs]
  · by_cases htr : t < r
    · have hs : s = t := min_eq_left (by omega)
      rw [hs]
    · have hs : s + 1 = r := by
        have hs' : s = r - 1 := min_eq_right (by omega)
        omega
      rw [qHeavyBallSeq_eq_of_rank_le hH hQ xStar x₀ (by omega), hs]

/-- The general $Q$-adaptive Heavy-ball sequence satisfies the $Q$-minimization recursion. -/
theorem qHeavyBallSeq_isQMinIterateSeq {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (xStar x₀ : EuclideanSpace ℝ ι) :
    IsQMinIterateSeq H Q xStar (qHeavyBallSeq H Q xStar x₀) := by
  have hx_first : IsFirstOrderIterateSeq H xStar (qHeavyBallSeq H Q xStar x₀) := by
    apply isFirstOrderIterateSeq_of_exists_polySeq
    refine ⟨orthoResidualPoly H hH Q (x₀ - xStar), orthoResidualPoly_isStepwise hH hQ (x₀ - xStar),
      fun t ↦ by rw [qHeavyBallSeq_zero]; exact qHeavyBallSeq_sub_xStar_eq hH hQ xStar x₀ t⟩
  rw [isQMinIterateSeq_def]
  intro t
  refine ⟨(isFirstOrderIterateSeq_def H xStar (qHeavyBallSeq H Q xStar x₀)).mp hx_first (t + 1),
    fun y hy ↦ ?_⟩
  rw [qHeavyBallSeq_zero] at hy
  by_cases hr0 : (activeEigenvalues H hH (x₀ - xStar)).card = 0
  · have hsub0 : firstOrderSubspace H xStar (qHeavyBallSeq H Q xStar x₀) (t + 1) = ⊥ := by
      rw [qHeavyBall_firstOrderSubspace_eq_rank hH hQ xStar x₀ (by omega), hr0,
        firstOrderSubspace_zero]
    rw [hsub0, Submodule.mem_bot, sub_eq_zero] at hy
    have hxt : qHeavyBallSeq H Q xStar x₀ (t + 1) = x₀ := by
      rw [qHeavyBallSeq_eq_of_rank_le hH hQ xStar x₀ (by omega), hr0, qHeavyBallSeq_zero]
    rw [hy, hxt]
  · have hr_pos : 0 < (activeEigenvalues H hH (x₀ - xStar)).card := Nat.pos_of_ne_zero hr0
    rcases qHeavyBall_mem_firstOrderSubspace_step_reduction hH hQ xStar x₀ (t := t) hr_pos with
      ⟨hsr, hsub_eq, hxt_eq⟩
    set s := min t ((activeEigenvalues H hH (x₀ - xStar)).card - 1)
    rw [hsub_eq] at hy
    rw [hxt_eq]
    have hP_exact : ∀ k ≤ s, (orthoResidualPoly H hH Q (x₀ - xStar) k).natDegree = k ∧
        (orthoResidualPoly H hH Q (x₀ - xStar) k).eval 0 = 1 ∧
        qHeavyBallSeq H Q xStar x₀ k - xStar =
          (Polynomial.aeval H.toEuclideanLin
            (orthoResidualPoly H hH Q (x₀ - xStar) k))
            (qHeavyBallSeq H Q xStar x₀ 0 - xStar) := by
      intro k hk
      rw [qHeavyBallSeq_zero]
      exact ⟨orthoResidualPoly_natDegree_eq hH hQ (x₀ - xStar) (hk.trans (le_of_lt hsr)),
        orthoResidualPoly_eval_zero hH hQ (x₀ - xStar) k,
        qHeavyBallSeq_sub_xStar_eq hH hQ xStar x₀ k⟩
    have hy' : y - qHeavyBallSeq H Q xStar x₀ 0 ∈
        firstOrderSubspace H xStar (qHeavyBallSeq H Q xStar x₀) (s + 1) := by
      rwa [qHeavyBallSeq_zero]
    rcases (mem_firstOrderSubspace_iff_exists_residualPoly hP_exact y).mp hy' with ⟨R, hR, hyR⟩
    rw [qHeavyBallSeq_zero] at hyR
    set e₀ := x₀ - xStar
    set P := orthoResidualPoly H hH Q e₀ (s + 1)
    have hP_deg : P.natDegree = s + 1 := orthoResidualPoly_natDegree_eq hH hQ e₀ hsr
    have hP_eval : P.eval 0 = 1 := orthoResidualPoly_eval_zero hH hQ e₀ (s + 1)
    rcases residualPoly_sub_eq_X_mul hP_deg hP_eval hR with ⟨W, hW, hRW⟩
    have hR_eq : R = P + X * W := by rw [← hRW]; ring
    rw [hR_eq] at hyR
    have hx_sub := qHeavyBallSeq_sub_xStar_eq hH hQ xStar x₀ (s + 1)
    rw [qWeightedSqError_aeval_eq_polyInnerQ hH.isHermitian Q xStar
        (qHeavyBallSeq H Q xStar x₀ (s + 1)) e₀ P hx_sub,
      qWeightedSqError_aeval_eq_polyInnerQ hH.isHermitian Q xStar y e₀ (P + X * W) hyR,
      polyInnerQ_add_self, polyInnerQ_mul_X_right, orthoResidualPoly_orthog hH hQ e₀ hsr hW]
    have hnn : 0 ≤ polyInnerQ H Q e₀ (X * W) (X * W) :=
      polyInnerQ_X_mul_self_nonneg hH hQ e₀ W
    linarith

/-- Uniqueness for `(Q-minimization)`: any sequence satisfying `IsQMinIterateSeq H Q xStar`
coincides with `qHeavyBallSeq H Q xStar (x 0)`. -/
theorem eq_qHeavyBallSeq_of_isQMinIterateSeq {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) {xStar : EuclideanSpace ℝ ι}
    {y : ℕ → EuclideanSpace ℝ ι} (hy : IsQMinIterateSeq H Q xStar y) :
    ∀ t : ℕ, y t = qHeavyBallSeq H Q xStar (y 0) t := by
  have hx_qmin := qHeavyBallSeq_isQMinIterateSeq hH hQ xStar (y 0)
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => rw [qHeavyBallSeq_zero]
    | succ t =>
      have hprefix : ∀ k < t + 1, y k = qHeavyBallSeq H Q xStar (y 0) k := fun k hk ↦ ih k hk
      have hsub_congr :
          firstOrderSubspace H xStar y (t + 1) =
            firstOrderSubspace H xStar (qHeavyBallSeq H Q xStar (y 0)) (t + 1) :=
        firstOrderSubspace_congr_prefix xStar hprefix
      have hy_step := (isQMinIterateSeq_def H Q xStar y).mp hy t
      have hx_step :=
        (isQMinIterateSeq_def H Q xStar (qHeavyBallSeq H Q xStar (y 0))).mp hx_qmin t
      rw [hsub_congr] at hy_step
      rw [qHeavyBallSeq_zero] at hx_step
      have hle1 : qWeightedSqError H Q xStar (y (t + 1)) ≤
          qWeightedSqError H Q xStar (qHeavyBallSeq H Q xStar (y 0) (t + 1)) :=
        hy_step.2 (qHeavyBallSeq H Q xStar (y 0) (t + 1)) hx_step.1
      have hle2 : qWeightedSqError H Q xStar (qHeavyBallSeq H Q xStar (y 0) (t + 1)) ≤
          qWeightedSqError H Q xStar (y (t + 1)) :=
        hx_step.2 (y (t + 1)) hy_step.1
      have herr_eq : qWeightedSqError H Q xStar (y (t + 1)) =
          qWeightedSqError H Q xStar (qHeavyBallSeq H Q xStar (y 0) (t + 1)) :=
        le_antisymm hle1 hle2
      by_cases hr0 : (activeEigenvalues H hH (y 0 - xStar)).card = 0
      · have hsub0 :
            firstOrderSubspace H xStar (qHeavyBallSeq H Q xStar (y 0)) (t + 1) = ⊥ := by
          rw [qHeavyBall_firstOrderSubspace_eq_rank hH hQ xStar (y 0) (by omega), hr0,
            firstOrderSubspace_zero]
        have hy_mem := hy_step.1
        have hx_mem := hx_step.1
        rw [hsub0, Submodule.mem_bot, sub_eq_zero] at hy_mem hx_mem
        exact hy_mem.trans hx_mem.symm
      · have hr_pos : 0 < (activeEigenvalues H hH (y 0 - xStar)).card := Nat.pos_of_ne_zero hr0
        rcases qHeavyBall_mem_firstOrderSubspace_step_reduction hH hQ xStar (y 0) (t := t)
            hr_pos with ⟨hsr, hsub_eq, hxt_eq⟩
        set s := min t ((activeEigenvalues H hH (y 0 - xStar)).card - 1)
        have hy_mem_s : y (t + 1) - qHeavyBallSeq H Q xStar (y 0) 0 ∈
            firstOrderSubspace H xStar (qHeavyBallSeq H Q xStar (y 0)) (s + 1) := by
          rw [qHeavyBallSeq_zero, ← hsub_eq]
          exact hy_step.1
        have hP_exact : ∀ k ≤ s, (orthoResidualPoly H hH Q (y 0 - xStar) k).natDegree = k ∧
            (orthoResidualPoly H hH Q (y 0 - xStar) k).eval 0 = 1 ∧
            qHeavyBallSeq H Q xStar (y 0) k - xStar =
              (Polynomial.aeval H.toEuclideanLin
                (orthoResidualPoly H hH Q (y 0 - xStar) k))
                (qHeavyBallSeq H Q xStar (y 0) 0 - xStar) := by
          intro k hk
          rw [qHeavyBallSeq_zero]
          exact ⟨orthoResidualPoly_natDegree_eq hH hQ (y 0 - xStar) (hk.trans (le_of_lt hsr)),
            orthoResidualPoly_eval_zero hH hQ (y 0 - xStar) k,
            qHeavyBallSeq_sub_xStar_eq hH hQ xStar (y 0) k⟩
        rcases (mem_firstOrderSubspace_iff_exists_residualPoly hP_exact (y (t + 1))).mp
            hy_mem_s with ⟨R, hR, hyR⟩
        rw [qHeavyBallSeq_zero] at hyR
        set e₀ := y 0 - xStar
        set P := orthoResidualPoly H hH Q e₀ (s + 1)
        have hP_deg : P.natDegree = s + 1 := orthoResidualPoly_natDegree_eq hH hQ e₀ hsr
        have hP_eval : P.eval 0 = 1 := orthoResidualPoly_eval_zero hH hQ e₀ (s + 1)
        rcases residualPoly_sub_eq_X_mul hP_deg hP_eval hR with ⟨W, hW, hRW⟩
        have hR_eq : R = P + X * W := by rw [← hRW]; ring
        rw [hR_eq] at hyR
        have hx_sub := qHeavyBallSeq_sub_xStar_eq hH hQ xStar (y 0) (s + 1)
        have hsq_eq :
            qWeightedSqError H Q xStar (y (t + 1)) =
              qWeightedSqError H Q xStar (qHeavyBallSeq H Q xStar (y 0) (s + 1)) +
                polyInnerQ H Q e₀ (X * W) (X * W) := by
          rw [qWeightedSqError_aeval_eq_polyInnerQ hH.isHermitian Q xStar
              (qHeavyBallSeq H Q xStar (y 0) (s + 1)) e₀ P hx_sub,
            qWeightedSqError_aeval_eq_polyInnerQ hH.isHermitian Q xStar (y (t + 1)) e₀
              (P + X * W) hyR,
            polyInnerQ_add_self, polyInnerQ_mul_X_right,
            orthoResidualPoly_orthog hH hQ e₀ hsr hW]
          ring
        rw [← hxt_eq, ← herr_eq] at hsq_eq
        have hXW0 : polyInnerQ H Q e₀ (X * W) (X * W) = 0 := by linarith
        have haeval0 : (Polynomial.aeval H.toEuclideanLin (X * W)) e₀ = 0 :=
          (polyInnerQ_X_mul_self_eq_zero_iff hH hQ e₀ W).mp hXW0
        rw [map_add, LinearMap.add_apply, haeval0, add_zero] at hyR
        have hdiff0 :
            y (t + 1) - xStar = qHeavyBallSeq H Q xStar (y 0) (s + 1) - xStar :=
          hyR.trans hx_sub.symm
        exact (sub_left_injective hdiff0).trans hxt_eq.symm

/-- **Main Theorem (Section 3, )**: for any $H \succeq 0$, any
polynomial $Q$ positive on $\mathbb{R}_{>0}$, and any initial point $x_0$, there is a unique
sequence $(x_t)_{t \in \mathbb{N}}$ starting at $x_0$ satisfying `(Q-minimization)`, and it is
given by the $Q$-adaptive Heavy-ball recursion `qHeavyBallSeq`. -/
theorem existsUnique_isQMinIterateSeq {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (xStar x₀ : EuclideanSpace ℝ ι) :
    ∃! x : ℕ → EuclideanSpace ℝ ι, x 0 = x₀ ∧ IsQMinIterateSeq H Q xStar x := by
  refine ⟨qHeavyBallSeq H Q xStar x₀, ⟨qHeavyBallSeq_zero H Q xStar x₀,
    qHeavyBallSeq_isQMinIterateSeq hH hQ xStar x₀⟩, fun y ⟨hy0, hy_qmin⟩ ↦ ?_⟩
  funext t
  rw [eq_qHeavyBallSeq_of_isQMinIterateSeq hH hQ hy_qmin t, hy0]

end MainEquivalence

section PolyakAndCGSpecializations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma quadMinGrad_eq_zero_of_obj_eq_fStar {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) {x : EuclideanSpace ℝ ι}
    (hobj : quadMinObj H xStar fStar x = fStar) :
    quadMinGrad H xStar x = 0 := by
  have hinner0 : ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ = 0 := by
    have h2 := two_mul_quadMinObj_sub_fStar H xStar fStar x
    linarith [hobj]
  have hpoly0 : polyInnerXQ H 1 (x - xStar) 1 1 = 0 := by
    simpa [polyInnerXQ_def] using hinner0
  have hQ1 : ∀ lam : ℝ, 0 < lam → 0 < (1 : ℝ[X]).eval lam := fun _ _ ↦ by simp
  have hH0 := (polyInnerXQ_self_eq_zero_iff hH hQ1 (x - xStar) 1).mp hpoly0
  simpa [quadMinGrad_def] using hH0

/-- Equivalence of the $Q = 1$ adaptive step-size and the Polyak-type step-size of
Algorithm 1. -/
theorem qHeavyBallStepSize_one_eq_polyak {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x : EuclideanSpace ℝ ι) :
    qHeavyBallStepSize H 1 xStar x = polyakHeavyBallStepSize H xStar fStar x := by
  rw [qHeavyBallStepSize_def, polyakHeavyBallStepSize_def, two_mul_quadMinObj_sub_fStar,
    norm_sq_quadMinGrad_eq hH]
  congr 2
  · simp
  · ext i
    simp [sq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Equivalence of the $Q = 1$ adaptive momentum coefficient and Algorithm 1's Polyak-step
momentum coefficient. -/
theorem qHeavyBallMomentum_one_eq_polyak {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (xPrev xCurr : EuclideanSpace ℝ ι) :
    qHeavyBallMomentum H 1 xStar xPrev xCurr =
      polyakHeavyBallMomentum H xStar fStar xPrev xCurr := by
  rw [qHeavyBallMomentum_def, polyakHeavyBallMomentum_def,
    qHeavyBallStepSize_one_eq_polyak hH.isHermitian xStar fStar xCurr,
    polyakHeavyBallStepSize_def, qHeavyBallBeta_def]
  have hnum_b :
      ⟪xCurr - xStar, (Polynomial.aeval H.toEuclideanLin (X ^ 2 * (1 : ℝ[X]))) (xPrev - xStar)⟫_ℝ =
        ⟪quadMinGrad H xStar xCurr, quadMinGrad H xStar xPrev⟫_ℝ := by
    rw [inner_quadMinGrad_eq hH.isHermitian]
    congr 2
    ext i
    simp [sq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hden_b :
      ⟪xPrev - xStar, (Polynomial.aeval H.toEuclideanLin (X * (1 : ℝ[X]))) (xPrev - xStar)⟫_ℝ =
        2 * (quadMinObj H xStar fStar xPrev - fStar) := by
    rw [two_mul_quadMinObj_sub_fStar]
    simp
  rw [hnum_b, hden_b]
  set dp := quadMinObj H xStar fStar xPrev - fStar
  set dc := quadMinObj H xStar fStar xCurr - fStar
  set ng := ‖quadMinGrad H xStar xCurr‖ ^ 2
  set ip := ⟪quadMinGrad H xStar xCurr, quadMinGrad H xStar xPrev⟫_ℝ
  by_cases hdp : dp = 0
  · have hgprev : quadMinGrad H xStar xPrev = 0 :=
      quadMinGrad_eq_zero_of_obj_eq_fStar hH xStar fStar (sub_eq_zero.mp hdp)
    have hip0 : ip = 0 := by simp [ip, hgprev]
    simp [hdp, hip0]
  · by_cases hng : ng = 0
    · have hgcurr : quadMinGrad H xStar xCurr = 0 := by
        simpa [ng, sq_eq_zero_iff, norm_eq_zero] using hng
      have hip0 : ip = 0 := by simp [ip, hgcurr]
      simp [hng, hip0]
    · by_cases hden : dp * ng + dc * ip = 0
      · have hzero_den : 1 + (ip / (2 * dp)) * (2 * dc / ng) = 0 := by
          field_simp [hdp, hng]
          linarith
        have hrhs : -dc * ip / (dp * ng + dc * ip) = 0 := by simp [hden]
        have hlhs :
            -((ip / (2 * dp)) * (2 * dc / ng)) / (1 + (ip / (2 * dp)) * (2 * dc / ng)) = 0 := by
          simp [hzero_den]
        exact hlhs.trans hrhs.symm
      · have hzero_den : 1 + (ip / (2 * dp)) * (2 * dc / ng) ≠ 0 := by
          intro hz
          apply hden
          have h1 : (2 * dp * ng + 2 * dc * ip) / (2 * dp * ng) = 0 := by
            calc (2 * dp * ng + 2 * dc * ip) / (2 * dp * ng)
                = 1 + (ip / (2 * dp)) * (2 * dc / ng) := by field_simp [hdp, hng]
              _ = 0 := hz
          rcases div_eq_zero_iff.mp h1 with hnum | hmul
          · linarith
          · exact absurd hmul (mul_ne_zero (mul_ne_zero two_ne_zero hdp) hng)
        field_simp [hdp, hng, hden, hzero_den]

/-- State-pair equivalence between `qHeavyBallPair H 1 xStar x₀` and Algorithm 1's state pair
`polyakHeavyBallPair H xStar fStar x₀`. -/
theorem qHeavyBallPair_one_eq_polyakHeavyBallPair {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    qHeavyBallPair H 1 xStar x₀ t = polyakHeavyBallPair H xStar fStar x₀ t := by
  induction t with
  | zero => rw [qHeavyBallPair_zero, polyakHeavyBallPair_zero]
  | succ t ih =>
    rw [qHeavyBallPair_succ, polyakHeavyBallPair_succ, ih]
    dsimp only
    rw [qHeavyBallStepSize_one_eq_polyak hH.isHermitian xStar fStar]
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      rw [qHeavyBallMomentum_one_eq_polyak hH xStar fStar]

/-- Iterate-sequence equivalence between `qHeavyBallSeq H 1 xStar x₀` and Algorithm 1
`polyakHeavyBallSeq H xStar fStar x₀`. -/
theorem qHeavyBallSeq_one_eq_polyakHeavyBallSeq {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    qHeavyBallSeq H 1 xStar x₀ t = polyakHeavyBallSeq H xStar fStar x₀ t := by
  rw [qHeavyBallSeq_def, polyakHeavyBallSeq_def, qHeavyBallPair_one_eq_polyakHeavyBallPair hH]

/-- Algorithm 1 (`polyakHeavyBallSeq`) satisfies the Euclidean-projection recursion. -/
theorem polyakHeavyBallSeq_isQMinIterateSeq {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    IsQMinIterateSeq H 1 xStar (polyakHeavyBallSeq H xStar fStar x₀) := by
  have hQ1 : ∀ lam : ℝ, 0 < lam → 0 < (1 : ℝ[X]).eval lam := fun _ _ ↦ by simp
  have hfun : polyakHeavyBallSeq H xStar fStar x₀ = qHeavyBallSeq H 1 xStar x₀ := by
    funext t
    exact (qHeavyBallSeq_one_eq_polyakHeavyBallSeq hH xStar fStar x₀ t).symm
  rw [hfun]
  exact qHeavyBallSeq_isQMinIterateSeq hH hQ1 xStar x₀

/-- **Theorem 1.1**: for any $H \succeq 0$, a sequence
$(x_t)_{t \in \mathbb{N}}$ satisfies the Euclidean projection recursion (`\eqref{eq:CG_like}`) if
and only if it is generated by Algorithm 1 (`polyakHeavyBallSeq`). -/
theorem thm_main_polyak_heavyBall {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x : ℕ → EuclideanSpace ℝ ι) :
    IsQMinIterateSeq H 1 xStar x ↔ x = polyakHeavyBallSeq H xStar fStar (x 0) := by
  have hQ1 : ∀ lam : ℝ, 0 < lam → 0 < (1 : ℝ[X]).eval lam := fun _ _ ↦ by simp
  constructor
  · intro hx
    funext t
    rw [eq_qHeavyBallSeq_of_isQMinIterateSeq hH hQ1 hx t]
    exact qHeavyBallSeq_one_eq_polyakHeavyBallSeq hH xStar fStar (x 0) t
  · intro hx
    rw [hx]
    exact polyakHeavyBallSeq_isQMinIterateSeq hH xStar fStar (x 0)

/-- Specialization to $Q(X) = X$ (conjugate gradient, Section 3): $X$-minimization is
equivalent to minimizing the excess objective $f(x) - f_\star$ over the first-order gradient span,
and is uniquely solved from $x_0$ by `qHeavyBallSeq H X xStar x₀`. -/
theorem cg_special_case_isQMinIterateSeq {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    (∀ x : ℕ → EuclideanSpace ℝ ι,
      IsQMinIterateSeq H X xStar x ↔
        ∀ t : ℕ,
          x (t + 1) - x 0 ∈ firstOrderSubspace H xStar x (t + 1) ∧
            ∀ y : EuclideanSpace ℝ ι, y - x 0 ∈ firstOrderSubspace H xStar x (t + 1) →
              quadMinObj H xStar fStar (x (t + 1)) - fStar ≤
                quadMinObj H xStar fStar y - fStar) ∧
      (∃! x : ℕ → EuclideanSpace ℝ ι,
        x 0 = x₀ ∧ IsQMinIterateSeq H X xStar x) ∧
      IsQMinIterateSeq H X xStar (qHeavyBallSeq H X xStar x₀) := by
  have hQX : ∀ lam : ℝ, 0 < lam → 0 < (X : ℝ[X]).eval lam := fun lam hlam ↦ by simpa using hlam
  refine ⟨fun x ↦ ?_, existsUnique_isQMinIterateSeq hH hQX xStar x₀,
    qHeavyBallSeq_isQMinIterateSeq hH hQX xStar x₀⟩
  rw [isQMinIterateSeq_def]
  constructor <;> intro h t
  · refine ⟨(h t).1, fun y hy ↦ ?_⟩
    have hle := (h t).2 y hy
    rw [qWeightedSqError_X, qWeightedSqError_X, ← two_mul_quadMinObj_sub_fStar H xStar fStar,
      ← two_mul_quadMinObj_sub_fStar H xStar fStar] at hle
    linarith
  · refine ⟨(h t).1, fun y hy ↦ ?_⟩
    have hle := (h t).2 y hy
    rw [qWeightedSqError_X, qWeightedSqError_X, ← two_mul_quadMinObj_sub_fStar H xStar fStar,
      ← two_mul_quadMinObj_sub_fStar H xStar fStar]
    linarith

end PolyakAndCGSpecializations

end Papers.arxiv_2210_06367
