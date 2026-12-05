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

public import Papers.arxiv_2210_06367.MainTheorem
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.Optimization.FirstOrder.PolyakStepsize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Bridges and Properties (i)–(ii)

Canonical bridges to `TauCeti.polyakStepsize` and `Matrix.cgIterate`, together with Properties
(i)–(ii) (finite-time convergence and instance optimality) from
`main.tex` (`arXiv:2210.06367v1`), all proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2210_06367.polyakHeavyBallStepSize_eq_tauCeti`: identification of
  `polyakHeavyBallStepSize` with `TauCeti.polyakStepsize 2`.
- `Papers.arxiv_2210_06367.qHeavyBallSeq_X_eq_cgIterate`: identification of
  `qHeavyBallSeq H X xStar x₀` with `Matrix.cgIterate` for $H \succ 0$.
- `Papers.arxiv_2210_06367.polyakHeavyBallSeq_grad_eq_zero_of_rank_le`,
  `Papers.arxiv_2210_06367.polyakHeavyBallSeq_obj_eq_fStar_of_card_le`,
  `Papers.arxiv_2210_06367.polyakHeavyBallSeq_eq_xStar_of_posDef`: Property (i)
  (finite-time convergence in at most $d$ steps).
- `Papers.arxiv_2210_06367.qHeavyBallSeq_instance_optimal`,
  `Papers.arxiv_2210_06367.polyakHeavyBallSeq_instance_optimal`: Property (ii)
  (instance optimality over all first-order methods).

## Source correspondence

- Section 1, Properties (i)–(ii), `main.tex` lines 169–173.
- Section 3, Conjugate gradient equivalence ($Q(X) = X$), `main.tex` lines 359–361.

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2210_06367

open scoped InnerProductSpace Matrix MatrixOrder

section CanonicalBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `polyakHeavyBallStepSize` agrees with the canonical `TauCeti.polyakStepsize` at relaxation
factor `2`. -/
theorem polyakHeavyBallStepSize_eq_tauCeti (H : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι)
    (fStar : ℝ) (x : EuclideanSpace ℝ ι) :
    polyakHeavyBallStepSize H xStar fStar x =
      TauCeti.polyakStepsize 2 fStar (quadMinObj H xStar fStar) (quadMinGrad H xStar x) x := by
  rw [polyakHeavyBallStepSize_def, TauCeti.polyakStepsize_def]

private lemma eq_zero_of_posDef_toEuclideanLin_eq_zero {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : H.toEuclideanLin v = 0) : v = 0 := by
  by_contra hne
  have hvo : v.ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective 2 h)
  have hpos := hH.dotProduct_mulVec_pos hvo
  have hzero : star v.ofLp ⬝ᵥ H *ᵥ v.ofLp = 0 := by
    have hinn : ⟪v, H.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ H *ᵥ v.ofLp := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm]
    rw [← hinn, hv, inner_zero_right]
  simp only [star_trivial] at hpos hzero
  linarith

private lemma krylovSubspace_neg {ι : Type*} (f : Module.End ℝ (EuclideanSpace ℝ ι))
    (v : EuclideanSpace ℝ ι) (k : ℕ) :
    Module.End.krylovSubspace f (-v) k = Module.End.krylovSubspace f v k := by
  rw [Module.End.krylovSubspace_def, Module.End.krylovSubspace_def]
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨j, hj, rfl⟩
  · dsimp only
    rw [map_neg, ← Module.End.krylovSubspace_def]
    exact Submodule.neg_mem _ (Module.End.pow_apply_mem_krylovSubspace f v hj)
  · dsimp only
    have hneg : (f ^ j) v = -((f ^ j) (-v)) := by rw [map_neg, neg_neg]
    rw [hneg, ← Module.End.krylovSubspace_def]
    exact Submodule.neg_mem _ (Module.End.pow_apply_mem_krylovSubspace f (-v) hj)

private lemma energyNorm_sq_eq_qWeightedSqError_X {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar y : EuclideanSpace ℝ ι) :
    H.energyNorm (y - xStar) ^ 2 = qWeightedSqError H X xStar y := by
  rw [Matrix.energyNorm_def, qWeightedSqError_X]
  have hnn : 0 ≤ ⟪y - xStar, H.toEuclideanLin (y - xStar)⟫_ℝ := by
    have hdot := hH.dotProduct_mulVec_nonneg (y - xStar).ofLp
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm] using hdot
  simpa using Real.sq_sqrt hnn

/-- For symmetric positive definite $H \succ 0$, the $Q(X) = X$ adaptive Heavy-ball sequence
`qHeavyBallSeq H X xStar x₀` coincides identically with the canonical Conjugate Gradient sequence
`H.cgIterate (H.toEuclideanLin xStar) x₀`. -/
theorem qHeavyBallSeq_X_eq_cgIterate {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (xStar x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    qHeavyBallSeq H X xStar x₀ t = H.cgIterate (H.toEuclideanLin xStar) x₀ t := by
  cases t with
  | zero =>
    rw [qHeavyBallSeq_zero, Matrix.cgIterate_zero]
  | succ s =>
    set b := H.toEuclideanLin xStar
    have hQX : ∀ lam : ℝ, 0 < lam → 0 < (X : ℝ[X]).eval lam := fun lam hlam ↦ by simpa using hlam
    have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
    have hxStar_inv : H⁻¹.toEuclideanLin b = xStar := by
      simp [b, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.nonsing_inv_mul H hdet, Matrix.toLpLin_one]
    have hres_eq : b - H.toEuclideanLin x₀ = -quadMinGrad H xStar x₀ := by
      rw [quadMinGrad_def, map_sub]
      change b - H.toEuclideanLin x₀ = -(H.toEuclideanLin x₀ - b)
      abel
    have hkrylov_eq : ∀ k : ℕ,
        Module.End.krylovSubspace H.toEuclideanLin (b - H.toEuclideanLin x₀) k =
          Module.End.krylovSubspace H.toEuclideanLin (quadMinGrad H xStar x₀) k := fun k ↦ by
      rw [hres_eq, krylovSubspace_neg]
    by_cases hsr : s < (activeEigenvalues H hH.posSemidef (x₀ - xStar)).card
    · have hP_exact : ∀ k ≤ s,
          (orthoResidualPoly H hH.posSemidef X (x₀ - xStar) k).natDegree = k ∧
          (orthoResidualPoly H hH.posSemidef X (x₀ - xStar) k).eval 0 = 1 ∧
          qHeavyBallSeq H X xStar x₀ k - xStar =
            (Polynomial.aeval H.toEuclideanLin
              (orthoResidualPoly H hH.posSemidef X (x₀ - xStar) k))
              (qHeavyBallSeq H X xStar x₀ 0 - xStar) := by
        intro k hk
        rw [qHeavyBallSeq_zero]
        exact ⟨orthoResidualPoly_natDegree_eq hH.posSemidef hQX (x₀ - xStar)
            (hk.trans (le_of_lt hsr)),
          orthoResidualPoly_eval_zero hH.posSemidef hQX (x₀ - xStar) k,
          qHeavyBallSeq_sub_xStar_eq hH.posSemidef hQX xStar x₀ k⟩
      have hspan_eq :
          firstOrderSubspace H xStar (qHeavyBallSeq H X xStar x₀) (s + 1) =
            Module.End.krylovSubspace H.toEuclideanLin (b - H.toEuclideanLin x₀) (s + 1) := by
        have h1 := firstOrderSubspace_eq_krylovSubspace_of_exact_natDegree hP_exact
        rw [qHeavyBallSeq_zero] at h1
        exact h1.trans (hkrylov_eq (s + 1)).symm
      set cg := H.cgIterate b x₀ (s + 1)
      have hcg_mem : cg - x₀ ∈
          firstOrderSubspace H xStar (qHeavyBallSeq H X xStar x₀) (s + 1) := by
        rw [hspan_eq]
        exact Matrix.cgIterate_sub_mem_krylovSubspace hH b x₀ (s + 1)
      set e₀ := x₀ - xStar
      set P := orthoResidualPoly H hH.posSemidef X e₀ (s + 1)
      have hP_deg : P.natDegree = s + 1 :=
        orthoResidualPoly_natDegree_eq hH.posSemidef hQX e₀ hsr
      have hP_eval : P.eval 0 = 1 := orthoResidualPoly_eval_zero hH.posSemidef hQX e₀ (s + 1)
      have hP_res_mem : P ∈ Polynomial.residualPolySet ℝ (s + 1) :=
        Polynomial.mem_residualPolySet_iff.mpr
          ⟨Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hP_deg.le), hP_eval⟩
      have hleast_cg := (Matrix.isLeast_energyNorm_cgIterate_sub hH b x₀ (s + 1)).2
        ⟨P, hP_res_mem, rfl⟩
      dsimp only at hleast_cg
      rw [hxStar_inv, ← qHeavyBallSeq_sub_xStar_eq hH.posSemidef hQX xStar x₀ (s + 1)] at hleast_cg
      have hle_q : qWeightedSqError H X xStar (qHeavyBallSeq H X xStar x₀ (s + 1)) ≤
          qWeightedSqError H X xStar cg := by
        have hqm := (isQMinIterateSeq_def H X xStar (qHeavyBallSeq H X xStar x₀)).mp
          (qHeavyBallSeq_isQMinIterateSeq hH.posSemidef hQX xStar x₀) s
        refine hqm.2 cg ?_
        simpa [qHeavyBallSeq_zero] using hcg_mem
      have hle_cg : qWeightedSqError H X xStar cg ≤
          qWeightedSqError H X xStar (qHeavyBallSeq H X xStar x₀ (s + 1)) := by
        rw [← energyNorm_sq_eq_qWeightedSqError_X hH.posSemidef,
          ← energyNorm_sq_eq_qWeightedSqError_X hH.posSemidef]
        exact pow_le_pow_left₀ (Matrix.energyNorm_nonneg _ _) hleast_cg 2
      have hdiff_zero :
          qWeightedSqError H X xStar cg =
            qWeightedSqError H X xStar (qHeavyBallSeq H X xStar x₀ (s + 1)) :=
        le_antisymm hle_cg hle_q
      have hcg_mem' : cg - qHeavyBallSeq H X xStar x₀ 0 ∈
          firstOrderSubspace H xStar (qHeavyBallSeq H X xStar x₀) (s + 1) := by
        simpa [qHeavyBallSeq_zero] using hcg_mem
      rcases (mem_firstOrderSubspace_iff_exists_residualPoly hP_exact cg).mp hcg_mem' with
        ⟨R, hR, hcgR⟩
      rw [qHeavyBallSeq_zero] at hcgR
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
          exact lt_of_lt_of_le hlt (Polynomial.natDegree_le_iff_degree_le.mp hsub_nat)
      have hR_eq : R = P + X * W := by linear_combination -hfac
      rw [hR_eq] at hcgR
      have hq_sub := qHeavyBallSeq_sub_xStar_eq hH.posSemidef hQX xStar x₀ (s + 1)
      have hsq_eq :
          qWeightedSqError H X xStar cg =
            qWeightedSqError H X xStar (qHeavyBallSeq H X xStar x₀ (s + 1)) +
              polyInnerQ H X e₀ (X * W) (X * W) := by
        rw [qWeightedSqError_aeval_eq_polyInnerQ hH.isHermitian X xStar
            (qHeavyBallSeq H X xStar x₀ (s + 1)) e₀ P hq_sub,
          qWeightedSqError_aeval_eq_polyInnerQ hH.isHermitian X xStar cg e₀ (P + X * W) hcgR,
          polyInnerQ_add_self, polyInnerQ_mul_X_right,
          orthoResidualPoly_orthog hH.posSemidef hQX e₀ hsr hW_mem]
        ring
      rw [hdiff_zero] at hsq_eq
      have hXW0 : polyInnerQ H X e₀ (X * W) (X * W) = 0 := by linarith
      have haeval0 : (Polynomial.aeval H.toEuclideanLin (X * W)) e₀ = 0 :=
        (polyInnerQ_X_mul_self_eq_zero_iff hH.posSemidef hQX e₀ W).mp hXW0
      rw [map_add, LinearMap.add_apply, haeval0, add_zero] at hcgR
      exact (sub_left_injective (hq_sub.trans hcgR.symm))
    · have hrs : (activeEigenvalues H hH.posSemidef (x₀ - xStar)).card ≤ s := Nat.le_of_not_lt hsr
      set r := (activeEigenvalues H hH.posSemidef (x₀ - xStar)).card
      have hq_grad : quadMinGrad H xStar (qHeavyBallSeq H X xStar x₀ r) = 0 :=
        quadMinGrad_qHeavyBallSeq_eq_zero_of_rank_le hH.posSemidef hQX xStar x₀ (le_refl r)
      have hqr_eq : qHeavyBallSeq H X xStar x₀ r = xStar :=
        sub_eq_zero.mp (eq_zero_of_posDef_toEuclideanLin_eq_zero hH
          (by simpa [quadMinGrad_def] using hq_grad))
      have hq_eq : qHeavyBallSeq H X xStar x₀ (s + 1) = xStar := by
        rw [qHeavyBallSeq_eq_of_rank_le hH.posSemidef hQX xStar x₀ (by omega), hqr_eq]
      set Pr := orthoResidualPoly H hH.posSemidef X (x₀ - xStar) r
      have hPr_deg : Pr.natDegree ≤ s + 1 := by
        have hstep := orthoResidualPoly_isStepwise hH.posSemidef hQX (x₀ - xStar)
        exact (hstep.natDegree_le r).trans (by omega)
      have hPr_eval : Pr.eval 0 = 1 := orthoResidualPoly_eval_zero hH.posSemidef hQX (x₀ - xStar) r
      have hPr_res_mem : Pr ∈ Polynomial.residualPolySet ℝ (s + 1) :=
        Polynomial.mem_residualPolySet_iff.mpr
          ⟨Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hPr_deg), hPr_eval⟩
      have hcg_le := (Matrix.isLeast_energyNorm_cgIterate_sub hH b x₀ (s + 1)).2
        ⟨Pr, hPr_res_mem, rfl⟩
      dsimp only at hcg_le
      rw [hxStar_inv, ← qHeavyBallSeq_sub_xStar_eq hH.posSemidef hQX xStar x₀ r, hqr_eq,
        sub_self, Matrix.energyNorm_zero_right] at hcg_le
      have hcg_zero : H.energyNorm (H.cgIterate b x₀ (s + 1) - xStar) = 0 :=
        le_antisymm hcg_le (Matrix.energyNorm_nonneg _ _)
      have hcg_eq : H.cgIterate b x₀ (s + 1) = xStar :=
        sub_eq_zero.mp ((Matrix.energyNorm_eq_zero_iff hH).mp hcg_zero)
      exact hq_eq.trans hcg_eq.symm

end CanonicalBridges

section PropertiesOneAndTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Property (i) (Finite-time gradient convergence)**: for any $H \succeq 0$ and any
$t \ge |\mathrm{Sp}_{e_0}(H)|$, Algorithm 1 reaches an exact stationary point
$\nabla f(x_t) = 0$. -/
theorem polyakHeavyBallSeq_grad_eq_zero_of_rank_le {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) {t : ℕ}
    (ht : (activeEigenvalues H hH (x₀ - xStar)).card ≤ t) :
    quadMinGrad H xStar (polyakHeavyBallSeq H xStar fStar x₀ t) = 0 := by
  have hQ1 : ∀ lam : ℝ, 0 < lam → 0 < (1 : ℝ[X]).eval lam := fun _ _ ↦ by simp
  rw [← qHeavyBallSeq_one_eq_polyakHeavyBallSeq hH xStar fStar x₀ t]
  exact quadMinGrad_qHeavyBallSeq_eq_zero_of_rank_le hH hQ1 xStar x₀ ht

/-- **Property (i) (Finite-time optimality for $H \succeq 0$)**: after at most $d$ iterations,
Algorithm 1 achieves the exact minimum value $f(x_t) = f_\star$ and is a global minimizer. -/
theorem polyakHeavyBallSeq_obj_eq_fStar_of_card_le {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) {t : ℕ}
    (ht : Fintype.card ι ≤ t) :
    quadMinObj H xStar fStar (polyakHeavyBallSeq H xStar fStar x₀ t) = fStar ∧
      IsMinOn (quadMinObj H xStar fStar) Set.univ (polyakHeavyBallSeq H xStar fStar x₀ t) := by
  have hgrad0 : quadMinGrad H xStar (polyakHeavyBallSeq H xStar fStar x₀ t) = 0 :=
    polyakHeavyBallSeq_grad_eq_zero_of_rank_le hH xStar fStar x₀
      ((activeEigenvalues_card_le H hH (x₀ - xStar)).trans ht)
  have hobj : quadMinObj H xStar fStar (polyakHeavyBallSeq H xStar fStar x₀ t) = fStar := by
    rw [quadMinObj_def]
    have hlin : H.toEuclideanLin (polyakHeavyBallSeq H xStar fStar x₀ t - xStar) = 0 := by
      simpa [quadMinGrad_def] using hgrad0
    simp [hlin]
  refine ⟨hobj, fun y _ ↦ ?_⟩
  rw [hobj]
  exact quadMinObj_ge_fStar hH xStar fStar y

/-- **Property (i) (Finite-time iterate convergence for $H \succ 0$)**: when $H$ is symmetric
positive definite, Algorithm 1 recovers $x_t = x_\star$ exactly for all $t \ge d$. -/
theorem polyakHeavyBallSeq_eq_xStar_of_posDef {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι) {t : ℕ}
    (ht : Fintype.card ι ≤ t) :
    polyakHeavyBallSeq H xStar fStar x₀ t = xStar := by
  have hgrad0 : quadMinGrad H xStar (polyakHeavyBallSeq H xStar fStar x₀ t) = 0 :=
    polyakHeavyBallSeq_grad_eq_zero_of_rank_le hH.posSemidef xStar fStar x₀
      ((activeEigenvalues_card_le H hH.posSemidef (x₀ - xStar)).trans ht)
  exact sub_eq_zero.mp (eq_zero_of_posDef_toEuclideanLin_eq_zero hH
    (by simpa [quadMinGrad_def] using hgrad0))

/-- **Property (ii) (Instance optimality for general $Q$)**: for every $H \succeq 0$, every
polynomial $Q$ positive on $\mathbb{R}_{>0}$, every first-order sequence $y$ starting at $x_0$,
and every $t \in \mathbb{N}$, `qHeavyBallSeq H Q xStar x₀ t` achieves at most the $Q$-weighted
squared error of $y_t$. -/
theorem qHeavyBallSeq_instance_optimal {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (xStar x₀ : EuclideanSpace ℝ ι)
    {y : ℕ → EuclideanSpace ℝ ι} (hy0 : y 0 = x₀) (hy : IsFirstOrderIterateSeq H xStar y)
    (t : ℕ) :
    qWeightedSqError H Q xStar (qHeavyBallSeq H Q xStar x₀ t) ≤
      qWeightedSqError H Q xStar (y t) := by
  cases t with
  | zero =>
    rw [qHeavyBallSeq_zero, hy0]
  | succ s =>
    rcases exists_polySeq_of_isFirstOrderIterateSeq hy with ⟨Rseq, hRseq, hyR⟩
    set R := Rseq (s + 1)
    have hR_deg : R.natDegree ≤ s + 1 := hRseq.natDegree_le (s + 1)
    have hR_eval : R.eval 0 = 1 := ((isStepwiseResidualPolySeq_def Rseq).mp hRseq).2.2 (s + 1)
    have hy_sub : y (s + 1) - xStar = (Polynomial.aeval H.toEuclideanLin R) (x₀ - xStar) := by
      simpa [hy0] using hyR (s + 1)
    set r := (activeEigenvalues H hH (x₀ - xStar)).card
    by_cases hsr : s < r
    · have hP_exact : ∀ k ≤ s, (orthoResidualPoly H hH Q (x₀ - xStar) k).natDegree = k ∧
          (orthoResidualPoly H hH Q (x₀ - xStar) k).eval 0 = 1 ∧
          qHeavyBallSeq H Q xStar x₀ k - xStar =
            (Polynomial.aeval H.toEuclideanLin (orthoResidualPoly H hH Q (x₀ - xStar) k))
              (qHeavyBallSeq H Q xStar x₀ 0 - xStar) := by
        intro k hk
        rw [qHeavyBallSeq_zero]
        exact ⟨orthoResidualPoly_natDegree_eq hH hQ (x₀ - xStar) (hk.trans (le_of_lt hsr)),
          orthoResidualPoly_eval_zero hH hQ (x₀ - xStar) k,
          qHeavyBallSeq_sub_xStar_eq hH hQ xStar x₀ k⟩
      have hR_mem : R ∈ Polynomial.residualPolySet ℝ (s + 1) :=
        Polynomial.mem_residualPolySet_iff.mpr
          ⟨Polynomial.mem_degreeLE.mpr (Polynomial.natDegree_le_iff_degree_le.mp hR_deg), hR_eval⟩
      have hy_mem : y (s + 1) - qHeavyBallSeq H Q xStar x₀ 0 ∈
          firstOrderSubspace H xStar (qHeavyBallSeq H Q xStar x₀) (s + 1) := by
        refine (mem_firstOrderSubspace_iff_exists_residualPoly hP_exact (y (s + 1))).mpr ?_
        refine ⟨R, hR_mem, ?_⟩
        simpa [qHeavyBallSeq_zero] using hy_sub
      exact ((isQMinIterateSeq_def H Q xStar (qHeavyBallSeq H Q xStar x₀)).mp
        (qHeavyBallSeq_isQMinIterateSeq hH hQ xStar x₀) s).2 (y (s + 1)) hy_mem
    · have hrs : r ≤ s + 1 := by omega
      rw [qHeavyBallSeq_eq_of_rank_le hH hQ xStar x₀ hrs]
      have hx_sub := qHeavyBallSeq_sub_xStar_eq hH hQ xStar x₀ r
      rw [qWeightedSqError_aeval_eq_polyInnerQ hH.isHermitian Q xStar
          (qHeavyBallSeq H Q xStar x₀ r) (x₀ - xStar)
          (orthoResidualPoly H hH Q (x₀ - xStar) r) hx_sub,
        qWeightedSqError_aeval_eq_polyInnerQ hH.isHermitian Q xStar
          (y (s + 1)) (x₀ - xStar) R hy_sub,
        polyInnerQ_self_eq_sum hH, polyInnerQ_self_eq_sum hH]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hμ : hH.isHermitian.eigenvalues i = 0
      · have hPr0 : (orthoResidualPoly H hH Q (x₀ - xStar) r).eval 0 = 1 :=
          orthoResidualPoly_eval_zero hH hQ (x₀ - xStar) r
        simp [hμ, hPr0, hR_eval]
      · have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
          lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ)
        have hQ_pos : 0 < Q.eval (hH.isHermitian.eigenvalues i) := hQ _ hμ_pos
        have hzero := (orthoResidualPoly_rank_eval_eq_zero hH hQ (x₀ - xStar)
          (le_refl r)).2 i hμ
        have hsq0 :
            (orthoResidualPoly H hH Q (x₀ - xStar) r).eval (hH.isHermitian.eigenvalues i) ^ 2 *
              (hH.isHermitian.eigenvectorBasis.repr (x₀ - xStar) i) ^ 2 = 0 := by
          have hmul :
              ((orthoResidualPoly H hH Q (x₀ - xStar) r).eval (hH.isHermitian.eigenvalues i) *
                hH.isHermitian.eigenvectorBasis.repr (x₀ - xStar) i) ^ 2 = 0 := by
            rw [hzero, zero_pow two_ne_zero]
          linarith [show ((orthoResidualPoly H hH Q (x₀ - xStar) r).eval
              (hH.isHermitian.eigenvalues i) *
                hH.isHermitian.eigenvectorBasis.repr (x₀ - xStar) i) ^ 2 =
              (orthoResidualPoly H hH Q (x₀ - xStar) r).eval
                (hH.isHermitian.eigenvalues i) ^ 2 *
                (hH.isHermitian.eigenvectorBasis.repr (x₀ - xStar) i) ^ 2 by ring]
        calc Q.eval (hH.isHermitian.eigenvalues i) *
              (orthoResidualPoly H hH Q (x₀ - xStar) r).eval
                (hH.isHermitian.eigenvalues i) ^ 2 *
              (hH.isHermitian.eigenvectorBasis.repr (x₀ - xStar) i) ^ 2
            = Q.eval (hH.isHermitian.eigenvalues i) *
                ((orthoResidualPoly H hH Q (x₀ - xStar) r).eval
                  (hH.isHermitian.eigenvalues i) ^ 2 *
                  (hH.isHermitian.eigenvectorBasis.repr (x₀ - xStar) i) ^ 2) := by ring
          _ = 0 := by rw [hsq0, mul_zero]
          _ ≤ Q.eval (hH.isHermitian.eigenvalues i) *
                R.eval (hH.isHermitian.eigenvalues i) ^ 2 *
                (hH.isHermitian.eigenvectorBasis.repr (x₀ - xStar) i) ^ 2 := by positivity

/-- **Property (ii) (Instance optimality for Algorithm 1)**: for every $H \succeq 0$, no
first-order method starting at $x_0$ achieves a smaller distance $\|y_t - x_\star\|$ than
Algorithm 1 at any iteration $t \in \mathbb{N}$. -/
theorem polyakHeavyBallSeq_instance_optimal {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) (fStar : ℝ) (x₀ : EuclideanSpace ℝ ι)
    {y : ℕ → EuclideanSpace ℝ ι} (hy0 : y 0 = x₀) (hy : IsFirstOrderIterateSeq H xStar y)
    (t : ℕ) :
    ‖polyakHeavyBallSeq H xStar fStar x₀ t - xStar‖ ≤ ‖y t - xStar‖ := by
  have hQ1 : ∀ lam : ℝ, 0 < lam → 0 < (1 : ℝ[X]).eval lam := fun _ _ ↦ by simp
  have hopt := qHeavyBallSeq_instance_optimal hH hQ1 xStar x₀ hy0 hy t
  rw [qHeavyBallSeq_one_eq_polyakHeavyBallSeq hH xStar fStar x₀ t,
    qWeightedSqError_one, qWeightedSqError_one] at hopt
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hopt

end PropertiesOneAndTwo

end Papers.arxiv_2210_06367
