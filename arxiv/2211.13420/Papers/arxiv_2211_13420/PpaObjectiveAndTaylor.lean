module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoshu Zeng, Roger Ghanem, "Projection
   pursuit adaptation on polynomial chaos expansions", arXiv:2211.13420,
   https://arxiv.org/abs/2211.13420, DOI: https://doi.org/10.1016/j.cma.2022.115845. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13420.PolynomialChaos
public import Papers.arxiv_2211_13420.ProjectionPursuitRegression

/-!
# Projection Pursuit Adaptation: Objectives and Multivariate Taylor Collapse

Formalization of the first half of Section 3.2 ("Integration of projection pursuit and basis
adaptation", lines 463–519) and Section 4.2.1 ("Multi-QoI capability", line 866) of Xiaoshu Zeng
and Roger Ghanem, *Projection pursuit adaptation on polynomial chaos expansions*
(`arXiv:2211.13420`, `PPA.tex`):

1. **Orthonormal projections, projected variables, and smooth multivariate PCE predictor**:
   row-orthonormality equivalences `C * Cᵀ = 1` vs. dot products and `Orthonormal` in
   `EuclideanSpace ℝ (Fin d)`, linear projections `ppaProj` and `ppaProjMatrix`, multivariate
   PCE evaluation `adaptedPceEval`, $C^{\infty}$ smoothness and explicit Fréchet derivatives of
   `normHermiteFun` and `adaptedPceEval`, full-model PPA objective `ppaLoss`, reduction to
   empirical PCE OLS regression `ppaPceOlsObjective_eq_pceOlsObjective`, and multi-QoI design
   matrix / Gram-inverse reuse `ppaMultiQoi_shared_design`.
2. **Stage-$r$ greedy row extension and multivariate Taylor collapse**: `appendRow`, stage loss
   `ppaStageLoss`, single-coordinate collapse `appendRow_mulVec_sub_eq_single`, chain rule
   `hasFDerivAt_ppaStagePred`, explicit stage-$r$ PCE derivative `hasFDerivAt_ppaStageAdaptedPce`,
   and Taylor remainder `isLittleO_sub_ppaLinearizedPred`.
3. **Univariate-PCE PPR specialization and strict separation from multivariate PPA**:
   univariate PCE ridge evaluation `pprUnivariatePceEval`, smoothness
   `contDiff_pprUnivariatePceEval`, exact reduction of the stage-wise PPR loss to 1D empirical
   PCE OLS regression `pprStageLoss_univariatePce_eq_pceOlsObjective` and its unique minimizer
   `isMinOn_pprStageLoss_univariatePce_iff_eq_pceOlsCoeffs`, embedding of every additive
   univariate degree-$p$ PPR predictor into multivariate degree-$p$ PPA
   `exists_adaptedPceEval_eq_pprEval_univariatePce`, and strict separation via the bivariate
   cross-term `not_exists_additive_eq_normHermiteFun_cross` and
   `exists_adaptedPceEval_not_pprEval_fin2`.

## Main declarations

* `Papers.«arxiv-2211.13420».ppaRowOrthonormal_iff`,
  `Papers.«arxiv-2211.13420».ppaRowOrthonormal_iff_orthonormal`,
  `Papers.«arxiv-2211.13420».ppaProj`, `Papers.«arxiv-2211.13420».ppaProjMatrix`,
  `Papers.«arxiv-2211.13420».ppaProjMatrix_row`, `Papers.«arxiv-2211.13420».adaptedPceEval`,
  `Papers.«arxiv-2211.13420».contDiff_normHermiteFun`,
  `Papers.«arxiv-2211.13420».contDiff_adaptedPceEval`,
  `Papers.«arxiv-2211.13420».differentiable_normHermiteFun`,
  `Papers.«arxiv-2211.13420».differentiable_adaptedPceEval`,
  `Papers.«arxiv-2211.13420».hasFDerivAt_normHermiteFun`,
  `Papers.«arxiv-2211.13420».hasFDerivAt_adaptedPceEval`, `Papers.«arxiv-2211.13420».ppaLoss`,
  `Papers.«arxiv-2211.13420».ppaPceOlsObjective`,
  `Papers.«arxiv-2211.13420».ppaPceOlsObjective_eq_pceOlsObjective`,
  `Papers.«arxiv-2211.13420».isMinOn_ppaPceOlsObjective_iff_eq_pceOlsCoeffs`,
  `Papers.«arxiv-2211.13420».ppaMultiQoi_shared_design`.
* `Papers.«arxiv-2211.13420».appendRow`, `Papers.«arxiv-2211.13420».appendRow_castSucc`,
  `Papers.«arxiv-2211.13420».appendRow_last`, `Papers.«arxiv-2211.13420».ppaStageLoss`,
  `Papers.«arxiv-2211.13420».appendRow_mulVec_sub_eq_single`,
  `Papers.«arxiv-2211.13420».ppaLastPartialDeriv`, `Papers.«arxiv-2211.13420».ppaLinearizedPred`,
  `Papers.«arxiv-2211.13420».hasFDerivAt_ppaStagePred`,
  `Papers.«arxiv-2211.13420».hasFDerivAt_ppaStageAdaptedPce`,
  `Papers.«arxiv-2211.13420».isLittleO_sub_ppaLinearizedPred`.
* `Papers.«arxiv-2211.13420».pprUnivariatePceEval`,
  `Papers.«arxiv-2211.13420».contDiff_pprUnivariatePceEval`,
  `Papers.«arxiv-2211.13420».pprStageLoss_univariatePce_eq_pceOlsObjective`,
  `Papers.«arxiv-2211.13420».isMinOn_pprStageLoss_univariatePce_iff_eq_pceOlsCoeffs`,
  `Papers.«arxiv-2211.13420».exists_adaptedPceEval_eq_pprEval_univariatePce`,
  `Papers.«arxiv-2211.13420».not_exists_additive_eq_normHermiteFun_cross`,
  `Papers.«arxiv-2211.13420».exists_adaptedPceEval_not_pprEval_fin2`.

## Source correspondence

From `PPA.tex`:

* Section 3.1, line 457: `pprUnivariatePceEval`, `contDiff_pprUnivariatePceEval`,
  `pprStageLoss_univariatePce_eq_pceOlsObjective`,
  `isMinOn_pprStageLoss_univariatePce_iff_eq_pceOlsCoeffs`.
* Section 1, line 193; Section 3.1, line 459; Section 3.2, line 466; Section 4.1, lines 645, 662;
  and Section 4.2, lines 827, 844: `exists_adaptedPceEval_eq_pprEval_univariatePce`,
  `not_exists_additive_eq_normHermiteFun_cross`, `exists_adaptedPceEval_not_pprEval_fin2`.
* Section 3.2, lines 466–480 and `\eqref{eq:opt_ppa}`: `ppaRowOrthonormal_iff`,
  `ppaRowOrthonormal_iff_orthonormal`, `ppaProj`, `ppaProjMatrix`, `adaptedPceEval`,
  `ppaLoss`, `ppaPceOlsObjective`, `ppaPceOlsObjective_eq_pceOlsObjective`,
  `isMinOn_ppaPceOlsObjective_iff_eq_pceOlsCoeffs`.
* Section 3.2, lines 481–519 and `\eqref{eq:opt_multid}`, `\eqref{eq:taylor_multid}`:
  `appendRow`, `ppaStageLoss`, `appendRow_mulVec_sub_eq_single`, `ppaLastPartialDeriv`,
  `ppaLinearizedPred`, `hasFDerivAt_ppaStagePred`, `hasFDerivAt_ppaStageAdaptedPce`,
  `isLittleO_sub_ppaLinearizedPred`.
* Section 4.2.1, line 866: `ppaMultiQoi_shared_design`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Asymptotics Topology
open ProbabilityTheory

namespace Papers.arxiv_2211_13420

/-! ### 1. Orthonormal Projections, Projected Variables, and Smooth Multivariate PCE Predictor -/

section OrthonormalProjections

/-- Row-orthonormality of $C \in \mathbb{R}^{r \times d}$ expressed via matrix multiplication
`C * Cᵀ = 1` is equivalent to pairwise dot-product orthonormality of its rows. -/
theorem ppaRowOrthonormal_iff {r d : ℕ} (C : Matrix (Fin r) (Fin d) ℝ) :
    C * Cᵀ = 1 ↔ ∀ j k : Fin r, C j ⬝ᵥ C k = if j = k then 1 else 0 := by
  constructor
  · intro h j k
    have hjk := congrFun (congrFun h j) k
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using hjk
  · intro h
    ext j k
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h j k

/-- Row-orthonormality `C * Cᵀ = 1` is equivalent to `Orthonormal ℝ` of the embedded rows
`fun j ↦ WithLp.toLp 2 (C j)` in `EuclideanSpace ℝ (Fin d)`. -/
theorem ppaRowOrthonormal_iff_orthonormal {r d : ℕ} (C : Matrix (Fin r) (Fin d) ℝ) :
    C * Cᵀ = 1 ↔ Orthonormal ℝ (fun j : Fin r ↦ WithLp.toLp 2 (C j)) := by
  rw [ppaRowOrthonormal_iff, orthonormal_iff_ite]
  refine forall₂_congr fun j k ↦ ?_
  have hinner : inner ℝ (WithLp.toLp 2 (C j)) (WithLp.toLp 2 (C k)) = C j ⬝ᵥ C k := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner]

/-- Projection map $\bm{x} \mapsto C \bm{x}$ from $\mathbb{R}^d$ to $\mathbb{R}^r$. -/
def ppaProj {r d : ℕ} (C : Matrix (Fin r) (Fin d) ℝ) (x : Fin d → ℝ) : Fin r → ℝ :=
  C *ᵥ x

lemma ppaProj_def {r d : ℕ} (C : Matrix (Fin r) (Fin d) ℝ) (x : Fin d → ℝ) :
    ppaProj C x = C *ᵥ x := rfl

@[simp, grind =]
lemma ppaProj_apply {r d : ℕ} (C : Matrix (Fin r) (Fin d) ℝ) (x : Fin d → ℝ) (j : Fin r) :
    ppaProj C x j = C j ⬝ᵥ x := rfl

/-- Sample-wise projected data matrix $Z = X C^{\mathsf{T}} \in \mathbb{R}^{N \times r}$ whose
$i$-th row is the projected vector $\bm{z}^i = C \bm{x}^i$. -/
def ppaProjMatrix {N r d : ℕ} (C : Matrix (Fin r) (Fin d) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) : Matrix (Fin N) (Fin r) ℝ :=
  X * Cᵀ

lemma ppaProjMatrix_def {N r d : ℕ} (C : Matrix (Fin r) (Fin d) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) :
    ppaProjMatrix C X = X * Cᵀ := rfl

/-- The $i$-th row of `ppaProjMatrix C X` equals `ppaProj C (X i)`. -/
theorem ppaProjMatrix_row {N r d : ℕ} (C : Matrix (Fin r) (Fin d) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) :
    ppaProjMatrix C X i = ppaProj C (X i) := by
  ext j
  simp [ppaProjMatrix_def, ppaProj_apply, Matrix.mul_apply, dotProduct, mul_comm]

@[simp, grind =]
lemma ppaProjMatrix_apply {N r d : ℕ} (C : Matrix (Fin r) (Fin d) ℝ)
    (X : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) (j : Fin r) :
    ppaProjMatrix C X i j = C j ⬝ᵥ X i := by
  simpa [ppaProj_apply] using congrFun (ppaProjMatrix_row C X i) j

end OrthonormalProjections

section SmoothMultivariatePCE

/-- Pointwise evaluation of an $r$-dimensional order-$p$ polynomial chaos expansion
$g_r(\bm{z}) = \sum_{\beta \in \mathcal{J}_{r,p}} c_{\beta}\,\psi_{\beta}(\bm{z})$. -/
def adaptedPceEval {r p : ℕ} (coeffs : pceIndexSet r p → ℝ) (z : Fin r → ℝ) : ℝ :=
  ∑ β : pceIndexSet r p, coeffs β * normHermiteFun β.1 z

lemma adaptedPceEval_def {r p : ℕ} (coeffs : pceIndexSet r p → ℝ) (z : Fin r → ℝ) :
    adaptedPceEval coeffs z =
      ∑ β : pceIndexSet r p, coeffs β * normHermiteFun β.1 z := rfl

@[simp, grind =]
lemma adaptedPceEval_apply {r p : ℕ} (coeffs : pceIndexSet r p → ℝ) (z : Fin r → ℝ) :
    adaptedPceEval coeffs z =
      ∑ β : pceIndexSet r p, coeffs β * normHermiteFun β.1 z := rfl

private lemma hasDerivAt_normHermite1D (k : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ Polynomial.aeval s (Polynomial.hermite k) / Real.sqrt (k.factorial : ℝ))
      (if k = 0 then 0 else
        Real.sqrt (k : ℝ) * (Polynomial.aeval t (Polynomial.hermite (k - 1)) /
          Real.sqrt ((k - 1).factorial : ℝ)))
      t := by
  let q : Polynomial ℝ := (Polynomial.hermite k).map (Int.castRingHom ℝ)
  have heq : (fun s : ℝ ↦ Polynomial.aeval s (Polynomial.hermite k)) = fun s ↦ q.eval s := by
    ext s
    simp [q, Polynomial.aeval_def, Polynomial.eval_map]
  have hd : HasDerivAt (fun s : ℝ ↦ Polynomial.aeval s (Polynomial.hermite k))
      (q.derivative.eval t) t := by
    rw [heq]
    exact q.hasDerivAt t
  have hdiv := hd.div_const (Real.sqrt (k.factorial : ℝ))
  rcases k with _ | m
  · have hzero : q.derivative = 0 := by
      simp [q, Polynomial.hermite_zero]
    simpa [hzero] using hdiv
  · have hderiv_eq : q.derivative.eval t =
        ((m : ℝ) + 1) * Polynomial.aeval t (Polynomial.hermite m) := by
      rw [Polynomial.derivative_map, Polynomial.derivative_hermite]
      simp [Polynomial.eval_map, Polynomial.aeval_def]
    have hfac : Real.sqrt (((m + 1).factorial : ℕ) : ℝ) =
        Real.sqrt ((m : ℝ) + 1) * Real.sqrt (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
      push_cast
      rfl
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hm1_ne : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hfac_ne : Real.sqrt (m.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr m.factorial_pos)).ne'
    have hrhs : q.derivative.eval t / Real.sqrt (((m + 1).factorial : ℕ) : ℝ) =
        Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (Polynomial.aeval t (Polynomial.hermite m) / Real.sqrt (m.factorial : ℝ)) := by
      rw [hderiv_eq, hfac]
      push_cast
      nth_rw 1 [← Real.mul_self_sqrt hm_nn]
      field_simp [hm1_ne, hfac_ne]
    simpa [Nat.succ_ne_zero, hrhs] using hdiv

private lemma hasFDerivAt_prod_hermite {r : ℕ} (β : Fin r → ℕ) (z : Fin r → ℝ)
    (s : Finset (Fin r)) :
    HasFDerivAt
      (fun w : Fin r → ℝ ↦ ∏ i ∈ s,
        Polynomial.aeval (w i) (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ))
      (∑ i ∈ s,
        ((∏ j ∈ s.erase i,
          Polynomial.aeval (z j) (Polynomial.hermite (β j)) / Real.sqrt ((β j).factorial : ℝ)) *
          (if β i = 0 then 0 else
            Real.sqrt (β i : ℝ) * (Polynomial.aeval (z i) (Polynomial.hermite (β i - 1)) /
              Real.sqrt ((β i - 1).factorial : ℝ)))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i)
      z := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using hasFDerivAt_const (1 : ℝ) z
  | @insert a s has ih =>
    have hga0 := (hasDerivAt_normHermite1D (β a) (z a)).comp_hasFDerivAt z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) a).hasFDerivAt
    have hga : HasFDerivAt
        (fun w : Fin r → ℝ ↦
          Polynomial.aeval (w a) (Polynomial.hermite (β a)) / Real.sqrt ((β a).factorial : ℝ))
        ((if β a = 0 then 0 else
            Real.sqrt (β a : ℝ) * (Polynomial.aeval (z a) (Polynomial.hermite (β a - 1)) /
              Real.sqrt ((β a - 1).factorial : ℝ))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) a)
        z := hga0
    have hmul := hga.mul ih
    have hfun : (fun w : Fin r → ℝ ↦ ∏ i ∈ insert a s,
        Polynomial.aeval (w i) (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ)) =
        fun w ↦ (Polynomial.aeval (w a) (Polynomial.hermite (β a)) /
          Real.sqrt ((β a).factorial : ℝ)) *
          ∏ i ∈ s, Polynomial.aeval (w i) (Polynomial.hermite (β i)) /
            Real.sqrt ((β i).factorial : ℝ) := by
      ext w
      exact Finset.prod_insert has
    rw [hfun]
    refine hmul.congr_fderiv ?_
    rw [Finset.sum_insert has, Finset.erase_insert has, Finset.smul_sum]
    simp only [smul_smul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := by rintro rfl; exact has hi
    rw [Finset.erase_insert_of_ne hne,
      Finset.prod_insert (fun hmem ↦ has (Finset.erase_subset _ _ hmem))]
    congr 1
    ring

private lemma contDiff_finset_prod {r : ℕ} {n : WithTop ℕ∞}
    (f : Fin r → (Fin r → ℝ) → ℝ) (hf : ∀ i, ContDiff ℝ n (f i)) (s : Finset (Fin r)) :
    ContDiff ℝ n (fun z : Fin r → ℝ ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using contDiff_const
  | @insert a s has ih =>
    simpa [Finset.prod_insert has] using (hf a).mul ih

/-- Smoothness ($C^\infty$, and in fact analytic) of every normalized multivariate Hermite
function `normHermiteFun β`. -/
theorem contDiff_normHermiteFun {r : ℕ} (β : Fin r → ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (normHermiteFun β) := by
  rw [normHermiteFun_def]
  refine contDiff_finset_prod _ (fun i ↦ ?_) Finset.univ
  let q : Polynomial ℝ := (Polynomial.hermite (β i)).map (Int.castRingHom ℝ)
  have heq : (fun z : Fin r → ℝ ↦
      Polynomial.aeval (z i) (Polynomial.hermite (β i)) / Real.sqrt ((β i).factorial : ℝ)) =
      fun z ↦ (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * (z i) ^ k) /
        Real.sqrt ((β i).factorial : ℝ) := by
    ext z
    congr 1
    rw [← Polynomial.eval_eq_sum_range]
    simp [q, Polynomial.aeval_def, Polynomial.eval_map]
  rw [heq]
  exact (ContDiff.sum fun k _ ↦ contDiff_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).contDiff.pow k)).div_const _

/-- Smoothness of every truncated multivariate PCE `adaptedPceEval coeffs`. -/
theorem contDiff_adaptedPceEval {r p : ℕ} (coeffs : pceIndexSet r p → ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (adaptedPceEval coeffs) := by
  rw [funext (adaptedPceEval_def coeffs)]
  exact ContDiff.sum fun β _ ↦ contDiff_const.mul (contDiff_normHermiteFun β.1)

/-- Explicit Fréchet derivative of `normHermiteFun β` at `z : Fin r → ℝ`, expressed in terms
of the lower-order normalized Hermite functions `normHermiteFun (Function.update β i (β i - 1))`.
-/
theorem hasFDerivAt_normHermiteFun {r : ℕ} (β : Fin r → ℕ) (z : Fin r → ℝ) :
    HasFDerivAt (normHermiteFun β)
      (∑ i : Fin r,
        (if β i = 0 then (0 : ℝ) else
          Real.sqrt (β i : ℝ) * normHermiteFun (Function.update β i (β i - 1)) z) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i)
      z := by
  have hprod := hasFDerivAt_prod_hermite β z Finset.univ
  refine hprod.congr_fderiv ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  by_cases h0 : β i = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [normHermiteFun_apply]
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin r))
      (fun j ↦ Polynomial.aeval (z j) (Polynomial.hermite (Function.update β i (β i - 1) j)) /
        Real.sqrt ((Function.update β i (β i - 1) j).factorial : ℝ))
      (Finset.mem_univ i)
    rw [← hsplit]
    have herase : ∏ j ∈ Finset.univ.erase i,
        Polynomial.aeval (z j) (Polynomial.hermite (Function.update β i (β i - 1) j)) /
          Real.sqrt ((Function.update β i (β i - 1) j).factorial : ℝ) =
        ∏ j ∈ Finset.univ.erase i,
          Polynomial.aeval (z j) (Polynomial.hermite (β j)) / Real.sqrt ((β j).factorial : ℝ) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase, Function.update_self]
    ring

/-- Differentiability of `normHermiteFun β` everywhere on `Fin r → ℝ`. -/
theorem differentiable_normHermiteFun {r : ℕ} (β : Fin r → ℕ) :
    Differentiable ℝ (normHermiteFun β) :=
  fun z ↦ (hasFDerivAt_normHermiteFun β z).differentiableAt

/-- Explicit Fréchet derivative of `adaptedPceEval coeffs` at `z : Fin r → ℝ`. -/
theorem hasFDerivAt_adaptedPceEval {r p : ℕ} (coeffs : pceIndexSet r p → ℝ) (z : Fin r → ℝ) :
    HasFDerivAt (adaptedPceEval coeffs)
      (∑ β : pceIndexSet r p, coeffs β •
        (∑ i : Fin r,
          (if β.1 i = 0 then (0 : ℝ) else
            Real.sqrt (β.1 i : ℝ) * normHermiteFun (Function.update β.1 i (β.1 i - 1)) z) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i))
      z := by
  have hfun : adaptedPceEval coeffs =
      ∑ β : pceIndexSet r p, fun w ↦ coeffs β * normHermiteFun β.1 w := by
    ext w
    simp [adaptedPceEval_apply]
  rw [hfun]
  exact HasFDerivAt.sum fun β _ ↦ (hasFDerivAt_normHermiteFun β.1 z).const_mul (coeffs β)

/-- Differentiability of `adaptedPceEval coeffs` everywhere on `Fin r → ℝ`. -/
theorem differentiable_adaptedPceEval {r p : ℕ} (coeffs : pceIndexSet r p → ℝ) :
    Differentiable ℝ (adaptedPceEval coeffs) :=
  fun z ↦ (hasFDerivAt_adaptedPceEval coeffs z).differentiableAt

end SmoothMultivariatePCE

section FullPpaObjective

/-- Full-model PPA empirical sum-of-squared-errors objective
$\sum_{i=0}^{N-1} (y^i - g_r(C \bm{x}^i))^2$. -/
def ppaLoss {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin r → ℝ) → ℝ) (C : Matrix (Fin r) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin N, (y i - g (C *ᵥ X i)) ^ 2

lemma ppaLoss_def {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin r → ℝ) → ℝ) (C : Matrix (Fin r) (Fin d) ℝ) :
    ppaLoss X y g C = ∑ i : Fin N, (y i - g (C *ᵥ X i)) ^ 2 := rfl

@[simp, grind =]
lemma ppaLoss_apply {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin r → ℝ) → ℝ) (C : Matrix (Fin r) (Fin d) ℝ) :
    ppaLoss X y g C = ∑ i : Fin N, (y i - g (C *ᵥ X i)) ^ 2 := rfl

lemma ppaLoss_nonneg {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin r → ℝ) → ℝ) (C : Matrix (Fin r) (Fin d) ℝ) :
    0 ≤ ppaLoss X y g C :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Fixed-direction PCE fitting objective $\sum_{i=0}^{N-1} (y^i - g_r(C \bm{x}^i))^2$ for
multivariate PCE coefficients `coeffs : pceIndexSet r p → ℝ`. -/
def ppaPceOlsObjective {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) (p : ℕ) (coeffs : pceIndexSet r p → ℝ) : ℝ :=
  ppaLoss X y (adaptedPceEval coeffs) C

lemma ppaPceOlsObjective_def {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) (p : ℕ) (coeffs : pceIndexSet r p → ℝ) :
    ppaPceOlsObjective X y C p coeffs = ppaLoss X y (adaptedPceEval coeffs) C := rfl

@[simp, grind =]
lemma ppaPceOlsObjective_apply {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (C : Matrix (Fin r) (Fin d) ℝ) (p : ℕ) (coeffs : pceIndexSet r p → ℝ) :
    ppaPceOlsObjective X y C p coeffs =
      ∑ i : Fin N, (y i - adaptedPceEval coeffs (C *ᵥ X i)) ^ 2 := rfl

/-- Exact identification of `ppaPceOlsObjective` with empirical PCE OLS regression
`pceOlsObjective` on the projected sample variables `fun i ↦ C *ᵥ X i`. -/
theorem ppaPceOlsObjective_eq_pceOlsObjective {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (y : Fin N → ℝ) (C : Matrix (Fin r) (Fin d) ℝ) (p : ℕ)
    (coeffs : pceIndexSet r p → ℝ) :
    ppaPceOlsObjective X y C p coeffs =
      pceOlsObjective (fun i ↦ ppaProj C (X i)) y p coeffs := by
  rw [ppaPceOlsObjective_apply, pceOlsObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adaptedPceEval_apply, ppaProj_def]

/-- Under full column rank of the projected PCE design matrix
`pceDesignMatrix (fun i ↦ C *ᵥ X i) p`, `pceOlsCoeffs (fun i ↦ C *ᵥ X i) y p` is the unique
global minimizer of `ppaPceOlsObjective X y C p`. -/
theorem isMinOn_ppaPceOlsObjective_iff_eq_pceOlsCoeffs {N r d : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (C : Matrix (Fin r) (Fin d) ℝ) (p : ℕ)
    (hfull : IsUnit (gramMatrix (pceDesignMatrix (fun i ↦ C *ᵥ X i) p)).det)
    (coeffs : pceIndexSet r p → ℝ) :
    IsMinOn (ppaPceOlsObjective X y C p) Set.univ coeffs ↔
      coeffs = pceOlsCoeffs (fun i ↦ C *ᵥ X i) y p := by
  have hobj : ppaPceOlsObjective X y C p = pceOlsObjective (fun i ↦ C *ᵥ X i) y p := by
    ext c'
    exact ppaPceOlsObjective_eq_pceOlsObjective X y C p c'
  rw [hobj]
  exact isMinOn_pceOlsObjective_iff_eq_pceOlsCoeffs (fun i ↦ C *ᵥ X i) y p hfull coeffs

/-- Multi-QoI data reuse: for a fixed input sample matrix `X`, projection matrix `C`, and PCE
order `p` whose projected PCE design matrix $\Psi = \mathrm{pceDesignMatrix}(C X, p)$ has
invertible Gram matrix $\Psi^{\mathsf{T}} \Psi$, every QoI `q : Fin m` in `y : Fin m → Fin N → ℝ`
shares the same design matrix $\Psi$ and Gram inverse $(\Psi^{\mathsf{T}} \Psi)^{-1}$, and admits
the unique global minimizer `pceOlsCoeffs (fun i ↦ C *ᵥ X i) (y q) p` for
`ppaPceOlsObjective X (y q) C p`. -/
theorem ppaMultiQoi_shared_design {N r d m : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (y : Fin m → Fin N → ℝ) (C : Matrix (Fin r) (Fin d) ℝ) (p : ℕ)
    (hfull : IsUnit (gramMatrix (pceDesignMatrix (fun i ↦ C *ᵥ X i) p)).det) :
    let Ψ := pceDesignMatrix (fun i ↦ C *ᵥ X i) p
    let Ginv := (gramMatrix Ψ)⁻¹
    ∀ q : Fin m,
      pceOlsCoeffs (fun i ↦ C *ᵥ X i) (y q) p = Ginv *ᵥ (Ψᵀ *ᵥ y q) ∧
        (∀ coeffs : pceIndexSet r p → ℝ,
          IsMinOn (ppaPceOlsObjective X (y q) C p) Set.univ coeffs ↔
            coeffs = pceOlsCoeffs (fun i ↦ C *ᵥ X i) (y q) p) := by
  intro Ψ Ginv q
  refine ⟨rfl, fun coeffs ↦ isMinOn_ppaPceOlsObjective_iff_eq_pceOlsCoeffs X (y q) C p hfull coeffs⟩

end FullPpaObjective

/-! ### 2. Stage-r Greedy Row Extension and Multivariate Taylor Collapse -/

section StageExtensionAndTaylor

/-- Append a new projection row `c_new : Fin d → ℝ` to an existing `r × d` projection matrix
`C_prev`, forming an `(r + 1) × d` matrix. -/
def appendRow {r d : ℕ} (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_new : Fin d → ℝ) :
    Matrix (Fin (r + 1)) (Fin d) ℝ :=
  Matrix.of (Fin.snoc (α := fun _ ↦ Fin d → ℝ) (fun j ↦ C_prev j) c_new)

lemma appendRow_def {r d : ℕ} (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_new : Fin d → ℝ) :
    appendRow C_prev c_new =
      Matrix.of (Fin.snoc (α := fun _ ↦ Fin d → ℝ) (fun j ↦ C_prev j) c_new) := rfl

@[grind =]
lemma appendRow_apply {r d : ℕ} (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_new : Fin d → ℝ)
    (j : Fin (r + 1)) (k : Fin d) :
    appendRow C_prev c_new j k =
      Fin.snoc (α := fun _ ↦ Fin d → ℝ) (fun j ↦ C_prev j) c_new j k := rfl

/-- The first `r` rows of `appendRow C_prev c_new` coincide with `C_prev`. -/
@[simp]
theorem appendRow_castSucc {r d : ℕ} (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_new : Fin d → ℝ)
    (j : Fin r) :
    appendRow C_prev c_new j.castSucc = C_prev j := by
  ext k
  rw [appendRow_apply, Fin.snoc_castSucc]

/-- The final row of `appendRow C_prev c_new` is `c_new`. -/
@[simp]
theorem appendRow_last {r d : ℕ} (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_new : Fin d → ℝ) :
    appendRow C_prev c_new (Fin.last r) = c_new := by
  ext k
  rw [appendRow_apply, Fin.snoc_last]

/-- Stage-`r` PPA direction-optimization objective with fixed `g` and `C_prev`, varying only the
newly appended row `c_new`. -/
def ppaStageLoss {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_new : Fin d → ℝ) : ℝ :=
  ppaLoss X y g (appendRow C_prev c_new)

lemma ppaStageLoss_def {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_new : Fin d → ℝ) :
    ppaStageLoss X y g C_prev c_new = ppaLoss X y g (appendRow C_prev c_new) := rfl

@[simp, grind =]
lemma ppaStageLoss_apply {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_new : Fin d → ℝ) :
    ppaStageLoss X y g C_prev c_new =
      ∑ i : Fin N, (y i - g (appendRow C_prev c_new *ᵥ X i)) ^ 2 := rfl

lemma ppaStageLoss_nonneg {N r d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_new : Fin d → ℝ) :
    0 ≤ ppaStageLoss X y g C_prev c_new :=
  ppaLoss_nonneg X y g (appendRow C_prev c_new)

/-- Varying only the last row collapses `(appendRow C_prev c *ᵥ x) - (appendRow C_prev c_old *ᵥ x)`
to a single nonzero entry `((c - c_old) ⬝ᵥ x)` in the final coordinate `Fin.last r`. -/
theorem appendRow_mulVec_sub_eq_single {r d : ℕ} (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c c_old x : Fin d → ℝ) :
    appendRow C_prev c *ᵥ x - appendRow C_prev c_old *ᵥ x =
      Pi.single (Fin.last r) ((c - c_old) ⬝ᵥ x) := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [Matrix.mulVec, sub_dotProduct]
  · simp [Matrix.mulVec, (Fin.castSucc_lt_last k).ne]

/-- Partial derivative along the newly appended coordinate `Fin.last r` extracted from the
Fréchet derivative `g' : (Fin (r + 1) → ℝ) →L[ℝ] ℝ`. -/
def ppaLastPartialDeriv {r : ℕ} (g' : (Fin (r + 1) → ℝ) →L[ℝ] ℝ) : ℝ :=
  g' (Pi.single (Fin.last r) 1)

lemma ppaLastPartialDeriv_def {r : ℕ} (g' : (Fin (r + 1) → ℝ) →L[ℝ] ℝ) :
    ppaLastPartialDeriv g' = g' (Pi.single (Fin.last r) 1) := rfl

@[simp, grind =]
lemma ppaLastPartialDeriv_apply {r : ℕ} (g' : (Fin (r + 1) → ℝ) →L[ℝ] ℝ) :
    ppaLastPartialDeriv g' = g' (Pi.single (Fin.last r) 1) := rfl

/-- First-order multivariate Taylor predictor around `c_old`, collapsed to the scalar partial
derivative `ppaLastPartialDeriv g'` along `(c - c_old) ⬝ᵥ x`. -/
def ppaLinearizedPred {r d : ℕ} (g : (Fin (r + 1) → ℝ) → ℝ)
    (g' : (Fin (r + 1) → ℝ) →L[ℝ] ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_old x c : Fin d → ℝ) : ℝ :=
  g (appendRow C_prev c_old *ᵥ x) + ppaLastPartialDeriv g' * ((c - c_old) ⬝ᵥ x)

lemma ppaLinearizedPred_def {r d : ℕ} (g : (Fin (r + 1) → ℝ) → ℝ)
    (g' : (Fin (r + 1) → ℝ) →L[ℝ] ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_old x c : Fin d → ℝ) :
    ppaLinearizedPred g g' C_prev c_old x c =
      g (appendRow C_prev c_old *ᵥ x) + ppaLastPartialDeriv g' * ((c - c_old) ⬝ᵥ x) := rfl

@[simp, grind =]
lemma ppaLinearizedPred_apply {r d : ℕ} (g : (Fin (r + 1) → ℝ) → ℝ)
    (g' : (Fin (r + 1) → ℝ) →L[ℝ] ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_old x c : Fin d → ℝ) :
    ppaLinearizedPred g g' C_prev c_old x c =
      g (appendRow C_prev c_old *ᵥ x) + ppaLastPartialDeriv g' * ((c - c_old) ⬝ᵥ x) := rfl

lemma ppaLinearizedPred_self {r d : ℕ} (g : (Fin (r + 1) → ℝ) → ℝ)
    (g' : (Fin (r + 1) → ℝ) →L[ℝ] ℝ) (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_old x : Fin d → ℝ) :
    ppaLinearizedPred g g' C_prev c_old x c_old = g (appendRow C_prev c_old *ᵥ x) := by
  simp

private lemma hasFDerivAt_appendRow_mulVec {r d : ℕ} (C_prev : Matrix (Fin r) (Fin d) ℝ)
    (c_old x : Fin d → ℝ) :
    HasFDerivAt (fun c ↦ appendRow C_prev c *ᵥ x)
      ((dotProductCLM x).smulRight (Pi.single (Fin.last r) (1 : ℝ))) c_old := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin (r + 1) → ℝ) :=
    (dotProductCLM x).smulRight (Pi.single (Fin.last r) (1 : ℝ))
  have hfun : (fun c ↦ appendRow C_prev c *ᵥ x) =
      fun c ↦ (appendRow C_prev c_old *ᵥ x - L c_old) + L c := by
    ext c j
    have hsub := congrFun (appendRow_mulVec_sub_eq_single C_prev c c_old x) j
    have hL : ∀ δ, L δ = Pi.single (Fin.last r) (δ ⬝ᵥ x) := fun δ ↦ by
      ext k
      by_cases hk : k = Fin.last r
      · subst hk; simp [L]
      · simp [L, hk]
    rw [Pi.add_apply, Pi.sub_apply, hL c_old, hL c]
    have hsingle : (Pi.single (Fin.last r) ((c - c_old) ⬝ᵥ x) : Fin (r + 1) → ℝ) j =
        (Pi.single (Fin.last r) (c ⬝ᵥ x) : Fin (r + 1) → ℝ) j -
          (Pi.single (Fin.last r) (c_old ⬝ᵥ x) : Fin (r + 1) → ℝ) j := by
      simp [Pi.single_apply, sub_dotProduct]
      split_ifs <;> ring
    rw [Pi.sub_apply] at hsub
    linarith [hsub, hsingle]
  rw [hfun]
  exact L.hasFDerivAt.const_add _

/-- Chain-rule collapse for multivariate predictors along `appendRow C_prev c *ᵥ x`: if `g` has
Fréchet derivative `g'` at `appendRow C_prev c_old *ᵥ x`, then `c ↦ g (appendRow C_prev c *ᵥ x)`
has Fréchet derivative `ppaLastPartialDeriv g' • dotProductCLM x` at `c_old`. -/
theorem hasFDerivAt_ppaStagePred {r d : ℕ} {g : (Fin (r + 1) → ℝ) → ℝ}
    {g' : (Fin (r + 1) → ℝ) →L[ℝ] ℝ} {C_prev : Matrix (Fin r) (Fin d) ℝ}
    {c_old x : Fin d → ℝ}
    (hg : HasFDerivAt g g' (appendRow C_prev c_old *ᵥ x)) :
    HasFDerivAt (fun c ↦ g (appendRow C_prev c *ᵥ x))
      (ppaLastPartialDeriv g' • dotProductCLM x) c_old := by
  have hcomp := hg.comp c_old (hasFDerivAt_appendRow_mulVec C_prev c_old x)
  refine hcomp.congr_fderiv ?_
  ext δ
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ppaLastPartialDeriv_apply, dotProductCLM_apply, map_smul, smul_eq_mul, mul_comm]

/-- Explicit stage-`r` directional Fréchet derivative of the multivariate PCE surrogate
`c ↦ adaptedPceEval coeffs (appendRow C_prev c *ᵥ x)` at `c_old`, combining
`hasFDerivAt_adaptedPceEval` and `hasFDerivAt_ppaStagePred`. -/
theorem hasFDerivAt_ppaStageAdaptedPce {r d p : ℕ} (coeffs : pceIndexSet (r + 1) p → ℝ)
    (C_prev : Matrix (Fin r) (Fin d) ℝ) (c_old x : Fin d → ℝ) :
    let z_old := appendRow C_prev c_old *ᵥ x
    let dz := ∑ β : pceIndexSet (r + 1) p, coeffs β *
      (if β.1 (Fin.last r) = 0 then (0 : ℝ) else
        Real.sqrt (β.1 (Fin.last r) : ℝ) *
          normHermiteFun (Function.update β.1 (Fin.last r) (β.1 (Fin.last r) - 1)) z_old)
    HasFDerivAt (fun c ↦ adaptedPceEval coeffs (appendRow C_prev c *ᵥ x))
      (dz • dotProductCLM x) c_old := by
  intro z_old dz
  have hstage := hasFDerivAt_ppaStagePred (hasFDerivAt_adaptedPceEval coeffs z_old)
  refine hstage.congr_fderiv ?_
  congr 1
  simp only [ppaLastPartialDeriv_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, dz]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_eq_single (Fin.last r)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- First-order multivariate Taylor remainder estimate: whenever
`HasFDerivAt g g' (appendRow C_prev c_old *ᵥ x)`, the difference
`g (appendRow C_prev c *ᵥ x) - ppaLinearizedPred g g' C_prev c_old x c` is `o(c - c_old)` as
`c → c_old`. -/
theorem isLittleO_sub_ppaLinearizedPred {r d : ℕ} {g : (Fin (r + 1) → ℝ) → ℝ}
    {g' : (Fin (r + 1) → ℝ) →L[ℝ] ℝ} {C_prev : Matrix (Fin r) (Fin d) ℝ}
    {c_old x : Fin d → ℝ}
    (hg : HasFDerivAt g g' (appendRow C_prev c_old *ᵥ x)) :
    (fun c ↦ g (appendRow C_prev c *ᵥ x) - ppaLinearizedPred g g' C_prev c_old x c) =o[𝓝 c_old]
      (fun c ↦ c - c_old) := by
  have hdiff := (hasFDerivAt_ppaStagePred hg).isLittleO
  refine hdiff.congr' ?_ (.of_forall fun _ ↦ rfl)
  filter_upwards with c
  simp only [ppaLinearizedPred_apply, smul_apply, smul_eq_mul, dotProductCLM_apply]
  ring

end StageExtensionAndTaylor

/-! ### 3. Univariate-PCE PPR Specialization and Strict Separation from Multivariate PPA -/

section UnivariatePcePprAndSeparation

/-- Univariate order-$p$ polynomial chaos ridge function
$f_j(z) = \sum_{\alpha \in \mathcal{J}_{1,p}} c_{\alpha}\,\psi_{\alpha}(z)$ obtained by
specializing `adaptedPceEval` to dimension `1`. -/
def pprUnivariatePceEval {p : ℕ} (c : pceIndexSet 1 p → ℝ) (z : ℝ) : ℝ :=
  adaptedPceEval c (fun _ ↦ z)

lemma pprUnivariatePceEval_def {p : ℕ} (c : pceIndexSet 1 p → ℝ) (z : ℝ) :
    pprUnivariatePceEval c z = adaptedPceEval c (fun _ ↦ z) := rfl

@[simp, grind =]
lemma pprUnivariatePceEval_apply {p : ℕ} (c : pceIndexSet 1 p → ℝ) (z : ℝ) :
    pprUnivariatePceEval c z =
      ∑ β : pceIndexSet 1 p, c β * normHermiteFun β.1 (fun _ ↦ z) := rfl

/-- Smoothness ($C^\infty$, and in fact analytic) of every univariate PCE ridge function
`pprUnivariatePceEval c`. -/
theorem contDiff_pprUnivariatePceEval {p : ℕ} (c : pceIndexSet 1 p → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (pprUnivariatePceEval c) := by
  have hpi : ContDiff ℝ n (fun z : ℝ ↦ (fun _ : Fin 1 ↦ z)) :=
    contDiff_pi.mpr fun _ ↦ contDiff_id
  exact (contDiff_adaptedPceEval c).comp hpi

/-- Exact identification of the single-stage PPR objective for a univariate order-$p$ PCE ridge
function with empirical 1D PCE OLS regression on the projected scalar samples
`fun i (_ : Fin 1) ↦ cj ⬝ᵥ X i`. -/
theorem pprStageLoss_univariatePce_eq_pceOlsObjective {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (ν : Fin N → ℝ) (cj : Fin d → ℝ) (p : ℕ) (c : pceIndexSet 1 p → ℝ) :
    pprStageLoss X ν (pprUnivariatePceEval c) cj =
      pceOlsObjective (fun i (_ : Fin 1) ↦ cj ⬝ᵥ X i) ν p c := by
  rw [pprStageLoss_apply, pceOlsObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pprUnivariatePceEval_apply]

/-- Under full column rank of the 1D projected PCE design matrix, `pceOlsCoeffs` is the unique
global minimizer of the stage-wise PPR loss over univariate order-$p$ PCE ridge functions. -/
theorem isMinOn_pprStageLoss_univariatePce_iff_eq_pceOlsCoeffs {N d : ℕ}
    (X : Matrix (Fin N) (Fin d) ℝ) (ν : Fin N → ℝ) (cj : Fin d → ℝ) (p : ℕ)
    (hfull : IsUnit (gramMatrix (pceDesignMatrix (fun i (_ : Fin 1) ↦ cj ⬝ᵥ X i) p)).det)
    (c : pceIndexSet 1 p → ℝ) :
    IsMinOn (fun coeffs ↦ pprStageLoss X ν (pprUnivariatePceEval coeffs) cj) Set.univ c ↔
      c = pceOlsCoeffs (fun i (_ : Fin 1) ↦ cj ⬝ᵥ X i) ν p := by
  have hobj : (fun coeffs ↦ pprStageLoss X ν (pprUnivariatePceEval coeffs) cj) =
      pceOlsObjective (fun i (_ : Fin 1) ↦ cj ⬝ᵥ X i) ν p := by
    ext coeffs
    exact pprStageLoss_univariatePce_eq_pceOlsObjective X ν cj p coeffs
  rw [hobj]
  exact isMinOn_pceOlsObjective_iff_eq_pceOlsCoeffs
    (fun i (_ : Fin 1) ↦ cj ⬝ᵥ X i) ν p hfull c

private lemma normHermiteFun_single_eq_fin1 {r : ℕ} (j : Fin r) (α : Fin 1 → ℕ)
    (z : Fin r → ℝ) :
    normHermiteFun (Pi.single j (α 0)) z = normHermiteFun α (fun _ ↦ z j) := by
  rw [normHermiteFun_apply, normHermiteFun_apply, Fin.prod_univ_one]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Embedding of additive univariate degree-$p$ PPR into multivariate degree-$p$ PPA: for any
projection matrix `C : Matrix (Fin r) (Fin d) ℝ` and any family `c` of `r` univariate order-$p$
PCE coefficient vectors, there exists a multivariate order-$p$ PCE coefficient vector `coeffs`
whose evaluation along `C *ᵥ x` reproduces the additive PPR predictor pointwise. -/
theorem exists_adaptedPceEval_eq_pprEval_univariatePce {r d p : ℕ}
    (C : Matrix (Fin r) (Fin d) ℝ) (c : Fin r → pceIndexSet 1 p → ℝ) :
    ∃ coeffs : pceIndexSet r p → ℝ, ∀ x : Fin d → ℝ,
      adaptedPceEval coeffs (C *ᵥ x) =
        pprEval (fun j ↦ pprUnivariatePceEval (c j)) (fun j ↦ C j) x := by
  classical
  let embed : Fin r → pceIndexSet 1 p → pceIndexSet r p := fun j α ↦
    ⟨Pi.single j (α.1 0), by
      have hα := mem_pceIndexSet_iff.mp α.2
      rw [mem_pceIndexSet_iff, ProbabilityTheory.multiIndexDeg_apply]
      rw [ProbabilityTheory.multiIndexDeg_apply, Fin.sum_univ_one] at hα
      simpa [Finset.sum_pi_single'] using hα⟩
  refine ⟨fun β ↦ ∑ j : Fin r, ∑ α : pceIndexSet 1 p, if embed j α = β then c j α else 0, ?_⟩
  intro x
  rw [adaptedPceEval_apply, pprEval_apply]
  calc
    ∑ β : pceIndexSet r p,
        (∑ j : Fin r, ∑ α : pceIndexSet 1 p, if embed j α = β then c j α else 0) *
          normHermiteFun β.1 (C *ᵥ x)
      = ∑ β : pceIndexSet r p, ∑ j : Fin r, ∑ α : pceIndexSet 1 p,
          (if embed j α = β then c j α * normHermiteFun β.1 (C *ᵥ x) else 0) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ j : Fin r, ∑ α : pceIndexSet 1 p, ∑ β : pceIndexSet r p,
          (if embed j α = β then c j α * normHermiteFun β.1 (C *ᵥ x) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
    _ = ∑ j : Fin r, ∑ α : pceIndexSet 1 p,
          c j α * normHermiteFun (embed j α).1 (C *ᵥ x) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          simp
    _ = ∑ j : Fin r, pprUnivariatePceEval (c j) (C j ⬝ᵥ x) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pprUnivariatePceEval_apply]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have hnorm := normHermiteFun_single_eq_fin1 j α.1 (C *ᵥ x)
          simpa [embed, Matrix.mulVec] using congrArg (c j α * ·) hnorm

/-- Strict separation between additive univariate ridge sums and bivariate Hermite cross-terms:
the normalized cross-term $\psi_{(1,1)}(z_0, z_1) = z_0 z_1$ cannot be written as an additive
sum $f_0(z_0) + f_1(z_1)$ of any two univariate functions $f_0, f_1 : \mathbb{R} \to \mathbb{R}$. -/
theorem not_exists_additive_eq_normHermiteFun_cross :
    ¬ ∃ f₀ f₁ : ℝ → ℝ, ∀ z : Fin 2 → ℝ,
      normHermiteFun ![1, 1] z = f₀ (z 0) + f₁ (z 1) := by
  rintro ⟨f₀, f₁, hf⟩
  have hcross : ∀ z : Fin 2 → ℝ, normHermiteFun ![1, 1] z = z 0 * z 1 := by
    intro z
    rw [normHermiteFun_apply, Fin.prod_univ_two]
    simp
  have h00 := hf ![0, 0]
  have h10 := hf ![1, 0]
  have h01 := hf ![0, 1]
  have h11 := hf ![1, 1]
  rw [hcross] at h00 h10 h01 h11
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10 h01 h11
  linarith

/-- Strict expressiveness separation between multivariate degree-`2` PPA and additive univariate
PPR on `Fin 2 → ℝ`: there exists a bivariate degree-`2` PCE coefficient vector whose evaluation
`adaptedPceEval coeffs` cannot be represented as `f₀ (z 0) + f₁ (z 1)` for any univariate
functions `f₀, f₁ : ℝ → ℝ`. -/
theorem exists_adaptedPceEval_not_pprEval_fin2 :
    ∃ coeffs : pceIndexSet 2 2 → ℝ, ¬ ∃ f₀ f₁ : ℝ → ℝ, ∀ z : Fin 2 → ℝ,
      adaptedPceEval coeffs z = f₀ (z 0) + f₁ (z 1) := by
  classical
  let βCross : pceIndexSet 2 2 := ⟨![1, 1], by
    rw [mem_pceIndexSet_iff, ProbabilityTheory.multiIndexDeg_apply, Fin.sum_univ_two]
    norm_num⟩
  refine ⟨fun β ↦ if β = βCross then 1 else 0, ?_⟩
  rintro ⟨f₀, f₁, hf⟩
  apply not_exists_additive_eq_normHermiteFun_cross
  refine ⟨f₀, f₁, fun z ↦ ?_⟩
  have hval : adaptedPceEval (fun β : pceIndexSet 2 2 ↦ if β = βCross then 1 else 0) z =
      normHermiteFun ![1, 1] z := by
    rw [adaptedPceEval_apply, Finset.sum_eq_single βCross]
    · simp [βCross]
    · intro β _ hne
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ βCross)).elim
  rw [← hval]
  exact hf z

end UnivariatePcePprAndSeparation

end Papers.arxiv_2211_13420

end
