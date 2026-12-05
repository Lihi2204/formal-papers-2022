module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Cabrelli, Ursula Molter, Daniel
   Suárez, "Frames of iterations and vector-valued model spaces", arXiv:2203.01301,
   https://arxiv.org/abs/2203.01301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.EssSup
public import Papers.arxiv_2203_01301.BilateralOrbits
public import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt

/-!
# Section 3 (Part 2): Bilateral Orbit Frame Characterizations and the Bilateral Frame Number

This module formalizes the second part of Section 3 of *Frames of iterations and vector-valued
model spaces* by Carlos Cabrelli, Ursula Molter, and Daniel Suárez (`arXiv:2203.01301v1`):

1. **Proposition 3.4 (`bimanyy`)**: lower-bound characterization of $M_{F F^*}$ on a doubly
   invariant subspace $\mathfrak{M} \subset (L^2)^m$ in terms of pointwise lower bounds for
   $\|F(t)^* c\|_{\mathbb{C}^k}^2 + \|\beta(t) c\|_{\mathbb{C}^m}^2$.
2. **Theorem 3.5 (`2coronaframe`)**: complete characterization of bilateral orbit Bessel sequences
   and frames in a doubly invariant subspace $\mathfrak{M} \subset (L^2)^m$, together with the
   single-orbit Bessel corollary.
3. **Kadison's measurable unitary diagonalization (`Ka84`, Theorem 3.19)** and
   **Theorem 3.6 (`minimum-double`, The bilateral frame number)**:
   $\vartheta_-(U|_{\mathfrak{M}}) = \mathrm{ess\,sup}_{z \in \mathbb{T}} \dim \ker \Theta(z)$.
-/

public section

namespace Papers.arxiv_2203_01301

open MeasureTheory Complex TauCeti InnerProductSpace Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal ComplexConjugate Matrix lp

/-! ### Proposition 3.4 (`bimanyy`) and Theorem 3.5 (`2coronaframe`) -/

/-- **Proposition 3.4 (`bimanyy`)**: for a doubly invariant subspace
$\mathfrak{M} \subset (L^2)^m$, $\beta \in (L^\infty)^{m \times m}$ with
$M_\beta = P_{\mathfrak{M}^\perp}$, and $F \in (L^\infty)^{m \times k}$,
$M_{F F^*} \ge \delta^2 I_{(L^2)^m}$ on $\mathfrak{M}$ for some $\delta > 0$ if and only if there
exists $\eta > 0$ such that $\|F(t)^* c\|_{\mathbb{C}^k}^2 + \|\beta(t) c\|_{\mathbb{C}^m}^2 \ge
\eta^2 \|c\|_{\mathbb{C}^m}^2$ for a.e. $t \in \mathbb{T}$ and all $c \in \mathbb{C}^m$. -/
theorem doublyInvariant_mulOp_lowerBound_iff {m k : ℕ}
    (M : Submodule ℂ (FinL2Space m)) (hM : IsFinDoublyInvariant M)
    [M.HasOrthogonalProjection] (β : LInftyMatrix m m)
    (hβ : matrixMulOp β = Mᗮ.starProjection) (F : LInftyMatrix m k) :
    (∃ δ > 0, ∀ h ∈ M, δ ^ 2 * ‖h‖ ^ 2 ≤ ‖matrixMulOpStar F h‖ ^ 2) ↔
      ∃ η > 0, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        ∀ c : EuclideanSpace ℂ (Fin m),
          η ^ 2 * ‖c‖ ^ 2 ≤
            ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle F t)ᴴ c‖ ^ 2 +
              ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle β t) c‖ ^ 2 := by
  have : CompleteSpace M := hM.isClosed.completeSpace_coe
  refine ⟨fun ⟨δ, hδ, hlow⟩ ↦ ?_, fun ⟨η, hη, hae⟩ ↦ ⟨η, hη, fun h hh ↦ ?_⟩⟩
  · set K : ℝ := max 1 ‖matrixMulOpStar F‖
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    set D : ℝ := 2 + 2 * K ^ 2 + δ ^ 2
    have hD_pos : 0 < D := by positivity
    set ε : ℝ := δ / Real.sqrt D
    have hε_pos : 0 < ε := div_pos hδ (Real.sqrt_pos.mpr hD_pos)
    have hε_sq : ε ^ 2 = δ ^ 2 / D := by rw [div_pow, Real.sq_sqrt hD_pos.le]
    have hglobal : ∀ h : FinL2Space m,
        ε ^ 2 * ‖h‖ ^ 2 ≤ ‖matrixMulOpStar F h‖ ^ 2 + ‖matrixMulOp β h‖ ^ 2 := by
      intro h; set x := M.starProjection h; set y := matrixMulOp β h
      have hy_eq : y = h - x := by
        change matrixMulOp β h = h - M.starProjection h
        rw [hβ, Submodule.starProjection_orthogonal, sub_apply,
          ContinuousLinearMap.id_apply]
      have hxy_orth : ⟪x, y⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (M.starProjection_apply_mem h)
          (hy_eq ▸ M.sub_starProjection_mem_orthogonal h)
      have hpyth : ‖h‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        have hsum : x + y = h := by rw [hy_eq, add_sub_cancel]
        have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y hxy_orth
        rw [← hsum]; linarith [sq ‖x + y‖, sq ‖x‖, sq ‖y‖]
      have hx_low : δ ^ 2 * ‖x‖ ^ 2 ≤ ‖matrixMulOpStar F x‖ ^ 2 :=
        hlow x (M.starProjection_apply_mem h)
      have hFx : matrixMulOpStar F x = matrixMulOpStar F h - matrixMulOpStar F y := by
        rw [hy_eq, map_sub, sub_sub_cancel]
      have hFy : ‖matrixMulOpStar F y‖ ≤ K * ‖y‖ :=
        ((matrixMulOpStar F).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg y))
      have htri : ‖matrixMulOpStar F x‖ ≤ ‖matrixMulOpStar F h‖ + K * ‖y‖ := by
        rw [hFx]; linarith [norm_sub_le (matrixMulOpStar F h) (matrixMulOpStar F y), hFy]
      have hsq_tri : ‖matrixMulOpStar F x‖ ^ 2 ≤
          2 * ‖matrixMulOpStar F h‖ ^ 2 + 2 * K ^ 2 * ‖y‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖matrixMulOpStar F h‖ - K * ‖y‖)]
      have hcomb : δ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ D * (‖matrixMulOpStar F h‖ ^ 2 + ‖y‖ ^ 2) := by
        dsimp [D]; nlinarith [sq_nonneg ‖matrixMulOpStar F h‖, sq_nonneg ‖y‖]
      rw [hε_sq, hpyth, div_mul_eq_mul_div, div_le_iff₀ hD_pos]; linarith
    have hpoint_c : ∀ c : EuclideanSpace ℂ (Fin m),
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          ε ^ 2 * ‖c‖ ^ 2 ≤
            ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle F t)ᴴ c‖ ^ 2 +
              ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle β t) c‖ ^ 2 := by
      intro c
      let φ : UnitAddCircle → ℝ := fun t ↦
        ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle F t)ᴴ c‖ ^ 2 +
          ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle β t) c‖ ^ 2 - ε ^ 2 * ‖c‖ ^ 2
      have hmeas_Fc : Measurable fun t : UnitAddCircle ↦
          Matrix.toEuclideanLin (evalLInftyMatrixCircle F t)ᴴ c := by
        have hfn : (fun t : UnitAddCircle ↦
            Matrix.toEuclideanLin (evalLInftyMatrixCircle F t)ᴴ c) =
            fun t ↦ WithLp.toLp 2 (fun j : Fin k ↦
              ∑ i : Fin m, star ((F i j : UnitAddCircle → ℂ) t) * c.ofLp i) := by
          ext t j
          simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
        rw [hfn]
        exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
          Finset.measurable_sum Finset.univ fun i _ ↦
            (continuous_star.measurable.comp
              (Lp.stronglyMeasurable (F i j)).measurable).mul measurable_const)
      have hmeas_βc : Measurable fun t : UnitAddCircle ↦
          Matrix.toEuclideanLin (evalLInftyMatrixCircle β t) c := by
        have hfn : (fun t : UnitAddCircle ↦
            Matrix.toEuclideanLin (evalLInftyMatrixCircle β t) c) =
            fun t ↦ WithLp.toLp 2 (fun i : Fin m ↦
              ∑ j : Fin m, (β i j : UnitAddCircle → ℂ) t * c.ofLp j) := by
          ext t i
          simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
        rw [hfn]
        exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
          Finset.measurable_sum Finset.univ fun j _ ↦
            ((Lp.stronglyMeasurable (β i j)).measurable).mul measurable_const)
      have hmeas_φ : Measurable φ :=
        ((hmeas_Fc.norm.pow_const 2).add (hmeas_βc.norm.pow_const 2)).sub measurable_const
      let E : Set UnitAddCircle := {t | φ t < 0}
      have hE : MeasurableSet E := measurableSet_lt hmeas_φ measurable_const
      let h : FinL2Space m := ∑ i : Fin m, lp.single 2 i
        (MeasureTheory.indicatorConstLp 2 hE (measure_ne_top _ E) (c.ofLp i))
      have hh_eval : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          evalFinL2Circle h t = E.indicator (fun _ ↦ c) t := by
        have hcomp : ∀ i : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            (h i : UnitAddCircle → ℂ) t = E.indicator (fun _ ↦ c.ofLp i) t := fun i ↦ by
          have hi : h i = MeasureTheory.indicatorConstLp 2 hE (measure_ne_top _ E) (c.ofLp i) := by
            change (lp.evalCLM ℂ (fun _ : Fin m ↦ CircleL2) 2 i) h = _
            simp only [h, map_sum, lp.evalCLM_apply]
            rw [Finset.sum_eq_single i (fun j _ hj ↦ lp.single_apply_ne 2 j _ hj.symm)
              (fun hi ↦ absurd (Finset.mem_univ i) hi), lp.single_apply_self]
          rw [hi]; exact MeasureTheory.indicatorConstLp_coeFn
        filter_upwards [MeasureTheory.ae_all_iff.mpr hcomp] with t ht
        ext i; rw [evalFinL2Circle_apply, ht i]
        by_cases htE : t ∈ E <;> simp [htE]
      have hint1 := integrable_norm_evalFinL2Circle_sq (matrixMulOp (Fᴴ) h)
      have hint2 := integrable_norm_evalFinL2Circle_sq (matrixMulOp β h)
      have hint12 : Integrable (fun t ↦
          ‖evalFinL2Circle (matrixMulOp (Fᴴ) h) t‖ ^ 2 +
            ‖evalFinL2Circle (matrixMulOp β h) t‖ ^ 2)
          (AddCircle.haarAddCircle (T := 1)) := hint1.add hint2
      have hint3 := (integrable_norm_evalFinL2Circle_sq h).const_mul (ε ^ 2)
      have hae_eq : (fun t ↦ ‖evalFinL2Circle (matrixMulOp (Fᴴ) h) t‖ ^ 2 +
          ‖evalFinL2Circle (matrixMulOp β h) t‖ ^ 2 - ε ^ 2 * ‖evalFinL2Circle h t‖ ^ 2) =ᵐ[
          AddCircle.haarAddCircle (T := 1)] E.indicator φ := by
        filter_upwards [hh_eval, ae_evalFinL2Circle_matrixMulOp (Fᴴ) h,
          ae_evalFinL2Circle_matrixMulOp β h, ae_evalLInftyMatrixCircle_conjTranspose F] with
          t hht hFt hβt hFct
        rw [hFt, hFct, hβt, hht]; by_cases htE : t ∈ E <;> simp [φ, htE]
      have h_int_ineq : 0 ≤ ∫ t : UnitAddCircle, E.indicator φ t
          ∂AddCircle.haarAddCircle (T := 1) := by
        have h1 := hglobal h
        rw [norm_finL2Space_sq_eq_integral, norm_finL2Space_sq_eq_integral,
          norm_finL2Space_sq_eq_integral, matrixMulOpStar_eq_matrixMulOp_conjTranspose,
          ← integral_const_mul, ← integral_add hint1 hint2] at h1
        have hsub : 0 ≤ ∫ t : UnitAddCircle,
            (‖evalFinL2Circle (matrixMulOp (Fᴴ) h) t‖ ^ 2 +
              ‖evalFinL2Circle (matrixMulOp β h) t‖ ^ 2 -
              ε ^ 2 * ‖evalFinL2Circle h t‖ ^ 2) ∂AddCircle.haarAddCircle (T := 1) := by
          rw [integral_sub hint12 hint3]; linarith
        exact hsub.trans_eq (integral_congr_ae hae_eq)
      have h_ind_int : Integrable (fun t ↦ -E.indicator φ t)
          (AddCircle.haarAddCircle (T := 1)) :=
        ((hint12.sub hint3).congr hae_eq).neg
      have h_nonneg : ∀ t : UnitAddCircle, 0 ≤ -E.indicator φ t := fun t ↦ by
        by_cases htE : t ∈ E
        · rw [Set.indicator_of_mem htE]; have hlt : φ t < 0 := htE; linarith
        · simp [Set.indicator_of_notMem htE]
      have h_zero_int : ∫ t : UnitAddCircle, (-E.indicator φ t)
          ∂AddCircle.haarAddCircle (T := 1) = 0 :=
        le_antisymm (by rw [integral_neg]; linarith) (integral_nonneg h_nonneg)
      have hae_zero : (fun t ↦ -E.indicator φ t) =ᵐ[AddCircle.haarAddCircle (T := 1)] 0 :=
        (integral_eq_zero_iff_of_nonneg h_nonneg h_ind_int).mp h_zero_int
      filter_upwards [hae_zero] with t ht
      change -E.indicator φ t = 0 at ht
      by_contra hnot
      have htE : t ∈ E := by change φ t < 0; dsimp [φ]; linarith
      rw [Set.indicator_of_mem htE] at ht; have hlt : φ t < 0 := htE; linarith
    obtain ⟨S, hS_count, hS_dense⟩ :=
      TopologicalSpace.exists_countable_dense (EuclideanSpace ℂ (Fin m))
    have hae_S : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ∀ c ∈ S,
        ε ^ 2 * ‖c‖ ^ 2 ≤
          ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle F t)ᴴ c‖ ^ 2 +
            ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle β t) c‖ ^ 2 :=
      (MeasureTheory.ae_ball_iff hS_count).mpr fun c _ ↦ hpoint_c c
    refine ⟨ε, hε_pos, hae_S.mono fun t ht c ↦ ?_⟩
    have hclosed_t : IsClosed {x : EuclideanSpace ℂ (Fin m) |
        ε ^ 2 * ‖x‖ ^ 2 ≤
          ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle F t)ᴴ x‖ ^ 2 +
            ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle β t) x‖ ^ 2} :=
      isClosed_le (continuous_const.mul (continuous_norm.pow 2))
        (((LinearMap.continuous_of_finiteDimensional _).norm.pow 2).add
          ((LinearMap.continuous_of_finiteDimensional _).norm.pow 2))
    exact hclosed_t.closure_subset_iff.mpr ht (hS_dense.closure_eq ▸ mem_univ c)
  · have hβh : matrixMulOp β h = 0 := by
      rw [hβ, Mᗮ.starProjection_apply_eq_zero_iff.mpr
        (by rwa [Submodule.orthogonal_orthogonal])]
    rw [norm_finL2Space_sq_eq_integral, norm_finL2Space_sq_eq_integral, ← integral_const_mul,
      matrixMulOpStar_eq_matrixMulOp_conjTranspose]
    have hβ_int : ∫ t : UnitAddCircle, ‖evalFinL2Circle (matrixMulOp β h) t‖ ^ 2
        ∂AddCircle.haarAddCircle (T := 1) = 0 := by
      rw [← norm_finL2Space_sq_eq_integral, hβh, norm_zero, zero_pow two_ne_zero]
    rw [← add_zero (∫ t, ‖evalFinL2Circle (matrixMulOp (Fᴴ) h) t‖ ^ 2 ∂_), ← hβ_int,
      ← integral_add (integrable_norm_evalFinL2Circle_sq _)
        (integrable_norm_evalFinL2Circle_sq _)]
    refine integral_mono_ae ((integrable_norm_evalFinL2Circle_sq h).const_mul (η ^ 2))
      ((integrable_norm_evalFinL2Circle_sq _).add (integrable_norm_evalFinL2Circle_sq _)) ?_
    filter_upwards [hae, ae_evalFinL2Circle_matrixMulOp (Fᴴ) h,
      ae_evalFinL2Circle_matrixMulOp β h, ae_evalLInftyMatrixCircle_conjTranspose F] with
      t hpt hFt hβt hFct
    rw [hFt, hFct, hβt]; exact hpt (evalFinL2Circle h t)

private lemma inner_clmZPow_scalar_finLInftyToL2_entry
    (a : CircleLInfty) (u : CircleL2) (n : ℤ) :
    ⟪clmZPow scalarBilateralShift n (scalarLInftyToL2 a), u⟫_ℂ =
      ⟪fourierBasis (T := 1) n, MeasureTheory.Lp.multiplicationOperator (star a) u⟫_ℂ := by
  rw [clmZPow_scalarBilateralShift, scalarLInftyToL2_def, ← ContinuousLinearMap.comp_apply,
    ← mul_def, (MeasureTheory.Lp.commute_multiplicationOperator _ _).eq,
    mul_def, ContinuousLinearMap.comp_apply, ← clmZPow_scalarBilateralShift,
    clmZPow_scalarBilateralShift_fourierBasis, add_zero,
    ← MeasureTheory.Lp.adjoint_multiplicationOperator a,
    ContinuousLinearMap.adjoint_inner_right]

private lemma inner_clmZPow_finLInftyToL2_col {m k : ℕ}
    (F : LInftyMatrix m k) (y : FinL2Space m) (n : ℤ) (j : Fin k) :
    ⟪clmZPow (finBilateralShift m) n (finLInftyToL2 (fun i ↦ F i j)), y⟫_ℂ =
      ⟪fourierBasis (T := 1) n, (matrixMulOpStar F y) j⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_fintype, matrixMulOpStar_eq_matrixMulOp_conjTranspose,
    matrixMulOp_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [clmZPow_vecBilateralShift_apply, finLInftyToL2_apply, Matrix.conjTranspose_apply,
    inner_clmZPow_scalar_finLInftyToL2_entry]

private lemma tsum_norm_inner_bilateralOrbit_matrixMulOp_col_sq {m k : ℕ}
    {M : Submodule ℂ (FinL2Space m)} (hM : IsFinDoublyInvariant M)
    [M.HasOrthogonalProjection] {σ : LInftyMatrix m m}
    (hσ : matrixMulOp σ = M.starProjection) (F : LInftyMatrix m k)
    (g : Fin k → M)
    (hg : ∀ j : Fin k, (g j : FinL2Space m) =
      matrixMulOp σ (finLInftyToL2 (fun i : Fin m ↦ F i j)))
    (x : M) :
    Summable (fun p : ℤ × Fin k ↦
      ‖⟪bilateralOrbit (restrictedVecBilateralShift hM) g p, x⟫_ℂ‖ ^ 2) ∧
    (∑' p : ℤ × Fin k,
      ‖⟪bilateralOrbit (restrictedVecBilateralShift hM) g p, x⟫_ℂ‖ ^ 2) =
      ‖matrixMulOpStar F (x : FinL2Space m)‖ ^ 2 := by
  have hinner : ∀ (n : ℤ) (j : Fin k),
      ⟪bilateralOrbit (restrictedVecBilateralShift hM) g (n, j), x⟫_ℂ =
        ⟪fourierBasis (T := 1) n, (matrixMulOpStar F (x : FinL2Space m)) j⟫_ℂ := by
    intro n j; rw [bilateralOrbit_apply]
    change ⟪(clmZPow (restrictedVecBilateralShift hM) n (g j) : FinL2Space m),
      (x : FinL2Space m)⟫_ℂ = _
    rw [coe_clmZPow_restrictedVecBilateralShift_apply, hg j, hσ,
      ← starProjection_clmZPow_vecBilateralShift hM,
      M.inner_starProjection_left_eq_right, M.starProjection_eq_self_iff.mpr x.2,
      inner_clmZPow_finLInftyToL2_col]
  have hsum_j : ∀ j : Fin k,
      Summable (fun n : ℤ ↦
        ‖⟪bilateralOrbit (restrictedVecBilateralShift hM) g (n, j), x⟫_ℂ‖ ^ 2) ∧
      (∑' n : ℤ, ‖⟪bilateralOrbit (restrictedVecBilateralShift hM) g (n, j), x⟫_ℂ‖ ^ 2) =
        ‖(matrixMulOpStar F (x : FinL2Space m)) j‖ ^ 2 := fun j ↦ by
    simp_rw [hinner _ j]
    exact tsum_fourierBasis_inner_sq ((matrixMulOpStar F (x : FinL2Space m)) j)
  have hcomm_sum : Summable (fun p : Fin k × ℤ ↦
      ‖⟪bilateralOrbit (restrictedVecBilateralShift hM) g
        (Equiv.prodComm (Fin k) ℤ p), x⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨fun j ↦ (hsum_j j).1, .of_finite⟩
  have hprod_sum : Summable (fun p : ℤ × Fin k ↦
      ‖⟪bilateralOrbit (restrictedVecBilateralShift hM) g p, x⟫_ℂ‖ ^ 2) :=
    (Equiv.prodComm (Fin k) ℤ).summable_iff.mp hcomm_sum
  refine ⟨hprod_sum, ?_⟩
  rw [← (Equiv.prodComm (Fin k) ℤ).tsum_eq,
    hcomm_sum.tsum_prod' fun j ↦ (hsum_j j).1, tsum_fintype, norm_finL2Space_sq]
  exact Finset.sum_congr rfl fun j _ ↦ (hsum_j j).2

/-- **Theorem 3.5 (`2coronaframe`, Bessel part)**: for a doubly invariant subspace
$\mathfrak{M} \subset (L^2)^m$ with $M_\sigma = P_{\mathfrak{M}}$ and
$g_1, \dots, g_k \in \mathfrak{M}$, the bilateral orbit family
$\{(U|_{\mathfrak{M}})^n g_j : n \in \mathbb{Z}, 1 \le j \le k\}$ is a Bessel sequence in
$\mathfrak{M}$ if and only if $g_j = M_\sigma f_j$ for some
$F = [f_1, \dots, f_k] \in (L^\infty)^{m \times k}$. -/
theorem bilateralShift_orbit_isBesselFamily_iff {m k : ℕ}
    (M : Submodule ℂ (FinL2Space m)) (hM : IsFinDoublyInvariant M)
    [M.HasOrthogonalProjection] (σ : LInftyMatrix m m)
    (hσ : matrixMulOp σ = M.starProjection) (g : Fin k → M) :
    (∃ B : ℝ, IsBesselFamily ℂ (bilateralOrbit (restrictedVecBilateralShift hM) g) B) ↔
      ∃ F : LInftyMatrix m k,
        ∀ j : Fin k, (g j : FinL2Space m) =
          matrixMulOp σ (finLInftyToL2 (fun i : Fin m ↦ F i j)) := by
  refine ⟨fun ⟨B, hb⟩ ↦ ?_, fun ⟨F, hF⟩ ↦ ?_⟩
  · have hj_bessel : ∀ j : Fin k, ∃ f : Fin m → CircleLInfty,
        (g j : FinL2Space m) = matrixMulOp σ (finLInftyToL2 f) := by
      intro j
      have hbdd : ∃ C ≥ 0, ∀ h : Fin m → CircleLInfty, finLInftyToL2 h ∈ M →
          ‖vecSymbolMulOpStar (g j : FinL2Space m) h‖ ≤ C * ‖finLInftyToL2 h‖ := by
        refine ⟨Real.sqrt B, Real.sqrt_nonneg B, fun h hh ↦ ?_⟩
        let x : M := ⟨finLInftyToL2 h, hh⟩
        have hsq : ‖vecSymbolMulOpStar (g j : FinL2Space m) h‖ ^ 2 ≤
            (Real.sqrt B * ‖finLInftyToL2 h‖) ^ 2 := by
          rw [← (tsum_norm_inner_clmZPow_finBilateralShift_sq (g j : FinL2Space m) h).2,
            mul_pow, Real.sq_sqrt hb.nonneg]
          have hinner_eq : ∀ n : ℤ,
              ⟪clmZPow (finBilateralShift m) n (g j : FinL2Space m), finLInftyToL2 h⟫_ℂ =
                ⟪bilateralOrbit (restrictedVecBilateralShift hM) g (n, j), x⟫_ℂ := fun n ↦ by
            rw [bilateralOrbit_apply, ← coe_clmZPow_restrictedVecBilateralShift_apply]; rfl
          simp_rw [hinner_eq]
          have hinj : Function.Injective (fun n : ℤ ↦ (n, j)) :=
            fun a b hab ↦ (Prod.mk.injEq a j b j).mp hab |>.1
          exact (tsum_comp_le_tsum_of_inj (hb.summable x) (fun _ ↦ sq_nonneg _) hinj).trans
            (hb.tsum_le x)
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      obtain ⟨f, g_orth, hg_orth, hdecomp⟩ :=
        (vecSymbolMulOpStar_bounded_on_doublyInvariant_iff hM (g j : FinL2Space m)).mp hbdd
      have hproj := congrArg M.starProjection hdecomp
      rw [M.starProjection_eq_self_iff.mpr (g j).2, map_add,
        M.starProjection_apply_eq_zero_iff.mpr hg_orth, add_zero, ← hσ] at hproj
      exact ⟨f, hproj⟩
    choose f hf using hj_bessel
    exact ⟨Matrix.of fun i j ↦ f j i, fun j ↦ hf j⟩
  · refine ⟨‖matrixMulOpStar F‖ ^ 2, isBesselFamily_iff.mpr ⟨sq_nonneg _, fun x ↦ ?_⟩⟩
    obtain ⟨hsum, htsum⟩ :=
      tsum_norm_inner_bilateralOrbit_matrixMulOp_col_sq hM hσ F g hF x
    refine ⟨hsum, htsum.le.trans ?_⟩
    simpa only [mul_pow, Submodule.norm_coe] using
      pow_le_pow_left₀ (norm_nonneg _) ((matrixMulOpStar F).le_opNorm (x : FinL2Space m)) 2

/-- **Theorem 3.5 (`2coronaframe`, frame part)**: for a doubly invariant subspace
$\mathfrak{M} \subset (L^2)^m$ with $M_\sigma = P_{\mathfrak{M}}$ and
$g_1, \dots, g_k \in \mathfrak{M}$, the bilateral orbit family
$\{(U|_{\mathfrak{M}})^n g_j : n \in \mathbb{Z}, 1 \le j \le k\}$ is a frame for $\mathfrak{M}$ if
and only if $g_j = M_\sigma f_j$ for some $F = [f_1, \dots, f_k] \in (L^\infty)^{m \times k}$
satisfying Proposition 3.4 (`bimanyy`) with $\beta = I_m - \sigma$. -/
theorem bilateralShift_orbit_isHilbertFrame_iff {m k : ℕ}
    (M : Submodule ℂ (FinL2Space m)) (hM : IsFinDoublyInvariant M)
    [M.HasOrthogonalProjection] (σ : LInftyMatrix m m)
    (hσ : matrixMulOp σ = M.starProjection) (g : Fin k → M) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (bilateralOrbit (restrictedVecBilateralShift hM) g) A B) ↔
      ∃ F : LInftyMatrix m k,
        (∀ j : Fin k, (g j : FinL2Space m) =
          matrixMulOp σ (finLInftyToL2 (fun i : Fin m ↦ F i j))) ∧
        (∃ η > 0, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          ∀ c : EuclideanSpace ℂ (Fin m),
            η ^ 2 * ‖c‖ ^ 2 ≤
              ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle F t)ᴴ c‖ ^ 2 +
                ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle (1 - σ) t) c‖ ^ 2) := by
  have hβ : matrixMulOp (1 - σ) = Mᗮ.starProjection := by
    rw [matrixMulOp_sub, matrixMulOp_one, hσ, Submodule.starProjection_orthogonal]
  refine ⟨fun ⟨A, B, hf⟩ ↦ ?_, fun ⟨F, hF, hcond⟩ ↦ ?_⟩
  · have hf' := isHilbertFrame_iff.mp hf
    obtain ⟨F, hF⟩ := (bilateralShift_orbit_isBesselFamily_iff M hM σ hσ g).mp
      ⟨B, hf.isBesselFamily⟩
    refine ⟨F, hF, (doublyInvariant_mulOp_lowerBound_iff M hM (1 - σ) hβ F).mp
      ⟨Real.sqrt A, Real.sqrt_pos.mpr hf'.1, fun h hh ↦ ?_⟩⟩
    let x : M := ⟨h, hh⟩
    rw [Real.sq_sqrt hf'.1.le,
      ← (tsum_norm_inner_bilateralOrbit_matrixMulOp_col_sq hM hσ F g hF x).2]
    exact (hf'.2.2 x).2.1
  · obtain ⟨δ, hδ, hlow⟩ :=
      (doublyInvariant_mulOp_lowerBound_iff M hM (1 - σ) hβ F).mpr hcond
    refine ⟨δ ^ 2, max (δ ^ 2) (‖matrixMulOpStar F‖ ^ 2),
      isHilbertFrame_iff.mpr ⟨sq_pos_of_pos hδ, le_max_left _ _, fun x ↦ ?_⟩⟩
    obtain ⟨hsum, htsum⟩ :=
      tsum_norm_inner_bilateralOrbit_matrixMulOp_col_sq hM hσ F g hF x
    refine ⟨hsum, htsum ▸ hlow (x : FinL2Space m) x.2, htsum.le.trans ?_⟩
    have hnorm_le : ‖matrixMulOpStar F (x : FinL2Space m)‖ ^ 2 ≤
        ‖matrixMulOpStar F‖ ^ 2 * ‖x‖ ^ 2 := by
      simpa only [mul_pow, Submodule.norm_coe] using
        pow_le_pow_left₀ (norm_nonneg _) ((matrixMulOpStar F).le_opNorm (x : FinL2Space m)) 2
    exact hnorm_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- **Single-orbit Bessel corollary (lines 1135–1136)**: for $f \in (L^2)^m$, the single bilateral
orbit $\{U^n f : n \in \mathbb{Z}\}$ is a Bessel sequence in $(L^2)^m$ if and only if
$f \in (L^\infty)^m$. -/
theorem bilateralShift_single_orbit_isBesselFamily_iff_mem_lInfty {m : ℕ}
    (f : FinL2Space m) :
    (∃ B : ℝ, IsBesselFamily ℂ (bilateralOrbit (finBilateralShift m) (fun _ : Fin 1 ↦ f)) B) ↔
      ∃ f_inf : Fin m → CircleLInfty, f = finLInftyToL2 f_inf := by
  have htop : IsFinDoublyInvariant (⊤ : Submodule ℂ (FinL2Space m)) :=
    isVecBilateralDoublyInvariant_iff.mpr
      ⟨isClosed_univ, fun _ _ ↦ trivial, fun y hy ↦ by
        rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hy ⊢; rw [hy, map_zero]⟩
  have h1 : matrixMulOp (1 : LInftyMatrix m m) =
      (⊤ : Submodule ℂ (FinL2Space m)).starProjection := by
    rw [matrixMulOp_one, Submodule.starProjection_top]
  let g : Fin 1 → (⊤ : Submodule ℂ (FinL2Space m)) := fun _ ↦ ⟨f, trivial⟩
  have hinner_eq : ∀ (i : ℤ × Fin 1) (x : (⊤ : Submodule ℂ (FinL2Space m))),
      ⟪bilateralOrbit (restrictedVecBilateralShift htop) g i, x⟫_ℂ =
        ⟪bilateralOrbit (finBilateralShift m) (fun _ : Fin 1 ↦ f) i, (x : FinL2Space m)⟫_ℂ := by
    rintro ⟨n, j⟩ x
    rw [Submodule.coe_inner, bilateralOrbit_apply, bilateralOrbit_apply,
      coe_clmZPow_restrictedVecBilateralShift_apply]
  have hequiv : (∃ B : ℝ,
      IsBesselFamily ℂ (bilateralOrbit (finBilateralShift m) (fun _ : Fin 1 ↦ f)) B) ↔
      (∃ B : ℝ, IsBesselFamily ℂ (bilateralOrbit (restrictedVecBilateralShift htop) g) B) := by
    simp_rw [isBesselFamily_iff, hinner_eq]
    exact exists_congr fun B ↦ and_congr_right fun _ ↦
      ⟨fun h x ↦ h (x : FinL2Space m), fun h y ↦ h ⟨y, trivial⟩⟩
  rw [hequiv, bilateralShift_orbit_isBesselFamily_iff ⊤ htop 1 h1 g]
  exact ⟨fun ⟨F, hF⟩ ↦ ⟨fun i ↦ F i 0, by simpa [g] using hF 0⟩,
    fun ⟨f_inf, hf⟩ ↦ ⟨Matrix.of fun i _ ↦ f_inf i, fun _ ↦ by simpa [g] using hf⟩⟩

/-! ### Theorem 3.6 (`minimum-double`): The Bilateral Frame Number -/

private lemma card_filter_lt_lt_card {α : Type*} [LinearOrder α]
    {S : Finset α} {k : α} (hk : k ∈ S) :
    (S.filter (· < k)).card < S.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ S, fun hsub ↦
    lt_irrefl k (Finset.mem_filter.mp (hsub hk)).2⟩

private lemma card_filter_lt_strictMonoOn {α : Type*} [LinearOrder α]
    (S : Finset α) {k₁ k₂ : α} (hk₁ : k₁ ∈ S) (hk₁₂ : k₁ < k₂) :
    (S.filter (· < k₁)).card < (S.filter (· < k₂)).card :=
  Finset.card_lt_card ⟨fun _ hx ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hk₁₂⟩,
    fun hsub ↦ lt_irrefl k₁
      (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hk₁, hk₁₂⟩))).2⟩

private lemma card_filter_lt_injOn {α : Type*} [LinearOrder α]
    (S : Finset α) {k₁ k₂ : α} (hk₁ : k₁ ∈ S) (hk₂ : k₂ ∈ S)
    (heq : (S.filter (· < k₁)).card = (S.filter (· < k₂)).card) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (card_filter_lt_strictMonoOn S hk₁ hlt))
  · rfl
  · exact absurd heq.symm (ne_of_lt (card_filter_lt_strictMonoOn S hk₂ hgt))

private noncomputable def projColVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) :
    EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ P i j)

private noncomputable def projGSCombined {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) :
    Fin (m + m) → EuclideanSpace ℂ (Fin m) :=
  Fin.append (gramSchmidtNormed ℂ (projColVec P)) (gramSchmidtNormed ℂ (projColVec (1 - P)))

private noncomputable def projGSRank {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (k : Fin (m + m)) : ℕ := by
  classical
  exact (Finset.univ.filter fun l : Fin (m + m) ↦ l < k ∧ projGSCombined P l ≠ 0).card

private noncomputable def projDiagUnitaryCol {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (r : Fin m) : EuclideanSpace ℂ (Fin m) := by
  classical
  exact ∑ k : Fin (m + m),
    if projGSCombined P k ≠ 0 ∧ projGSRank P k = (r : ℕ) then projGSCombined P k else 0

private noncomputable def projDiagUnitary {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i r ↦ (projDiagUnitaryCol P r).ofLp i

private noncomputable def projDiagEigen {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (r : Fin m) : ℂ := by
  classical
  exact ∑ k : Fin (m + m),
    if projGSCombined P k ≠ 0 ∧ projGSRank P k = (r : ℕ) ∧ (k : ℕ) < m then 1 else 0

private lemma projDiagUnitary_props {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hidem : P * P = P) (hsa : Pᴴ = P) :
    (projDiagUnitary P)ᴴ * projDiagUnitary P = 1 ∧
      projDiagUnitary P * (projDiagUnitary P)ᴴ = 1 ∧
      (∀ r : Fin m, projDiagEigen P r = 1 ∨ projDiagEigen P r = 0) ∧
      (projDiagUnitary P)ᴴ * P * projDiagUnitary P = Matrix.diagonal (projDiagEigen P) := by
  classical
  let u₁ := gramSchmidtNormed ℂ (projColVec P)
  let u₀ := gramSchmidtNormed ℂ (projColVec (1 - P))
  have hcolP : ∀ j : Fin m, Matrix.toEuclideanLin P (projColVec P j) = projColVec P j := fun j ↦ by
    ext i; change (P * P) i j = P i j; rw [hidem]
  have hcolQ : ∀ j : Fin m, Matrix.toEuclideanLin P (projColVec (1 - P) j) = 0 := fun j ↦ by
    ext i; change (P * (1 - P)) i j = 0; rw [mul_sub, mul_one, hidem, sub_self, Matrix.zero_apply]
  have hu₁_eig : ∀ j : Fin m, Matrix.toEuclideanLin P (u₁ j) = u₁ j := fun j ↦ by
    have hmem : u₁ j ∈ Submodule.span ℂ (Set.range (projColVec P)) := by
      rw [← span_gramSchmidt ℂ, ← span_gramSchmidtNormed_range]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hsub : Submodule.span ℂ (Set.range (projColVec P)) ≤
        LinearMap.ker (LinearMap.id - Matrix.toEuclideanLin P) := by
      rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        hcolP r, sub_self]
    have hker := LinearMap.mem_ker.mp (hsub hmem)
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hker; exact hker.symm
  have hu₀_eig : ∀ j : Fin m, Matrix.toEuclideanLin P (u₀ j) = 0 := fun j ↦ by
    have hmem : u₀ j ∈ Submodule.span ℂ (Set.range (projColVec (1 - P))) := by
      rw [← span_gramSchmidt ℂ, ← span_gramSchmidtNormed_range]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hsub : Submodule.span ℂ (Set.range (projColVec (1 - P))) ≤
        LinearMap.ker (Matrix.toEuclideanLin P) := by
      rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact hcolQ r
    exact hsub hmem
  have hu₁_u₀_orth : ∀ i j : Fin m, ⟪u₁ i, u₀ j⟫_ℂ = 0 := fun i j ↦ by
    rw [← hu₁_eig i]
    have h1 : ⟪Matrix.toEuclideanLin P (u₁ i), u₀ j⟫_ℂ =
        ⟪u₁ i, Matrix.toEuclideanLin (Pᴴ) (u₀ j)⟫_ℂ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        RCLike.star_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hsa, hu₀_eig j, inner_zero_right]
  have hw_eig : ∀ k : Fin (m + m),
      Matrix.toEuclideanLin P (projGSCombined P k) =
        (if (k : ℕ) < m then (1 : ℂ) else 0) • projGSCombined P k := fun k ↦ by
    unfold projGSCombined Fin.append
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Fin.addCases_left, Fin.val_castAdd, i.2, ↓reduceIte, one_smul]
      exact hu₁_eig i
    · have hj : ¬ ((Fin.natAdd m j : Fin (m + m)) : ℕ) < m := by simp
      simp only [Fin.addCases_right, hj, ↓reduceIte, zero_smul]
      exact hu₀_eig j
  have hw_orth : Orthonormal ℂ
      (fun k : {k : Fin (m + m) // projGSCombined P k ≠ 0} ↦ projGSCombined P k.1) := by
    rw [orthonormal_iff_ite]; rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    simp only [Subtype.mk.injEq]
    by_cases h12 : k₁ = k₂
    · subst h12; simp only [↓reduceIte]
      have hnorm1 : ‖projGSCombined P k₁‖ = 1 := by
        unfold projGSCombined Fin.append at hk₁ ⊢
        refine Fin.addCases (fun i hi ↦ ?_) (fun j hj ↦ ?_) k₁ hk₁
        · rw [Fin.addCases_left] at hi ⊢; exact gramSchmidtNormed_unit_length' hi
        · rw [Fin.addCases_right] at hj ⊢; exact gramSchmidtNormed_unit_length' hj
      rw [inner_self_eq_norm_sq_to_K, hnorm1, RCLike.ofReal_one, one_pow]
    · unfold projGSCombined Fin.append
      revert h12
      refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) k₁
      · refine Fin.addCases (fun i₂ h12 ↦ ?_) (fun j₂ h12 ↦ ?_) k₂
        · simp only [h12, ↓reduceIte, Fin.addCases_left]
          have hi12 : i₁ ≠ i₂ := fun h ↦ h12 (congrArg (Fin.castAdd m) h)
          simp [gramSchmidtNormed, inner_smul_left, inner_smul_right,
            gramSchmidt_orthogonal ℂ (projColVec P) hi12]
        · simp only [h12, ↓reduceIte, Fin.addCases_left, Fin.addCases_right]
          exact hu₁_u₀_orth i₁ j₂
      · refine Fin.addCases (fun i₂ h12 ↦ ?_) (fun j₂ h12 ↦ ?_) k₂
        · simp only [h12, ↓reduceIte, Fin.addCases_right, Fin.addCases_left]
          rw [← inner_conj_symm, hu₁_u₀_orth i₂ j₁, map_zero]
        · simp only [h12, ↓reduceIte, Fin.addCases_right]
          have hj12 : j₁ ≠ j₂ := fun h ↦ h12 (congrArg (Fin.natAdd m) h)
          simp [gramSchmidtNormed, inner_smul_left, inner_smul_right,
            gramSchmidt_orthogonal ℂ (projColVec (1 - P)) hj12]
  have hw_span : Submodule.span ℂ
      (Set.range fun k : {k : Fin (m + m) // projGSCombined P k ≠ 0} ↦
        projGSCombined P k.1) = ⊤ := by
    rw [eq_top_iff]
    have hrange_eq : Submodule.span ℂ
        (Set.range fun k : {k : Fin (m + m) // projGSCombined P k ≠ 0} ↦
          projGSCombined P k.1) =
        Submodule.span ℂ (Set.range (projGSCombined P)) := by
      apply le_antisymm (Submodule.span_mono (by rintro _ ⟨⟨k, _⟩, rfl⟩; exact ⟨k, rfl⟩))
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      by_cases hk : projGSCombined P k = 0
      · rw [hk]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    rw [hrange_eq]
    have hu₁_span : Set.range (projColVec P) ⊆
        (Submodule.span ℂ (Set.range (projGSCombined P)) : Set _) := by
      calc Set.range (projColVec P)
          ⊆ (Submodule.span ℂ (Set.range (projColVec P)) : Set _) := Submodule.subset_span
        _ = (Submodule.span ℂ (Set.range u₁) : Set _) := by
          rw [← span_gramSchmidt ℂ (projColVec P), ← span_gramSchmidtNormed_range (projColVec P)]
        _ ⊆ (Submodule.span ℂ (Set.range (projGSCombined P)) : Set _) :=
          Submodule.span_mono (by
            rintro _ ⟨i, rfl⟩
            exact ⟨Fin.castAdd m i, by
              change Fin.addCases u₁ u₀ (Fin.castAdd m i) = u₁ i
              exact Fin.addCases_left i⟩)
    have hu₀_span : Set.range (projColVec (1 - P)) ⊆
        (Submodule.span ℂ (Set.range (projGSCombined P)) : Set _) := by
      calc Set.range (projColVec (1 - P))
          ⊆ (Submodule.span ℂ (Set.range (projColVec (1 - P))) : Set _) := Submodule.subset_span
        _ = (Submodule.span ℂ (Set.range u₀) : Set _) := by
          rw [← span_gramSchmidt ℂ (projColVec (1 - P)),
            ← span_gramSchmidtNormed_range (projColVec (1 - P))]
        _ ⊆ (Submodule.span ℂ (Set.range (projGSCombined P)) : Set _) :=
          Submodule.span_mono (by
            rintro _ ⟨j, rfl⟩
            exact ⟨Fin.natAdd m j, by
              change Fin.addCases u₁ u₀ (Fin.natAdd m j) = u₀ j
              exact Fin.addCases_right j⟩)
    intro x _
    have hx_sum : x = ∑ j : Fin m, x.ofLp j • (projColVec P j + projColVec (1 - P) j) := by
      ext i
      simp only [projColVec, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_add,
        Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Matrix.sub_apply,
        add_sub_cancel, smul_eq_mul, Matrix.one_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          have hne : i ≠ j := Ne.symm hji
          simp [hne])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp
    rw [hx_sum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.add_mem _ (hu₁_span ⟨j, rfl⟩) (hu₀_span ⟨j, rfl⟩))
  let S : Finset (Fin (m + m)) := Finset.univ.filter fun k ↦ projGSCombined P k ≠ 0
  have hS_card : S.card = m := by
    let b := Module.Basis.mk hw_orth.linearIndependent (by rw [hw_span])
    have hcard := Module.finrank_eq_card_basis b
    rw [finrank_euclideanSpace_fin, Fintype.card_of_subtype S (fun k ↦ by simp [S])] at hcard
    exact hcard.symm
  have hrank_eq : ∀ k : Fin (m + m), projGSRank P k = (S.filter (· < k)).card := fun k ↦ by
    unfold projGSRank; congr 1; ext l; simp [S, and_comm]
  let g_map : S → Fin m := fun k ↦
    ⟨projGSRank P k.1, by rw [hrank_eq]; exact (card_filter_lt_lt_card k.2).trans_eq hS_card⟩
  have hg_inj : Function.Injective g_map := by
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h12
    exact Subtype.ext (card_filter_lt_injOn S hk₁ hk₂
      (by simpa only [g_map, Fin.mk.injEq, hrank_eq] using h12))
  let e : S ≃ Fin m := Equiv.ofBijective g_map
    ((Fintype.bijective_iff_injective_and_card g_map).mpr
      ⟨hg_inj, by rw [Fintype.card_coe, hS_card, Fintype.card_fin]⟩)
  have hcond_iff : ∀ (k : Fin (m + m)) (r : Fin m),
      (projGSCombined P k ≠ 0 ∧ projGSRank P k = (r : ℕ)) ↔ k = (e.symm r).1 := fun k r ↦
    ⟨fun ⟨hk, hr⟩ ↦ by
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have he : e ⟨k, hkS⟩ = r := Fin.ext hr
      rw [← he, Equiv.symm_apply_apply],
     fun hk ↦ by
      subst hk
      exact ⟨(Finset.mem_filter.mp (e.symm r).2).2, congrArg Fin.val (e.apply_symm_apply r)⟩⟩
  have hcol_eq : ∀ r : Fin m, projDiagUnitaryCol P r = projGSCombined P (e.symm r).1 := fun r ↦ by
    unfold projDiagUnitaryCol; simp_rw [hcond_iff _ r]; simp
  have heig_eq : ∀ r : Fin m,
      projDiagEigen P r = if ((e.symm r).1 : ℕ) < m then 1 else 0 := fun r ↦ by
    unfold projDiagEigen
    have hrew : ∀ k : Fin (m + m),
        (projGSCombined P k ≠ 0 ∧ projGSRank P k = (r : ℕ) ∧ (k : ℕ) < m) ↔
          (k = (e.symm r).1 ∧ (k : ℕ) < m) := fun k ↦ by rw [← and_assoc, hcond_iff k r]
    simp_rw [hrew]
    rw [Finset.sum_eq_single (e.symm r).1 (fun k _ hk ↦ by simp [hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hlt : ((e.symm r).1 : ℕ) < m <;> simp [hlt]
  have hU_orth : (projDiagUnitary P)ᴴ * projDiagUnitary P = 1 := by
    ext r₁ r₂
    have hinner : ((projDiagUnitary P)ᴴ * projDiagUnitary P) r₁ r₂ =
        ⟪projDiagUnitaryCol P r₁, projDiagUnitaryCol P r₂⟫_ℂ := by
      simp [projDiagUnitary, Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    rw [hinner, hcol_eq, hcol_eq]
    let s₁ : {k : Fin (m + m) // projGSCombined P k ≠ 0} :=
      ⟨(e.symm r₁).1, (Finset.mem_filter.mp (e.symm r₁).2).2⟩
    let s₂ : {k : Fin (m + m) // projGSCombined P k ≠ 0} :=
      ⟨(e.symm r₂).1, (Finset.mem_filter.mp (e.symm r₂).2).2⟩
    have hs12 : s₁ = s₂ ↔ r₁ = r₂ :=
      ⟨fun h ↦ e.symm.injective (Subtype.ext (Subtype.mk.inj h)), fun h ↦ by subst h; rfl⟩
    have horth_ite := orthonormal_iff_ite.mp hw_orth s₁ s₂
    change ⟪projGSCombined P (e.symm r₁).1, projGSCombined P (e.symm r₂).1⟫_ℂ =
      if s₁ = s₂ then 1 else 0 at horth_ite
    rw [horth_ite]
    by_cases hr : r₁ = r₂ <;> simp [hs12, hr, Matrix.one_apply]
  have hPU : P * projDiagUnitary P =
      projDiagUnitary P * Matrix.diagonal (projDiagEigen P) := by
    ext i r; rw [Matrix.mul_diagonal]
    have hlhs : (P * projDiagUnitary P) i r =
        (Matrix.toEuclideanLin P (projDiagUnitaryCol P r)).ofLp i := rfl
    rw [hlhs, hcol_eq, hw_eig, heig_eq]
    split_ifs <;> simp [projDiagUnitary, hcol_eq]
  exact ⟨hU_orth, mul_eq_one_comm.mp hU_orth,
    fun r ↦ by rw [heig_eq]; split_ifs <;> simp,
    by rw [Matrix.mul_assoc, hPU, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul]⟩

private lemma ae_evalLInftyMatrixCircle_mul {m k l : ℕ}
    (A : LInftyMatrix m k) (B : LInftyMatrix k l) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle (A * B) t =
        evalLInftyMatrixCircle A t * evalLInftyMatrixCircle B t := by
  have hentry : ∀ (i : Fin m) (j : Fin l), ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle (A * B) t i j =
        (evalLInftyMatrixCircle A t * evalLInftyMatrixCircle B t) i j := by
    intro i j; simp only [evalLInftyMatrixCircle_apply, Matrix.mul_apply]
    have hsum : ∀ (s : Finset (Fin k)), ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        ((∑ r ∈ s, A i r * B r j : CircleLInfty) : UnitAddCircle → ℂ) t =
          ∑ r ∈ s, (A i r : UnitAddCircle → ℂ) t * (B r j : UnitAddCircle → ℂ) t := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht
        rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
      | @insert r s hr ih =>
        filter_upwards [ih, Lp.coeFn_add (A i r * B r j) (∑ q ∈ s, A i q * B q j),
          Lp.coeFn_mul (A i r) (B r j)] with t hih hadd hmul
        rw [Finset.sum_insert hr, Finset.sum_insert hr, hadd, Pi.add_apply, hmul, Pi.mul_apply, hih]
    exact hsum Finset.univ
  exact (MeasureTheory.ae_all_iff.mpr fun i ↦
    MeasureTheory.ae_all_iff.mpr fun j ↦ hentry i j).mono fun _ ht ↦
    Matrix.ext fun i j ↦ ht i j

private lemma ae_evalLInftyMatrixCircle_one {m : ℕ} :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle (1 : LInftyMatrix m m) t = 1 := by
  have hall : ∀ i r : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle (1 : LInftyMatrix m m) t i r =
        (1 : Matrix (Fin m) (Fin m) ℂ) i r := fun i r ↦ by
    by_cases hir : i = r
    · subst hir; simp only [evalLInftyMatrixCircle_apply, Matrix.one_apply_eq]
      exact Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1))
    · simp only [evalLInftyMatrixCircle_apply, Matrix.one_apply_ne hir]
      exact Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))
  exact (MeasureTheory.ae_all_iff.mpr fun i ↦
    MeasureTheory.ae_all_iff.mpr fun r ↦ hall i r).mono fun _ ht ↦
    Matrix.ext fun i r ↦ ht i r

private lemma lInftyMatrix_eq_iff_ae {m k : ℕ} (A B : LInftyMatrix m k) :
    A = B ↔ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle A t = evalLInftyMatrixCircle B t := by
  refine ⟨fun h ↦ by subst h; exact Filter.Eventually.of_forall fun _ ↦ rfl, fun hae ↦ ?_⟩
  refine Matrix.ext fun i j ↦ ?_; apply Lp.ext
  filter_upwards [hae] with t ht
  simpa only [evalLInftyMatrixCircle_apply] using congrFun (congrFun ht i) j

/-- **Kadison's measurable unitary diagonalization (`Ka84`, Theorem 3.19, lines 1154–1157)**:
for any self-adjoint projection matrix $\Theta \in (L^\infty)^{m \times m}$ ($\Theta^2 = \Theta$
and $\Theta^* = \Theta$), there exist measurable sets $E_1, \dots, E_m \subset \mathbb{T}$ and a
unitary matrix $V \in (L^\infty)^{m \times m}$ ($V^* V = V V^* = I_m$) such that
$V^* \Theta V = \mathrm{diag}(\chi_{E_1}, \dots, \chi_{E_m})$. -/
theorem exists_unitary_lInftyMatrix_conj_eq_diagonal_indicator {m : ℕ}
    (Θ : LInftyMatrix m m) (hidem : Θ * Θ = Θ) (hsa : Θᴴ = Θ) :
    ∃ (E : Fin m → Set UnitAddCircle) (hE : ∀ i : Fin m, MeasurableSet (E i))
      (V : LInftyMatrix m m),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        Vᴴ * Θ * V = Matrix.diagonal (fun i : Fin m ↦
          MeasureTheory.indicatorConstLp ∞ (hE i) (measure_ne_top _ (E i)) (1 : ℂ)) := by
  classical
  let P : UnitAddCircle → Matrix (Fin m) (Fin m) ℂ := evalLInftyProjSanitized Θ
  have hP_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), P t = evalLInftyMatrixCircle Θ t := by
    filter_upwards [ae_evalLInftyMatrixCircle_mul Θ Θ,
      ae_evalLInftyMatrixCircle_conjTranspose Θ] with t h1 h2
    exact evalLInftyProjSanitized_of_proj Θ t ⟨by rw [← h1, hidem], by rw [← h2, hsa]⟩
  have hP_proj : ∀ t : UnitAddCircle, P t * P t = P t ∧ (P t)ᴴ = P t :=
    evalLInftyProjSanitized_isProj Θ
  have hmeas_P : ∀ i j : Fin m, Measurable fun t : UnitAddCircle ↦ P t i j :=
    measurable_evalLInftyProjSanitized Θ
  have hmeas_w : ∀ k : Fin (m + m),
      Measurable fun t : UnitAddCircle ↦ projGSCombined (P t) k := by
    have hcolP : ∀ j : Fin m, Measurable fun t : UnitAddCircle ↦ projColVec (P t) j :=
      fun j ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ hmeas_P i j)
    have hcolQ : ∀ j : Fin m, Measurable fun t : UnitAddCircle ↦ projColVec (1 - P t) j :=
      fun j ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦
        measurable_const.sub (hmeas_P i j))
    intro k; unfold projGSCombined Fin.append
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp_rw [Fin.addCases_left]; exact Measurable.gramSchmidtNormed (𝕜 := ℂ) hcolP i
    · simp_rw [Fin.addCases_right]; exact Measurable.gramSchmidtNormed (𝕜 := ℂ) hcolQ j
  have hmeas_rank : ∀ k : Fin (m + m),
      Measurable fun t : UnitAddCircle ↦ projGSRank (P t) k := fun k ↦ by
    have hsum : (fun t : UnitAddCircle ↦ projGSRank (P t) k) =
        fun t ↦ ∑ l : Fin (m + m),
          if l < k ∧ projGSCombined (P t) l ≠ 0 then (1 : ℕ) else 0 := by
      ext t; unfold projGSRank; rw [Finset.card_filter]
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      Measurable.ite ((MeasurableSet.const (l < k)).inter
        ((measurableSet_eq_fun (hmeas_w l) measurable_const).compl))
        measurable_const measurable_const
  have hmeas_cond : ∀ (k : Fin (m + m)) (r : Fin m),
      MeasurableSet {t : UnitAddCircle |
        projGSCombined (P t) k ≠ 0 ∧ projGSRank (P t) k = (r : ℕ)} :=
    fun k r ↦ ((measurableSet_eq_fun (hmeas_w k) measurable_const).compl).inter
      (measurableSet_eq_fun (hmeas_rank k) measurable_const)
  have hmeas_U : ∀ i r : Fin m,
      Measurable fun t : UnitAddCircle ↦ projDiagUnitary (P t) i r := fun i r ↦
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp
      (Finset.measurable_sum Finset.univ fun k _ ↦
        Measurable.ite (hmeas_cond k r) (hmeas_w k) measurable_const))
  have hmem_U : ∀ i r : Fin m,
      MemLp (fun t : UnitAddCircle ↦ projDiagUnitary (P t) i r) ∞
        (AddCircle.haarAddCircle (T := 1)) := fun i r ↦ by
    refine MeasureTheory.memLp_top_of_bound (hmeas_U i r).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have h1 : ((projDiagUnitary (P t))ᴴ * projDiagUnitary (P t)) r r = 1 := by
      rw [(projDiagUnitary_props (hP_proj t).1 (hP_proj t).2).1, Matrix.one_apply_eq]
    have hnorm_col : ‖projDiagUnitaryCol (P t) r‖ ^ 2 = 1 := by
      have hinner : ((projDiagUnitary (P t))ᴴ * projDiagUnitary (P t)) r r =
          ⟪projDiagUnitaryCol (P t) r, projDiagUnitaryCol (P t) r⟫_ℂ := by
        simp only [projDiagUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hre := congrArg RCLike.re (hinner.symm.trans h1)
      rwa [inner_self_eq_norm_sq, RCLike.one_re] at hre
    calc ‖projDiagUnitary (P t) i r‖
        ≤ ‖projDiagUnitaryCol (P t) r‖ := PiLp.norm_apply_le (projDiagUnitaryCol (P t) r) i
      _ ≤ 1 := by nlinarith [norm_nonneg (projDiagUnitaryCol (P t) r)]
  let V : LInftyMatrix m m := Matrix.of fun i r ↦ (hmem_U i r).toLp _
  have hV_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle V t = projDiagUnitary (P t) :=
    (MeasureTheory.ae_all_iff.mpr fun i ↦
      MeasureTheory.ae_all_iff.mpr fun r ↦ (hmem_U i r).coeFn_toLp).mono fun _ ht ↦
      Matrix.ext fun i r ↦ by
        simpa only [evalLInftyMatrixCircle_apply, V, Matrix.of_apply] using ht i r
  let E : Fin m → Set UnitAddCircle := fun r ↦ {t | projDiagEigen (P t) r = 1}
  have hE : ∀ r : Fin m, MeasurableSet (E r) := fun r ↦
    measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun k _ ↦
      Measurable.ite (((measurableSet_eq_fun (hmeas_w k) measurable_const).compl).inter
        ((measurableSet_eq_fun (hmeas_rank k) measurable_const).inter
          (MeasurableSet.const ((k : ℕ) < m))))
        measurable_const measurable_const) measurable_const
  let D : LInftyMatrix m m := Matrix.diagonal fun r ↦
    MeasureTheory.indicatorConstLp ∞ (hE r) (measure_ne_top _ (E r)) (1 : ℂ)
  have hD_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalLInftyMatrixCircle D t = Matrix.diagonal (projDiagEigen (P t)) := by
    have hall : ∀ i r : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        evalLInftyMatrixCircle D t i r = Matrix.diagonal (projDiagEigen (P t)) i r := by
      intro i r
      by_cases hir : i = r
      · subst hir
        filter_upwards [MeasureTheory.indicatorConstLp_coeFn (s := E i)
          (hs := hE i) (hμs := measure_ne_top _ (E i)) (p := ∞) (c := (1 : ℂ))] with t ht
        simp only [evalLInftyMatrixCircle_apply, D, Matrix.diagonal_apply_eq, ht]
        rcases (projDiagUnitary_props (hP_proj t).1 (hP_proj t).2).2.2.1 i with h1 | h0
        · have htE : t ∈ E i := h1; rw [Set.indicator_of_mem htE, h1]
        · have htE : t ∉ E i := by change projDiagEigen (P t) i ≠ 1; rw [h0]; exact zero_ne_one
          rw [Set.indicator_of_notMem htE, h0]
      · simp only [evalLInftyMatrixCircle_apply, D, Matrix.diagonal_apply_ne _ hir]
        exact Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))
    exact (MeasureTheory.ae_all_iff.mpr fun i ↦
      MeasureTheory.ae_all_iff.mpr fun r ↦ hall i r).mono fun _ ht ↦
      Matrix.ext fun i r ↦ ht i r
  refine ⟨E, hE, V, ?_, ?_, ?_⟩
  · rw [lInftyMatrix_eq_iff_ae]
    filter_upwards [ae_evalLInftyMatrixCircle_mul (Vᴴ) V,
      ae_evalLInftyMatrixCircle_conjTranspose V, hV_ae, ae_evalLInftyMatrixCircle_one] with
      t hmul hct hVt h1t
    rw [hmul, hct, hVt, h1t, (projDiagUnitary_props (hP_proj t).1 (hP_proj t).2).1]
  · rw [lInftyMatrix_eq_iff_ae]
    filter_upwards [ae_evalLInftyMatrixCircle_mul V (Vᴴ),
      ae_evalLInftyMatrixCircle_conjTranspose V, hV_ae, ae_evalLInftyMatrixCircle_one] with
      t hmul hct hVt h1t
    rw [hmul, hct, hVt, h1t, (projDiagUnitary_props (hP_proj t).1 (hP_proj t).2).2.1]
  · rw [lInftyMatrix_eq_iff_ae]
    filter_upwards [ae_evalLInftyMatrixCircle_mul (Vᴴ * Θ) V,
      ae_evalLInftyMatrixCircle_mul (Vᴴ) Θ,
      ae_evalLInftyMatrixCircle_conjTranspose V, hV_ae, hP_ae, hD_ae] with
      t hmul1 hmul2 hct hVt hPt hDt
    rw [hmul1, hmul2, hct, hVt, ← hPt, hDt,
      (projDiagUnitary_props (hP_proj t).1 (hP_proj t).2).2.2.2]

private lemma matrixKerDim_le (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :
    matrixKerDim A ≤ m := by
  rw [matrixKerDim_def]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)

private lemma matrixKerDim_conj_unitary {m : ℕ} (A U : Matrix (Fin m) (Fin m) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    matrixKerDim (Uᴴ * A * U) = matrixKerDim A := by
  rw [matrixKerDim_def, matrixKerDim_def]
  let eU : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' U) (Matrix.toLin' (Uᴴ))
      (by rw [← Matrix.toLin'_mul, hU2, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hU1, Matrix.toLin'_one])
  have hker : ∀ x : Fin m → ℂ,
      x ∈ LinearMap.ker (Matrix.toLin' (Uᴴ * A * U)) ↔
        eU x ∈ LinearMap.ker (Matrix.toLin' A) := fun x ↦ by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply]
    change (Uᴴ * A * U) *ᵥ x = 0 ↔ A *ᵥ (U *ᵥ x) = 0
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrArg (fun v ↦ U *ᵥ v) h
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hU2, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_zero]
  exact LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨eU x.1, (hker x.1).mp x.2⟩
      invFun := fun y ↦ ⟨eU.symm y.1, (hker (eU.symm y.1)).mpr (by simp [eU, hU2])⟩
      left_inv := fun x ↦ Subtype.ext (eU.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eU.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eU x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul eU c x.1) }

private lemma matrixKerDim_diagonal {m : ℕ} (d : Fin m → ℂ) :
    matrixKerDim (Matrix.diagonal d) =
      (Finset.univ.filter fun i : Fin m ↦ d i = 0).card := by
  classical
  rw [matrixKerDim_def]
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ d i = 0
  have hmem_ker : ∀ x : Fin m → ℂ,
      x ∈ LinearMap.ker (Matrix.toLin' (Matrix.diagonal d)) ↔
        ∀ i : Fin m, i ∉ S → x i = 0 := fun x ↦ by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    refine ⟨fun h i hi ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
    · have hdi : d i ≠ 0 := by simpa [S] using hi
      have h1 := congrFun h i
      rw [Matrix.mulVec_diagonal, Pi.zero_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left hdi
    · rw [Matrix.mulVec_diagonal, Pi.zero_apply]
      by_cases hi : i ∈ S
      · rw [(Finset.mem_filter.mp hi).2, zero_mul]
      · rw [h i hi, mul_zero]
  let e : LinearMap.ker (Matrix.toLin' (Matrix.diagonal d)) ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun x i ↦ x.1 i.1
      invFun := fun y ↦ ⟨fun i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else 0,
        (hmem_ker _).mpr fun i hi ↦ by simp [hi]⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, (hmem_ker x.1).mp x.2 i hi])
      right_inv := fun y ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]

/-- **Theorem 3.6 (`minimum-double`, The bilateral frame number, lines 1142–1189)**: for any
closed doubly invariant subspace $\mathfrak{M} \subset (L^2)^m$ and
$\Theta \in (L^\infty)^{m \times m}$ satisfying $M_\Theta = P_{\mathfrak{M}^\perp}$,
$$\vartheta_-(U|_{\mathfrak{M}}) =
\mathrm{ess\,sup}_{t \in \mathbb{T}} (\dim \ker \Theta(t)).$$ -/
theorem bilateralFrameNumberNat_eq_essSup_matrixKerDim {m : ℕ}
    (M : Submodule ℂ (FinL2Space m)) (hM : IsFinDoublyInvariant M)
    [M.HasOrthogonalProjection] (Θ : LInftyMatrix m m)
    (hΘ : matrixMulOp Θ = Mᗮ.starProjection) :
    bilateralFrameNumberNat (restrictedVecBilateralShift hM) =
      essSup (fun t : UnitAddCircle ↦ matrixKerDim (evalLInftyMatrixCircle Θ t))
        (AddCircle.haarAddCircle (T := 1)) := by
  classical
  have : CompleteSpace M := hM.isClosed.completeSpace_coe
  set f : UnitAddCircle → ℕ := fun t ↦ matrixKerDim (evalLInftyMatrixCircle Θ t)
  set p : ℕ := essSup f (AddCircle.haarAddCircle (T := 1))
  have hf_bdd : IsBoundedUnder (· ≤ ·) (ae (AddCircle.haarAddCircle (T := 1))) f :=
    ⟨m, eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ matrixKerDim_le m _)⟩
  have hf_cobdd : IsCoboundedUnder (· ≤ ·) (ae (AddCircle.haarAddCircle (T := 1))) f :=
    ⟨0, fun a _ ↦ Nat.zero_le a⟩
  let σ : LInftyMatrix m m := 1 - Θ
  have hσ : matrixMulOp σ = M.starProjection := by
    rw [matrixMulOp_sub, matrixMulOp_one, hΘ, Submodule.starProjection_orthogonal, sub_sub_cancel]
  have h1_sub_σ : 1 - σ = Θ := sub_sub_cancel 1 Θ
  have hlow_all : ∀ k : ℕ,
      HasBilateralOrbitFrameOfCard (restrictedVecBilateralShift hM) k → p ≤ k := by
    intro k hk
    rcases hasBilateralOrbitFrameOfCard_iff.mp hk with ⟨g, A, B, hf_frame⟩
    obtain ⟨F, _, η, hη, hae⟩ :=
      (bilateralShift_orbit_isHilbertFrame_iff M hM σ hσ g).mp ⟨A, B, hf_frame⟩
    rw [h1_sub_σ] at hae
    have hae_le : f ≤ᵐ[AddCircle.haarAddCircle (T := 1)] fun _ ↦ k := by
      filter_upwards [hae] with t ht
      dsimp [f]; rw [matrixKerDim_def]
      let L : LinearMap.ker (Matrix.toLin' (evalLInftyMatrixCircle Θ t)) →ₗ[ℂ] (Fin k → ℂ) :=
        (Matrix.toLin' (evalLInftyMatrixCircle F t)ᴴ).comp (Submodule.subtype _)
      have hL_inj : Function.Injective L := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
        let c : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 x.1
        have hFc : Matrix.toEuclideanLin (evalLInftyMatrixCircle F t)ᴴ c = 0 := by
          ext j; exact congrFun hx j
        have hΘc : Matrix.toEuclideanLin (evalLInftyMatrixCircle Θ t) c = 0 := by
          ext i; exact congrFun x.2 i
        have hineq := ht c
        simp only [hFc, hΘc, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero] at hineq
        have hc0 : ‖c‖ = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hineq (sq_pos_of_pos hη))
            (sq_nonneg _))
        exact Subtype.ext (by simpa [c] using congrArg WithLp.ofLp (norm_eq_zero.mp hc0))
      exact (LinearMap.finrank_le_finrank_of_injective hL_inj).trans_eq (Module.finrank_fin_fun ℂ)
    exact essSup_le_of_ae_le k hae_le hf_cobdd
  have hΘ_idem : Θ * Θ = Θ := matrixMulOp_injective
    (by rw [← matrixMulOp_comp, hΘ]; exact Mᗮ.isIdempotentElem_starProjection.eq)
  have hΘ_sa : Θᴴ = Θ := matrixMulOp_injective (by
    rw [← adjoint_matrixMulOp, hΘ]
    ext1 x; apply ext_inner_right ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left, Mᗮ.inner_starProjection_left_eq_right])
  obtain ⟨E, hE, V, hV1, hV2, hVΘV⟩ :=
    exists_unitary_lInftyMatrix_conj_eq_diagonal_indicator Θ hΘ_idem hΘ_sa
  let D : LInftyMatrix m m := Matrix.diagonal fun i : Fin m ↦
    MeasureTheory.indicatorConstLp ∞ (hE i) (measure_ne_top _ (E i)) (1 : ℂ)
  have hS_meas : ∀ (i : Fin m) (r : Fin p),
      MeasurableSet {t : UnitAddCircle |
        t ∉ E i ∧ (Finset.univ.filter fun j : Fin m ↦ j < i ∧ t ∉ E j).card = (r : ℕ)} :=
    fun i r ↦ by
      have hsum : (fun t : UnitAddCircle ↦
          (Finset.univ.filter fun j : Fin m ↦ j < i ∧ t ∉ E j).card) =
          fun t ↦ ∑ j : Fin m, if j < i ∧ t ∉ E j then (1 : ℕ) else 0 := by
        ext t; rw [Finset.card_filter]
      exact (hE i).compl.inter (measurableSet_eq_fun (hsum ▸
        Finset.measurable_sum Finset.univ fun j _ ↦
          Measurable.ite ((MeasurableSet.const (j < i)).inter (hE j).compl)
            measurable_const measurable_const) measurable_const)
  let G : LInftyMatrix m p := Matrix.of fun i r ↦
    MeasureTheory.indicatorConstLp ∞ (hS_meas i r) (measure_ne_top _ _) (1 : ℂ)
  let F : LInftyMatrix m p := V * G
  let g_p : Fin p → M := fun r ↦
    ⟨matrixMulOp σ (finLInftyToL2 (fun i : Fin m ↦ F i r)),
      by rw [hσ]; exact M.starProjection_apply_mem _⟩
  have hp_frame : HasBilateralOrbitFrameOfCard (restrictedVecBilateralShift hM) p := by
    rw [hasBilateralOrbitFrameOfCard_iff]
    have hframe_p : ∃ A B : ℝ,
        IsHilbertFrame ℂ (bilateralOrbit (restrictedVecBilateralShift hM) g_p) A B := by
      refine (bilateralShift_orbit_isHilbertFrame_iff M hM σ hσ g_p).mpr
        ⟨F, fun _ ↦ rfl, 1, zero_lt_one, ?_⟩
      have hD_eval_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          evalLInftyMatrixCircle D t =
            Matrix.diagonal (fun i : Fin m ↦ (E i).indicator (1 : UnitAddCircle → ℂ) t) := by
        have hall : ∀ i j : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            evalLInftyMatrixCircle D t i j =
              Matrix.diagonal (fun r : Fin m ↦ (E r).indicator (1 : UnitAddCircle → ℂ) t) i j := by
          intro i j
          by_cases hij : i = j
          · subst hij; simp only [evalLInftyMatrixCircle_apply, D, Matrix.diagonal_apply_eq]
            exact MeasureTheory.indicatorConstLp_coeFn
          · simp only [evalLInftyMatrixCircle_apply, D, Matrix.diagonal_apply_ne _ hij]
            exact Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))
        exact (MeasureTheory.ae_all_iff.mpr fun i ↦
          MeasureTheory.ae_all_iff.mpr fun j ↦ hall i j).mono fun _ ht ↦
          Matrix.ext fun i j ↦ ht i j
      have hG_eval_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          ∀ (i : Fin m) (r : Fin p),
            evalLInftyMatrixCircle G t i r =
              if t ∉ E i ∧
                (Finset.univ.filter fun j : Fin m ↦ j < i ∧ t ∉ E j).card = (r : ℕ) then
                (1 : ℂ) else 0 := by
        refine MeasureTheory.ae_all_iff.mpr fun i ↦ MeasureTheory.ae_all_iff.mpr fun r ↦ ?_
        filter_upwards [MeasureTheory.indicatorConstLp_coeFn (s := _)
          (hs := hS_meas i r) (hμs := measure_ne_top _ _) (p := ∞) (c := (1 : ℂ))] with t ht
        simp only [evalLInftyMatrixCircle_apply, G, Matrix.of_apply, ht]
        by_cases hcond : t ∉ E i ∧
          (Finset.univ.filter fun j : Fin m ↦ j < i ∧ t ∉ E j).card = (r : ℕ) <;>
          simp [Set.indicator, hcond]
      rw [h1_sub_σ]
      filter_upwards [ae_le_essSup hf_bdd, ae_evalLInftyMatrixCircle_one,
        (lInftyMatrix_eq_iff_ae (Vᴴ * V) 1).mp hV1,
        (lInftyMatrix_eq_iff_ae (V * Vᴴ) 1).mp hV2,
        (lInftyMatrix_eq_iff_ae (Vᴴ * Θ * V) D).mp hVΘV,
        ae_evalLInftyMatrixCircle_mul (Vᴴ) V,
        ae_evalLInftyMatrixCircle_mul V (Vᴴ),
        ae_evalLInftyMatrixCircle_mul (Vᴴ * Θ) V,
        ae_evalLInftyMatrixCircle_mul (Vᴴ) Θ,
        ae_evalLInftyMatrixCircle_mul V G,
        ae_evalLInftyMatrixCircle_conjTranspose V,
        hD_eval_ae, hG_eval_ae] with
        t hfp h1t hVV1 hVV2 hVΘVt hmul_VV1 hmul_VV2 hmul_VΘV hmul_VΘ hmul_VG hVct hDt hGt c
      set Vt := evalLInftyMatrixCircle V t
      set Θt := evalLInftyMatrixCircle Θ t
      set Gt := evalLInftyMatrixCircle G t
      set dt : Fin m → ℂ := fun i ↦ (E i).indicator (1 : UnitAddCircle → ℂ) t
      have hVt1 : Vtᴴ * Vt = 1 := by rw [← hVct, ← hmul_VV1, hVV1, h1t]
      have hVt2 : Vt * Vtᴴ = 1 := by rw [← hVct, ← hmul_VV2, hVV2, h1t]
      have hVΘVt' : Vtᴴ * Θt * Vt = Matrix.diagonal dt := by
        rw [← hVct, ← hmul_VΘ, ← hmul_VΘV, hVΘVt, hDt]
      have hΘt_eq : Θt = Vt * Matrix.diagonal dt * Vtᴴ := by
        calc Θt = (Vt * Vtᴴ) * Θt * (Vt * Vtᴴ) := by rw [hVt2, Matrix.one_mul, Matrix.mul_one]
          _ = Vt * (Vtᴴ * Θt * Vt) * Vtᴴ := by simp only [Matrix.mul_assoc]
          _ = Vt * Matrix.diagonal dt * Vtᴴ := by rw [hVΘVt']
      let Z : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ t ∉ E i
      have hdt_zero_iff : ∀ i : Fin m, dt i = 0 ↔ i ∈ Z := fun i ↦ by
        simp only [dt, Z, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : t ∈ E i <;> simp [hi]
      have hZ_card : Z.card ≤ p := by
        have hker_eq : Z.card = f t := by
          rw [show Z = Finset.univ.filter fun i : Fin m ↦ dt i = 0 by ext i; simp [hdt_zero_iff],
            ← matrixKerDim_diagonal dt, ← hVΘVt', matrixKerDim_conj_unitary Θt Vt hVt1 hVt2]
        exact hker_eq ▸ hfp
      let b : EuclideanSpace ℂ (Fin m) := Matrix.toEuclideanLin (Vtᴴ) c
      have hU_norm : ∀ (U : Matrix (Fin m) (Fin m) ℂ), Uᴴ * U = 1 →
          ∀ x : EuclideanSpace ℂ (Fin m), ‖Matrix.toEuclideanLin U x‖ ^ 2 = ‖x‖ ^ 2 := by
        intro U hU x
        have hinner : ⟪Matrix.toEuclideanLin U x, Matrix.toEuclideanLin U x⟫_ℂ =
            ⟪x, Matrix.toEuclideanLin (Uᴴ * U) x⟫_ℂ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toEuclideanLin,
            Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            RCLike.star_def, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hU, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] at hinner
        have hre := congrArg RCLike.re hinner
        rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
      have hb_norm : ‖b‖ ^ 2 = ‖c‖ ^ 2 :=
        hU_norm (Vtᴴ) (by rw [Matrix.conjTranspose_conjTranspose, hVt2]) c
      have hFc_norm : ‖Matrix.toEuclideanLin (evalLInftyMatrixCircle F t)ᴴ c‖ ^ 2 =
          ‖Matrix.toEuclideanLin (Gtᴴ) b‖ ^ 2 := by
        have h1 : Matrix.toEuclideanLin (evalLInftyMatrixCircle F t)ᴴ c =
            Matrix.toEuclideanLin (Gtᴴ) b := by
          ext r
          change ((evalLInftyMatrixCircle F t)ᴴ *ᵥ c.ofLp) r = (Gtᴴ *ᵥ (Vtᴴ *ᵥ c.ofLp)) r
          rw [hmul_VG, Matrix.conjTranspose_mul, Matrix.mulVec_mulVec]
        rw [h1]
      have hΘc_norm : ‖Matrix.toEuclideanLin Θt c‖ ^ 2 =
          ‖Matrix.toEuclideanLin (Matrix.diagonal dt) b‖ ^ 2 := by
        rw [hΘt_eq]
        have hlin : Matrix.toEuclideanLin (Vt * Matrix.diagonal dt * Vtᴴ) c =
            Matrix.toEuclideanLin Vt (Matrix.toEuclideanLin (Matrix.diagonal dt) b) := by
          ext i
          change ((Vt * Matrix.diagonal dt * Vtᴴ) *ᵥ c.ofLp) i =
            (Vt *ᵥ (Matrix.diagonal dt *ᵥ (Vtᴴ *ᵥ c.ofLp))) i
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [hlin, hU_norm Vt hVt1]
      rw [one_pow, one_mul, hFc_norm, hΘc_norm, ← hb_norm,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hDb : ∀ i : Fin m,
          ‖(Matrix.toEuclideanLin (Matrix.diagonal dt) b).ofLp i‖ ^ 2 =
            if i ∈ Z then 0 else ‖b.ofLp i‖ ^ 2 := fun i ↦ by
        change ‖(Matrix.diagonal dt *ᵥ b.ofLp) i‖ ^ 2 = _
        rw [Matrix.mulVec_diagonal]
        by_cases hi : i ∈ Z
        · simp [hi, (hdt_zero_iff i).mpr hi]
        · have htE : t ∈ E i := by
            by_contra hnot; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)
          simp [hi, dt, htE]
      simp_rw [hDb]
      have hsplit : (∑ i : Fin m, ‖b.ofLp i‖ ^ 2) =
          (∑ i : Fin m, if i ∈ Z then ‖b.ofLp i‖ ^ 2 else 0) +
          (∑ i : Fin m, if i ∈ Z then 0 else ‖b.ofLp i‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ Z <;> simp [hi]
      rw [hsplit]; gcongr
      rw [← Finset.sum_filter, show Finset.filter (· ∈ Z) Finset.univ = Z by ext i; simp]
      let emb : Z → Fin p := fun i ↦
        ⟨(Z.filter (· < i.1)).card, (card_filter_lt_lt_card i.2).trans_le hZ_card⟩
      have hemb_inj : Function.Injective emb := by
        rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ h12
        exact Subtype.ext (card_filter_lt_injOn Z hi₁ hi₂ (Fin.mk.inj h12))
      have hGb_at : ∀ i : Z,
          ‖(Matrix.toEuclideanLin (Gtᴴ) b).ofLp (emb i)‖ ^ 2 = ‖b.ofLp i.1‖ ^ 2 := by
        rintro ⟨i, hiZ⟩
        change ‖(Gtᴴ *ᵥ b.ofLp) (emb ⟨i, hiZ⟩)‖ ^ 2 = ‖b.ofLp i‖ ^ 2
        have hval : (Gtᴴ *ᵥ b.ofLp) (emb ⟨i, hiZ⟩) = b.ofLp i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
          rw [Finset.sum_eq_single i]
          · have hcond : t ∉ E i ∧
                (Finset.univ.filter fun j : Fin m ↦ j < i ∧ t ∉ E j).card =
                  (emb ⟨i, hiZ⟩ : ℕ) :=
              ⟨(Finset.mem_filter.mp hiZ).2, by dsimp [emb]; congr 1; ext j; simp [Z, and_comm]⟩
            rw [hGt i (emb ⟨i, hiZ⟩)]
            simp [hcond]
          · intro k _ hki
            have hnot : ¬ (t ∉ E k ∧
                (Finset.univ.filter fun j : Fin m ↦ j < k ∧ t ∉ E j).card =
                  (emb ⟨i, hiZ⟩ : ℕ)) := by
              rintro ⟨hkE, hcard_k⟩
              have hkZ : k ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkE⟩
              have hfeq : (Finset.univ.filter fun j : Fin m ↦ j < k ∧ t ∉ E j) =
                  Z.filter (· < k) := by
                ext j; simp [Z, and_comm]
              rw [hfeq] at hcard_k
              exact hki (card_filter_lt_injOn Z hkZ hiZ hcard_k)
            rw [hGt k (emb ⟨i, hiZ⟩)]
            simp [hnot]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hval]
      have hsum_Z : (∑ i ∈ Z, ‖b.ofLp i‖ ^ 2) =
          ∑ r ∈ Finset.univ.image emb, ‖(Matrix.toEuclideanLin (Gtᴴ) b).ofLp r‖ ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ hxy ↦ hemb_inj hxy), ← Finset.sum_coe_sort Z]
        exact Finset.sum_congr rfl fun i _ ↦ (hGb_at i).symm
      rw [hsum_Z]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    obtain ⟨A, B, hAB⟩ := hframe_p
    exact ⟨g_p, A, B, hAB⟩
  rw [bilateralFrameNumberNat_def]
  exact le_antisymm (Nat.sInf_le hp_frame)
    (le_csInf ⟨p, hp_frame⟩ fun k hk ↦ hlow_all k hk)

end Papers.arxiv_2203_01301
