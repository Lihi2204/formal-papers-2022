module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "IID Time Series
   Testing", arXiv:2203.10405, https://arxiv.org/abs/2203.10405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10405.MainCLTs
public import Papers.arxiv_2203_10405.WhitenedMatrixSlutsky

/-!
# Whitened CLTs and Portmanteau Statistical Tests (Lemma 4, Theorem 5, Corollaries 6–8)

This module completes the formalization of Andrey Sarantsev, *"IID Time Series Testing"*
(`arXiv:2203.10405v2`, Sections 2.2 and 3, `testing.tex:226-378`) under standard Lean axioms:

1. **Lemma 4 (`\label{lemma:CLT-iid}`, `testing.tex:228-243`)**:
   `tendstoInDistribution_whitened_empiricalCovMultiVec` and
   `tendstoInDistribution_whitened_empiricalCorrMultiVec` (together with their canonical
   square-root inverse whitening specializations).
2. **Theorem 5 (`\label{thm:empirical}`, `testing.tex:250-268`)**:
   `tendstoInDistribution_estimated_whitened_empiricalCovMultiVec` and
   `tendstoInDistribution_estimated_whitened_empiricalCorrMultiVec` (both for arbitrary
   continuous whitening maps `IsContinuousWhiteningMap Φ` and for `canonicalWhiteningMap`).
3. **Corollary 6 (`\label{cor:iid}`, `testing.tex:276-296`)**:
   `tendstoInDistribution_boxPierceStat`, showing $\mathbb{T}_N \Rightarrow \chi^2_{m^2 K}$.
4. **Corollary 7 (`\label{cor:iid-Ljung}`, `testing.tex:304-330`)**:
   `tendstoInDistribution_ljungBoxStat`, showing $\mathbb{L}_N \Rightarrow \chi^2_{m^2 K}$
   for any $c > 0$.
5. **Corollary 8 (`\label{cor:test-general}`, `testing.tex:353-375`)**:
   `tendstoInDistribution_generalBoxPierceCorrStat`,
   `tendstoInDistribution_generalLjungBoxCorrStat`,
   `tendstoInDistribution_generalBoxPierceCovStat`, and
   `tendstoInDistribution_generalLjungBoxCovStat`, showing all four general whitened
   Box–Pierce and Ljung–Box test statistics converge in distribution to $\chi^2_{m^2 K}$.
6. **Remark 2 and Trigonometric Specializations & End-to-End Non-Vacuity**:
   specializations of Corollaries 6 and 7 to `simpleTestFunctions` ($f_1(x)=x, f_2(x)=|x|$)
   and `trigTestFunctions` ($f_1(x)=\sin(ax), f_2(x)=\cos(ax)$), and a complete joint
   intended-domain non-vacuity verification on the infinite-product standard Gaussian process
   `stdGaussianIIDProcess` showing strict positive-definiteness of $\mathcal{Q}$ and
   $\mathcal{C}$ and instantiating all main limit theorems.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix Kronecker NNReal

namespace Papers.arxiv_2203_10405

variable {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MeasurableSpace Ω'] {P' : Measure Ω'}

/-! ### 1. Matrix Measurability, Symmetry, and Positivity Helpers -/

section Helpers

private lemma aemeasurable_empiricalZeroLagCovMatrix
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (N : ℕ) :
    AEMeasurable (empiricalZeroLagCovMatrix X f N) P := by
  refine aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ ?_
  have hfun : (fun ω ↦ empiricalZeroLagCovMatrix X f N ω i j) =
      empiricalCrossCov X (f i) (f j) N 0 := by
    ext ω; exact empiricalZeroLagCovMatrix_apply X f N ω i j
  rw [hfun]
  exact aemeasurable_empiricalCrossCov hX (hf.measurable i) (hf.measurable j) N 0

private lemma aemeasurable_empiricalZeroLagCorrMatrix
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (N : ℕ) :
    AEMeasurable (empiricalZeroLagCorrMatrix X f N) P := by
  refine aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ ?_
  have hfun : (fun ω ↦ empiricalZeroLagCorrMatrix X f N ω i j) =
      fun ω ↦ empiricalCrossCov X (f i) (f j) N 0 ω /
        (empiricalStdDev X (f i) N ω * empiricalStdDev X (f j) N ω) := by
    ext ω
    rw [empiricalZeroLagCorrMatrix_apply, empiricalCrossCorr_apply]
  rw [hfun]
  exact (aemeasurable_empiricalCrossCov hX (hf.measurable i) (hf.measurable j) N 0).div
    ((aemeasurable_empiricalStdDev hX (hf.measurable i) N).mul
      (aemeasurable_empiricalStdDev hX (hf.measurable j) N))

private lemma pos_theoreticalVar_of_posDef_theoreticalCorrMatrix
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hC : (theoreticalCorrMatrix X P f).PosDef) (i : Fin m) :
    0 < theoreticalVar X P (f i) := by
  have hdiag : 0 < theoreticalCorrMatrix X P f i i := hC.diag_pos
  rw [theoreticalCorrMatrix_apply, theoreticalCorr_def] at hdiag
  have hnonneg : 0 ≤ theoreticalVar X P (f i) := by
    rw [theoreticalVar_def]; exact variance_nonneg _ P
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · exfalso
    have hs0 : theoreticalStdDev X P (f i) = 0 := by
      rw [theoreticalStdDev_def, ← h0, Real.sqrt_zero]
    rw [hs0, mul_zero, div_zero] at hdiag
    exact lt_irrefl 0 hdiag
  · exact hpos

private lemma measurable_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun A : Matrix ι ι ℝ ↦ A⁻¹) := by
  have hfun : (fun A : Matrix ι ι ℝ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfun]
  have hdet_cont : Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) := continuous_id.matrix_det
  have hdet : Measurable (fun A : Matrix ι ι ℝ ↦ (A.det)⁻¹) :=
    measurable_inv.comp hdet_cont.measurable
  have hadj : Measurable (fun A : Matrix ι ι ℝ ↦ A.adjugate) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hentry : (fun A : Matrix ι ι ℝ ↦ A.adjugate i j) =
        fun A ↦ (A.updateRow j (Pi.single i 1)).det := by
      ext A; exact Matrix.adjugate_apply A i j
    rw [hentry]
    refine hdet_cont.measurable.comp ?_
    refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
    by_cases hr : r = j
    · subst hr
      have hc : (fun A : Matrix ι ι ℝ ↦ A.updateRow r (Pi.single i 1) r c) =
          fun _ ↦ (Pi.single i (1 : ℝ) : ι → ℝ) c := by
        ext A; simp [Matrix.updateRow_self]
      rw [hc]; exact measurable_const
    · have hc : (fun A : Matrix ι ι ℝ ↦ A.updateRow j (Pi.single i 1) r c) =
          fun A ↦ A r c := by
        ext A; simp [Matrix.updateRow_ne hr]
      rw [hc]
      exact (measurable_pi_apply c).comp (measurable_pi_apply r)
  exact hdet.smul hadj

private lemma aemeasurable_empiricalLimitingCorrMatrix
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (N : ℕ) :
    AEMeasurable (empiricalLimitingCorrMatrix X f N) P := by
  refine aemeasurable_pi_iff.mpr fun p ↦ aemeasurable_pi_iff.mpr fun q ↦ ?_
  have hfun : (fun ω ↦ empiricalLimitingCorrMatrix X f N ω p q) =
      fun ω ↦ empiricalZeroLagCorrMatrix X f N ω p.1 q.1 *
        empiricalZeroLagCorrMatrix X f N ω p.2 q.2 := by
    ext ω; rw [empiricalLimitingCorrMatrix_def, Matrix.kroneckerMap_apply]
  rw [hfun]
  have hC := aemeasurable_empiricalZeroLagCorrMatrix hX hf N
  exact ((measurable_pi_apply q.1).comp (measurable_pi_apply p.1) |>.comp_aemeasurable hC).mul
    ((measurable_pi_apply q.2).comp (measurable_pi_apply p.2) |>.comp_aemeasurable hC)

private lemma aemeasurable_empiricalLimitingCovMatrix
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (N : ℕ) :
    AEMeasurable (empiricalLimitingCovMatrix X f N) P := by
  refine aemeasurable_pi_iff.mpr fun p ↦ aemeasurable_pi_iff.mpr fun q ↦ ?_
  have hfun : (fun ω ↦ empiricalLimitingCovMatrix X f N ω p q) =
      fun ω ↦ empiricalZeroLagCovMatrix X f N ω p.1 q.1 *
        empiricalZeroLagCovMatrix X f N ω p.2 q.2 := by
    ext ω; rw [empiricalLimitingCovMatrix_def, Matrix.kroneckerMap_apply]
  rw [hfun]
  have hQ := aemeasurable_empiricalZeroLagCovMatrix hX hf N
  exact ((measurable_pi_apply q.1).comp (measurable_pi_apply p.1) |>.comp_aemeasurable hQ).mul
    ((measurable_pi_apply q.2).comp (measurable_pi_apply p.2) |>.comp_aemeasurable hQ)

private lemma aemeasurable_empiricalCorrVec_ofLp
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (N k : ℕ) :
    AEMeasurable (fun ω ↦ (empiricalCorrVec X f N k ω).ofLp) P := by
  refine aemeasurable_pi_iff.mpr fun p ↦ ?_
  have hfun : (fun ω ↦ (empiricalCorrVec X f N k ω).ofLp p) =
      fun ω ↦ empiricalCrossCov X (f p.1) (f p.2) N k ω /
        (empiricalStdDev X (f p.1) N ω * empiricalStdDev X (f p.2) N ω) := by
    ext ω; rw [empiricalCorrVec_apply, empiricalCrossCorr_apply]
  rw [hfun]
  exact (aemeasurable_empiricalCrossCov hX (hf.measurable p.1) (hf.measurable p.2) N k).div
    ((aemeasurable_empiricalStdDev hX (hf.measurable p.1) N).mul
      (aemeasurable_empiricalStdDev hX (hf.measurable p.2) N))

private lemma aemeasurable_empiricalCovVec_ofLp
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (N k : ℕ) :
    AEMeasurable (fun ω ↦ (empiricalCovVec X f N k ω).ofLp) P := by
  refine aemeasurable_pi_iff.mpr fun p ↦ ?_
  have hfun : (fun ω ↦ (empiricalCovVec X f N k ω).ofLp p) =
      empiricalCrossCov X (f p.1) (f p.2) N k := by
    ext ω; rw [empiricalCovVec_apply]
  rw [hfun]
  exact aemeasurable_empiricalCrossCov hX (hf.measurable p.1) (hf.measurable p.2) N k

private lemma aemeasurable_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Ω → Matrix ι ι ℝ} {v : Ω → ι → ℝ}
    (hM : AEMeasurable M P) (hv : AEMeasurable v P) :
    AEMeasurable (fun ω ↦ v ω ⬝ᵥ (M ω)⁻¹.mulVec (v ω)) P := by
  have hMinv : AEMeasurable (fun ω ↦ (M ω)⁻¹) P := measurable_matrix_inv.comp_aemeasurable hM
  have hfun : (fun ω ↦ v ω ⬝ᵥ (M ω)⁻¹.mulVec (v ω)) =
      fun ω ↦ ∑ p : ι, v ω p * ∑ q : ι, (M ω)⁻¹ p q * v ω q := by
    ext ω; simp only [dotProduct, Matrix.mulVec]
  rw [hfun]
  refine Finset.aemeasurable_fun_sum _ fun p _ ↦ ?_
  refine ((measurable_pi_apply p).comp_aemeasurable hv).mul ?_
  refine Finset.aemeasurable_fun_sum _ fun q _ ↦ ?_
  exact (((measurable_pi_apply q).comp (measurable_pi_apply p)).comp_aemeasurable hMinv).mul
    ((measurable_pi_apply q).comp_aemeasurable hv)

private lemma aemeasurable_generalBoxPierceCorrStat
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (K N : ℕ) :
    AEMeasurable (generalBoxPierceCorrStat X f K N) P := by
  have hfun : generalBoxPierceCorrStat X f K N = fun ω ↦ (N : ℝ) * ∑ k ∈ Finset.Icc 1 K,
      (empiricalCorrVec X f N k ω).ofLp ⬝ᵥ
        (empiricalLimitingCorrMatrix X f N ω)⁻¹.mulVec (empiricalCorrVec X f N k ω).ofLp := by
    ext ω; exact generalBoxPierceCorrStat_def X f K N ω
  rw [hfun]
  refine (Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_).const_mul _
  exact aemeasurable_quadForm (aemeasurable_empiricalLimitingCorrMatrix hX hf N)
    (aemeasurable_empiricalCorrVec_ofLp hX hf N k)

private lemma aemeasurable_generalLjungBoxCorrStat
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (c : ℝ) (K N : ℕ) :
    AEMeasurable (generalLjungBoxCorrStat X f c K N) P := by
  have hfun : generalLjungBoxCorrStat X f c K N = fun ω ↦
      (N : ℝ) * ((N : ℝ) + c) * ∑ k ∈ Finset.Icc 1 K,
        ((N : ℝ) - (k : ℝ))⁻¹ * ((empiricalCorrVec X f N k ω).ofLp ⬝ᵥ
          (empiricalLimitingCorrMatrix X f N ω)⁻¹.mulVec (empiricalCorrVec X f N k ω).ofLp) := by
    ext ω; exact generalLjungBoxCorrStat_def X f c K N ω
  rw [hfun]
  refine (Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_).const_mul _
  exact (aemeasurable_quadForm (aemeasurable_empiricalLimitingCorrMatrix hX hf N)
    (aemeasurable_empiricalCorrVec_ofLp hX hf N k)).const_mul _

private lemma aemeasurable_generalBoxPierceCovStat
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (K N : ℕ) :
    AEMeasurable (generalBoxPierceCovStat X f K N) P := by
  have hfun : generalBoxPierceCovStat X f K N = fun ω ↦ (N : ℝ) * ∑ k ∈ Finset.Icc 1 K,
      (empiricalCovVec X f N k ω).ofLp ⬝ᵥ
        (empiricalLimitingCovMatrix X f N ω)⁻¹.mulVec (empiricalCovVec X f N k ω).ofLp := by
    ext ω; exact generalBoxPierceCovStat_def X f K N ω
  rw [hfun]
  refine (Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_).const_mul _
  exact aemeasurable_quadForm (aemeasurable_empiricalLimitingCovMatrix hX hf N)
    (aemeasurable_empiricalCovVec_ofLp hX hf N k)

private lemma aemeasurable_generalLjungBoxCovStat
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (c : ℝ) (K N : ℕ) :
    AEMeasurable (generalLjungBoxCovStat X f c K N) P := by
  have hfun : generalLjungBoxCovStat X f c K N = fun ω ↦
      (N : ℝ) * ((N : ℝ) + c) * ∑ k ∈ Finset.Icc 1 K,
        ((N : ℝ) - (k : ℝ))⁻¹ * ((empiricalCovVec X f N k ω).ofLp ⬝ᵥ
          (empiricalLimitingCovMatrix X f N ω)⁻¹.mulVec (empiricalCovVec X f N k ω).ofLp) := by
    ext ω; exact generalLjungBoxCovStat_def X f c K N ω
  rw [hfun]
  refine (Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_).const_mul _
  exact (aemeasurable_quadForm (aemeasurable_empiricalLimitingCovMatrix hX hf N)
    (aemeasurable_empiricalCovVec_ofLp hX hf N k)).const_mul _

private lemma aemeasurable_ljungBoxStat
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (c : ℝ) (K N : ℕ) :
    AEMeasurable (ljungBoxStat X f c K N) P := by
  have hfun : ljungBoxStat X f c K N = fun ω ↦ (N : ℝ) * ((N : ℝ) + c) *
      ∑ k ∈ Finset.Icc 1 K,
        (∑ p : Fin m × Fin m, ((empiricalCorrVec X f N k ω).ofLp p) ^ 2) /
          ((N : ℝ) - (k : ℝ)) := by
    ext ω
    rw [ljungBoxStat_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hfun]
  refine (Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_).const_mul _
  refine (Finset.aemeasurable_fun_sum _ fun p _ ↦ ?_).div_const _
  exact ((measurable_pi_apply p).comp_aemeasurable
    (aemeasurable_empiricalCorrVec_ofLp hX hf N k)).pow_const 2

private lemma sum_fin_succ_eq_sum_Icc' {α : Type*} [AddCommMonoid α] (K : ℕ) (g : ℕ → α) :
    ∑ k : Fin K, g (k.1 + 1) = ∑ j ∈ Finset.Icc 1 K, g j := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1)) K]
  refine Finset.sum_nbij (· + 1) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_range, Finset.mem_Icc] at ha ⊢; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hb
    exact ⟨b - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩

private lemma card_prod_fin_cast (m K : ℕ) :
    (Fintype.card (Fin K × (Fin m × Fin m)) : ℝ) = ((m ^ 2 * K : ℕ) : ℝ) := by
  have hnat : Fintype.card (Fin K × (Fin m × Fin m)) = m ^ 2 * K := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  exact congrArg Nat.cast hnat

end Helpers

/-! ### 2. Lemma 4 and Theorem 5 (Whitened Empirical CLTs) -/

section WhitenedCLTs

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

private lemma empiricalCovMultiVec_clt_kronecker
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • empiricalCovMultiVec X f K N ω)
      atTop (id : EuclideanSpace ℝ (Fin K × (Fin m × Fin m)) → _) (fun _ ↦ P)
      (multivariateGaussian 0 ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ
        (theoreticalCovMatrix X P f ⊗ₖ theoreticalCovMatrix X P f))) := by
  have h1 := tendstoInDistribution_empiricalCovMultiVec K hX hf
    (Z := id) (P' := multivariateGaussian 0
      ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCovMatrix X P f))
    ⟨aemeasurable_id, Measure.map_id⟩
  rwa [limitingCovMatrix_eq_kronecker] at h1

private lemma empiricalCorrMultiVec_clt_kronecker
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hvar : ∀ i : Fin m, 0 < theoreticalVar X P (f i)) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • empiricalCorrMultiVec X f K N ω)
      atTop (id : EuclideanSpace ℝ (Fin K × (Fin m × Fin m)) → _) (fun _ ↦ P)
      (multivariateGaussian 0 ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ
        (theoreticalCorrMatrix X P f ⊗ₖ theoreticalCorrMatrix X P f))) := by
  have h1 := tendstoInDistribution_empiricalCorrMultiVec K hX hf hvar
    (Z := id) (P' := multivariateGaussian 0
      ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ limitingCorrMatrix X P f))
    ⟨aemeasurable_id, Measure.map_id⟩
  rwa [limitingCorrMatrix_eq_kronecker] at h1

/-- **Lemma 4 (covariance form, `\label{lemma:CLT-iid}`, eq. (15), `testing.tex:228-243`)**:
under the null hypothesis (`IsIIDTimeSeries X P`), Assumption 1 (`HasFiniteFourthMoments X P f`),
positive definiteness of $\mathcal{Q}$, and any continuous whitening map
`IsContinuousWhiteningMap Φ` satisfying
$\Phi(\mathcal{Q}) \mathcal{Q} \Phi(\mathcal{Q})^\top = I_m$,
the whitened scaled empirical covariance vector converges in distribution to
$\mathcal{N}_{m^2 K}(\mathbf{0}, I_{m^2 K})$. -/
theorem tendstoInDistribution_whitened_empiricalCovMultiVec
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hQ : (theoreticalCovMatrix X P f).PosDef)
    {Φ : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hΦ : IsContinuousWhiteningMap Φ)
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • whitenedMultiVec (Φ (theoreticalCovMatrix X P f))
        (empiricalCovMultiVec X f K N ω))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_whitenedMultiVec_of_clt (empiricalCovMultiVec_clt_kronecker K hX hf)
    ⟨aemeasurable_id, Measure.map_id⟩ hQ.posSemidef
    (((isContinuousWhiteningMap_iff Φ).mp hΦ).2 (theoreticalCovMatrix X P f) hQ).2.2 hZ

/-- **Lemma 4 (covariance form with canonical whitening $\Phi(A) = (A^{1/2})^{-1}$)**
(`testing.tex:226-243`), obtained directly from
`tendstoInDistribution_whitened_empiricalCovMultiVec` and
`isContinuousWhiteningMap_canonicalWhiteningMap`. -/
theorem tendstoInDistribution_canonical_whitened_empiricalCovMultiVec
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hQ : (theoreticalCovMatrix X P f).PosDef)
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) •
        whitenedMultiVec (canonicalWhiteningMap (theoreticalCovMatrix X P f))
          (empiricalCovMultiVec X f K N ω))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_whitened_empiricalCovMultiVec K hX hf hQ
    isContinuousWhiteningMap_canonicalWhiteningMap hZ

/-- **Lemma 4 (correlation form, `\label{lemma:CLT-iid}`, eq. (16), `testing.tex:228-243`)**:
under the null hypothesis (`IsIIDTimeSeries X P`), Assumption 1 (`HasFiniteFourthMoments X P f`),
positive definiteness of $\mathcal{C}$, and any continuous whitening map
`IsContinuousWhiteningMap Φ`, the whitened scaled empirical correlation vector converges in
distribution to $\mathcal{N}_{m^2 K}(\mathbf{0}, I_{m^2 K})$. -/
theorem tendstoInDistribution_whitened_empiricalCorrMultiVec
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hC : (theoreticalCorrMatrix X P f).PosDef)
    {Φ : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hΦ : IsContinuousWhiteningMap Φ)
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • whitenedMultiVec (Φ (theoreticalCorrMatrix X P f))
        (empiricalCorrMultiVec X f K N ω))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_whitenedMultiVec_of_clt
    (empiricalCorrMultiVec_clt_kronecker K hX hf
      (pos_theoreticalVar_of_posDef_theoreticalCorrMatrix hC))
    ⟨aemeasurable_id, Measure.map_id⟩ hC.posSemidef
    (((isContinuousWhiteningMap_iff Φ).mp hΦ).2 (theoreticalCorrMatrix X P f) hC).2.2 hZ

/-- **Lemma 4 (correlation form with canonical whitening $\Phi(A) = (A^{1/2})^{-1}$)**
(`testing.tex:226-243`), obtained directly from
`tendstoInDistribution_whitened_empiricalCorrMultiVec` and
`isContinuousWhiteningMap_canonicalWhiteningMap`. -/
theorem tendstoInDistribution_canonical_whitened_empiricalCorrMultiVec
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hC : (theoreticalCorrMatrix X P f).PosDef)
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) •
        whitenedMultiVec (canonicalWhiteningMap (theoreticalCorrMatrix X P f))
          (empiricalCorrMultiVec X f K N ω))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_whitened_empiricalCorrMultiVec K hX hf hC
    isContinuousWhiteningMap_canonicalWhiteningMap hZ

/-- **Theorem 5 (covariance form, `\label{thm:empirical}`, eq. (17), `testing.tex:250-268`)**:
replacing $\mathcal{Q}$ by its empirical estimate $\hat{\mathcal{Q}}_N$ in Lemma 4 preserves
convergence in distribution to $\mathcal{N}_{m^2 K}(\mathbf{0}, I_{m^2 K})$ for every continuous
whitening map `IsContinuousWhiteningMap Φ`. -/
theorem tendstoInDistribution_estimated_whitened_empiricalCovMultiVec
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hQ : (theoreticalCovMatrix X P f).PosDef)
    {Φ : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hΦ : IsContinuousWhiteningMap Φ)
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • whitenedMultiVec (Φ (empiricalZeroLagCovMatrix X f N ω))
        (empiricalCovMultiVec X f K N ω))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_estimated_whitenedMultiVec_of_isContinuousWhiteningMap
    (empiricalCovMultiVec_clt_kronecker K hX hf) ⟨aemeasurable_id, Measure.map_id⟩ hQ hΦ
    (aemeasurable_empiricalZeroLagCovMatrix hX hf)
    (isSymm_empiricalZeroLagCovMatrix (X := X) (f := f))
    (tendsto_empiricalZeroLagCovMatrix_ae hX hf) hZ

/-- **Theorem 5 (covariance form with canonical whitening $\Phi(A) = (A^{1/2})^{-1}$)**
(`testing.tex:226, 250-268`), obtained directly from
`tendstoInDistribution_estimated_whitened_empiricalCovMultiVec` and
`isContinuousWhiteningMap_canonicalWhiteningMap`. -/
theorem tendstoInDistribution_estimated_canonical_whitened_empiricalCovMultiVec
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hQ : (theoreticalCovMatrix X P f).PosDef)
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) •
        whitenedMultiVec (canonicalWhiteningMap (empiricalZeroLagCovMatrix X f N ω))
          (empiricalCovMultiVec X f K N ω))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_estimated_whitened_empiricalCovMultiVec K hX hf hQ
    isContinuousWhiteningMap_canonicalWhiteningMap hZ

/-- **Theorem 5 (correlation form, `\label{thm:empirical}`, eq. (18), `testing.tex:250-268`)**:
replacing $\mathcal{C}$ by its empirical estimate $\hat{\mathcal{C}}_N$ in Lemma 4 preserves
convergence in distribution to $\mathcal{N}_{m^2 K}(\mathbf{0}, I_{m^2 K})$ for every continuous
whitening map `IsContinuousWhiteningMap Φ`. -/
theorem tendstoInDistribution_estimated_whitened_empiricalCorrMultiVec
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hC : (theoreticalCorrMatrix X P f).PosDef)
    {Φ : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hΦ : IsContinuousWhiteningMap Φ)
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • whitenedMultiVec (Φ (empiricalZeroLagCorrMatrix X f N ω))
        (empiricalCorrMultiVec X f K N ω))
      atTop Z (fun _ ↦ P) P' :=
  have hvar := pos_theoreticalVar_of_posDef_theoreticalCorrMatrix hC
  tendstoInDistribution_estimated_whitenedMultiVec_of_isContinuousWhiteningMap
    (empiricalCorrMultiVec_clt_kronecker K hX hf hvar) ⟨aemeasurable_id, Measure.map_id⟩ hC hΦ
    (aemeasurable_empiricalZeroLagCorrMatrix hX hf)
    (isSymm_empiricalZeroLagCorrMatrix (X := X) (f := f))
    (tendsto_empiricalZeroLagCorrMatrix_ae hX hf hvar) hZ

/-- **Theorem 5 (correlation form with canonical whitening $\Phi(A) = (A^{1/2})^{-1}$)**
(`testing.tex:226, 250-268`), obtained directly from
`tendstoInDistribution_estimated_whitened_empiricalCorrMultiVec` and
`isContinuousWhiteningMap_canonicalWhiteningMap`. -/
theorem tendstoInDistribution_estimated_canonical_whitened_empiricalCorrMultiVec
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hC : (theoreticalCorrMatrix X P f).PosDef)
    {Z : Ω' → EuclideanSpace ℝ (Fin K × (Fin m × Fin m))}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) •
        whitenedMultiVec (canonicalWhiteningMap (empiricalZeroLagCorrMatrix X f N ω))
          (empiricalCorrMultiVec X f K N ω))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_estimated_whitened_empiricalCorrMultiVec K hX hf hC
    isContinuousWhiteningMap_canonicalWhiteningMap hZ

end WhitenedCLTs

/-! ### 3. Corollaries 6, 7, and 8 (Chi-Squared Portmanteau Tests) -/

section ChiSquaredTests

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- **Corollary 6 (`\label{cor:iid}`, `testing.tex:276-296`)**:
under the assumptions of Lemma 3 (null hypothesis `IsIIDTimeSeries X P`, Assumption 1
`HasFiniteFourthMoments X P f`, positive marginal variances $Q(f_i) > 0$, and zero off-diagonal
covariances $Q(f_i, f_j) = 0$ for $i \ne j$), the Box–Pierce type statistic $\mathbb{T}_N$
converges in distribution to $\chi^2_{m^2 K}$. -/
theorem tendstoInDistribution_boxPierceStat
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hvar : ∀ i : Fin m, 0 < theoreticalVar X P (f i))
    (huncorr : ∀ i j : Fin m, i ≠ j → theoreticalCov X P (f i) (f j) = 0)
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((m ^ 2 * K : ℕ) : ℝ)) P') :
    TendstoInDistribution (boxPierceStat X f K) atTop W (fun _ ↦ P) P' := by
  let ι := Fin K × (Fin m × Fin m)
  have hclt := tendstoInDistribution_empiricalCorrMultiVec_of_uncorrelated K hX hf hvar huncorr
    (Z := (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) (P' := multivariateGaussian 0 1)
    ⟨aemeasurable_id, Measure.map_id⟩
  have hchi := tendstoInDistribution_norm_sq_chiSquaredMeasure hclt
    ⟨aemeasurable_id, Measure.map_id⟩ ((card_prod_fin_cast m K).symm ▸ hW)
  have heq : (fun (N : ℕ) ω ↦ ‖√(N : ℝ) • empiricalCorrMultiVec X f K N ω‖ ^ 2) =
      boxPierceStat X f K := by
    ext N ω
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg N),
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, boxPierceStat_def]
    congr 1
    have hlag (k : Fin K) : ∑ p : Fin m × Fin m, (empiricalCorrMultiVec X f K N ω (k, p)) ^ 2 =
        ‖empiricalCorrVec X f N (k.1 + 1) ω‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ ↦ by
        rw [empiricalCorrMultiVec_apply, empiricalCorrVec_apply]
    simp_rw [hlag]
    exact sum_fin_succ_eq_sum_Icc' K fun j ↦ ‖empiricalCorrVec X f N j ω‖ ^ 2
  exact heq ▸ hchi

/-- **Corollary 7 (`\label{cor:iid-Ljung}`, `testing.tex:304-330`)**:
under the assumptions of Lemma 3 and for any constant $c > 0$, the Ljung–Box type statistic
$\mathbb{L}_N$ converges in distribution to $\chi^2_{m^2 K}$. -/
theorem tendstoInDistribution_ljungBoxStat
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (c : ℝ) (hc : 0 < c) (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hvar : ∀ i : Fin m, 0 < theoreticalVar X P (f i))
    (huncorr : ∀ i j : Fin m, i ≠ j → theoreticalCov X P (f i) (f j) = 0)
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((m ^ 2 * K : ℕ) : ℝ)) P') :
    TendstoInDistribution (ljungBoxStat X f c K) atTop W (fun _ ↦ P) P' := by
  let ι := Fin K × (Fin m × Fin m)
  have hclt := tendstoInDistribution_empiricalCorrMultiVec_of_uncorrelated K hX hf hvar huncorr
    (Z := (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) (P' := multivariateGaussian 0 1)
    ⟨aemeasurable_id, Measure.map_id⟩
  have hchi := tendstoInDistribution_ljungBox_norm_sq_chiSquaredMeasure c hclt
    ⟨aemeasurable_id, Measure.map_id⟩ hW
  refine hchi.congr_ae_eventually_eq (aemeasurable_ljungBoxStat hX hf c K) ?_
  refine ae_of_all _ fun ω ↦ ?_
  filter_upwards [eventually_gt_atTop K] with N hNK
  rw [ljungBoxStat_def, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  have hterm (k : Fin K) :
      ∑ p : Fin m × Fin m,
          (√((N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((k.1 + 1 : ℕ) : ℝ))) *
            empiricalCorrMultiVec X f K N ω (k, p)) ^ 2 =
        (N : ℝ) * ((N : ℝ) + c) *
          (‖empiricalCorrVec X f N (k.1 + 1) ω‖ ^ 2 / ((N : ℝ) - ((k.1 + 1 : ℕ) : ℝ))) := by
    have hden : 0 < (N : ℝ) - ((k.1 + 1 : ℕ) : ℝ) := by
      have hlt : ((k.1 + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_lt k.2 hNK)
      linarith
    have hfrac : 0 ≤ (N : ℝ) * ((N : ℝ) + c) / ((N : ℝ) - ((k.1 + 1 : ℕ) : ℝ)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg N) (by linarith [Nat.cast_nonneg (α := ℝ) N])) hden.le
    simp_rw [mul_pow, Real.sq_sqrt hfrac, ← Finset.mul_sum]
    have hlag : ∑ p : Fin m × Fin m, (empiricalCorrMultiVec X f K N ω (k, p)) ^ 2 =
        ‖empiricalCorrVec X f N (k.1 + 1) ω‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ ↦ by
        rw [empiricalCorrMultiVec_apply, empiricalCorrVec_apply]
    rw [hlag]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum]
  congr 1
  exact (sum_fin_succ_eq_sum_Icc' K fun j ↦
    ‖empiricalCorrVec X f N j ω‖ ^ 2 / ((N : ℝ) - (j : ℝ))).symm

/-- **Corollary 8 (general Box–Pierce correlation statistic, `\label{cor:test-general}`,
eq. (24), `testing.tex:353-375`)**:
under the null hypothesis, Assumption 1, and positive definiteness of $\mathcal{C}$, the general
Box–Pierce correlation statistic $\tilde{\mathbb{T}}_N$ converges in distribution to
$\chi^2_{m^2 K}$. -/
theorem tendstoInDistribution_generalBoxPierceCorrStat
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hC : (theoreticalCorrMatrix X P f).PosDef)
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((m ^ 2 * K : ℕ) : ℝ)) P') :
    TendstoInDistribution (generalBoxPierceCorrStat X f K) atTop W (fun _ ↦ P) P' := by
  let ι := Fin K × (Fin m × Fin m)
  have hvar := pos_theoreticalVar_of_posDef_theoreticalCorrMatrix hC
  have hclt := tendstoInDistribution_estimated_canonical_whitened_empiricalCorrMultiVec K hX hf hC
    (Z := (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) (P' := multivariateGaussian 0 1)
    ⟨aemeasurable_id, Measure.map_id⟩
  have hchi := tendstoInDistribution_norm_sq_chiSquaredMeasure hclt
    ⟨aemeasurable_id, Measure.map_id⟩ ((card_prod_fin_cast m K).symm ▸ hW)
  refine hchi.congr_ae_eventually_eq (aemeasurable_generalBoxPierceCorrStat hX hf K) ?_
  filter_upwards [tendsto_empiricalZeroLagCorrMatrix_ae hX hf hvar] with ω hω
  have hpos := hC.eventually_posDef_of_isHermitian hω (Eventually.of_forall fun N ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_empiricalZeroLagCorrMatrix X f N ω)
  filter_upwards [hpos] with N hN
  exact (norm_sq_whitened_empiricalCorrMultiVec X f K N ω hN).symm

/-- **Corollary 8 (general Ljung–Box correlation statistic, `\label{cor:test-general}`,
eq. (24), `testing.tex:353-375`)**:
under the null hypothesis, Assumption 1, positive definiteness of $\mathcal{C}$, and $c > 0$,
the general Ljung–Box correlation statistic $\tilde{\mathbb{L}}_N$ converges in distribution to
$\chi^2_{m^2 K}$. -/
theorem tendstoInDistribution_generalLjungBoxCorrStat
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (c : ℝ) (hc : 0 < c) (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hC : (theoreticalCorrMatrix X P f).PosDef)
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((m ^ 2 * K : ℕ) : ℝ)) P') :
    TendstoInDistribution (generalLjungBoxCorrStat X f c K) atTop W (fun _ ↦ P) P' := by
  let ι := Fin K × (Fin m × Fin m)
  have hvar := pos_theoreticalVar_of_posDef_theoreticalCorrMatrix hC
  have hclt := tendstoInDistribution_estimated_canonical_whitened_empiricalCorrMultiVec K hX hf hC
    (Z := (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) (P' := multivariateGaussian 0 1)
    ⟨aemeasurable_id, Measure.map_id⟩
  have hchi := tendstoInDistribution_ljungBox_norm_sq_chiSquaredMeasure c hclt
    ⟨aemeasurable_id, Measure.map_id⟩ hW
  refine hchi.congr_ae_eventually_eq (aemeasurable_generalLjungBoxCorrStat hX hf c K) ?_
  filter_upwards [tendsto_empiricalZeroLagCorrMatrix_ae hX hf hvar] with ω hω
  have hpos := hC.eventually_posDef_of_isHermitian hω (Eventually.of_forall fun N ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_empiricalZeroLagCorrMatrix X f N ω)
  filter_upwards [eventually_gt_atTop K, hpos] with N hNK hN
  exact (norm_sq_ljungBox_whitened_empiricalCorrMultiVec X f c K N ω hNK
    (by linarith [Nat.cast_nonneg (α := ℝ) N]) hN).symm

/-- **Corollary 8 (general Box–Pierce covariance statistic, `\label{cor:test-general}`,
`testing.tex:366-375`)**:
under the null hypothesis, Assumption 1, and positive definiteness of $\mathcal{Q}$, replacing
$\hat{\mathbb{C}}_k, \hat{\mathcal{C}}$ by $\hat{\mathbb{Q}}_k, \hat{\mathcal{Q}}$ yields a
general Box–Pierce covariance statistic converging in distribution to $\chi^2_{m^2 K}$. -/
theorem tendstoInDistribution_generalBoxPierceCovStat
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hQ : (theoreticalCovMatrix X P f).PosDef)
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((m ^ 2 * K : ℕ) : ℝ)) P') :
    TendstoInDistribution (generalBoxPierceCovStat X f K) atTop W (fun _ ↦ P) P' := by
  let ι := Fin K × (Fin m × Fin m)
  have hclt := tendstoInDistribution_estimated_canonical_whitened_empiricalCovMultiVec K hX hf hQ
    (Z := (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) (P' := multivariateGaussian 0 1)
    ⟨aemeasurable_id, Measure.map_id⟩
  have hchi := tendstoInDistribution_norm_sq_chiSquaredMeasure hclt
    ⟨aemeasurable_id, Measure.map_id⟩ ((card_prod_fin_cast m K).symm ▸ hW)
  refine hchi.congr_ae_eventually_eq (aemeasurable_generalBoxPierceCovStat hX hf K) ?_
  filter_upwards [tendsto_empiricalZeroLagCovMatrix_ae hX hf] with ω hω
  have hpos := hQ.eventually_posDef_of_isHermitian hω (Eventually.of_forall fun N ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_empiricalZeroLagCovMatrix X f N ω)
  filter_upwards [hpos] with N hN
  exact (norm_sq_whitened_empiricalCovMultiVec X f K N ω hN).symm

/-- **Corollary 8 (general Ljung–Box covariance statistic, `\label{cor:test-general}`,
`testing.tex:366-375`)**:
under the null hypothesis, Assumption 1, positive definiteness of $\mathcal{Q}$, and $c > 0$,
replacing $\hat{\mathbb{C}}_k, \hat{\mathcal{C}}$ by $\hat{\mathbb{Q}}_k, \hat{\mathcal{Q}}$
yields a general Ljung–Box covariance statistic converging in distribution to $\chi^2_{m^2 K}$. -/
theorem tendstoInDistribution_generalLjungBoxCovStat
    {X : ℕ → Ω → ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ} (c : ℝ) (hc : 0 < c) (K : ℕ)
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (hQ : (theoreticalCovMatrix X P f).PosDef)
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((m ^ 2 * K : ℕ) : ℝ)) P') :
    TendstoInDistribution (generalLjungBoxCovStat X f c K) atTop W (fun _ ↦ P) P' := by
  let ι := Fin K × (Fin m × Fin m)
  have hclt := tendstoInDistribution_estimated_canonical_whitened_empiricalCovMultiVec K hX hf hQ
    (Z := (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) (P' := multivariateGaussian 0 1)
    ⟨aemeasurable_id, Measure.map_id⟩
  have hchi := tendstoInDistribution_ljungBox_norm_sq_chiSquaredMeasure c hclt
    ⟨aemeasurable_id, Measure.map_id⟩ hW
  refine hchi.congr_ae_eventually_eq (aemeasurable_generalLjungBoxCovStat hX hf c K) ?_
  filter_upwards [tendsto_empiricalZeroLagCovMatrix_ae hX hf] with ω hω
  have hpos := hQ.eventually_posDef_of_isHermitian hω (Eventually.of_forall fun N ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_empiricalZeroLagCovMatrix X f N ω)
  filter_upwards [eventually_gt_atTop K, hpos] with N hNK hN
  exact (norm_sq_ljungBox_whitened_empiricalCovMultiVec X f c K N ω hNK
    (by linarith [Nat.cast_nonneg (α := ℝ) N]) hN).symm

end ChiSquaredTests

/-! ### 4. Remark 2, Trigonometric Instantiations, and End-to-End Non-Vacuity -/

section ConcreteTestsAndNonVacuity

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- **Remark 2 Box–Pierce test (`testing.tex:344-347`)**:
under the null hypothesis, Assumption 2 (`IsSymmetricDist (X 0) P`), repaired Assumption 3
(`HasFiniteFourthMomentRV (X 0) P`), and positive variances of $X_0$ and $|X_0|$, the Box–Pierce
statistic with $f_1(x) = x$, $f_2(x) = |x|$ converges in distribution to $\chi^2_{4K}$. -/
theorem tendstoInDistribution_boxPierceStat_simpleTestFunctions
    {X : ℕ → Ω → ℝ} (K : ℕ) (hX : IsIIDTimeSeries X P)
    (hsym : IsSymmetricDist (X 0) P) (hmom : HasFiniteFourthMomentRV (X 0) P)
    (hvar : ∀ i : Fin 2, 0 < theoreticalVar X P (simpleTestFunctions i))
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) P') :
    TendstoInDistribution (boxPierceStat X simpleTestFunctions K) atTop W (fun _ ↦ P) P' :=
  tendstoInDistribution_boxPierceStat K hX (hasFiniteFourthMoments_simpleTestFunctions hmom) hvar
    (fun _ _ hij ↦ theoreticalCov_simpleTestFunctions_eq_zero hsym hmom hij) hW

/-- **Remark 2 Ljung–Box test (`testing.tex:304-347`)**:
under the null hypothesis, Assumptions 2 and 3, positive variances of $X_0$ and $|X_0|$, and
$c > 0$, the Ljung–Box statistic with $f_1(x) = x$, $f_2(x) = |x|$ converges in distribution to
$\chi^2_{4K}$. -/
theorem tendstoInDistribution_ljungBoxStat_simpleTestFunctions
    {X : ℕ → Ω → ℝ} (c : ℝ) (hc : 0 < c) (K : ℕ) (hX : IsIIDTimeSeries X P)
    (hsym : IsSymmetricDist (X 0) P) (hmom : HasFiniteFourthMomentRV (X 0) P)
    (hvar : ∀ i : Fin 2, 0 < theoreticalVar X P (simpleTestFunctions i))
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) P') :
    TendstoInDistribution (ljungBoxStat X simpleTestFunctions c K) atTop W (fun _ ↦ P) P' :=
  tendstoInDistribution_ljungBoxStat c hc K hX
    (hasFiniteFourthMoments_simpleTestFunctions hmom) hvar
    (fun _ _ hij ↦ theoreticalCov_simpleTestFunctions_eq_zero hsym hmom hij) hW

/-- **Trigonometric Box–Pierce test (`testing.tex:349-350`)**:
under the null hypothesis, Assumption 2 (`IsSymmetricDist (X 0) P`) alone (no finite-moment
assumption required), and positive variances of $\sin(a X_0)$ and $\cos(a X_0)$, the Box–Pierce
statistic with $f_1(x) = \sin(ax)$, $f_2(x) = \cos(ax)$ converges in distribution to
$\chi^2_{4K}$. -/
theorem tendstoInDistribution_boxPierceStat_trigTestFunctions
    {X : ℕ → Ω → ℝ} (a : ℝ) (K : ℕ) (hX : IsIIDTimeSeries X P)
    (hsym : IsSymmetricDist (X 0) P)
    (hvar : ∀ i : Fin 2, 0 < theoreticalVar X P (trigTestFunctions a i))
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) P') :
    TendstoInDistribution (boxPierceStat X (trigTestFunctions a) K) atTop W (fun _ ↦ P) P' :=
  tendstoInDistribution_boxPierceStat K hX
    (hasFiniteFourthMoments_trigTestFunctions (hX.aemeasurable 0) a) hvar
    (fun _ _ hij ↦ theoreticalCov_trigTestFunctions_eq_zero hsym a hij) hW

/-- **Trigonometric Ljung–Box test (`testing.tex:304-330, 349-350`)**:
under the null hypothesis, Assumption 2 alone, positive variances of $\sin(a X_0)$ and
$\cos(a X_0)$, and $c > 0$, the Ljung–Box statistic with $f_1(x) = \sin(ax)$, $f_2(x) = \cos(ax)$
converges in distribution to $\chi^2_{4K}$. -/
theorem tendstoInDistribution_ljungBoxStat_trigTestFunctions
    {X : ℕ → Ω → ℝ} (a c : ℝ) (hc : 0 < c) (K : ℕ) (hX : IsIIDTimeSeries X P)
    (hsym : IsSymmetricDist (X 0) P)
    (hvar : ∀ i : Fin 2, 0 < theoreticalVar X P (trigTestFunctions a i))
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) P') :
    TendstoInDistribution (ljungBoxStat X (trigTestFunctions a) c K) atTop W (fun _ ↦ P) P' :=
  tendstoInDistribution_ljungBoxStat c hc K hX
    (hasFiniteFourthMoments_trigTestFunctions (hX.aemeasurable 0) a) hvar
    (fun _ _ hij ↦ theoreticalCov_trigTestFunctions_eq_zero hsym a hij) hW

/-- For a standard Gaussian random variable $Z \sim \mathcal{N}(0, 1)$, $\mathrm{Var}(|Z|) > 0$. -/
theorem variance_abs_gaussianReal_std_pos :
    0 < Var[abs; gaussianReal 0 1] := by
  have hnonneg : 0 ≤ Var[abs; gaussianReal 0 1] := variance_nonneg abs (gaussianReal 0 1)
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · exfalso
    have hmem : MemLp abs 2 (gaussianReal 0 1) :=
      ((hasFiniteFourthMomentRV_iff.mp (hasFiniteFourthMomentRV_id_gaussianReal 0 1)).mono_exponent
        (by norm_num)).norm
    have hev_ne : evariance abs (gaussianReal 0 1) ≠ ⊤ :=
      ne_top_of_lt (evariance_lt_top hmem)
    have hev0 : evariance abs (gaussianReal 0 1) = 0 := by
      have hv : Var[abs; gaussianReal 0 1] = (evariance abs (gaussianReal 0 1)).toReal := rfl
      rw [← h0] at hv
      exact ((ENNReal.toReal_eq_zero_iff _).mp hv.symm).resolve_right hev_ne
    have hae : abs =ᵐ[gaussianReal 0 1] fun _ ↦ ∫ y, |y| ∂gaussianReal 0 1 :=
      (evariance_eq_zero_iff continuous_abs.measurable.aemeasurable).mp hev0
    set μ := ∫ y, |y| ∂gaussianReal 0 1
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hae
    have hae_vol : ∀ᵐ x ∂(volume : Measure ℝ), |x| = μ := by
      have h1 := (ae_withDensity_iff (measurable_gaussianPDF 0 1)).mp hae
      filter_upwards [h1] with x hx
      exact hx (gaussianPDF_pos 0 one_ne_zero x).ne'
    have hmeas0 : (volume : Measure ℝ) {x : ℝ | |x| ≠ μ} = 0 :=
      ae_iff.mp hae_vol
    have hsub : Set.Ioo (|μ| + 1) (|μ| + 2) ⊆ {x : ℝ | |x| ≠ μ} := by
      intro x hx
      have hgt : |μ| + 1 < x := hx.1
      have habs : |x| = x := abs_of_pos (by linarith [abs_nonneg μ])
      simp only [Set.mem_ofPred_eq, habs]
      linarith [le_abs_self μ]
    have hvol0 : (volume : Measure ℝ) (Set.Ioo (|μ| + 1) (|μ| + 2)) = 0 :=
      measure_mono_null hsub hmeas0
    rw [Real.volume_Ioo] at hvol0
    have hpos_len : (0 : ℝ) < (|μ| + 2) - (|μ| + 1) := by linarith
    exact (ENNReal.ofReal_pos.mpr hpos_len).ne' hvol0
  · exact hpos

/-- Both test functions $f_1(x) = x$ and $f_2(x) = |x|$ have strictly positive variance on the
infinite-product standard Gaussian time series `stdGaussianIIDProcess`. -/
theorem theoreticalVar_stdGaussianIID_simpleTestFunctions_pos (i : Fin 2) :
    0 < theoreticalVar stdGaussianIIDProcess stdGaussianIIDMeasure (simpleTestFunctions i) := by
  fin_cases i
  · change 0 < theoreticalVar stdGaussianIIDProcess stdGaussianIIDMeasure (simpleTestFunctions 0)
    have h1 := (stdGaussianIID_joint_satisfiability 1).2.2.2.2.2.1
    linarith
  · change 0 < theoreticalVar stdGaussianIIDProcess stdGaussianIIDMeasure (simpleTestFunctions 1)
    rw [theoreticalVar_def, simpleTestFunctions_one_fn]
    have hid : IdentDistrib (fun ω ↦ |stdGaussianIIDProcess 0 ω|) abs
        stdGaussianIIDMeasure (gaussianReal 0 1) :=
      (identDistrib_stdGaussianIIDProcess_id 0).comp continuous_abs.measurable
    rw [hid.variance_eq]
    exact variance_abs_gaussianReal_std_pos

/-- The theoretical covariance matrix $\mathcal{Q}$ of `simpleTestFunctions` on
`stdGaussianIIDProcess` is strictly positive definite. -/
theorem posDef_theoreticalCovMatrix_stdGaussianIID_simpleTestFunctions :
    (theoreticalCovMatrix stdGaussianIIDProcess stdGaussianIIDMeasure
      simpleTestFunctions).PosDef := by
  have hf := hasFiniteFourthMoments_simpleTestFunctions
    hasFiniteFourthMomentRV_stdGaussianIIDProcess_zero
  have hdiag : theoreticalCovMatrix stdGaussianIIDProcess stdGaussianIIDMeasure
      simpleTestFunctions =
      Matrix.diagonal (fun i : Fin 2 ↦
        theoreticalVar stdGaussianIIDProcess stdGaussianIIDMeasure (simpleTestFunctions i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, theoreticalCovMatrix_apply,
        theoreticalCov_self ((hf.measurable i).comp_aemeasurable
          (isIIDTimeSeries_stdGaussianIIDProcess.aemeasurable 0))]
    · rw [Matrix.diagonal_apply_ne _ hij, theoreticalCovMatrix_apply]
      exact theoreticalCov_simpleTestFunctions_eq_zero
        isSymmetricDist_stdGaussianIIDProcess_zero
        hasFiniteFourthMomentRV_stdGaussianIIDProcess_zero hij
  rw [hdiag]
  exact Matrix.posDef_diagonal_iff.mpr theoreticalVar_stdGaussianIID_simpleTestFunctions_pos

/-- The theoretical correlation matrix $\mathcal{C}$ of `simpleTestFunctions` on
`stdGaussianIIDProcess` equals $I_2$ and is strictly positive definite. -/
theorem posDef_theoreticalCorrMatrix_stdGaussianIID_simpleTestFunctions :
    (theoreticalCorrMatrix stdGaussianIIDProcess stdGaussianIIDMeasure
      simpleTestFunctions).PosDef := by
  have h1 : theoreticalCorrMatrix stdGaussianIIDProcess stdGaussianIIDMeasure
      simpleTestFunctions = 1 :=
    theoreticalCorrMatrix_eq_one_of_uncorrelated
      (isIIDTimeSeries_stdGaussianIIDProcess.aemeasurable 0)
      (hasFiniteFourthMoments_simpleTestFunctions
        hasFiniteFourthMomentRV_stdGaussianIIDProcess_zero).measurable
      theoreticalVar_stdGaussianIID_simpleTestFunctions_pos
      (fun _ _ hij ↦ theoreticalCorr_simpleTestFunctions_eq_zero
        isSymmetricDist_stdGaussianIIDProcess_zero
        hasFiniteFourthMomentRV_stdGaussianIIDProcess_zero hij)
  rw [h1]
  exact Matrix.PosDef.one

/-- End-to-end joint non-vacuity witness on the concrete infinite-product standard Gaussian i.i.d.
process `stdGaussianIIDProcess` with Remark 2 test functions $f_1(x) = x$, $f_2(x) = |x|$:
all hypotheses of Theorems 1, 2, 5, Lemmas 3, 4, and Corollaries 6, 7, 8 hold jointly, yielding
simultaneous convergence of $\mathbb{T}_N$, $\mathbb{L}_N$, $\tilde{\mathbb{T}}_N$,
$\tilde{\mathbb{L}}_N$, and their covariance analogues to $\chi^2_{4K}$. -/
theorem stdGaussianIID_simpleTestFunctions_all_tests_converge (c : ℝ) (hc : 0 < c) (K : ℕ)
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) P') :
    TendstoInDistribution (boxPierceStat stdGaussianIIDProcess simpleTestFunctions K)
      atTop W (fun _ ↦ stdGaussianIIDMeasure) P' ∧
    TendstoInDistribution (ljungBoxStat stdGaussianIIDProcess simpleTestFunctions c K)
      atTop W (fun _ ↦ stdGaussianIIDMeasure) P' ∧
    TendstoInDistribution (generalBoxPierceCorrStat stdGaussianIIDProcess simpleTestFunctions K)
      atTop W (fun _ ↦ stdGaussianIIDMeasure) P' ∧
    TendstoInDistribution (generalLjungBoxCorrStat stdGaussianIIDProcess simpleTestFunctions c K)
      atTop W (fun _ ↦ stdGaussianIIDMeasure) P' ∧
    TendstoInDistribution (generalBoxPierceCovStat stdGaussianIIDProcess simpleTestFunctions K)
      atTop W (fun _ ↦ stdGaussianIIDMeasure) P' ∧
    TendstoInDistribution (generalLjungBoxCovStat stdGaussianIIDProcess simpleTestFunctions c K)
      atTop W (fun _ ↦ stdGaussianIIDMeasure) P' := by
  have hX := isIIDTimeSeries_stdGaussianIIDProcess
  have hsym := isSymmetricDist_stdGaussianIIDProcess_zero
  have hmom := hasFiniteFourthMomentRV_stdGaussianIIDProcess_zero
  have hf := hasFiniteFourthMoments_simpleTestFunctions hmom
  have hvar := theoreticalVar_stdGaussianIID_simpleTestFunctions_pos
  have hQ := posDef_theoreticalCovMatrix_stdGaussianIID_simpleTestFunctions
  have hC := posDef_theoreticalCorrMatrix_stdGaussianIID_simpleTestFunctions
  exact ⟨tendstoInDistribution_boxPierceStat_simpleTestFunctions K hX hsym hmom hvar hW,
    tendstoInDistribution_ljungBoxStat_simpleTestFunctions c hc K hX hsym hmom hvar hW,
    tendstoInDistribution_generalBoxPierceCorrStat K hX hf hC hW,
    tendstoInDistribution_generalLjungBoxCorrStat c hc K hX hf hC hW,
    tendstoInDistribution_generalBoxPierceCovStat K hX hf hQ hW,
    tendstoInDistribution_generalLjungBoxCovStat c hc K hX hf hQ hW⟩

/-- Concrete instantiation of `stdGaussianIID_simpleTestFunctions_all_tests_converge` using
`TauCeti.Probability.chiSquaredMeasure` as the target probability space. -/
theorem stdGaussianIID_simpleTestFunctions_all_tests_converge_self (c : ℝ) (hc : 0 < c) (K : ℕ) :
    let _inst :
        IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
    TendstoInDistribution (boxPierceStat stdGaussianIIDProcess simpleTestFunctions K)
      atTop id (fun _ ↦ stdGaussianIIDMeasure)
      (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) ∧
    TendstoInDistribution (ljungBoxStat stdGaussianIIDProcess simpleTestFunctions c K)
      atTop id (fun _ ↦ stdGaussianIIDMeasure)
      (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) ∧
    TendstoInDistribution (generalBoxPierceCorrStat stdGaussianIIDProcess simpleTestFunctions K)
      atTop id (fun _ ↦ stdGaussianIIDMeasure)
      (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) ∧
    TendstoInDistribution (generalLjungBoxCorrStat stdGaussianIIDProcess simpleTestFunctions c K)
      atTop id (fun _ ↦ stdGaussianIIDMeasure)
      (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) ∧
    TendstoInDistribution (generalBoxPierceCovStat stdGaussianIIDProcess simpleTestFunctions K)
      atTop id (fun _ ↦ stdGaussianIIDMeasure)
      (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) ∧
    TendstoInDistribution (generalLjungBoxCovStat stdGaussianIIDProcess simpleTestFunctions c K)
      atTop id (fun _ ↦ stdGaussianIIDMeasure)
      (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) := by
  let _inst : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((2 ^ 2 * K : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  exact stdGaussianIID_simpleTestFunctions_all_tests_converge c hc K
    ⟨aemeasurable_id, Measure.map_id⟩

/-- Concrete instantiation of the general `IsContinuousWhiteningMap` Lemma 4 and Theorem 5
limit theorems on `stdGaussianIIDProcess`, `simpleTestFunctions`, and `canonicalWhiteningMap`. -/
theorem stdGaussianIID_simpleTestFunctions_whitened_clts_converge (K : ℕ) :
    let ι := Fin K × (Fin 2 × Fin 2)
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) •
        whitenedMultiVec (canonicalWhiteningMap
          (theoreticalCovMatrix stdGaussianIIDProcess stdGaussianIIDMeasure simpleTestFunctions))
          (empiricalCovMultiVec stdGaussianIIDProcess simpleTestFunctions K N ω))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ stdGaussianIIDMeasure)
      (multivariateGaussian 0 1) ∧
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) •
        whitenedMultiVec (canonicalWhiteningMap
          (theoreticalCorrMatrix stdGaussianIIDProcess stdGaussianIIDMeasure simpleTestFunctions))
          (empiricalCorrMultiVec stdGaussianIIDProcess simpleTestFunctions K N ω))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ stdGaussianIIDMeasure)
      (multivariateGaussian 0 1) ∧
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) •
        whitenedMultiVec (canonicalWhiteningMap
          (empiricalZeroLagCovMatrix stdGaussianIIDProcess simpleTestFunctions N ω))
          (empiricalCovMultiVec stdGaussianIIDProcess simpleTestFunctions K N ω))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ stdGaussianIIDMeasure)
      (multivariateGaussian 0 1) ∧
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) •
        whitenedMultiVec (canonicalWhiteningMap
          (empiricalZeroLagCorrMatrix stdGaussianIIDProcess simpleTestFunctions N ω))
          (empiricalCorrMultiVec stdGaussianIIDProcess simpleTestFunctions K N ω))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ stdGaussianIIDMeasure)
      (multivariateGaussian 0 1) := by
  have hX := isIIDTimeSeries_stdGaussianIIDProcess
  have hf := hasFiniteFourthMoments_simpleTestFunctions
    hasFiniteFourthMomentRV_stdGaussianIIDProcess_zero
  have hQ := posDef_theoreticalCovMatrix_stdGaussianIID_simpleTestFunctions
  have hC := posDef_theoreticalCorrMatrix_stdGaussianIID_simpleTestFunctions
  have hΦ := isContinuousWhiteningMap_canonicalWhiteningMap (m := 2)
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin K × (Fin 2 × Fin 2)) → _)
      (multivariateGaussian 0 1) (multivariateGaussian 0 1) := ⟨aemeasurable_id, Measure.map_id⟩
  exact ⟨tendstoInDistribution_whitened_empiricalCovMultiVec K hX hf hQ hΦ hZ,
    tendstoInDistribution_whitened_empiricalCorrMultiVec K hX hf hC hΦ hZ,
    tendstoInDistribution_estimated_whitened_empiricalCovMultiVec K hX hf hQ hΦ hZ,
    tendstoInDistribution_estimated_whitened_empiricalCorrMultiVec K hX hf hC hΦ hZ⟩

end ConcreteTestsAndNonVacuity

end Papers.arxiv_2203_10405
