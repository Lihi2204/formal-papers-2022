module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Díaz de Alba, Luisa Fermo,
   Federica Pes, Giuseppe Rodriguez, "Regularized minimal-norm solution of an overdetermined
   system of first kind integral equations", arXiv:2201.12054, https://arxiv.org/abs/2201.12054,
   DOI: https://doi.org/10.1007/s11075-022-01282-2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12054.CollocationDefs

/-!
# Computing the Minimal-Norm Solution via Riesz Representers and the Block Gram System

Formalization of the theoretical development of Section 3 (`sec:method`) of
*Regularized minimal-norm solution of an overdetermined system of first kind integral equations*
(P. Díaz de Alba, L. Fermo, F. Pes, G. Rodriguez, `arXiv:2201.12054v1`).

## Main declarations

* Minimal-norm least-squares solution and double-sum Riesz expansion (,
  `\eqref{normalphi}`):
  `Papers.arxiv_2201_12054.minNormSol`,
  `Papers.arxiv_2201_12054.minNormSol_isLeastSquares_and_minNorm`,
  `Papers.arxiv_2201_12054.existsUnique_minCurvature_leastSquares_inhomogeneous`,
  `Papers.arxiv_2201_12054.exists_minNormSol_eq_doubleSum_blockRiesz`.
* Reproducing-kernel and Green second-derivative representation of Riesz representers
  (`\eqref{eta}`, `\eqref{etasecondo}`), plus boundary-value characterization:
  `Papers.arxiv_2201_12054.blockRiesz_apply_eq_inner_reproducingElem`,
  `Papers.arxiv_2201_12054.blockRiesz_boundary`,
  `Papers.arxiv_2201_12054.eqCollocationOp_eq_fubini_greenSecondKernel`,
  `Papers.arxiv_2201_12054.blockRiesz_deriv2_eq_integral`,
  `Papers.arxiv_2201_12054.blockRiesz_deriv2_boundary`,
  `Papers.arxiv_2201_12054.greenWeightedSecondDeriv_eq_of_bvp`,
  `Papers.arxiv_2201_12054.blockRiesz_deriv2_and_apply_eq_of_bvp`.
* Block Gram matrix, normal linear system, and spectral expansion
  (`\eqref{linsystem}`–`\eqref{fc}`):
  `Papers.arxiv_2201_12054.blockGramMatrix`,
  `Papers.arxiv_2201_12054.blockGramDiag`,
  `Papers.arxiv_2201_12054.blockGramOffDiag`,
  `Papers.arxiv_2201_12054.blockGramMatrix_diag_block`,
  `Papers.arxiv_2201_12054.blockGramMatrix_offDiag_block`,
  `Papers.arxiv_2201_12054.blockGramOffDiag_transpose`,
  `Papers.arxiv_2201_12054.blockGramOffDiag_eq_integral_deriv2`,
  `Papers.arxiv_2201_12054.eq_minNormSol_of_blockGramMatrix_mulVec`,
  `Papers.arxiv_2201_12054.blockGramMatrix_spectral_factorization`,
  `Papers.arxiv_2201_12054.minNormSol_eq_sum_spectralCoeff`.

## Source correspondence

From `paperarxiv2.tex` (`arXiv:2201.12054v1`):
*  (, `\eqref{normalphi}`, Remark 2.1 inhomogeneous lift):
  `minNormSol`, `minNormSol_isLeastSquares_and_minNorm`,
  `existsUnique_minCurvature_leastSquares_inhomogeneous`,
  `exists_minNormSol_eq_doubleSum_blockRiesz`.
* `\eqref{eta}`–`\eqref{etasecondo}` (lines 616–637 & 701–705):
  `blockRiesz_apply_eq_inner_reproducingElem`, `blockRiesz_boundary`,
  `eqCollocationOp_eq_fubini_greenSecondKernel`, `blockRiesz_deriv2_eq_integral`,
  `blockRiesz_deriv2_boundary`.
* `\eqref{linsystem}`–`\eqref{fc}` (lines 754–849):
  `blockGramMatrix`, `blockGramDiag`, `blockGramOffDiag`,
  `blockGramMatrix_diag_block`, `blockGramMatrix_offDiag_block`,
  `blockGramOffDiag_transpose`, `blockGramOffDiag_eq_integral_deriv2`,
  `eq_minNormSol_of_blockGramMatrix_mulVec`, `blockGramMatrix_spectral_factorization`,
  `minNormSol_eq_sum_spectralCoeff`.

## Formalization Notes

None in the theoretical method of Section 3.
-/

public noncomputable section

open MeasureTheory Set Filter DirichletCurvature
open scoped InnerProductSpace Matrix Real

namespace Papers.arxiv_2201_12054

/-! ### Section 3.1: Minimal-norm solution and Theorem 3.1 -/

section TheoremOne

/-- Minimal-norm least-squares solution `f† = K† g` of `\eqref{modeloperator}` in `W([a, b])`. -/
def minNormSol (a b : ℝ) (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (g : EuclideanSpace ℝ (Fin (totalCount n))) : DirichletCurvatureSpace a b hab :=
  (blockIntegralOp a b hab k x hk).moorePenrose
    (blockIntegralOp a b hab k x hk).isClosed_range_fin g

theorem minNormSol_def (a b : ℝ) (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    minNormSol a b hab k x hk g =
      (blockIntegralOp a b hab k x hk).moorePenrose
        (blockIntegralOp a b hab k x hk).isClosed_range_fin g := by rfl

/-- `minNormSol` minimizes the Euclidean residual `‖K f - g‖₂` and has minimal `W`-norm among all
least-squares minimizers (`\eqref{leastsquare}`–`\eqref{minfs}`). -/
theorem minNormSol_isLeastSquares_and_minNorm {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    let K := blockIntegralOp a b hab k x hk
    let fDag := minNormSol a b hab k x hk g
    (∀ z : DirichletCurvatureSpace a b hab, ‖K fDag - g‖ ≤ ‖K z - g‖) ∧
      ∀ f' : DirichletCurvatureSpace a b hab,
        (∀ z : DirichletCurvatureSpace a b hab, ‖K f' - g‖ ≤ ‖K z - g‖) → ‖fDag‖ ≤ ‖f'‖ := by
  intro K fDag
  exact ⟨K.moorePenrose_isLeastSquares K.isClosed_range_fin g,
    fun f' hf' ↦ K.norm_moorePenrose_le_of_isLeastSquares K.isClosed_range_fin hf'⟩

private lemma residual_sq_eq_homogenized {a b : ℝ} (hab : a < b) (f₀ f₁ : ℝ)
    {m : ℕ} {n : Fin m → ℕ} (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (g : Fin m → ℝ → ℝ) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (ξW : DirichletCurvatureSpace a b hab)
    (hξ : ∀ t ∈ Icc a b, zeroExtend a b ξW t = f t - homogenizer a b f₀ f₁ t) :
    let K := blockIntegralOp a b hab k x hk
    let g_hom : EuclideanSpace ℝ (Fin (totalCount n)) := WithLp.toLp 2 fun j ↦
      let p := (lexIndexEquiv n).symm j
      homogenizedRhs a b f₀ f₁ (k p.1) (g p.1) (x p.1 p.2)
    ‖K ξW - g_hom‖ ^ 2 =
      ∑ ℓ : Fin m, ∑ i : Fin (n ℓ),
        ((∫ t in a..b, k ℓ (x ℓ i) t * f t) - g ℓ (x ℓ i)) ^ 2 := by
  intro K g_hom
  rw [EuclideanSpace.norm_sq_eq, ← (lexIndexEquiv n).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hk_int : IntervalIntegrable (k ℓ (x ℓ i)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      ((hk ℓ i).mono_set Ioc_subset_Icc_self)
  have hkf : IntervalIntegrable (fun t ↦ k ℓ (x ℓ i) t * f t) volume a b :=
    hk_int.mul_continuousOn (uIcc_of_le hab.le ▸ hf_cont)
  have hkγ : IntervalIntegrable
      (fun t ↦ k ℓ (x ℓ i) t * homogenizer a b f₀ f₁ t) volume a b :=
    hk_int.mul_continuousOn
      ((hasCurvatureSobolev_homogenizer hab f₀ f₁).1.continuousOn)
  have hcongr : EqOn (fun t ↦ k ℓ (x ℓ i) t * zeroExtend a b ξW t)
      (fun t ↦ k ℓ (x ℓ i) t * f t - k ℓ (x ℓ i) t * homogenizer a b f₀ f₁ t)
      (uIcc a b) := fun t ht ↦ by
    rw [uIcc_of_le hab.le] at ht
    dsimp only
    rw [hξ t ht, mul_sub]
  have hg_eval : g_hom (lexIndexEquiv n ⟨ℓ, i⟩) =
      homogenizedRhs a b f₀ f₁ (k ℓ) (g ℓ) (x ℓ i) := by
    dsimp only [g_hom]
    rw [Equiv.symm_apply_apply]
  rw [PiLp.sub_apply, blockIntegralOp_apply, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub hkf hkγ, hg_eval,
    homogenizedRhs_def, Real.norm_eq_abs, sq_abs]
  congr 1; ring

/-- Inhomogeneous minimal-curvature least-squares optimality and uniqueness (Section 2.1, Remark
2.1 and `\eqref{leastsquare}`–`\eqref{minfs}`): lifting `minNormSol` by `homogenizer a b f₀ f₁`
yields a function `f† = ξ† + γ` satisfying `HasCurvatureSobolev a b f†` and boundary values
`f₀, f₁` that minimizes the collocated discrete squared residual over all `HasCurvatureSobolev`
candidates with the same boundary values, and uniquely (up to `EqOn` on `[a, b]`) minimizes
`∫ t in a..b, (D² f t) ^ 2` among all such least-squares minimizers. -/
theorem existsUnique_minCurvature_leastSquares_inhomogeneous {a b : ℝ} (hab : a < b)
    (f₀ f₁ : ℝ) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (g : Fin m → ℝ → ℝ) :
    let g_hom : EuclideanSpace ℝ (Fin (totalCount n)) := WithLp.toLp 2 fun j ↦
      let p := (lexIndexEquiv n).symm j
      homogenizedRhs a b f₀ f₁ (k p.1) (g p.1) (x p.1 p.2)
    let fDag : ℝ → ℝ :=
      fun t ↦ zeroExtend a b (minNormSol a b hab k x hk g_hom) t + homogenizer a b f₀ f₁ t
    let resSq : (ℝ → ℝ) → ℝ := fun f ↦
      ∑ ℓ : Fin m, ∑ i : Fin (n ℓ),
        ((∫ t in a..b, k ℓ (x ℓ i) t * f t) - g ℓ (x ℓ i)) ^ 2
    HasCurvatureSobolev a b fDag ∧ fDag a = f₀ ∧ fDag b = f₁ ∧
      (∀ f : ℝ → ℝ, HasCurvatureSobolev a b f → f a = f₀ → f b = f₁ →
        resSq fDag ≤ resSq f) ∧
      (∀ f : ℝ → ℝ, HasCurvatureSobolev a b f → f a = f₀ → f b = f₁ →
        (∀ f' : ℝ → ℝ, HasCurvatureSobolev a b f' → f' a = f₀ → f' b = f₁ →
          resSq f ≤ resSq f') →
        (∫ t in a..b, (derivWithin (derivWithin fDag (Icc a b)) (Icc a b) t) ^ 2) ≤
          ∫ t in a..b, (derivWithin (derivWithin f (Icc a b)) (Icc a b) t) ^ 2) ∧
      (∀ f : ℝ → ℝ, HasCurvatureSobolev a b f → f a = f₀ → f b = f₁ →
        (∀ f' : ℝ → ℝ, HasCurvatureSobolev a b f' → f' a = f₀ → f' b = f₁ →
          resSq f ≤ resSq f') →
        (∫ t in a..b, (derivWithin (derivWithin f (Icc a b)) (Icc a b) t) ^ 2) ≤
          (∫ t in a..b, (derivWithin (derivWithin fDag (Icc a b)) (Icc a b) t) ^ 2) →
        EqOn f fDag (Icc a b)) := by
  intro g_hom fDag resSq
  let K := blockIntegralOp a b hab k x hk
  let ξDag := minNormSol a b hab k x hk g_hom
  have hγ_sob := hasCurvatureSobolev_homogenizer hab f₀ f₁
  have hξ_sob : HasCurvatureSobolev a b fDag :=
    hasCurvatureSobolev_add hab ξDag.hasCurvatureSobolev hγ_sob
  have hfa : fDag a = f₀ := by
    dsimp only [fDag]
    rw [zeroExtend_of_mem _ (left_mem_Icc.mpr hab.le), homogenizer_left hab.ne]
    simp
  have hfb : fDag b = f₁ := by
    dsimp only [fDag]
    rw [zeroExtend_of_mem _ (right_mem_Icc.mpr hab.le), homogenizer_right hab.ne]
    simp
  have hres_dag : ‖K ξDag - g_hom‖ ^ 2 = resSq fDag :=
    residual_sq_eq_homogenized hab f₀ f₁ k x hk g (uIcc_of_le hab.le ▸ hξ_sob.1.continuousOn) ξDag
      fun t _ ↦ by dsimp only [fDag]; ring
  have hcurv_dag :
      (∫ t in a..b, (derivWithin (derivWithin fDag (Icc a b)) (Icc a b) t) ^ 2) =
        ‖ξDag‖ ^ 2 := by
    obtain ⟨hξ, hEq, hnorm⟩ := integral_deriv2_sq_eq_homogenized hab hξ_sob hfa hfb
    have hsub_eq : fDag - homogenizer a b f₀ f₁ = zeroExtend a b ξDag := by
      ext t; dsimp only [Pi.sub_apply, fDag]; ring
    have hW_eq : DirichletCurvatureSpace.ofHasDirichletCurvature (hab := hab) hξ = ξDag := by
      ext t
      rw [DirichletCurvatureSpace.ofHasDirichletCurvature_apply, hsub_eq,
        zeroExtend_of_mem _ t.2]
    rw [hEq, hnorm, hW_eq]
  have hmin_W := minNormSol_isLeastSquares_and_minNorm hab k x hk g_hom
  have hfor : ∀ f : ℝ → ℝ, HasCurvatureSobolev a b f → f a = f₀ → f b = f₁ →
      ∃ ξW : DirichletCurvatureSpace a b hab,
        ‖K ξW - g_hom‖ ^ 2 = resSq f ∧
        (∫ t in a..b, (derivWithin (derivWithin f (Icc a b)) (Icc a b) t) ^ 2) = ‖ξW‖ ^ 2 ∧
        ∀ t ∈ Icc a b, f t = zeroExtend a b ξW t + homogenizer a b f₀ f₁ t := by
    intro f hf hfa' hfb'
    obtain ⟨hξf, hEqf, hnormf⟩ := integral_deriv2_sq_eq_homogenized hab hf hfa' hfb'
    let ξW := DirichletCurvatureSpace.ofHasDirichletCurvature (hab := hab) hξf
    refine ⟨ξW, ?_, hEqf.trans hnormf, fun t ht ↦ ?_⟩
    · exact residual_sq_eq_homogenized hab f₀ f₁ k x hk g
        (uIcc_of_le hab.le ▸ hf.1.continuousOn) ξW fun s hs ↦ by
          rw [zeroExtend_of_mem _ hs, DirichletCurvatureSpace.ofHasDirichletCurvature_apply]
          rfl
    · rw [zeroExtend_of_mem _ ht, DirichletCurvatureSpace.ofHasDirichletCurvature_apply]
      dsimp only [Pi.sub_apply]; ring
  have hleast_iff : ∀ f : ℝ → ℝ, ∀ hf : HasCurvatureSobolev a b f,
      ∀ hfa' : f a = f₀, ∀ hfb' : f b = f₁,
      let ξW := (hfor f hf hfa' hfb').choose
      (∀ f' : ℝ → ℝ, HasCurvatureSobolev a b f' → f' a = f₀ → f' b = f₁ →
        resSq f ≤ resSq f') →
      ∀ z : DirichletCurvatureSpace a b hab, ‖K ξW - g_hom‖ ≤ ‖K z - g_hom‖ := by
    intro f hf hfa' hfb' ξW hmin_f z
    obtain ⟨hresW, _, _⟩ := (hfor f hf hfa' hfb').choose_spec
    let fz : ℝ → ℝ := fun t ↦ zeroExtend a b z t + homogenizer a b f₀ f₁ t
    have hfz_sob : HasCurvatureSobolev a b fz :=
      hasCurvatureSobolev_add hab z.hasCurvatureSobolev hγ_sob
    have hfz_a : fz a = f₀ := by
      dsimp only [fz]; rw [zeroExtend_of_mem _ (left_mem_Icc.mpr hab.le),
        homogenizer_left hab.ne]; simp
    have hfz_b : fz b = f₁ := by
      dsimp only [fz]; rw [zeroExtend_of_mem _ (right_mem_Icc.mpr hab.le),
        homogenizer_right hab.ne]; simp
    have hres_z : ‖K z - g_hom‖ ^ 2 = resSq fz :=
      residual_sq_eq_homogenized hab f₀ f₁ k x hk g
        (uIcc_of_le hab.le ▸ hfz_sob.1.continuousOn) z fun t _ ↦ by dsimp only [fz]; ring
    have hsq : ‖K ξW - g_hom‖ ^ 2 ≤ ‖K z - g_hom‖ ^ 2 := by
      rw [hresW, hres_z]; exact hmin_f fz hfz_sob hfz_a hfz_b
    nlinarith [norm_nonneg (K ξW - g_hom), norm_nonneg (K z - g_hom)]
  refine ⟨hξ_sob, hfa, hfb, fun f hf hfa' hfb' ↦ ?_, fun f hf hfa' hfb' hmin_f ↦ ?_,
      fun f hf hfa' hfb' hmin_f hcurv_le ↦ ?_⟩
  · obtain ⟨ξW, hresW, _, _⟩ := hfor f hf hfa' hfb'
    rw [← hres_dag, ← hresW]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmin_W.1 ξW) 2
  · obtain ⟨hresW, hcurvW, _⟩ := (hfor f hf hfa' hfb').choose_spec
    rw [hcurv_dag, hcurvW]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hmin_W.2 _ (hleast_iff f hf hfa' hfb' hmin_f)) 2
  · obtain ⟨hresW, hcurvW, hEqf⟩ := (hfor f hf hfa' hfb').choose_spec
    set ξW := (hfor f hf hfa' hfb').choose
    have hW_le : ‖ξW‖ ≤ ‖ξDag‖ := by
      have hsq : ‖ξW‖ ^ 2 ≤ ‖ξDag‖ ^ 2 := by rw [← hcurvW, ← hcurv_dag]; exact hcurv_le
      nlinarith [norm_nonneg ξW, norm_nonneg ξDag]
    have hW_eq : ξW = ξDag :=
      (K.existsUnique_minNorm_leastSquares K.isClosed_range_fin g_hom).unique
        ⟨hleast_iff f hf hfa' hfb' hmin_f, fun z hz ↦ hW_le.trans (hmin_W.2 z hz)⟩
        ⟨hmin_W.1, hmin_W.2⟩
    intro t ht
    rw [hEqf t ht, hW_eq]

/-- Double-sum Riesz-representer expansion of the minimal-norm solution (,
`\eqref{normalphi}`): `f† = ∑_{ℓ=1}^m ∑_{i=1}^{n_ℓ} c_{i + N_{ℓ-1}} η_{ℓ, i}`. -/
theorem exists_minNormSol_eq_doubleSum_blockRiesz {a b : ℝ} (hab : a < b)
    {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    ∃ c : Fin (totalCount n) → ℝ,
      minNormSol a b hab k x hk g =
        ∑ ℓ : Fin m, ∑ i : Fin (n ℓ),
          c (lexIndexEquiv n ⟨ℓ, i⟩) • blockRiesz a b hab k x hk ℓ i := by
  obtain ⟨c, hc⟩ :=
    (blockIntegralOp a b hab k x hk).exists_moorePenrose_eq_sum_rieszRepresenter g
  refine ⟨c, ?_⟩
  rw [minNormSol_def, hc, ← (lexIndexEquiv n).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rieszRepresenter_blockIntegralOp]

end TheoremOne

/-! ### Section 3.2: Reproducing kernel, Green second derivative, and BVP characterization -/

section RieszSecondDeriv

/-- Reproducing-kernel representation `η_{ℓ, i}(t) = ⟪G_t, η_{ℓ, i}⟫_W` (`\eqref{eta}`). -/
theorem blockRiesz_apply_eq_inner_reproducingElem {a b : ℝ} (hab : a < b)
    {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ : Fin m) (i : Fin (n ℓ)) (t : Icc a b) :
    blockRiesz a b hab k x hk ℓ i t =
      ⟪DirichletCurvatureSpace.reproducingElem a b hab t,
        blockRiesz a b hab k x hk ℓ i⟫_ℝ :=
  (DirichletCurvatureSpace.inner_reproducingElem t _).symm

/-- Endpoint vanishing `η_{ℓ, i}(a) = 0` and `η_{ℓ, i}(b) = 0` (`\eqref{eta}`). -/
theorem blockRiesz_boundary {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ : Fin m) (i : Fin (n ℓ)) :
    blockRiesz a b hab k x hk ℓ i ⟨a, left_mem_Icc.mpr hab.le⟩ = 0 ∧
      blockRiesz a b hab k x hk ℓ i ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 :=
  ⟨DirichletCurvatureSpace.apply_left _, DirichletCurvatureSpace.apply_right _⟩

/-- Second-derivative integral formula `η_{ℓ, i}''(z) = ∫_a^b G_t''(z) k_ℓ(x_{ℓ, i}, t) dt` on
`[a, b]` (`\eqref{etasecondo}`). -/
theorem blockRiesz_deriv2_eq_integral {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ : Fin m) (i : Fin (n ℓ)) {z : ℝ} (hz : z ∈ Icc a b) :
    (blockRiesz a b hab k x hk ℓ i).deriv2 z =
      ∫ t in a..b, greenSecondKernel a b t z * k ℓ (x ℓ i) t := by
  rw [blockRiesz_def, DirichletCurvatureSpace.weightedIntegralRiesz_deriv2 (hk ℓ i) hz,
    greenWeightedSecondDeriv_def]

/-- Fubini derivation `(K_ℓ f)(x_{ℓ, i}) = ∫_a^b f''(z) (∫_a^b G_t''(z) k_ℓ(x_{ℓ, i}, t) dt) dz`
(Section 3, lines 628–631). -/
theorem eqCollocationOp_eq_fubini_greenSecondKernel {a b : ℝ} (hab : a < b) {n : ℕ}
    (k : ℝ → ℝ → ℝ) (x : Fin n → ℝ) (hk : ∀ i : Fin n, IntegrableOn (k (x i)) (Icc a b))
    (f : DirichletCurvatureSpace a b hab) (i : Fin n) :
    eqCollocationOp a b hab k x hk f i =
      ∫ z in a..b, f.deriv2 z *
        (∫ t in a..b, greenSecondKernel a b t z * k (x i) t) := by
  rw [eqCollocationOp_apply hab k x hk f i,
    ← DirichletCurvatureSpace.inner_weightedIntegralRiesz (hk i) f,
    DirichletCurvatureSpace.inner_eq]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le hab.le] at hz
  rw [DirichletCurvatureSpace.weightedIntegralRiesz_deriv2 (hk i) hz,
    greenWeightedSecondDeriv_def, mul_comm]

/-- Endpoint vanishing of the second derivative `η_{ℓ, i}''(a) = 0` and `η_{ℓ, i}''(b) = 0`
(Section 3, lines 704–705). -/
theorem blockRiesz_deriv2_boundary {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ : Fin m) (i : Fin (n ℓ)) :
    (blockRiesz a b hab k x hk ℓ i).deriv2 a = 0 ∧
      (blockRiesz a b hab k x hk ℓ i).deriv2 b = 0 := by
  rw [blockRiesz_deriv2_eq_integral hab k x hk ℓ i (left_mem_Icc.mpr hab.le),
    blockRiesz_deriv2_eq_integral hab k x hk ℓ i (right_mem_Icc.mpr hab.le),
    ← greenWeightedSecondDeriv_def, ← greenWeightedSecondDeriv_def,
    greenWeightedSecondDeriv_left, greenWeightedSecondDeriv_right]
  exact ⟨rfl, rfl⟩

/-- Boundary-value characterization of `greenWeightedSecondDeriv a b w`: if `H` vanishes at `a`
and `b` and has relative first derivative `H'` and continuous relative second derivative `w` on
`[a, b]`, then `greenWeightedSecondDeriv a b w z = H z` for every `z ∈ [a, b]`. -/
theorem greenWeightedSecondDeriv_eq_of_bvp {a b : ℝ} (hab : a < b)
    {w H H' : ℝ → ℝ}
    (ha : H a = 0) (hb : H b = 0)
    (hH : ∀ t ∈ Icc a b, HasDerivWithinAt H (H' t) (Icc a b) t)
    (hH' : ∀ t ∈ Icc a b, HasDerivWithinAt H' (w t) (Icc a b) t)
    (hw : ContinuousOn w (Icc a b)) {z : ℝ} (hz : z ∈ Icc a b) :
    greenWeightedSecondDeriv a b w z = H z := by
  have hDir : HasDirichletCurvature a b H :=
    ⟨ha, hb, hasCurvatureSobolev_of_hasDerivWithinAt hab hH hH' hw⟩
  let hElem : DirichletCurvatureSpace a b hab :=
    DirichletCurvatureSpace.ofHasDirichletCurvature hDir
  have hD1 : EqOn (derivWithin H (Icc a b)) H' (Icc a b) :=
    fun t ht ↦ (hH t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
  have hD2 : ∀ t ∈ Icc a b, hElem.deriv2 t = w t := fun t ht ↦ by
    have hzeroD1 : EqOn hElem.deriv1 H' (Icc a b) := fun s hs ↦ by
      rw [DirichletCurvatureSpace.deriv1_def]
      exact (derivWithin_zeroExtend_eq H hs).trans (hD1 hs)
    rw [DirichletCurvatureSpace.deriv2_def]
    exact ((hH' t ht).congr (fun s hs ↦ hzeroD1 hs) (hzeroD1 ht)).derivWithin
      (uniqueDiffOn_Icc hab t ht)
  have hGreen := DirichletCurvatureSpace.apply_eq_integral_greenSecondKernel hElem ⟨z, hz⟩
  change H z = ∫ t in a..b, greenSecondKernel a b z t * hElem.deriv2 t at hGreen
  rw [greenWeightedSecondDeriv_def, hGreen]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab.le] at ht
  rw [greenSecondKernel_symm, hD2 t ht]

/-- Simultaneous closed-form boundary-value verification for `η_{ℓ, i}''` and `η_{ℓ, i}` on
`[a, b]`: if `H` solves `H'' = k_ℓ(x_{ℓ, i}, ·)` with `H(a) = H(b) = 0` and `E` solves `E'' = H`
with `E(a) = E(b) = 0`, then `(blockRiesz ... ℓ i).deriv2 = H` and `blockRiesz ... ℓ i = E` on
`[a, b]`. -/
theorem blockRiesz_deriv2_and_apply_eq_of_bvp {a b : ℝ} (hab : a < b)
    {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ : Fin m) (i : Fin (n ℓ))
    {H H' E E' : ℝ → ℝ}
    (hHa : H a = 0) (hHb : H b = 0)
    (hH : ∀ t ∈ Icc a b, HasDerivWithinAt H (H' t) (Icc a b) t)
    (hH' : ∀ t ∈ Icc a b, HasDerivWithinAt H' (k ℓ (x ℓ i) t) (Icc a b) t)
    (hk_cont : ContinuousOn (k ℓ (x ℓ i)) (Icc a b))
    (hEa : E a = 0) (hEb : E b = 0)
    (hE : ∀ y ∈ Icc a b, HasDerivWithinAt E (E' y) (Icc a b) y)
    (hE' : ∀ y ∈ Icc a b, HasDerivWithinAt E' (H y) (Icc a b) y) :
    (∀ z ∈ Icc a b, (blockRiesz a b hab k x hk ℓ i).deriv2 z = H z) ∧
      ∀ y : Icc a b, blockRiesz a b hab k x hk ℓ i y = E y := by
  have hH_eq : ∀ z ∈ Icc a b, greenWeightedSecondDeriv a b (k ℓ (x ℓ i)) z = H z :=
    fun z hz ↦ greenWeightedSecondDeriv_eq_of_bvp hab hHa hHb hH hH' hk_cont hz
  have hH_cont : ContinuousOn H (Icc a b) := fun z hz ↦ (hH z hz).continuousWithinAt
  have hEDir : HasDirichletCurvature a b E :=
    ⟨hEa, hEb, hasCurvatureSobolev_of_hasDerivWithinAt hab hE hE' hH_cont⟩
  have hED1 : EqOn (derivWithin E (Icc a b)) E' (Icc a b) :=
    fun y hy ↦ (hE y hy).derivWithin (uniqueDiffOn_Icc hab y hy)
  have hED2 : ∀ y ∈ Icc a b, derivWithin (derivWithin E (Icc a b)) (Icc a b) y = H y :=
    fun y hy ↦ ((hE' y hy).congr (fun s hs ↦ hED1 hs) (hED1 hy)).derivWithin
      (uniqueDiffOn_Icc hab y hy)
  have hae : derivWithin (derivWithin E (Icc a b)) (Icc a b) =ᵐ[volume.restrict (Icc a b)]
      greenWeightedSecondDeriv a b (k ℓ (x ℓ i)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [hED2 y hy, hH_eq y hy]
  refine ⟨fun z hz ↦ ?_, fun y ↦ ?_⟩
  · rw [blockRiesz_deriv2_eq_integral hab k x hk ℓ i hz, ← greenWeightedSecondDeriv_def,
      hH_eq z hz]
  · rw [blockRiesz_def]
    exact (DirichletCurvatureSpace.apply_eq_weightedIntegralRiesz_of_deriv2_ae
      (hk ℓ i) hEDir hae y).symm

end RieszSecondDeriv

/-! ### Section 3.3: Block Gram matrix, normal system, and spectral coefficient formula -/

section BlockGramSystem

/-- Stacked `N_m × N_m` Gram matrix `G = (⟪η_i, η_j⟫_W)` of `blockIntegralOp`
(`\eqref{grammatrix}`). -/
def blockGramMatrix (a b : ℝ) (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b)) :
    Matrix (Fin (totalCount n)) (Fin (totalCount n)) ℝ :=
  (blockIntegralOp a b hab k x hk).gramMatrix

theorem blockGramMatrix_def (a b : ℝ) (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b)) :
    blockGramMatrix a b hab k x hk = (blockIntegralOp a b hab k x hk).gramMatrix := by rfl

/-- Diagonal block `G^ℓ ∈ ℝ^{n_ℓ × n_ℓ}` with entries `G^ℓ_{i j} = ⟪η_{ℓ, i}, η_{ℓ, j}⟫_W`
(`\eqref{gramel1}`). -/
def blockGramDiag (a b : ℝ) (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ : Fin m) : Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℝ :=
  Matrix.of fun i j ↦ ⟪blockRiesz a b hab k x hk ℓ i, blockRiesz a b hab k x hk ℓ j⟫_ℝ

/-- Off-diagonal block `Γ^{ℓ, r} ∈ ℝ^{n_ℓ × n_r}` with entries
`Γ^{ℓ, r}_{i j} = ⟪η_{ℓ, i}, η_{r, j}⟫_W` (`\eqref{gramel2}`). -/
def blockGramOffDiag (a b : ℝ) (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ r : Fin m) : Matrix (Fin (n ℓ)) (Fin (n r)) ℝ :=
  Matrix.of fun i j ↦ ⟪blockRiesz a b hab k x hk ℓ i, blockRiesz a b hab k x hk r j⟫_ℝ

/-- Diagonal-block decomposition of `blockGramMatrix` (`\eqref{grammatrix}`, `\eqref{gramel1}`). -/
theorem blockGramMatrix_diag_block {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ : Fin m) (i j : Fin (n ℓ)) :
    blockGramMatrix a b hab k x hk (lexIndexEquiv n ⟨ℓ, i⟩) (lexIndexEquiv n ⟨ℓ, j⟩) =
      blockGramDiag a b hab k x hk ℓ i j := by
  simp [blockGramMatrix, ContinuousLinearMap.gramMatrix_apply, blockGramDiag]

/-- Off-diagonal block decomposition of `blockGramMatrix` (`\eqref{grammatrix}`,
`\eqref{gramel2}`). -/
theorem blockGramMatrix_offDiag_block {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ r : Fin m) (i : Fin (n ℓ)) (j : Fin (n r)) :
    blockGramMatrix a b hab k x hk (lexIndexEquiv n ⟨ℓ, i⟩) (lexIndexEquiv n ⟨r, j⟩) =
      blockGramOffDiag a b hab k x hk ℓ r i j := by
  simp [blockGramMatrix, ContinuousLinearMap.gramMatrix_apply, blockGramOffDiag]

/-- Block symmetry `(Γ^{ℓ, r})ᵀ = Γ^{r, ℓ}` (`\eqref{grammatrix}`). -/
theorem blockGramOffDiag_transpose {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ r : Fin m) :
    (blockGramOffDiag a b hab k x hk ℓ r)ᵀ = blockGramOffDiag a b hab k x hk r ℓ := by
  ext j i
  simp [blockGramOffDiag, real_inner_comm]

/-- Second-derivative integral formula for Gram block entries (Section 3, lines 804–805):
`Γ^{ℓ, r}_{i j} = ∫_a^b η_{ℓ, i}''(z) η_{r, j}''(z) dz`. -/
theorem blockGramOffDiag_eq_integral_deriv2 {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ r : Fin m) (i : Fin (n ℓ)) (j : Fin (n r)) :
    blockGramOffDiag a b hab k x hk ℓ r i j =
      ∫ z in a..b, (blockRiesz a b hab k x hk ℓ i).deriv2 z *
        (blockRiesz a b hab k x hk r j).deriv2 z := by
  simp only [blockGramOffDiag, Matrix.of_apply, DirichletCurvatureSpace.inner_eq]

/-- Linear system characterization (`\eqref{linsystem}`, `\eqref{fc}`): any coefficient vector `c`
solving `G c = g` yields the minimal-norm solution `f† = ∑_{j=1}^{N_m} c_j η_j` satisfying
`K f† = g`. -/
theorem eq_minNormSol_of_blockGramMatrix_mulVec {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    {c : Fin (totalCount n) → ℝ} {g : EuclideanSpace ℝ (Fin (totalCount n))}
    (hc : blockGramMatrix a b hab k x hk *ᵥ c = g.ofLp) :
    let K := blockIntegralOp a b hab k x hk
    (∑ j : Fin (totalCount n), c j • K.rieszRepresenter j) = minNormSol a b hab k x hk g ∧
      K (minNormSol a b hab k x hk g) = g := by
  intro K
  have heq : (∑ j : Fin (totalCount n), c j • K.rieszRepresenter j) =
      minNormSol a b hab k x hk g := by
    rw [minNormSol_def]
    exact K.eq_moorePenrose_of_gramMatrix_mulVec hc
  refine ⟨heq, ?_⟩
  rw [← heq, K.apply_sum_rieszRepresenter, ← blockGramMatrix_def, hc]

/-- Canonical spectral factorization `G = U Λ Uᵀ` with nonincreasing nonnegative eigenvalues
`λ₁ ≥ λ₂ ≥ ⋯ ≥ λ_{N_m} ≥ 0` (`\eqref{eig}`). -/
theorem blockGramMatrix_spectral_factorization {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b)) :
    let K := blockIntegralOp a b hab k x hk
    let U := ContinuousLinearMap.eigMatrix K.gramEigvec
    Antitone K.gramEigval ∧
      (∀ ℓ : Fin (totalCount n), 0 ≤ K.gramEigval ℓ) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      blockGramMatrix a b hab k x hk = U * Matrix.diagonal K.gramEigval * Uᵀ := by
  intro K U
  refine ⟨K.gramEigval_antitone, K.gramEigval_nonneg,
    ContinuousLinearMap.transpose_mul_eigMatrix K.gramEigvec,
    ContinuousLinearMap.eigMatrix_mul_transpose K.gramEigvec, ?_⟩
  rw [blockGramMatrix_def]
  exact (K.gramMatrix_mulVec_iff_spectral_factorization K.gramEigval K.gramEigvec).mp
    K.gramMatrix_mulVec_gramEigvec

/-- Spectral expansion of the minimal-norm solution (`\eqref{etacoef}`, `\eqref{fc}`): when `G` is
positive definite with spectral factorization `G = U diag(λ) Uᵀ`, the vector
`c = ∑_{ℓ=1}^{N_m} ((u_ℓᵀ g) / λ_ℓ) u_ℓ` solves `G c = g` and satisfies
`f† = ∑_{j=1}^{N_m} c_j η_j`. -/
theorem minNormSol_eq_sum_spectralCoeff {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (hpos : (blockGramMatrix a b hab k x hk).PosDef)
    (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    let K := blockIntegralOp a b hab k x hk
    let c := ContinuousLinearMap.spectralCoeff K.gramEigval K.gramEigvec g
    blockGramMatrix a b hab k x hk *ᵥ c.ofLp = g.ofLp ∧
      minNormSol a b hab k x hk g = ∑ j : Fin (totalCount n), c j • K.rieszRepresenter j := by
  intro K c
  have hpos' : ∀ ℓ : Fin (totalCount n), 0 < K.gramEigval ℓ :=
    K.gramEigval_pos_of_posDef hpos
  refine ⟨?_, ?_⟩
  · rw [blockGramMatrix_def]
    exact K.gramMatrix_mulVec_spectralCoeff K.gramMatrix_mulVec_gramEigvec hpos' g
  · rw [minNormSol_def]
    exact K.moorePenrose_eq_sum_spectralCoeff K.gramMatrix_mulVec_gramEigvec hpos' g

end BlockGramSystem

end Papers.arxiv_2201_12054
