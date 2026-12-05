module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Kassel, Thierry Lévy, "On the mean
   projection theorem for determinantal point processes", arXiv:2203.04628,
   https://arxiv.org/abs/2203.04628, DOI: https://doi.org/10.30757/ALEA.v20-17. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04628.MeanProjection

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Variance Identity, Covariance Polarization, and Corollaries

Formalization of the continuous mean projection variance identity, covariance polarization, the
$m = 1$ Ermakov–Zolotukhin specialization, an explicit two-dimensional Legendre polynomial
determinantal point process witness on $[0, 1]$, and a discrete two-point counterexample for the
almost-everywhere non-degeneracy hypothesis:

1. **Variance identity (, `\eqref{eq:second-moment}`)**:
   $$\mathrm{Var}(\mathsf{P}_{\mathsf{X}} f_0 \wedge \dots \wedge \mathsf{P}_{\mathsf{X}} f_{m-1}) =
   \sum_{k=1}^m \binom{n - m + k}{k} \|\mathsf{\Pi}_k(f_0 \wedge \dots \wedge f_{m-1})\|^2$$
   under $\lambda^{\otimes n}$-almost-everywhere non-degeneracy of $\det(\varphi_j(x_i))$.
2. **Covariance polarization and Ermakov–Zolotukhin corollaries**: Hermitian polarization of
   the quadratic variance identity in a single wedge slot (paper line 186) and specialization to
   $m = 1$ giving $\mathbb{E}[\mathsf{P}_{\mathsf{X}} f] = \mathsf{\Pi}^H f$ and
   $\mathrm{Var}(\mathsf{P}_{\mathsf{X}} f) = n \|\mathsf{\Pi}^{H^\perp} f\|^2$ (paper lines
   190–191).
3. **Intended-domain witness**: the two-dimensional Legendre polynomial determinantal point process
   on $[0, 1]$ with Lebesgue measure, verifying joint satisfiability of all hypotheses and
   evaluating the Ermakov–Zolotukhin variance for $f(x) = x^2$.
4. **Erratum counterexample**: on $S = \{0, 1\}$ with counting measure,
   $\varphi_0 = \mathbf{1}_{\{0\}}$, and $f_0 = \mathbf{1}_{\{1\}}$, the variance LHS equals $0$
   while the RHS equals $1$.

## Main declarations

- `variance_exterior_projection`.
- `covariance_re_exterior_projection`, `covariance_exterior_projection`,
  `ermakov_zolotukhin_first_moment`, `ermakov_zolotukhin_variance`.
- `legendreUnitMeasure`, `legendreBasisUnit`, `legendreBasisUnit_memLp`,
  `legendreBasisUnit_orthonormal`, `finrank_legendreBasisUnit_span`,
  `ae_slaterWedge_legendreBasisUnit_ne_zero`, `isProbabilityMeasure_legendreDpp`,
  `ermakov_zolotukhin_first_moment_legendreUnit`, `ermakov_zolotukhin_variance_legendreUnit`.
- `twoPointPhi`, `twoPointFunc`, `twoPointPhi_memLp`, `twoPointPhi_orthonormal`,
  `twoPointFunc_memLp`, `twoPoint_variance_lhs_eq_zero`, `twoPoint_variance_rhs_eq_one`,
  `twoPoint_variance_counterexample`.

## Source correspondence

- `mean-projection-fevrier-2023.tex` (`arXiv:2203.04628`),
  Section 2, , `\eqref{eq:second-moment}`, lines 175–191 and
  lines 255–294.

## Formalization Notes

- In `mean-projection-fevrier-2023.tex` (`arXiv:2203.04628`),
  Section 2, line 263, cancelling $|\det M|^2$ against $(\det M)^{-1}$ inside the integral
  $\int_{S^n} |\det A^I|^2 |\det M|^2 \, d\lambda^{\otimes n} =
  \int_{S^n} |\det M_{[I \leftarrow F]}|^2 \, d\lambda^{\otimes n}$
  requires $\det(\varphi_j(x_i)) \neq 0$ for $\lambda^{\otimes n}$-almost every
  $(x_0, \dots, x_{n-1}) \in S^n$; `twoPoint_variance_counterexample` exhibits a discrete
  two-point space where all stated assumptions hold yet the variance LHS is $0$ and the RHS is $1$.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2203_04628

/-! ### Section 1: Continuous Mean Projection Variance Identity (`\eqref{eq:second-moment}`) -/

private lemma memLp_conj_var {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {f : S → ℂ} (hf : MemLp f 2 lam) :
    MemLp (fun s : S ↦ starRingEnd ℂ (f s)) 2 lam := by
  have haesm : AEStronglyMeasurable (fun s : S ↦ starRingEnd ℂ (f s)) lam :=
    Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]
  simpa using (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_conj_mul_var {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {f g : S → ℂ} (hf : MemLp f 2 lam) (hg : MemLp g 2 lam) :
    Integrable (fun s : S ↦ starRingEnd ℂ (f s) * g s) lam :=
  (memLp_conj_var hf).integrable_mul hg

private lemma replaceVectorFamily_memLp_var {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (I : Fin m ↪o Fin n) {f : Fin m → C(S, ℂ)}
    (hf : ∀ i : Fin m, MemLp (fun s : S ↦ (f i s : ℂ)) 2 lam) (b : Fin n) :
    MemLp (fun s : S ↦
      (replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f b s : ℂ)) 2 lam := by
  by_cases hb : b ∈ Set.range I.toEmbedding
  · rcases hb with ⟨k, rfl⟩
    rw [replaceVectorFamily_apply_range]
    exact hf k
  · rw [replaceVectorFamily_apply_not_mem_range _ _ _ _ hb]
    exact hφ_mem b

private lemma det_replaceCols_basis_func_eq_slaterWedge_var {S : Type*} [TopologicalSpace S]
    {n m : ℕ} (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (I : Fin m ↪o Fin n) (x : Fin n → S) :
    (replaceCols (basisEvalMat φ x) I.toEmbedding (funcEvalMat f x)).det =
      slaterWedge (fun b : Fin n ↦
        (replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f b : S → ℂ)) x := by
  rw [slaterWedge_apply]
  congr 1
  ext a b
  by_cases hb : b ∈ Set.range I.toEmbedding
  · rcases hb with ⟨k, rfl⟩
    have h1 := replaceCols_apply_range (basisEvalMat φ x) I.toEmbedding (funcEvalMat f x) a k
    have h2 := replaceVectorFamily_apply_range (E := C(S, ℂ)) φ I.toEmbedding f k
    simp only [Matrix.of_apply, h1, h2, funcEvalMat_apply]
  · have h1 :=
      replaceCols_apply_not_mem_range (basisEvalMat φ x) I.toEmbedding (funcEvalMat f x) a b hb
    have h2 := replaceVectorFamily_apply_not_mem_range (E := C(S, ℂ)) φ I.toEmbedding f b hb
    simp only [Matrix.of_apply, h1, h2, basisEvalMat_apply]

private lemma det_coeffMat_mul_normSq_eq_var {S : Type*} [TopologicalSpace S]
    {n m : ℕ} (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (I : Fin m ↪o Fin n) (x : Fin n → S) :
    (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det *
        (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ) =
      starRingEnd ℂ (slaterWedge (fun a ↦ (φ a : S → ℂ)) x) *
        slaterWedge (fun b : Fin n ↦
          (replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f b : S → ℂ)) x := by
  have hMdet_eq : (basisEvalMat φ x).det = slaterWedge (fun j ↦ (φ j : S → ℂ)) x := rfl
  have hcm : (Complex.normSq (basisEvalMat φ x).det : ℂ) =
      (basisEvalMat φ x).det * starRingEnd ℂ (basisEvalMat φ x).det := by
    rw [Complex.mul_conj', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  by_cases hdet : slaterWedge (fun j ↦ (φ j : S → ℂ)) x = 0
  · simp [hdet]
  · have hMdet : (basisEvalMat φ x).det ≠ 0 := by rwa [hMdet_eq]
    have hcramer := cramer_minor_det_mul_normSq (basisEvalMat φ x) hMdet I.toEmbedding
      (coeffMat φ f x) (funcEvalMat f x) (basisEvalMat_mul_coeffMat φ f x hdet)
    simp only [Complex.star_def] at hcramer
    rw [← hMdet_eq, hcm, hcramer, ← det_replaceCols_basis_func_eq_slaterWedge_var φ f I x]
    change (replaceCols (basisEvalMat φ x) I.toEmbedding (funcEvalMat f x)).det *
        starRingEnd ℂ (basisEvalMat φ x).det = _
    ring

private lemma normSq_det_coeffMat_mul_normSq_of_ne_zero_var {S : Type*} [TopologicalSpace S]
    {n m : ℕ} (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (I : Fin m ↪o Fin n)
    {x : Fin n → S} (hdet : slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0) :
    Complex.normSq (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det *
        Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) =
      ‖slaterWedge (fun b : Fin n ↦
        (replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f b : S → ℂ)) x‖ ^ 2 := by
  have hMdet_eq : (basisEvalMat φ x).det = slaterWedge (fun j ↦ (φ j : S → ℂ)) x := rfl
  have hMdet : (basisEvalMat φ x).det ≠ 0 := by rwa [hMdet_eq]
  have hcramer := cramer_minor_det (basisEvalMat φ x) hMdet I.toEmbedding
    (coeffMat φ f x) (funcEvalMat f x) (basisEvalMat_mul_coeffMat φ f x hdet)
  have hnz : Complex.normSq (basisEvalMat φ x).det ≠ 0 :=
    mt Complex.normSq_eq_zero.mp hMdet
  rw [← hMdet_eq, hcramer, map_mul, Complex.normSq_inv,
    ← det_replaceCols_basis_func_eq_slaterWedge_var φ f I x,
    mul_comm _ (Complex.normSq (basisEvalMat φ x).det),
    mul_inv_cancel_left₀ hnz, Complex.normSq_eq_norm_sq]

private lemma measurable_coeffMat_entry_var {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] {n m : ℕ}
    (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (i : Fin n) (j : Fin m) :
    Measurable (fun x : Fin n → S ↦ coeffMat φ f x i j) := by
  have hM_cont : Continuous (fun x : Fin n → S ↦ (basisEvalMat φ x : Matrix (Fin n) (Fin n) ℂ)) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ (φ b).continuous.comp (continuous_apply a)
  have hdet_meas : Measurable (fun x : Fin n → S ↦ ((basisEvalMat φ x).det)⁻¹) :=
    (Continuous.matrix_det hM_cont).measurable.inv
  have hadj_meas (a b : Fin n) :
      Measurable (fun x : Fin n → S ↦ (basisEvalMat φ x).adjugate a b) :=
    ((continuous_apply b).comp ((continuous_apply a).comp
      (Continuous.matrix_adjugate hM_cont))).measurable
  simp only [coeffMat_def, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.smul_apply, smul_eq_mul, funcEvalMat_apply]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact ((hdet_meas.mul (hadj_meas i k)).mul
    ((f j).continuous.comp (continuous_apply k)).measurable)

private lemma measurable_det_rowSubmatrix_coeffMat_var {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] {n m : ℕ}
    (φ : Fin n → C(S, ℂ)) (f : Fin m → C(S, ℂ)) (I : Fin m ↪o Fin n) :
    Measurable (fun x : Fin n → S ↦ (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det) := by
  simp_rw [Matrix.det_apply]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  refine Measurable.const_smul ?_ _
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact measurable_coeffMat_entry_var φ f (I (σ i)) i

private lemma injective_of_slaterWedge_ne_zero_var {S : Type*} {n : ℕ}
    {g : Fin n → S → ℂ} {x : Fin n → S} (hdet : slaterWedge g x ≠ 0) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  exact hdet (slaterWedge_eq_zero_of_eq g x hne hij)

private lemma normSq_sum_orthonormal_slaterWedge_var {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] {lam : Measure S} [SigmaFinite lam] {n m : ℕ}
    {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (α : (Fin m ↪o Fin n) → ℂ) :
    ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          ‖∑ I : Fin m ↪o Fin n, α I * slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y‖ ^ 2
        ∂(piMeas m lam) =
      ∑ I : Fin m ↪o Fin n, Complex.normSq (α I) := by
  classical
  have hmem (I : Fin m ↪o Fin n) :
      MemLp (slaterWedge (fun k ↦ (φ (I k) : S → ℂ))) 2 (piMeas m lam) :=
    slaterWedge_memLp fun k ↦ hφ_mem (I k)
  have hnorm_re : (fun y : Fin m → S ↦
      ‖∑ I : Fin m ↪o Fin n, α I * slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y‖ ^ 2) =
      fun y : Fin m → S ↦
        RCLike.re (∑ I : Fin m ↪o Fin n, ∑ J : Fin m ↪o Fin n,
          (starRingEnd ℂ (α I) * α J) *
            (starRingEnd ℂ (slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
              slaterWedge (fun k ↦ (φ (J k) : S → ℂ)) y)) := by
    ext y
    have hcm := Complex.conj_mul'
      (∑ I : Fin m ↪o Fin n, α I * slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y)
    have hre : ‖∑ I : Fin m ↪o Fin n, α I * slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y‖ ^ 2 =
        RCLike.re (starRingEnd ℂ
            (∑ I : Fin m ↪o Fin n, α I * slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
          (∑ J : Fin m ↪o Fin n, α J * slaterWedge (fun k ↦ (φ (J k) : S → ℂ)) y)) := by
      exact_mod_cast (congrArg RCLike.re hcm).symm
    rw [hre]
    congr 1
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [map_mul]
    ring
  have hint_double : Integrable (fun y : Fin m → S ↦
      ∑ I : Fin m ↪o Fin n, ∑ J : Fin m ↪o Fin n,
        (starRingEnd ℂ (α I) * α J) *
          (starRingEnd ℂ (slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
            slaterWedge (fun k ↦ (φ (J k) : S → ℂ)) y)) (piMeas m lam) :=
    integrable_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun J _ ↦
        (integrable_conj_mul_var (hmem I) (hmem J)).const_mul _
  rw [hnorm_re, integral_re hint_double,
    integral_finsetSum Finset.univ fun I _ ↦
      integrable_finsetSum Finset.univ fun J _ ↦
        (integrable_conj_mul_var (hmem I) (hmem J)).const_mul _]
  simp only [RCLike.re_to_complex, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun J _ ↦
    (integrable_conj_mul_var (hmem I) (hmem J)).const_mul _]
  simp only [Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_eq_single I]
  · have horth := orthonormal_slaterWedge_emb (fun j ↦ hφ_mem j) hφ_orth I I
    simp only [↓reduceIte] at horth
    have hmul : ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ (α I) * α I) *
            (starRingEnd ℂ (slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
              slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) ∂(piMeas m lam) =
        (starRingEnd ℂ (α I) * α I) * 1 := by
      rw [integral_const_mul, ← mul_assoc, mul_comm ((m.factorial : ℂ))⁻¹, mul_assoc]
      exact congrArg ((starRingEnd ℂ (α I) * α I) * ·) horth
    have hcm := Complex.conj_mul' (α I)
    have hre_term : (((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ (α I) * α I) *
            (starRingEnd ℂ (slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
              slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) ∂(piMeas m lam)).re =
        Complex.normSq (α I) := by
      rw [hmul, mul_one, hcm]
      norm_cast
      simp [Complex.normSq_eq_norm_sq]
    simpa [Complex.mul_re] using hre_term
  · intro J _ hJI
    have horth := orthonormal_slaterWedge_emb (fun j ↦ hφ_mem j) hφ_orth I J
    simp only [hJI.symm, ↓reduceIte] at horth
    have hmul : ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ (α I) * α J) *
            (starRingEnd ℂ (slaterWedge (fun k ↦ (φ (I k) : S → ℂ)) y) *
              slaterWedge (fun k ↦ (φ (J k) : S → ℂ)) y) ∂(piMeas m lam) = 0 := by
      rw [integral_const_mul, ← mul_assoc, mul_comm ((m.factorial : ℂ))⁻¹, mul_assoc]
      exact (congrArg ((starRingEnd ℂ (α I) * α J) * ·) horth).trans (mul_zero _)
    simpa [Complex.mul_re] using congrArg Complex.re hmul
  · intro hnot
    exact absurd (Finset.mem_univ I) hnot

private lemma integrable_configDppMeasure_real_of_ae {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    (lam : Measure S) {n : ℕ} (φ : Fin n → C(S, ℂ)) {F : ConfigSpace n S → ℝ}
    (hF : Measurable F) {G : (Fin n → S) → ℝ} (hG : Integrable G (piMeas n lam))
    (hae : ∀ᵐ x : Fin n → S ∂(piMeas n lam),
      (by classical exact if hx : Function.Injective x then F (tupleToConfig x hx) else 0) *
        Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) = G x) :
    Integrable F (configDppMeasure lam φ) := by
  classical
  by_cases hne : Nonempty (ConfigSpace n S)
  · rw [configDppMeasure_of_nonempty lam φ hne,
      integrable_map_measure hF.aestronglyMeasurable
        (measurable_tupleToConfigOr hne.some).aemeasurable,
      tupleDppMeasure_def]
    have hdens_meas : Measurable (fun x : Fin n → S ↦ ENNReal.ofReal (dppDensity n φ x)) := by
      simp only [dppDensity_def]
      exact (Continuous.measurable (continuous_const.mul
        (Complex.continuous_normSq.comp (slaterWedgeCont φ).continuous))).ennreal_ofReal
    rw [integrable_withDensity_iff hdens_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq_dens : (fun x : Fin n → S ↦
        (F ∘ tupleToConfigOr hne.some) x *
          (ENNReal.ofReal (dppDensity n φ x)).toReal) =ᵐ[piMeas n lam]
        fun x : Fin n → S ↦ ((n.factorial : ℝ))⁻¹ * G x := by
      filter_upwards [hae] with x hx_eq
      dsimp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (dppDensity_nonneg n φ x), dppDensity_def]
      by_cases hinj : Function.Injective x
      · simp only [tupleToConfigOr_of_injective hne.some hinj, hinj, ↓reduceDIte] at hx_eq ⊢
        calc
          F (tupleToConfig x hinj) *
              (((n.factorial : ℝ))⁻¹ * Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x))
              = ((n.factorial : ℝ))⁻¹ *
                  (F (tupleToConfig x hinj) *
                    Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x)) := by ring
          _ = ((n.factorial : ℝ))⁻¹ * G x := by rw [hx_eq]
      · have h0 : dppDensity n φ x = 0 := dppDensity_eq_zero_of_not_injective n φ hinj
        have hnsq0 : Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) = 0 := by
          have hfac : ((n.factorial : ℝ))⁻¹ ≠ 0 :=
            inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
          rw [dppDensity_def] at h0
          exact (mul_eq_zero.mp h0).resolve_left hfac
        simp only [tupleToConfigOr_of_not_injective hne.some hinj, hinj, ↓reduceDIte, hnsq0,
          mul_zero] at hx_eq ⊢
        simp [← hx_eq]
    exact (hG.const_mul ((n.factorial : ℝ))⁻¹).congr heq_dens.symm
  · rw [configDppMeasure_of_isEmpty lam φ hne]
    exact integrable_zero_measure

private lemma configDppMeasure_integral_real_of_ae {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    (lam : Measure S) {n : ℕ} (φ : Fin n → C(S, ℂ)) {F : ConfigSpace n S → ℝ}
    (hF : Measurable F) {G : (Fin n → S) → ℝ} (hG : Integrable G (piMeas n lam))
    (hae : ∀ᵐ x : Fin n → S ∂(piMeas n lam),
      (by classical exact if hx : Function.Injective x then F (tupleToConfig x hx) else 0) *
        Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) = G x) :
    ∫ X : ConfigSpace n S, F X ∂(configDppMeasure lam φ) =
      ((n.factorial : ℝ))⁻¹ * ∫ x : Fin n → S, G x ∂(piMeas n lam) := by
  classical
  have hF_cx : AEStronglyMeasurable (fun X : ConfigSpace n S ↦ (F X : ℂ))
      (configDppMeasure lam φ) :=
    (Complex.continuous_ofReal.measurable.comp hF).aestronglyMeasurable
  have hcx := configDppMeasure_integral_eq lam φ hF_cx
  have hre : Complex.re (∫ X : ConfigSpace n S, (F X : ℂ) ∂(configDppMeasure lam φ)) =
      Complex.re (((n.factorial : ℂ))⁻¹ *
        ∫ x : Fin n → S,
          (if hx : Function.Injective x then ((F (tupleToConfig x hx) : ℝ) : ℂ) else 0) *
            (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ) ∂(piMeas n lam)) :=
    congrArg Complex.re hcx
  have hint_F_cx : Integrable (fun X : ConfigSpace n S ↦ (F X : ℂ)) (configDppMeasure lam φ) :=
    (integrable_configDppMeasure_real_of_ae lam φ hF hG hae).ofReal
  have hre_lhs : Complex.re (∫ X : ConfigSpace n S, (F X : ℂ) ∂(configDppMeasure lam φ)) =
      ∫ X : ConfigSpace n S, F X ∂(configDppMeasure lam φ) := by
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using (integral_re hint_F_cx).symm
  rw [hre_lhs] at hre
  have hcast_mul : Complex.re (((n.factorial : ℂ))⁻¹ *
      ∫ x : Fin n → S,
        (if hx : Function.Injective x then ((F (tupleToConfig x hx) : ℝ) : ℂ) else 0) *
          (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ) ∂(piMeas n lam)) =
      ((n.factorial : ℝ))⁻¹ *
        Complex.re (∫ x : Fin n → S,
          (if hx : Function.Injective x then ((F (tupleToConfig x hx) : ℝ) : ℂ) else 0) *
            (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ) ∂(piMeas n lam)) := by
    have h1 : (((n.factorial : ℂ))⁻¹ : ℂ) = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, mul_comm, Complex.re_mul_ofReal, mul_comm]
  have hint_cx : Integrable (fun x : Fin n → S ↦
      (if hx : Function.Injective x then ((F (tupleToConfig x hx) : ℝ) : ℂ) else 0) *
        (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ)) (piMeas n lam) := by
    have heq_cx : (fun x : Fin n → S ↦
        (if hx : Function.Injective x then ((F (tupleToConfig x hx) : ℝ) : ℂ) else 0) *
          (Complex.normSq (slaterWedge (fun j ↦ (φ j : S → ℂ)) x) : ℂ)) =ᵐ[piMeas n lam]
        fun x : Fin n → S ↦ (G x : ℂ) := by
      filter_upwards [hae] with x hx_eq
      by_cases hx : Function.Injective x <;> simp [hx] at hx_eq ⊢ <;>
        simpa only [Complex.ofReal_mul, Complex.ofReal_zero] using
          congrArg (fun r : ℝ ↦ (r : ℂ)) hx_eq
    exact hG.ofReal.congr heq_cx.symm
  rw [hcast_mul, ← RCLike.re_to_complex, ← integral_re hint_cx] at hre
  simp only [RCLike.re_to_complex] at hre
  rw [hre]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx_eq
  convert hx_eq using 1
  split_ifs <;> simp

/-- Joint integrability and expectation identity for the squared
$L^2(S^m, \frac{1}{m!}\lambda^{\otimes m})$ norm of the centered exterior projection
$\mathsf{P}_{\mathsf{X}} f_0 \wedge \dots \wedge \mathsf{P}_{\mathsf{X}} f_{m-1} -
\mathsf{\Pi}^H f_0 \wedge \dots \wedge \mathsf{\Pi}^H f_{m-1}$
(paper , `\eqref{eq:second-moment}`, lines 175–185). -/
theorem variance_centered_wedge_spec {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    {lam : Measure S} [SigmaFinite lam] {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (hdet_ae : ∀ᵐ x : Fin n → S ∂(piMeas n lam),
      slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0)
    (hm : 1 ≤ m) (f : Fin m → C(S, ℂ))
    (hf : ∀ i : Fin m, MemLp (fun s : S ↦ (f i s : ℂ)) 2 lam) :
    Integrable (fun X : ConfigSpace n S ↦
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          ‖slaterWedge (fun i ↦
            (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 (f i) : S → ℂ)) y -
            slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (f i)) y‖ ^ 2
        ∂(piMeas m lam))
      (configDppMeasure lam φ) ∧
    ∫ X : ConfigSpace n S,
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          ‖slaterWedge (fun i ↦
            (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 (f i) : S → ℂ)) y -
            slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (f i)) y‖ ^ 2
        ∂(piMeas m lam)
      ∂(configDppMeasure lam φ) =
    ∑ k ∈ Finset.Icc 1 m,
      (Nat.choose (n + k - m) k : ℝ) *
        piKL2NormSq m lam (fun j ↦ (φ j : S → ℂ)) k (fun i ↦ (f i : S → ℂ)) := by
  classical
  let φ₀ : Fin n → S → ℂ := fun j s ↦ φ j s
  let f₀ : Fin m → S → ℂ := fun i s ↦ f i s
  let H := Submodule.span ℂ (Set.range φ)
  by_cases hmn : m ≤ n
  · have hfin : FiniteDimensional ℂ H := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hdim : Module.finrank ℂ H = n := finrank_span_orthonormal_eq hφ_mem hφ_orth
    let gI (I : Fin m ↪o Fin n) : ℂ := (rowSubmatrix (gramMat lam φ f) I.toEmbedding).det
    let detA (x : Fin n → S) (I : Fin m ↪o Fin n) : ℂ :=
      (rowSubmatrix (coeffMat φ f x) I.toEmbedding).det
    let wφ (I : Fin m ↪o Fin n) : Fin m → S → ℂ := fun k ↦ φ₀ (I k)
    have hvar_X (X : ConfigSpace n S) :
        ((m.factorial : ℝ))⁻¹ *
          ∫ y : Fin m → S,
            ‖slaterWedge (fun i ↦ (obliqueProjCont H X.1 (f i) : S → ℂ)) y -
              slaterWedge (fun i ↦ projHOfOrthonormal lam φ₀ (f i)) y‖ ^ 2
          ∂(piMeas m lam) =
        ∑ I : Fin m ↪o Fin n,
          if hcompl : IsCompl H (vanishingSubmodule S X.1) then
            let x := Classical.choose (exists_tupleToConfig_eq X)
            Complex.normSq (detA x I - gI I)
          else Complex.normSq (gI I) := by
      have hWH : slaterWedge (fun i ↦ projHOfOrthonormal lam φ₀ (f i)) =
          fun y ↦ ∑ I : Fin m ↪o Fin n, gI I * slaterWedge (wφ I) y :=
        funext fun y ↦ slaterWedge_projH_eq_sum lam φ f y
      by_cases hcompl : IsCompl H (vanishingSubmodule S X.1)
      · simp only [hcompl, ↓reduceDIte]
        let x := Classical.choose (exists_tupleToConfig_eq X)
        obtain ⟨hx, hX⟩ := Classical.choose_spec (exists_tupleToConfig_eq X)
        have hdet : slaterWedge φ₀ x ≠ 0 :=
          (isCompl_vanishingSubmodule_iff H hdim φ rfl X.1 X.2).mp hcompl x
            (congrArg Subtype.val hX)
        have hWX : slaterWedge (fun i ↦ (obliqueProjCont H X.1 (f i) : S → ℂ)) =
            fun y ↦ ∑ I : Fin m ↪o Fin n, detA x I * slaterWedge (wφ I) y := by
          ext y; rw [← hX]; exact slaterWedge_obliqueProj_eq_sum hφ_mem hφ_orth f x hx hdet y
        have hdiff : (fun y : Fin m → S ↦
            ‖slaterWedge (fun i ↦ (obliqueProjCont H X.1 (f i) : S → ℂ)) y -
              slaterWedge (fun i ↦ projHOfOrthonormal lam φ₀ (f i)) y‖ ^ 2) =
            fun y : Fin m → S ↦
              ‖∑ I : Fin m ↪o Fin n, (detA x I - gI I) * slaterWedge (wφ I) y‖ ^ 2 := by
          ext y; rw [hWX, hWH, ← Finset.sum_sub_distrib]; congr 2
          exact Finset.sum_congr rfl fun I _ ↦ by ring
        rw [hdiff, normSq_sum_orthonormal_slaterWedge_var hφ_mem hφ_orth]
      · simp only [hcompl, ↓reduceDIte]
        have hob0 : obliqueProjCont H X.1 = 0 := obliqueProjCont_eq_zero_of_not_isCompl hcompl
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
        have hWX0 : slaterWedge (fun i ↦ (obliqueProjCont H X.1 (f i) : S → ℂ)) = 0 := by
          ext y; rw [slaterWedge_apply]
          exact Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by simp [hob0]
        have hdiff : (fun y : Fin (m' + 1) → S ↦
            ‖slaterWedge (fun i ↦ (obliqueProjCont H X.1 (f i) : S → ℂ)) y -
              slaterWedge (fun i ↦ projHOfOrthonormal lam φ₀ (f i)) y‖ ^ 2) =
            fun y : Fin (m' + 1) → S ↦
              ‖∑ I : Fin (m' + 1) ↪o Fin n, gI I * slaterWedge (wφ I) y‖ ^ 2 := by
          ext y; rw [hWX0, hWH]; simp [norm_neg]
        rw [hdiff, normSq_sum_orthonormal_slaterWedge_var hφ_mem hφ_orth]
    have hcoeff_inj (x : Fin n → S) (hx : Function.Injective x)
        (hcompl : IsCompl H (vanishingSubmodule S (tupleToConfig x hx).1))
        (I : Fin m ↪o Fin n) :
        detA (Classical.choose (exists_tupleToConfig_eq (tupleToConfig x hx))) I = detA x I := by
      let y := Classical.choose (exists_tupleToConfig_eq (tupleToConfig x hx))
      obtain ⟨hy, hY⟩ := Classical.choose_spec (exists_tupleToConfig_eq (tupleToConfig x hx))
      have hdet_x : slaterWedge φ₀ x ≠ 0 :=
        (isCompl_vanishingSubmodule_iff H hdim φ rfl
          (tupleToConfig x hx).1 (tupleToConfig x hx).2).mp hcompl x rfl
      have hdet_y : slaterWedge φ₀ y ≠ 0 :=
        (isCompl_vanishingSubmodule_iff H hdim φ rfl
          (tupleToConfig x hx).1 (tupleToConfig x hx).2).mp hcompl y (congrArg Subtype.val hY)
      have hdiff_zero : ((m.factorial : ℝ))⁻¹ *
          ∫ s : Fin m → S,
            ‖∑ J : Fin m ↪o Fin n, (detA y J - detA x J) * slaterWedge (wφ J) s‖ ^ 2
          ∂(piMeas m lam) = 0 := by
        have hzero_fn : (fun s : Fin m → S ↦
            ‖∑ J : Fin m ↪o Fin n, (detA y J - detA x J) * slaterWedge (wφ J) s‖ ^ 2) =
            fun _ ↦ 0 := by
          ext s
          have hsub : ∑ J : Fin m ↪o Fin n, (detA y J - detA x J) * slaterWedge (wφ J) s = 0 := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
            rw [← slaterWedge_obliqueProj_eq_sum hφ_mem hφ_orth f y hy hdet_y s,
              ← slaterWedge_obliqueProj_eq_sum hφ_mem hφ_orth f x hx hdet_x s, hY, sub_self]
          simp [hsub]
        rw [hzero_fn, integral_zero, mul_zero]
      rw [normSq_sum_orthonormal_slaterWedge_var hφ_mem hφ_orth] at hdiff_zero
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun J _ ↦ Complex.normSq_nonneg _).mp
          hdiff_zero I (Finset.mem_univ I)))
    let F_var : ConfigSpace n S → ℝ := fun X ↦
      ∑ I : Fin m ↪o Fin n,
        if hcompl : IsCompl H (vanishingSubmodule S X.1) then
          Complex.normSq (detA (Classical.choose (exists_tupleToConfig_eq X)) I - gI I)
        else Complex.normSq (gI I)
    let G_var : (Fin n → S) → ℝ := fun x ↦
      ∑ I : Fin m ↪o Fin n, Complex.normSq (detA x I - gI I) * Complex.normSq (slaterWedge φ₀ x)
    have hF_meas : Measurable F_var := by
      rw [measurable_configSpace_iff]
      refine Finset.measurable_sum Finset.univ fun I _ ↦ ?_
      have heq_sub : (fun x : {x : Fin n → S // Function.Injective x} ↦
          if hcompl : IsCompl H (vanishingSubmodule S (tupleToConfig x.1 x.2).1) then
            Complex.normSq
              (detA (Classical.choose (exists_tupleToConfig_eq (tupleToConfig x.1 x.2))) I - gI I)
          else Complex.normSq (gI I)) =
          fun x : {x : Fin n → S // Function.Injective x} ↦
            if slaterWedge φ₀ x.1 = 0 then Complex.normSq (gI I)
            else Complex.normSq (detA x.1 I - gI I) := by
        ext x
        by_cases hdet : slaterWedge φ₀ x.1 = 0
        · have hnot : ¬ IsCompl H (vanishingSubmodule S (tupleToConfig x.1 x.2).1) := by
            rw [isCompl_vanishingSubmodule_iff H hdim φ rfl
              (tupleToConfig x.1 x.2).1 (tupleToConfig x.1 x.2).2]
            intro hall; exact (hall x.1 rfl) hdet
          simp [hdet, hnot]
        · have hcompl : IsCompl H (vanishingSubmodule S (tupleToConfig x.1 x.2).1) := by
            rw [isCompl_vanishingSubmodule_iff H hdim φ rfl
              (tupleToConfig x.1 x.2).1 (tupleToConfig x.1 x.2).2]
            intro y hy; obtain ⟨σ, hσ⟩ := exists_perm_eq_of_tupleToFinset_eq x.2 hy
            rw [← hσ, slaterWedge_comp_perm] at hdet; exact right_ne_zero_of_mul hdet
          simp only [hdet, ↓reduceIte, hcompl, ↓reduceDIte]
          congr 2; exact hcoeff_inj x.1 x.2 hcompl I
      rw [heq_sub]
      refine Measurable.ite
        (((slaterWedgeCont φ).continuous.comp continuous_subtype_val).measurable
          (measurableSet_singleton 0)) measurable_const ?_
      exact Complex.continuous_normSq.measurable.comp
        (((measurable_det_rowSubmatrix_coeffMat_var φ f I).comp measurable_subtype_coe).sub
          measurable_const)
    have h1_int (I : Fin m ↪o Fin n) : Integrable (fun x : Fin n → S ↦
        Complex.normSq (detA x I) * Complex.normSq (slaterWedge φ₀ x)) (piMeas n lam) := by
      let ψI : Fin n → C(S, ℂ) := replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f
      have hae1 : (fun x : Fin n → S ↦
          Complex.normSq (detA x I) * Complex.normSq (slaterWedge φ₀ x)) =ᵐ[piMeas n lam]
          fun x : Fin n → S ↦ ‖slaterWedge (fun b ↦ (ψI b : S → ℂ)) x‖ ^ 2 := by
        filter_upwards [hdet_ae] with x hdet
        exact normSq_det_coeffMat_mul_normSq_of_ne_zero_var φ f I hdet
      exact ((memLp_two_iff_integrable_sq_norm
        (slaterWedge_memLp (replaceVectorFamily_memLp_var hφ_mem I hf)).aestronglyMeasurable).mp
        (slaterWedge_memLp (replaceVectorFamily_memLp_var hφ_mem I hf))).congr hae1.symm
    have h2_int (I : Fin m ↪o Fin n) : Integrable (fun x : Fin n → S ↦
        (starRingEnd ℂ (gI I) * detA x I).re * Complex.normSq (slaterWedge φ₀ x))
        (piMeas n lam) := by
      let ψI : Fin n → C(S, ℂ) := replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f
      have heq_re : (fun x : Fin n → S ↦
          (starRingEnd ℂ (gI I) * detA x I).re * Complex.normSq (slaterWedge φ₀ x)) =
          fun x : Fin n → S ↦
            (starRingEnd ℂ (gI I) *
              (starRingEnd ℂ (slaterWedge φ₀ x) * slaterWedge (fun b ↦ (ψI b : S → ℂ)) x)).re := by
        ext x; rw [← det_coeffMat_mul_normSq_eq_var φ f I x, ← mul_assoc]
        exact (Complex.re_mul_ofReal _ _).symm
      rw [heq_re]
      exact ((integrable_conj_mul_var (slaterWedge_memLp fun j ↦ hφ_mem j)
        (slaterWedge_memLp (replaceVectorFamily_memLp_var hφ_mem I hf))).const_mul _).re
    have h3_int (I : Fin m ↪o Fin n) : Integrable (fun x : Fin n → S ↦
        Complex.normSq (gI I) * Complex.normSq (slaterWedge φ₀ x)) (piMeas n lam) := by
      have hsq := (memLp_two_iff_integrable_sq_norm
        (slaterWedge_memLp fun j ↦ hφ_mem j).aestronglyMeasurable).mp
        (slaterWedge_memLp fun j ↦ hφ_mem j)
      have heq3 : (fun x : Fin n → S ↦
          Complex.normSq (gI I) * Complex.normSq (slaterWedge φ₀ x)) =
          fun x : Fin n → S ↦ Complex.normSq (gI I) * ‖slaterWedge φ₀ x‖ ^ 2 := by
        ext x; simp [Complex.normSq_eq_norm_sq]
      rw [heq3]; exact hsq.const_mul _
    have hdecomp (I : Fin m ↪o Fin n) : (fun x : Fin n → S ↦
        Complex.normSq (detA x I - gI I) * Complex.normSq (slaterWedge φ₀ x)) =
        fun x : Fin n → S ↦
          (Complex.normSq (detA x I) * Complex.normSq (slaterWedge φ₀ x) -
            2 * ((starRingEnd ℂ (gI I) * detA x I).re * Complex.normSq (slaterWedge φ₀ x))) +
          Complex.normSq (gI I) * Complex.normSq (slaterWedge φ₀ x) := by
      ext x
      have hsq := Complex.normSq_sub (detA x I) (gI I)
      rw [hsq]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hG_term_int (I : Fin m ↪o Fin n) : Integrable (fun x : Fin n → S ↦
        Complex.normSq (detA x I - gI I) * Complex.normSq (slaterWedge φ₀ x)) (piMeas n lam) := by
      rw [hdecomp I]; exact ((h1_int I).sub ((h2_int I).const_mul 2)).add (h3_int I)
    have hG_int : Integrable G_var (piMeas n lam) :=
      integrable_finsetSum Finset.univ fun I _ ↦ hG_term_int I
    have hae_FG : ∀ᵐ x : Fin n → S ∂(piMeas n lam),
        (if hx : Function.Injective x then F_var (tupleToConfig x hx) else 0) *
          Complex.normSq (slaterWedge φ₀ x) = G_var x := by
      filter_upwards [hdet_ae] with x hdet
      have hx : Function.Injective x := injective_of_slaterWedge_ne_zero_var hdet
      have hcompl : IsCompl H (vanishingSubmodule S (tupleToConfig x hx).1) := by
        rw [isCompl_vanishingSubmodule_iff H hdim φ rfl
          (tupleToConfig x hx).1 (tupleToConfig x hx).2]
        intro y hy; obtain ⟨σ, hσ⟩ := exists_perm_eq_of_tupleToFinset_eq hx hy
        rw [← hσ, slaterWedge_comp_perm] at hdet; exact right_ne_zero_of_mul hdet
      simp only [hx, ↓reduceDIte, F_var, G_var, hcompl, Finset.sum_mul]
      exact Finset.sum_congr rfl fun I _ ↦ by rw [hcoeff_inj x hx hcompl I]
    have hfn_eq : (fun X : ConfigSpace n S ↦
        ((m.factorial : ℝ))⁻¹ *
          ∫ y : Fin m → S,
            ‖slaterWedge (fun i ↦ (obliqueProjCont H X.1 (f i) : S → ℂ)) y -
              slaterWedge (fun i ↦ projHOfOrthonormal lam φ₀ (f i)) y‖ ^ 2
          ∂(piMeas m lam)) = F_var := funext hvar_X
    refine ⟨?_, ?_⟩
    · rw [hfn_eq]
      exact integrable_configDppMeasure_real_of_ae lam φ hF_meas hG_int hae_FG
    · change ∫ X : ConfigSpace n S,
        ((m.factorial : ℝ))⁻¹ *
          ∫ y : Fin m → S,
            ‖slaterWedge (fun i ↦ (obliqueProjCont H X.1 (f i) : S → ℂ)) y -
              slaterWedge (fun i ↦ projHOfOrthonormal lam φ₀ (f i)) y‖ ^ 2
          ∂(piMeas m lam)
        ∂(configDppMeasure lam φ) = _
      rw [hfn_eq, configDppMeasure_integral_real_of_ae lam φ hF_meas hG_int hae_FG,
        integral_finsetSum Finset.univ fun I _ ↦ hG_term_int I, Finset.mul_sum]
      have hterm_re (I : Fin m ↪o Fin n) :
          ((n.factorial : ℝ))⁻¹ *
            ∫ x : Fin n → S,
              Complex.normSq (detA x I - gI I) * Complex.normSq (slaterWedge φ₀ x) ∂(piMeas n lam) =
          (((m.factorial : ℂ))⁻¹ *
            ∫ y : Fin m → S,
              starRingEnd ℂ (slaterWedge f₀ y) *
                slaterWedge
                  (fun i s ↦ projHPerpOfOrthonormal lam φ₀ (f i) s +
                    ∑ k : Fin m, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) * φ (I k) s) y
              ∂(piMeas m lam)).re - Complex.normSq (gI I) := by
        have hcx_id := integral_normSq_det_coeffMat_mul_normSq hφ_mem hφ_orth hdet_ae hf I
        have hre_id : RCLike.re (((n.factorial : ℂ))⁻¹ *
            ∫ x : Fin n → S,
              (Complex.normSq (detA x I) : ℂ) * (Complex.normSq (slaterWedge φ₀ x) : ℂ)
              ∂(piMeas n lam)) =
            RCLike.re (((m.factorial : ℂ))⁻¹ *
              ∫ y : Fin m → S,
                starRingEnd ℂ (slaterWedge f₀ y) *
                  slaterWedge
                    (fun i s ↦ projHPerpOfOrthonormal lam φ₀ (f i) s +
                      ∑ k : Fin m, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) * φ (I k) s) y
                ∂(piMeas m lam)) := congrArg RCLike.re hcx_id
        have heq_cx : (fun x : Fin n → S ↦
            (Complex.normSq (detA x I) : ℂ) * (Complex.normSq (slaterWedge φ₀ x) : ℂ)) =
            fun x : Fin n → S ↦
              ((Complex.normSq (detA x I) * Complex.normSq (slaterWedge φ₀ x) : ℝ) : ℂ) := by
          ext x; push_cast; rfl
        have h1_cast : (((n.factorial : ℂ))⁻¹ : ℂ) = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by
          push_cast; rfl
        have hre_lhs : RCLike.re (((n.factorial : ℂ))⁻¹ *
            ∫ x : Fin n → S,
              (Complex.normSq (detA x I) : ℂ) * (Complex.normSq (slaterWedge φ₀ x) : ℂ)
              ∂(piMeas n lam)) =
            ((n.factorial : ℝ))⁻¹ *
              ∫ x : Fin n → S,
                Complex.normSq (detA x I) * Complex.normSq (slaterWedge φ₀ x) ∂(piMeas n lam) := by
          have hint_re1 : (∫ x : Fin n → S,
              ((Complex.normSq (detA x I) * Complex.normSq (slaterWedge φ₀ x) : ℝ) : ℂ)
              ∂(piMeas n lam)).re =
            ∫ x : Fin n → S,
              Complex.normSq (detA x I) * Complex.normSq (slaterWedge φ₀ x) ∂(piMeas n lam) := by
            have h0 : RCLike.re (∫ x : Fin n → S,
                ((Complex.normSq (detA x I) * Complex.normSq (slaterWedge φ₀ x) : ℝ) : ℂ)
                ∂(piMeas n lam)) =
              ∫ x : Fin n → S,
                RCLike.re ((Complex.normSq (detA x I) * Complex.normSq (slaterWedge φ₀ x) : ℝ) : ℂ)
                ∂(piMeas n lam) := (integral_re (h1_int I).ofReal).symm
            simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h0
          rw [h1_cast, RCLike.re_to_complex, mul_comm, Complex.re_mul_ofReal, mul_comm, heq_cx,
            ← hint_re1]
        rw [hre_lhs] at hre_id
        have hcross_val : ((n.factorial : ℝ))⁻¹ *
            ∫ x : Fin n → S,
              (starRingEnd ℂ (gI I) * detA x I).re * Complex.normSq (slaterWedge φ₀ x)
              ∂(piMeas n lam) = Complex.normSq (gI I) := by
          let ψI : Fin n → C(S, ℂ) := replaceVectorFamily (E := C(S, ℂ)) φ I.toEmbedding f
          have hint_d : Integrable (fun x : Fin n → S ↦
              starRingEnd ℂ (gI I) *
                (starRingEnd ℂ (slaterWedge φ₀ x) * slaterWedge (fun b ↦ (ψI b : S → ℂ)) x))
              (piMeas n lam) :=
            (integrable_conj_mul_var (slaterWedge_memLp fun j ↦ hφ_mem j)
              (slaterWedge_memLp (replaceVectorFamily_memLp_var hφ_mem I hf))).const_mul _
          have heq_re : (fun x : Fin n → S ↦
              (starRingEnd ℂ (gI I) * detA x I).re * Complex.normSq (slaterWedge φ₀ x)) =
              fun x : Fin n → S ↦
                (starRingEnd ℂ (gI I) *
                  (starRingEnd ℂ (slaterWedge φ₀ x) *
                    slaterWedge (fun b ↦ (ψI b : S → ℂ)) x)).re := by
            ext x; rw [← det_coeffMat_mul_normSq_eq_var φ f I x, ← mul_assoc]
            exact (Complex.re_mul_ofReal _ _).symm
          have hint_re : (∫ x : Fin n → S,
              (starRingEnd ℂ (gI I) *
                (starRingEnd ℂ (slaterWedge φ₀ x) * slaterWedge (fun b ↦ (ψI b : S → ℂ)) x)).re
              ∂(piMeas n lam)) =
            (∫ x : Fin n → S,
              starRingEnd ℂ (gI I) *
                (starRingEnd ℂ (slaterWedge φ₀ x) * slaterWedge (fun b ↦ (ψI b : S → ℂ)) x)
              ∂(piMeas n lam)).re := by
            simpa only [RCLike.re_to_complex] using integral_re hint_d
          rw [heq_re, hint_re, integral_const_mul]
          have h1 := congrArg (fun z : ℂ ↦ (starRingEnd ℂ (gI I) * z).re)
            (integral_det_coeffMat_mul_normSq hφ_mem hφ_orth hf I)
          simp_rw [det_coeffMat_mul_normSq_eq_var φ f I] at h1
          rw [← mul_assoc, mul_comm (starRingEnd ℂ (gI I)) ((n.factorial : ℂ))⁻¹,
            mul_assoc, h1_cast] at h1
          have h1_comm : ∀ a b : ℂ, a * b = b * a := mul_comm
          rw [h1_comm (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ), Complex.re_mul_ofReal, mul_comm] at h1
          rw [h1, Complex.conj_mul']
          simp [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
        have hconst_val : ((n.factorial : ℝ))⁻¹ *
            ∫ x : Fin n → S, Complex.normSq (gI I) * Complex.normSq (slaterWedge φ₀ x)
            ∂(piMeas n lam) = Complex.normSq (gI I) := by
          rw [integral_const_mul, ← mul_assoc, mul_comm ((n.factorial : ℝ))⁻¹, mul_assoc,
            ← integral_const_mul]
          have hdpp : ∫ x : Fin n → S, ((n.factorial : ℝ))⁻¹ * Complex.normSq (slaterWedge φ₀ x)
              ∂(piMeas n lam) = 1 := by
            simpa [dppDensity_def] using integral_dppDensity_eq_one hφ_mem hφ_orth
          rw [hdpp, mul_one]
        have h12_int : Integrable (fun x : Fin n → S ↦
            Complex.normSq (detA x I) * Complex.normSq (slaterWedge φ₀ x) -
              2 * (((starRingEnd ℂ) (gI I) * detA x I).re * Complex.normSq (slaterWedge φ₀ x)))
            (piMeas n lam) :=
          (h1_int I).sub ((h2_int I).const_mul 2)
        simp_rw [hdecomp I]
        rw [integral_add h12_int (h3_int I),
          integral_sub (h1_int I) ((h2_int I).const_mul 2), integral_const_mul,
          mul_add, mul_sub, ← mul_assoc, mul_comm ((n.factorial : ℝ))⁻¹ 2, mul_assoc,
          hcross_val, hconst_val, hre_id, RCLike.re_to_complex]
        ring
      simp_rw [hterm_re]
      rw [Finset.sum_sub_distrib]
      have hsum_first :
          (∑ I : Fin m ↪o Fin n,
            (((m.factorial : ℂ))⁻¹ *
              ∫ y : Fin m → S,
                starRingEnd ℂ (slaterWedge f₀ y) *
                  slaterWedge
                    (fun i s ↦ projHPerpOfOrthonormal lam φ₀ (f i) s +
                      ∑ k : Fin m, (∫ t, starRingEnd ℂ (φ (I k) t) * f i t ∂lam) * φ (I k) s) y
                ∂(piMeas m lam)).re) =
          ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (n + k - m) k : ℝ) * piKL2NormSq m lam φ₀ k f₀ := by
        have hre_sum := congrArg Complex.re
          (sum_emb_inner_slaterWedge_eq_sum_piK hmn hφ_mem hφ_orth hf)
        rw [Complex.re_sum, Complex.re_sum] at hre_sum
        simpa [Complex.re_mul_ofReal] using hre_sum
      have hsum_second :
          (∑ I : Fin m ↪o Fin n, Complex.normSq (gI I)) = piKL2NormSq m lam φ₀ 0 f₀ := by
        rw [← normSq_sum_orthonormal_slaterWedge_var hφ_mem hφ_orth gI]
        have h0 : piKOfOrthonormal lam φ₀ 0 f₀ =
            fun y : Fin m → S ↦ ∑ I : Fin m ↪o Fin n, gI I * slaterWedge (wφ I) y := by
          ext y
          simp only [piKOfOrthonormal_def, Finset.powersetCard_zero, Finset.sum_singleton,
            Finset.notMem_empty, ↓reduceIte]
          exact slaterWedge_projH_eq_sum lam φ f y
        rw [piKL2NormSq_def, h0]
      rw [hsum_first, hsum_second, Finset.sum_range_succ', Nat.add_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul, add_sub_cancel_right]
      refine Finset.sum_bij (fun (k : ℕ) _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k,
          Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by
          have h1 := (Finset.mem_Icc.mp hk).1
          have h2 := (Finset.mem_Icc.mp hk).2
          omega), Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1⟩)
        (fun _ _ ↦ rfl)
  · have hgt : n < m := Nat.lt_of_not_ge hmn
    have hzero : (fun X : ConfigSpace n S ↦
        ((m.factorial : ℝ))⁻¹ *
          ∫ y : Fin m → S,
            ‖slaterWedge (fun i ↦ (obliqueProjCont H X.1 (f i) : S → ℂ)) y -
              slaterWedge (fun i ↦ projHOfOrthonormal lam φ₀ (f i)) y‖ ^ 2
          ∂(piMeas m lam)) = fun _ ↦ 0 := by
      ext X
      rw [slaterWedge_obliqueProj_eq_zero_of_gt hgt φ X.1 f,
        slaterWedge_projH_eq_zero_of_gt lam hgt φ f]
      simp
    refine ⟨?_, ?_⟩
    · rw [hzero]
      exact integrable_zero _ _ _
    · rw [hzero, integral_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlt : n + k - m < k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp

/-- **Continuous mean projection theorem** (variance identity): for every $m \ge 1$ and
$f_0, \dots, f_{m-1} \in L^2(S, \lambda) \cap \mathcal{C}(S)$ such that
$\det(\varphi_j(x_i)) \neq 0$ for $\lambda^{\otimes n}$-almost every $x \in S^n$,
$$\mathrm{Var}(\mathsf{P}_{\mathsf{X}} f_0 \wedge \dots \wedge \mathsf{P}_{\mathsf{X}} f_{m-1}) =
\sum_{k=1}^m \binom{n - m + k}{k} \|\mathsf{\Pi}_k(f_0 \wedge \dots \wedge f_{m-1})\|^2$$
(paper , `\eqref{eq:second-moment}`, lines 175–185). -/
theorem variance_exterior_projection {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    {lam : Measure S} [SigmaFinite lam] {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (hdet_ae : ∀ᵐ x : Fin n → S ∂(piMeas n lam),
      slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0)
    (hm : 1 ≤ m) (f : Fin m → C(S, ℂ))
    (hf : ∀ i : Fin m, MemLp (fun s : S ↦ (f i s : ℂ)) 2 lam) :
    ∫ X : ConfigSpace n S,
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          ‖slaterWedge (fun i ↦
            (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 (f i) : S → ℂ)) y -
            slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (f i)) y‖ ^ 2
        ∂(piMeas m lam)
      ∂(configDppMeasure lam φ) =
    ∑ k ∈ Finset.Icc 1 m,
      (Nat.choose (n + k - m) k : ℝ) *
        piKL2NormSq m lam (fun j ↦ (φ j : S → ℂ)) k (fun i ↦ (f i : S → ℂ)) :=
  (variance_centered_wedge_spec hφ_mem hφ_orth hdet_ae hm f hf).2

/-! ### Section 2: Ermakov–Zolotukhin $m = 1$ Specialization (Paper Lines 190–191) -/

private lemma slaterWedge_finOne {S : Type*} (g : Fin 1 → S → ℂ) (y : Fin 1 → S) :
    slaterWedge g y = g 0 (y 0) := by
  rw [slaterWedge_apply, Matrix.det_unique]
  rfl

private lemma piKOfOrthonormal_finOne_one {S : Type*} [MeasurableSpace S] (lam : Measure S)
    {n : ℕ} (φ : Fin n → S → ℂ) (f : Fin 1 → S → ℂ) (y : Fin 1 → S) :
    piKOfOrthonormal lam φ 1 f y = projHPerpOfOrthonormal lam φ (f 0) (y 0) := by
  classical
  simp only [piKOfOrthonormal_def, Finset.powersetCard_one, Finset.sum_map,
    Function.Embedding.coeFn_mk]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Fin.eq_zero i]
  rw [huniv, Finset.sum_singleton, slaterWedge_finOne]
  simp

private lemma integral_piMeas_finOne {S : Type*} [MeasurableSpace S] (lam : Measure S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : S → E) :
    ∫ y : Fin 1 → S, g (y 0) ∂(piMeas 1 lam) = ∫ s : S, g s ∂lam := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) S)
      (piMeas 1 lam) lam :=
    measurePreserving_funUnique (α := Fin 1) lam
  have h := hmp.integral_comp' g
  simpa [MeasurableEquiv.funUnique] using h

/-- **Ermakov–Zolotukhin first-moment formula** ($m = 1$, paper Section 2, line 191): for every
$f \in L^2(S, \lambda) \cap \mathcal{C}(S)$ and every $s \in S$,
$$\mathbb{E}[\mathsf{P}_{\mathsf{X}} f(s)] = (\mathsf{\Pi}^H f)(s).$$ -/
theorem ermakov_zolotukhin_first_moment {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    {lam : Measure S} [SigmaFinite lam] {n : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (f : C(S, ℂ)) (hf : MemLp (fun s : S ↦ (f s : ℂ)) 2 lam) (s : S) :
    ∫ X : ConfigSpace n S,
      obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 f s ∂(configDppMeasure lam φ) =
    projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) f s := by
  have h := mean_exterior_projection hφ_mem hφ_orth (le_refl 1)
    (fun _ : Fin 1 ↦ f) (fun _ ↦ hf) (fun _ : Fin 1 ↦ s)
  simpa [slaterWedge_finOne] using h

/-- **Ermakov–Zolotukhin variance formula** ($m = 1$, paper Section 2, line 191): under
$\lambda^{\otimes n}$-almost-everywhere non-degeneracy of $\det(\varphi_j(x_i))$,
$$\mathrm{Var}(\mathsf{P}_{\mathsf{X}} f) =
\mathbb{E}\big[\|\mathsf{P}_{\mathsf{X}} f - \mathsf{\Pi}^H f\|_{L^2(S, \lambda)}^2\big] =
n \|\mathsf{\Pi}^{H^\perp} f\|_{L^2(S, \lambda)}^2.$$ -/
theorem ermakov_zolotukhin_variance {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    {lam : Measure S} [SigmaFinite lam] {n : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (hdet_ae : ∀ᵐ x : Fin n → S ∂(piMeas n lam),
      slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0)
    (f : C(S, ℂ)) (hf : MemLp (fun s : S ↦ (f s : ℂ)) 2 lam) :
    ∫ X : ConfigSpace n S,
      ∫ s : S,
        ‖obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 f s -
          projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) f s‖ ^ 2 ∂lam
      ∂(configDppMeasure lam φ) =
    (n : ℝ) * ∫ s : S, ‖projHPerpOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) f s‖ ^ 2 ∂lam := by
  have h := variance_exterior_projection hφ_mem hφ_orth hdet_ae (le_refl 1)
    (fun _ : Fin 1 ↦ f) (fun _ ↦ hf)
  have hIcc : Finset.Icc 1 1 = {1} := rfl
  rw [hIcc, Finset.sum_singleton, Nat.add_sub_cancel, Nat.choose_one_right] at h
  have hLHS : (fun X : ConfigSpace n S ↦
      ((Nat.factorial 1 : ℝ))⁻¹ *
        ∫ y : Fin 1 → S,
          ‖slaterWedge (fun _ : Fin 1 ↦
              (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 f : S → ℂ)) y -
            slaterWedge (fun _ : Fin 1 ↦
              projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) f) y‖ ^ 2
          ∂(piMeas 1 lam)) =
      fun X : ConfigSpace n S ↦
        ∫ s : S,
          ‖obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 f s -
            projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) f s‖ ^ 2 ∂lam := by
    ext X
    simp only [slaterWedge_finOne, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    exact integral_piMeas_finOne lam (fun s : S ↦
      ‖obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 f s -
        projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) f s‖ ^ 2)
  have hRHS : piKL2NormSq 1 lam (fun j ↦ (φ j : S → ℂ)) 1 (fun _ : Fin 1 ↦ (f : S → ℂ)) =
      ∫ s : S, ‖projHPerpOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) f s‖ ^ 2 ∂lam := by
    rw [piKL2NormSq_def]
    simp only [piKOfOrthonormal_finOne_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    exact integral_piMeas_finOne lam (fun s : S ↦
      ‖projHPerpOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) f s‖ ^ 2)
  rw [hLHS, hRHS] at h
  exact h

/-! ### Section 3: Intended-Domain Witness (2-Point Legendre Polynomial DPP on $[0, 1]$) -/

/-- Lebesgue measure restricted to the unit interval $[0, 1] \subset \mathbb{R}$. -/
noncomputable def legendreUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance instIsFiniteMeasureLegendreUnitMeasure :
    IsFiniteMeasure legendreUnitMeasure := by
  unfold legendreUnitMeasure
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Orthonormal basis $(\varphi_0, \varphi_1)$ of linear polynomials on $([0, 1], dx)$:
$\varphi_0(t) = 1$ and $\varphi_1(t) = \sqrt{3}(2t - 1)$ (paper Section 2, line 154). -/
noncomputable def legendreBasisUnit : Fin 2 → C(ℝ, ℂ)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ =>
    { toFun := fun t : ℝ ↦ (Real.sqrt 3 : ℂ) * (2 * (t : ℂ) - 1)
      continuous_toFun :=
        continuous_const.mul
          ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const) }

@[simp]
theorem legendreBasisUnit_zero (t : ℝ) : legendreBasisUnit 0 t = 1 := rfl

@[simp]
theorem legendreBasisUnit_one (t : ℝ) :
    legendreBasisUnit 1 t = (Real.sqrt 3 : ℂ) * (2 * (t : ℂ) - 1) := rfl

private lemma memLp_two_legendreUnit_of_continuous (g : C(ℝ, ℂ)) :
    MemLp (fun s : ℝ ↦ (g s : ℂ)) 2 legendreUnitMeasure := by
  rw [memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable]
  exact (g.continuous.norm.pow 2).integrableOn_Icc

/-- Each Legendre basis function on $[0, 1]$ belongs to $L^2([0, 1], dx)$. -/
theorem legendreBasisUnit_memLp (j : Fin 2) :
    MemLp (fun s : ℝ ↦ (legendreBasisUnit j s : ℂ)) 2 legendreUnitMeasure :=
  memLp_two_legendreUnit_of_continuous (legendreBasisUnit j)

private lemma integral_legendreUnit_eq_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ s : ℝ, g s ∂legendreUnitMeasure = ∫ s in (0 : ℝ)..1, g s := by
  unfold legendreUnitMeasure
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma integral_Icc_poly_zero_one :
    (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 ∧
    (∫ t in (0 : ℝ)..1, t) = 1 / 2 ∧
    (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 ∧
    (∫ t in (0 : ℝ)..1, t ^ 3) = 1 / 4 ∧
    (∫ t in (0 : ℝ)..1, t ^ 4) = 1 / 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [integral_id]; norm_num
  · rw [integral_pow]; norm_num
  · rw [integral_pow]; norm_num
  · rw [integral_pow]; norm_num

/-- Orthonormality of `legendreBasisUnit` in $L^2([0, 1], dx)$. -/
theorem legendreBasisUnit_orthonormal (a b : Fin 2) :
    ∫ s : ℝ, starRingEnd ℂ (legendreBasisUnit a s) * legendreBasisUnit b s
      ∂legendreUnitMeasure = if a = b then 1 else 0 := by
  obtain ⟨h0, h1, h2, _, _⟩ := integral_Icc_poly_zero_one
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, ↓reduceIte, legendreBasisUnit_zero, map_one, mul_one]
    rw [integral_legendreUnit_eq_interval]
    have hre : (∫ s in (0 : ℝ)..1, (1 : ℂ)) = ((∫ s in (0 : ℝ)..1, (1 : ℝ) : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hre, h0, Complex.ofReal_one]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte,
      legendreBasisUnit_zero, legendreBasisUnit_one, map_one, one_mul]
    rw [integral_legendreUnit_eq_interval]
    have hreal : (fun t : ℝ ↦ (Real.sqrt 3 : ℂ) * (2 * (t : ℂ) - 1)) =
        fun t : ℝ ↦ ((Real.sqrt 3 * (2 * t - 1) : ℝ) : ℂ) := by
      ext t; push_cast; ring
    rw [hreal, intervalIntegral.integral_ofReal]
    have hint : ∫ t in (0 : ℝ)..1, Real.sqrt 3 * (2 * t - 1) = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hi1.const_mul 2) hi0,
        intervalIntegral.integral_const_mul, h1, h0]
      ring
    rw [hint, Complex.ofReal_zero]
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
      legendreBasisUnit_one, legendreBasisUnit_zero, mul_one]
    rw [integral_legendreUnit_eq_interval]
    have hreal : (fun t : ℝ ↦ starRingEnd ℂ ((Real.sqrt 3 : ℂ) * (2 * (t : ℂ) - 1))) =
        fun t : ℝ ↦ ((Real.sqrt 3 * (2 * t - 1) : ℝ) : ℂ) := by
      ext t
      have hconj : starRingEnd ℂ ((Real.sqrt 3 : ℂ) * (2 * (t : ℂ) - 1)) =
          starRingEnd ℂ (((Real.sqrt 3 * (2 * t - 1) : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [hconj, Complex.conj_ofReal]
    rw [hreal, intervalIntegral.integral_ofReal]
    have hint : ∫ t in (0 : ℝ)..1, Real.sqrt 3 * (2 * t - 1) = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hi1.const_mul 2) hi0,
        intervalIntegral.integral_const_mul, h1, h0]
      ring
    rw [hint, Complex.ofReal_zero]
  · simp only [Fin.mk_one, ↓reduceIte, legendreBasisUnit_one]
    rw [integral_legendreUnit_eq_interval]
    have hreal : (fun t : ℝ ↦
        starRingEnd ℂ ((Real.sqrt 3 : ℂ) * (2 * (t : ℂ) - 1)) *
          ((Real.sqrt 3 : ℂ) * (2 * (t : ℂ) - 1))) =
        fun t : ℝ ↦ ((Real.sqrt 3 ^ 2 * (4 * t ^ 2 - 4 * t + 1) : ℝ) : ℂ) := by
      ext t
      have hconj : starRingEnd ℂ ((Real.sqrt 3 : ℂ) * (2 * (t : ℂ) - 1)) =
          starRingEnd ℂ (((Real.sqrt 3 * (2 * t - 1) : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [hconj, Complex.conj_ofReal]
      push_cast
      ring
    rw [hreal, intervalIntegral.integral_ofReal]
    have hint : ∫ t in (0 : ℝ)..1, Real.sqrt 3 ^ 2 * (4 * t ^ 2 - 4 * t + 1) = 1 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hi2.const_mul 4).sub (hi1.const_mul 4)) hi0,
        intervalIntegral.integral_sub (hi2.const_mul 4) (hi1.const_mul 4),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        h2, h1, h0, hsqrt3]
      ring
    rw [hint, Complex.ofReal_one]

/-- The span of `legendreBasisUnit` has complex dimension `2`. -/
theorem finrank_legendreBasisUnit_span :
    Module.finrank ℂ (Submodule.span ℂ (Set.range legendreBasisUnit)) = 2 :=
  finrank_span_orthonormal_eq legendreBasisUnit_memLp legendreBasisUnit_orthonormal

/-- Almost-everywhere non-vanishing of the $2 \times 2$ Slater determinant for `legendreBasisUnit`
under `piMeas 2 legendreUnitMeasure`. -/
theorem ae_slaterWedge_legendreBasisUnit_ne_zero :
    ∀ᵐ x : Fin 2 → ℝ ∂(piMeas 2 legendreUnitMeasure),
      slaterWedge (fun j ↦ (legendreBasisUnit j : ℝ → ℂ)) x ≠ 0 := by
  have hdet_eq (x : Fin 2 → ℝ) :
      slaterWedge (fun j ↦ (legendreBasisUnit j : ℝ → ℂ)) x =
        2 * (Real.sqrt 3 : ℂ) * ((x 1 : ℂ) - (x 0 : ℂ)) := by
    rw [slaterWedge_apply, Matrix.det_fin_two]
    simp only [Matrix.of_apply, legendreBasisUnit_zero, legendreBasisUnit_one]
    ring
  have hnull_diag : piMeas 2 legendreUnitMeasure {x : Fin 2 → ℝ | x 0 = x 1} = 0 := by
    let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have hmp : MeasurePreserving e (piMeas 2 legendreUnitMeasure)
        (legendreUnitMeasure.prod legendreUnitMeasure) :=
      measurePreserving_finTwoArrow legendreUnitMeasure
    have hpre : e ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x : Fin 2 → ℝ | x 0 = x 1} := by
      ext x; simp [e]
    have hmeas_diag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [← hpre, hmp.measure_preimage hmeas_diag.nullMeasurableSet,
      Measure.prod_apply hmeas_diag]
    have hsing (a : ℝ) : legendreUnitMeasure {a} = 0 := by
      unfold legendreUnitMeasure
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
        zero_le
    simp [hsing]
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull_diag
  simp only [Set.mem_ofPred_eq, Classical.not_not] at hx ⊢
  rw [hdet_eq] at hx
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hdiff0 : (x 1 : ℂ) - (x 0 : ℂ) = 0 :=
    (mul_eq_zero.mp hx).resolve_left (mul_ne_zero h2 hs3)
  exact Complex.ofReal_injective (sub_eq_zero.mp hdiff0).symm

/-- The 2-point Legendre determinantal point process on $[0, 1]$ is a probability measure. -/
theorem isProbabilityMeasure_legendreDpp :
    IsProbabilityMeasure (configDppMeasure legendreUnitMeasure legendreBasisUnit) :=
  isProbabilityMeasure_configDppMeasure legendreBasisUnit_memLp legendreBasisUnit_orthonormal

/-- Degree-2 Legendre test polynomial $f(t) = t^2 - t + \tfrac{1}{6}$ on $[0, 1]$, orthogonal to
`legendreBasisUnit`. -/
noncomputable def legendreTestFunc : C(ℝ, ℂ) where
  toFun t := (t : ℂ) ^ 2 - (t : ℂ) + (1 / 6 : ℂ)
  continuous_toFun :=
    ((Complex.continuous_ofReal.pow 2).sub Complex.continuous_ofReal).add continuous_const

@[simp]
theorem legendreTestFunc_apply (t : ℝ) :
    legendreTestFunc t = (t : ℂ) ^ 2 - (t : ℂ) + (1 / 6 : ℂ) := rfl

private lemma legendreTestFunc_memLp :
    MemLp (fun s : ℝ ↦ (legendreTestFunc s : ℂ)) 2 legendreUnitMeasure :=
  memLp_two_legendreUnit_of_continuous legendreTestFunc

private lemma legendreTestFunc_inner_basis (j : Fin 2) :
    ∫ s : ℝ, starRingEnd ℂ (legendreBasisUnit j s) * legendreTestFunc s
      ∂legendreUnitMeasure = 0 := by
  obtain ⟨h0, h1, h2, h3, _⟩ := integral_Icc_poly_zero_one
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ t ^ 3) volume 0 1 :=
    (continuous_pow 3).intervalIntegrable 0 1
  fin_cases j
  · simp only [Fin.zero_eta, legendreBasisUnit_zero, map_one, one_mul, legendreTestFunc_apply]
    rw [integral_legendreUnit_eq_interval]
    have hreal : (fun t : ℝ ↦ (t : ℂ) ^ 2 - (t : ℂ) + (1 / 6 : ℂ)) =
        fun t : ℝ ↦ ((t ^ 2 - t + 1 / 6 : ℝ) : ℂ) := by
      ext t; push_cast; ring
    rw [hreal, intervalIntegral.integral_ofReal]
    have hint : ∫ t in (0 : ℝ)..1, (t ^ 2 - t + 1 / 6) = 0 := by
      rw [intervalIntegral.integral_add (hi2.sub hi1) intervalIntegrable_const,
        intervalIntegral.integral_sub hi2 hi1, intervalIntegral.integral_const,
        h2, h1]
      norm_num
    rw [hint, Complex.ofReal_zero]
  · simp only [Fin.mk_one, legendreBasisUnit_one, legendreTestFunc_apply]
    rw [integral_legendreUnit_eq_interval]
    have hreal : (fun t : ℝ ↦
        starRingEnd ℂ ((Real.sqrt 3 : ℂ) * (2 * (t : ℂ) - 1)) *
          ((t : ℂ) ^ 2 - (t : ℂ) + (1 / 6 : ℂ))) =
        fun t : ℝ ↦ ((Real.sqrt 3 * (2 * t ^ 3 - 3 * t ^ 2 + (4 / 3) * t - 1 / 6) : ℝ) : ℂ) := by
      ext t
      have hconj : starRingEnd ℂ ((Real.sqrt 3 : ℂ) * (2 * (t : ℂ) - 1)) =
          starRingEnd ℂ (((Real.sqrt 3 * (2 * t - 1) : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [hconj, Complex.conj_ofReal]
      push_cast
      ring
    rw [hreal, intervalIntegral.integral_ofReal]
    have hint : ∫ t in (0 : ℝ)..1,
        Real.sqrt 3 * (2 * t ^ 3 - 3 * t ^ 2 + (4 / 3) * t - 1 / 6) = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub
          ((hi3.const_mul 2).sub (hi2.const_mul 3) |>.add (hi1.const_mul (4 / 3)))
          intervalIntegrable_const,
        intervalIntegral.integral_add ((hi3.const_mul 2).sub (hi2.const_mul 3))
          (hi1.const_mul (4 / 3)),
        intervalIntegral.integral_sub (hi3.const_mul 2) (hi2.const_mul 3),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        h3, h2, h1]
      norm_num
    rw [hint, Complex.ofReal_zero]

private lemma projHOfOrthonormal_legendreTestFunc_eq_zero :
    projHOfOrthonormal legendreUnitMeasure
      (fun j ↦ (legendreBasisUnit j : ℝ → ℂ)) legendreTestFunc = 0 := by
  ext s
  simp only [projHOfOrthonormal_def, Fin.sum_univ_two, legendreTestFunc_inner_basis,
    zero_mul, add_zero, Pi.zero_apply]

/-- Concrete evaluation of the first moment on the 2-point Legendre DPP on $[0, 1]$ for
$f(t) = t^2 - t + \tfrac{1}{6}$: $\mathbb{E}[\mathsf{P}_{\mathsf{X}} f(s)] = 0$. -/
theorem ermakov_zolotukhin_first_moment_legendreUnit (s : ℝ) :
    ∫ X : ConfigSpace 2 ℝ,
      obliqueProjCont (Submodule.span ℂ (Set.range legendreBasisUnit)) X.1 legendreTestFunc s
      ∂(configDppMeasure legendreUnitMeasure legendreBasisUnit) = 0 := by
  rw [ermakov_zolotukhin_first_moment legendreBasisUnit_memLp legendreBasisUnit_orthonormal
    legendreTestFunc legendreTestFunc_memLp s, projHOfOrthonormal_legendreTestFunc_eq_zero,
    Pi.zero_apply]

/-- Concrete evaluation of the Ermakov–Zolotukhin variance on the 2-point Legendre DPP on $[0, 1]$
for $f(t) = t^2 - t + \tfrac{1}{6}$:
$\mathrm{Var}(\mathsf{P}_{\mathsf{X}} f) = 2 \|f\|_{L^2([0, 1])}^2 = \tfrac{1}{90}$. -/
theorem ermakov_zolotukhin_variance_legendreUnit :
    ∫ X : ConfigSpace 2 ℝ,
      ∫ s : ℝ,
        ‖obliqueProjCont (Submodule.span ℂ (Set.range legendreBasisUnit)) X.1 legendreTestFunc s -
          projHOfOrthonormal legendreUnitMeasure
            (fun j ↦ (legendreBasisUnit j : ℝ → ℂ)) legendreTestFunc s‖ ^ 2
        ∂legendreUnitMeasure
      ∂(configDppMeasure legendreUnitMeasure legendreBasisUnit) = 1 / 90 := by
  rw [ermakov_zolotukhin_variance legendreBasisUnit_memLp legendreBasisUnit_orthonormal
    ae_slaterWedge_legendreBasisUnit_ne_zero legendreTestFunc legendreTestFunc_memLp]
  have hperp : projHPerpOfOrthonormal legendreUnitMeasure
      (fun j ↦ (legendreBasisUnit j : ℝ → ℂ)) legendreTestFunc =
      fun s : ℝ ↦ (legendreTestFunc s : ℂ) := by
    ext s
    simp [projHPerpOfOrthonormal_def, projHOfOrthonormal_legendreTestFunc_eq_zero]
  rw [hperp, integral_legendreUnit_eq_interval]
  have hnorm_eq : (fun s : ℝ ↦ ‖(legendreTestFunc s : ℂ)‖ ^ 2) =
      fun s : ℝ ↦ s ^ 4 - 2 * s ^ 3 + (4 / 3) * s ^ 2 - (1 / 3) * s + 1 / 36 := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, legendreTestFunc_apply]
    have hcast : ((s : ℂ) ^ 2 - (s : ℂ) + (1 / 6 : ℂ)) = ((s ^ 2 - s + 1 / 6 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.normSq_ofReal]
    ring
  rw [hnorm_eq]
  obtain ⟨_, h1, h2, h3, h4⟩ := integral_Icc_poly_zero_one
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ t ^ 3) volume 0 1 :=
    (continuous_pow 3).intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun t : ℝ ↦ t ^ 4) volume 0 1 :=
    (continuous_pow 4).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add
      ((hi4.sub (hi3.const_mul 2) |>.add (hi2.const_mul (4 / 3))).sub (hi1.const_mul (1 / 3)))
      intervalIntegrable_const,
    intervalIntegral.integral_sub
      (hi4.sub (hi3.const_mul 2) |>.add (hi2.const_mul (4 / 3)))
      (hi1.const_mul (1 / 3)),
    intervalIntegral.integral_add (hi4.sub (hi3.const_mul 2)) (hi2.const_mul (4 / 3)),
    intervalIntegral.integral_sub hi4 (hi3.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    h4, h3, h2, h1]
  norm_num

/-! ### Section 4: Discrete Two-Point Erratum Counterexample -/

/-- Basis vector $\varphi_0 = \mathbf{1}_{\{0\}}$ on the discrete two-point space `Fin 2`. -/
def twoPointPhi : Fin 1 → C(Fin 2, ℂ) :=
  fun _ ↦ ⟨fun i : Fin 2 ↦ if i = 0 then 1 else 0, continuous_of_discreteTopology⟩

/-- Test function $f_0 = \mathbf{1}_{\{1\}}$ on `Fin 2`, supported on the zero locus of
$\varphi_0$. -/
def twoPointFunc : C(Fin 2, ℂ) :=
  ⟨fun i : Fin 2 ↦ if i = 1 then 1 else 0, continuous_of_discreteTopology⟩

@[simp]
theorem twoPointPhi_apply (j : Fin 1) (i : Fin 2) :
    twoPointPhi j i = if i = 0 then 1 else 0 := rfl

@[simp]
theorem twoPointFunc_apply (i : Fin 2) :
    twoPointFunc i = if i = 1 then 1 else 0 := rfl

/-- `twoPointPhi 0` belongs to $L^2(\mathrm{Fin}\, 2, \mathrm{count})$. -/
theorem twoPointPhi_memLp (j : Fin 1) :
    MemLp (fun s : Fin 2 ↦ (twoPointPhi j s : ℂ)) 2 Measure.count :=
  MemLp.of_discrete

/-- `twoPointPhi` is orthonormal in $L^2(\mathrm{Fin}\, 2, \mathrm{count})$. -/
theorem twoPointPhi_orthonormal (a b : Fin 1) :
    ∫ s : Fin 2, starRingEnd ℂ (twoPointPhi a s) * twoPointPhi b s ∂Measure.count =
      if a = b then 1 else 0 := by
  rw [Subsingleton.elim a b, integral_fintype]
  · simp
  · exact Integrable.of_finite

/-- `twoPointFunc` belongs to $L^2(\mathrm{Fin}\, 2, \mathrm{count})$. -/
theorem twoPointFunc_memLp :
    MemLp (fun s : Fin 2 ↦ (twoPointFunc s : ℂ)) 2 Measure.count :=
  MemLp.of_discrete

private lemma twoPoint_projH_eq_zero :
    projHOfOrthonormal (Measure.count : Measure (Fin 2))
      (fun j ↦ (twoPointPhi j : Fin 2 → ℂ)) twoPointFunc = 0 := by
  ext s
  simp only [projHOfOrthonormal_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.zero_apply]
  have hinner : ∫ t : Fin 2,
      starRingEnd ℂ (twoPointPhi 0 t) * twoPointFunc t ∂Measure.count = 0 := by
    rw [integral_fintype]
    · simp
    · exact Integrable.of_finite
  rw [hinner, zero_mul]

private lemma twoPoint_obliqueProj_eq_zero (X : Finset (Fin 2)) :
    obliqueProjCont (Submodule.span ℂ (Set.range twoPointPhi)) X twoPointFunc = 0 := by
  by_cases hcompl : IsCompl (Submodule.span ℂ (Set.range twoPointPhi))
      (vanishingSubmodule (Fin 2) X)
  · apply (eq_obliqueProjCont_apply_of_mem_H_of_eq_on hcompl
      (Submodule.zero_mem _) fun s hs ↦ ?_).symm
    simp only [ContinuousMap.zero_apply]
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hs1 : s = 1 := by fin_cases s <;> simp_all
      subst hs1
      have h0_mem : twoPointPhi 0 ∈ Submodule.span ℂ (Set.range twoPointPhi) :=
        Submodule.subset_span ⟨0, rfl⟩
      by_cases h0X : (0 : Fin 2) ∈ X
      · have htop : twoPointFunc ∈
            Submodule.span ℂ (Set.range twoPointPhi) ⊔ vanishingSubmodule (Fin 2) X := by
          rw [hcompl.codisjoint.eq_top]
          trivial
        rw [Submodule.mem_sup] at htop
        obtain ⟨h, hh, v, hv, hhv⟩ := htop
        rw [Submodule.mem_span_range_iff_exists_fun] at hh
        obtain ⟨c, rfl⟩ := hh
        have hev1 := congrFun (congrArg DFunLike.coe hhv) 1
        simp only [ContinuousMap.coe_add, ContinuousMap.coe_smul, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Pi.add_apply, Pi.smul_apply,
          twoPointPhi_apply, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
          smul_eq_mul, mul_zero, zero_add, hv 1 hs, twoPointFunc_apply] at hev1
        exact absurd hev1 zero_ne_one
      · have h0_van : twoPointPhi 0 ∈ vanishingSubmodule (Fin 2) X := by
          intro r hr
          have hr1 : r = 1 := by
            fin_cases r
            · exact absurd hr h0X
            · rfl
          subst hr1
          simp
        have hinf : twoPointPhi 0 ∈
            Submodule.span ℂ (Set.range twoPointPhi) ⊓ vanishingSubmodule (Fin 2) X :=
          ⟨h0_mem, h0_van⟩
        rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hinf
        have h10 := congrFun (congrArg DFunLike.coe hinf) 0
        simp at h10
  · rw [obliqueProjCont_eq_zero_of_not_isCompl hcompl]
    rfl

/-- On `Fin 2` with counting measure, $\varphi_0 = \mathbf{1}_{\{0\}}$, and
$f_0 = \mathbf{1}_{\{1\}}$, the variance LHS of `\eqref{eq:second-moment}` equals `0`. -/
theorem twoPoint_variance_lhs_eq_zero :
    ∫ X : ConfigSpace 1 (Fin 2),
      ((Nat.factorial 1 : ℝ))⁻¹ *
        ∫ y : Fin 1 → Fin 2,
          ‖slaterWedge (fun _ : Fin 1 ↦
              (obliqueProjCont (Submodule.span ℂ (Set.range twoPointPhi)) X.1
                twoPointFunc : Fin 2 → ℂ)) y -
            slaterWedge (fun _ : Fin 1 ↦
              projHOfOrthonormal (Measure.count : Measure (Fin 2))
                (fun j ↦ (twoPointPhi j : Fin 2 → ℂ)) twoPointFunc) y‖ ^ 2
          ∂(piMeas 1 Measure.count)
      ∂(configDppMeasure Measure.count twoPointPhi) = 0 := by
  have hzero : (fun X : ConfigSpace 1 (Fin 2) ↦
      ((Nat.factorial 1 : ℝ))⁻¹ *
        ∫ y : Fin 1 → Fin 2,
          ‖slaterWedge (fun _ : Fin 1 ↦
              (obliqueProjCont (Submodule.span ℂ (Set.range twoPointPhi)) X.1
                twoPointFunc : Fin 2 → ℂ)) y -
            slaterWedge (fun _ : Fin 1 ↦
              projHOfOrthonormal (Measure.count : Measure (Fin 2))
                (fun j ↦ (twoPointPhi j : Fin 2 → ℂ)) twoPointFunc) y‖ ^ 2
          ∂(piMeas 1 Measure.count)) = fun _ ↦ 0 := by
    ext X
    simp [slaterWedge_finOne, twoPoint_obliqueProj_eq_zero, twoPoint_projH_eq_zero]
  rw [hzero, integral_zero]

/-- On `Fin 2` with counting measure, $\varphi_0 = \mathbf{1}_{\{0\}}$, and
$f_0 = \mathbf{1}_{\{1\}}$, the variance RHS of `\eqref{eq:second-moment}` equals `1`. -/
theorem twoPoint_variance_rhs_eq_one :
    ∑ k ∈ Finset.Icc 1 1,
      (Nat.choose (1 + k - 1) k : ℝ) *
        piKL2NormSq 1 (Measure.count : Measure (Fin 2))
          (fun j ↦ (twoPointPhi j : Fin 2 → ℂ)) k (fun _ : Fin 1 ↦ (twoPointFunc : Fin 2 → ℂ)) =
    1 := by
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one,
    one_mul, piKL2NormSq_def]
  simp only [piKOfOrthonormal_finOne_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  rw [integral_piMeas_finOne Measure.count (fun s : Fin 2 ↦
    ‖projHPerpOfOrthonormal (Measure.count : Measure (Fin 2))
      (fun j ↦ (twoPointPhi j : Fin 2 → ℂ)) twoPointFunc s‖ ^ 2)]
  have hperp : projHPerpOfOrthonormal (Measure.count : Measure (Fin 2))
      (fun j ↦ (twoPointPhi j : Fin 2 → ℂ)) twoPointFunc =
      fun s : Fin 2 ↦ (twoPointFunc s : ℂ) := by
    ext s
    simp [projHPerpOfOrthonormal_def, twoPoint_projH_eq_zero]
  rw [hperp, integral_fintype]
  · simp [Fin.sum_univ_two]
  · exact Integrable.of_finite

/-- **Counterexample to unguarded `\eqref{eq:second-moment}`**: without $\lambda^{\otimes n}$-almost
everywhere non-degeneracy of $\det(\varphi_j(x_i))$, the variance LHS (`0`) does not equal the
RHS (`1`) on the two-point discrete space `Fin 2` with counting measure. -/
theorem twoPoint_variance_counterexample :
    (∫ X : ConfigSpace 1 (Fin 2),
      ((Nat.factorial 1 : ℝ))⁻¹ *
        ∫ y : Fin 1 → Fin 2,
          ‖slaterWedge (fun _ : Fin 1 ↦
              (obliqueProjCont (Submodule.span ℂ (Set.range twoPointPhi)) X.1
                twoPointFunc : Fin 2 → ℂ)) y -
            slaterWedge (fun _ : Fin 1 ↦
              projHOfOrthonormal (Measure.count : Measure (Fin 2))
                (fun j ↦ (twoPointPhi j : Fin 2 → ℂ)) twoPointFunc) y‖ ^ 2
          ∂(piMeas 1 Measure.count)
      ∂(configDppMeasure Measure.count twoPointPhi)) ≠
    ∑ k ∈ Finset.Icc 1 1,
      (Nat.choose (1 + k - 1) k : ℝ) *
        piKL2NormSq 1 (Measure.count : Measure (Fin 2))
          (fun j ↦ (twoPointPhi j : Fin 2 → ℂ)) k (fun _ : Fin 1 ↦ (twoPointFunc : Fin 2 → ℂ)) := by
  rw [twoPoint_variance_lhs_eq_zero, twoPoint_variance_rhs_eq_one]
  exact zero_ne_one

end Papers.arxiv_2203_04628
