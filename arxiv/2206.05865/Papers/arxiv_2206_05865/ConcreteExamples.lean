module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Laurent Saloff-Coste,
   "On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential
   operators", arXiv:2206.05865, https://arxiv.org/abs/2206.05865, DOI:
   https://doi.org/10.1016/j.jde.2023.03.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2206_05865.Defs
public import Papers.arxiv_2206_05865.Homogeneous
public import Papers.arxiv_2206_05865.HomogeneousExamples
public import Papers.arxiv_2206_05865.TechnicalEstimates
public import Papers.arxiv_2206_05865.OnDiagonal
public import Papers.arxiv_2206_05865.ConvolutionBasics
public import Papers.arxiv_2206_05865.LocalLimit
public import Papers.arxiv_2206_05865.ConcreteSymbols
public import Papers.arxiv_2206_05865.ConcreteTaylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 5 Concrete Examples: `φ`, `ψ`, Lemma 5.7, and Proposition 5.8 (`arxiv-2206.05865`)

Formalization of Section 5 Examples 5.5 and 5.6, Lemma 5.7, and Proposition 5.8 from
Randles–Saloff-Coste (`arXiv:2206.05865`), *On-diagonal asymptotics for heat kernels of a class of
inhomogeneous partial differential operators*, proved under standard Lean axioms.

## Main declarations

- `example55_LLT`, `example55_supNorm_asymp`, `example55_supNorm_limit`: local limit theorem,
  two-sided supremum-norm asymptotic, and exact limit `100^{5/8} Γ(9/8) / (2 π^{3/2})` for `φ`.
- `introPsi`, `psiHatReal`, `psiHatLiteral`, `fourierTransform_introPsi`,
  `fourierTransform_introPsi_ne_psiHatLiteral`, `psiHatLiteral_pi_zero_eq_one`,
  `psiHatReal_zero`, `introPsi_fourierTransform_zero`, `psiHatReal_pos`, `psiHatReal_le_one`,
  `introPsi_fourierTransform_norm_le_one`, `introPsi_fourierTransform_unique_max`: the nearby
  non-example `ψ`, its exact Fourier symbol, erratum counterexamples for the printed display, and
  unique-maximum property on `𝕋²`.
- `introPsiRem`, `introPsiR1`, `introPsiR2`, `introPsiR2_isLittleO`,
  `introPsiR1_tilde_tendsto_atBot`, `not_introPsiRem_isLittleO`: remainder decomposition
  `R = R₁ + R₂`, little-o bound for `R₂`, divergence of `t⁻¹ R̃₁(t^G ξ)` to `-∞`, and failure
  of `R = o(P / 100)`.
- `lem57_psiNotAsymptotic`: upper bound `R(ξ) ≤ ((1 - δ) / 100) P(ξ)` near `0` (Lemma 5.7).
- `prop58_psiNotAsymptotic`: faster-than-`n^{-5/8}` decay `n^{5/8} ‖ψ^{(n)}‖_∞ → 0`
  (Proposition 5.8).

## Source correspondence

- `InHomOnDiagEst_ArXiv.tex`: Example 5.5 (L1528–1584), Example 5.6 (L1588–1733), Lemma 5.7
  (L1677–1703), and Proposition 5.8 (L1671–1676, L1704–1731).

## Formalization Notes

- In Example 5.6 (L1624), the printed display for `ψ̂(ξ)` omits
  `-(797/600) sin⁴ η - 10 sin⁶(η/2)`; at `(π, 0) ∈ 𝕋² \ {0}`, the actual Fourier transform equals
  `9/10` whereas the printed display equals `1` (`fourierTransform_introPsi_ne_psiHatLiteral`,
  `psiHatLiteral_pi_zero_eq_one`).
-/

namespace Papers.arxiv_2206_05865

open Filter Topology MeasureTheory

public section

private abbrev E2 := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)

private lemma volume_isAddHaarMeasure_prod :
    (volume : Measure E2).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ### 1. Example 5.5: Local Limit Theorem and Supremum-Norm Asymptotics for `φ` -/

section Example55

private noncomputable def scaledP1 (η : EuclideanSpace ℝ (Fin 1)) : ℝ := (η 0) ^ 2 / 100

private noncomputable def scaledP2 (η : EuclideanSpace ℝ (Fin 1)) : ℝ := (η 0) ^ 4 / 100

private def motQ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  canonicalNMH (id : Fin 1 → Fin 1) (fun _ => 2)

private noncomputable def motE1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  diagCLM (![(1 / 2 : ℝ)])

private noncomputable def motE2 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  diagCLM (![(1 / 4 : ℝ)])

private noncomputable def motF1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  diagCLM (![(1 / 4 : ℝ)])

private noncomputable def motF2 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  diagCLM (![(1 / 8 : ℝ)])

private lemma scaled_motivating_setup :
    IsPositiveHomogeneous scaledP1 ∧ IsPositiveHomogeneous scaledP2 ∧
      IsNondegenerateMultivariateHomogeneous motQ ∧
      motE1 ∈ ExpSet scaledP1 ∧ motE2 ∈ ExpSet scaledP2 ∧
      IsHomogeneousPair motQ motE1 motF1 ∧ IsHomogeneousPair motQ motE2 motF2 ∧
      Commute motE1 motE2 ∧ IsContracting (motE1 - motE2) := by
  have hE1_c : IsContracting motE1 := isContracting_diagCLM fun i => by fin_cases i; norm_num
  have hE2_c : IsContracting motE2 := isContracting_diagCLM fun i => by fin_cases i; norm_num
  have hE1_exp : motE1 ∈ ExpSet scaledP1 := by
    rw [mem_expSet_iff]; intro t ht η
    change t * ((η 0) ^ 2 / 100) = (oneParamGroup (diagCLM (![(1 / 2 : ℝ)])) t η 0) ^ 2 / 100
    rw [oneParamGroup_diagCLM _ ht η 0]
    simp only [Matrix.cons_val_zero, mul_pow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul ht.le]
    norm_num; ring
  have hE2_exp : motE2 ∈ ExpSet scaledP2 := by
    rw [mem_expSet_iff]; intro t ht η
    change t * ((η 0) ^ 4 / 100) = (oneParamGroup (diagCLM (![(1 / 4 : ℝ)])) t η 0) ^ 4 / 100
    rw [oneParamGroup_diagCLM _ ht η 0]
    simp only [Matrix.cons_val_zero, mul_pow, ← Real.rpow_natCast (t ^ (1 / 4 : ℝ)),
      ← Real.rpow_mul ht.le]
    norm_num; ring
  have hP1 : IsPositiveHomogeneous scaledP1 := by
    rw [isPositiveHomogeneous_iff]
    refine ⟨(((EuclideanSpace.proj (0 : Fin 1)).continuous).pow 2).div_const 100, ?_,
      motE1, hE1_exp, hE1_c⟩
    rw [isPositiveDefinite_iff]
    refine ⟨fun η => by dsimp only [scaledP1]; positivity,
      fun η => ⟨fun h => ?_, fun h => by simp [scaledP1, h]⟩⟩
    ext i; fin_cases i
    have h0 : (η 0) ^ 2 = 0 := by dsimp only [scaledP1] at h; linarith
    exact eq_zero_of_pow_eq_zero h0
  have hP2 : IsPositiveHomogeneous scaledP2 := by
    rw [isPositiveHomogeneous_iff]
    refine ⟨(((EuclideanSpace.proj (0 : Fin 1)).continuous).pow 4).div_const 100, ?_,
      motE2, hE2_exp, hE2_c⟩
    rw [isPositiveDefinite_iff]
    refine ⟨fun η => by dsimp only [scaledP2]; positivity,
      fun η => ⟨fun h => ?_, fun h => by simp [scaledP2, h]⟩⟩
    ext i; fin_cases i
    have h0 : (η 0) ^ 4 = 0 := by dsimp only [scaledP2] at h; linarith
    exact eq_zero_of_pow_eq_zero h0
  have hQ : IsNondegenerateMultivariateHomogeneous motQ :=
    isNondegenerateMultivariateHomogeneous_canonicalNMH
      (fun j => ⟨0, Subsingleton.elim _ _⟩) (fun _ => by norm_num)
  have hHom1 : IsHomogeneousPair motQ motE1 motF1 := by
    rw [isHomogeneousPair_iff]; intro t ht ζ
    ext i; fin_cases i
    change oneParamGroup (diagCLM (![(1 / 2 : ℝ)])) t (motQ ζ) 0 =
      motQ (oneParamGroup (diagCLM (![(1 / 4 : ℝ)])) t ζ) 0
    rw [oneParamGroup_diagCLM _ ht _ 0, motQ, canonicalNMH_apply, canonicalNMH_apply, id_eq,
      oneParamGroup_diagCLM _ ht ζ 0]
    simp only [Matrix.cons_val_zero, mul_pow, ← Real.rpow_natCast (t ^ (1 / 4 : ℝ)),
      ← Real.rpow_mul ht.le]
    norm_num
  have hHom2 : IsHomogeneousPair motQ motE2 motF2 := by
    rw [isHomogeneousPair_iff]; intro t ht ζ
    ext i; fin_cases i
    change oneParamGroup (diagCLM (![(1 / 4 : ℝ)])) t (motQ ζ) 0 =
      motQ (oneParamGroup (diagCLM (![(1 / 8 : ℝ)])) t ζ) 0
    rw [oneParamGroup_diagCLM _ ht _ 0, motQ, canonicalNMH_apply, canonicalNMH_apply, id_eq,
      oneParamGroup_diagCLM _ ht ζ 0]
    simp only [Matrix.cons_val_zero, mul_pow, ← Real.rpow_natCast (t ^ (1 / 8 : ℝ)),
      ← Real.rpow_mul ht.le]
    norm_num
  have hcomm : Commute motE1 motE2 := commute_diagCLM _ _
  have hsub : IsContracting (motE1 - motE2) := by
    dsimp only [motE1, motE2]; rw [← diagCLM_sub]
    exact isContracting_diagCLM fun i => by fin_cases i; norm_num
  exact ⟨hP1, hP2, hQ, hE1_exp, hE2_exp, hHom1, hHom2, hcomm, hsub⟩

private lemma scaled_homOrder_eq :
    homOrder scaledP1 + homOrder (scaledP2 ∘ (-motQ)) = (5 / 8 : ℝ) := by
  obtain ⟨hP1, hP2, hQ, hE1, hE2, _, hHom2, _, _⟩ := scaled_motivating_setup
  have hneg : scaledP2 ∘ (-motQ) = scaledP2 ∘ fun ζ => -motQ ζ := rfl
  rw [homOrder_eq_trace hP1 hE1, hneg, (comp_neg_nmh hP2 hQ hE2 hHom2).2.2,
    motE1, motF2, trace_diagCLM, trace_diagCLM, Fin.sum_univ_one, Fin.sum_univ_one]
  norm_num

private lemma scaledP_eq_motivatingSym (ξ : E2) :
    scaledP1 (ξ.1 + motQ ξ.2) + scaledP2 ξ.1 = motivatingSym ξ / 100 := by
  simp only [scaledP1, scaledP2, motQ, PiLp.add_apply, canonicalNMH_apply, id_eq,
    motivatingSym_apply]
  ring

private lemma introPhiRem_continuous : Continuous introPhiRem := by
  have h1 : Continuous (fun ξ : E2 => ξ.1 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
  have h2 : Continuous (fun ξ : E2 => ξ.2 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
  have hphi_cont : Continuous (fun ξ : E2 => phiHatReal (ξ.1 0) (ξ.2 0)) := by
    simp_rw [phiHatReal_apply]; fun_prop
  have heq : introPhiRem = fun ξ : E2 =>
      ((Real.log (phiHatReal (ξ.1 0) (ξ.2 0)) + motivatingSym ξ / 100 : ℝ) : ℂ) := by
    funext ξ
    rw [introPhiRem_apply, fourierTransform_introPhi,
      ← Complex.ofReal_log (phiHatReal_pos _ _).le]
    push_cast; rfl
  rw [heq]
  have hlog : Continuous (fun ξ : E2 => Real.log (phiHatReal (ξ.1 0) (ξ.2 0))) :=
    hphi_cont.log fun ξ => (phiHatReal_pos _ _).ne'
  have hsym : Continuous motivatingSym := by rw [motivatingSym_def]; fun_prop
  exact Complex.continuous_ofReal.comp (hlog.add (hsym.div_const 100))

private lemma introPhi_exp_repr (ξ : E2) :
    fourierTransform introPhi (ξ + 0) = fourierTransform introPhi 0 *
      Complex.exp (-((scaledP1 (ξ.1 + motQ ξ.2) + scaledP2 ξ.1 : ℝ) : ℂ) + introPhiRem ξ) := by
  rw [add_zero, introPhi_fourierTransform_zero, one_mul, scaledP_eq_motivatingSym,
    introPhiRem_apply]
  have hcancel : -((motivatingSym ξ / 100 : ℝ) : ℂ) +
      (Complex.log (fourierTransform introPhi ξ) + ((motivatingSym ξ / 100 : ℝ) : ℂ)) =
      Complex.log (fourierTransform introPhi ξ) := by ring
  rw [hcancel, Complex.exp_log]
  rw [fourierTransform_introPhi]
  exact Complex.ofReal_ne_zero.mpr (phiHatReal_pos _ _).ne'

private lemma introPhi_unique_max_eq :
    ∀ ξ ∈ torusBox 1 1, ‖fourierTransform introPhi ξ‖ = 1 → ξ = 0 := fun _ hξ h1 =>
  by_contra fun hne => (introPhi_fourierTransform_unique_max hξ hne).ne h1

/-- Local limit theorem for the introductory example `φ` (Example 5.5):
`φ^{(n)}(x) = H_P^{n/100}(x) + o(n^{-5/8})` uniformly in `x ∈ ℤ²`. -/
theorem example55_LLT :
    ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ x : (Fin 1 → ℤ) × (Fin 1 → ℤ),
      ‖convPower introPhi n x -
          heatKernel (fun ξ => (motivatingP ξ : ℂ)) ((n : ℝ) / 100) (latToEuclid x)‖ <
        ε * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
  obtain ⟨hP1, hP2, hQ, hE1, hE2, hHom1, hHom2, hcomm, hc⟩ := scaled_motivating_setup
  have hR_o : Asymptotics.IsLittleO (𝓝 (0 : E2)) introPhiRem
      (fun p => scaledP1 (p.1 + motQ p.2) + scaledP2 p.1) :=
    introPhi_gamma_isLittleO.congr_right fun ξ => (scaledP_eq_motivatingSym ξ).symm
  have hΓ : ∀ ξ ∈ (Set.univ : Set E2), fourierTransform introPhi (ξ + 0) =
      fourierTransform introPhi 0 *
        Complex.exp (Complex.I * (prodInner 0 ξ : ℂ) -
          ((scaledP1 (ξ.1 + motQ ξ.2) + scaledP2 ξ.1 : ℝ) : ℂ) + introPhiRem ξ) := fun ξ _ => by
    simpa only [prodInner_zero_left, Complex.ofReal_zero, mul_zero, zero_sub] using
      introPhi_exp_repr ξ
  have hllt := thm_LLT introPhi 0 0 hP1 hP2 hQ hE1 hE2 hHom1 hHom2 hcomm hc.isNonExpanding
    (by rw [introPhi_fourierTransform_zero, norm_one])
    introPhi_fourierTransform_norm_le_one introPhi_unique_max_eq
    isOpen_univ (Set.mem_univ 0) introPhiRem introPhiRem_continuous.continuousOn hR_o hΓ
  dsimp only at hllt
  rw [scaled_homOrder_eq] at hllt
  intro ε hε
  obtain ⟨N, hN1, hN⟩ := hllt ε hε
  refine ⟨N, hN1, fun n hn x => ?_⟩
  have hx := hN n hn x
  simp only [introPhi_fourierTransform_zero, one_pow, prodInner_zero_right, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one, one_mul, smul_zero, sub_zero] at hx
  have hhk : heatKernel (fun ξ => ((scaledP1 (ξ.1 + motQ ξ.2) + scaledP2 ξ.1 : ℝ) : ℂ))
      (n : ℝ) (latToEuclid x) =
      heatKernel (fun ξ => (motivatingP ξ : ℂ)) ((n : ℝ) / 100) (latToEuclid x) := by
    rw [heatKernel_apply, heatKernel_apply]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 2
    rw [scaledP_eq_motivatingSym, motivatingSym_apply, motivatingP_apply]
    push_cast; ring
  rwa [← hhk]

/-- Two-sided supremum-norm asymptotic for `φ` (Example 5.5):
`‖φ^{(n)}‖_∞ ≍ n^{-5/8}` for all `n ≥ 1`. -/
theorem example55_supNorm_asymp :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ n : ℕ, 1 ≤ n →
      C * (n : ℝ) ^ (-(5 / 8 : ℝ)) ≤ latSupNorm (convPower introPhi n) ∧
        latSupNorm (convPower introPhi n) ≤ C' * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
  obtain ⟨hP1, hP2, hQ, hE1, hE2, hHom1, hHom2, hcomm, hc⟩ := scaled_motivating_setup
  have hR_o : Asymptotics.IsLittleO (𝓝 (0 : E2)) introPhiRem
      (fun p => scaledP1 (p.1 + motQ p.2) + scaledP2 p.1) :=
    introPhi_gamma_isLittleO.congr_right fun ξ => (scaledP_eq_motivatingSym ξ).symm
  have h := cor_convSupNorm_asymp introPhi 0 hP1 hP2 hQ hE1 hE2 hHom1 hHom2 hcomm
    hc.isNonExpanding (by rw [introPhi_fourierTransform_zero, norm_one])
    introPhi_fourierTransform_norm_le_one introPhi_unique_max_eq
    isOpen_univ (Set.mem_univ 0) introPhiRem introPhiRem_continuous.continuousOn hR_o
    (fun ξ _ => introPhi_exp_repr ξ)
  dsimp only at h
  rwa [scaled_homOrder_eq] at h

/-- Exact supremum-norm limit for `φ` (Example 5.5):
`n^{5/8} ‖φ^{(n)}‖_∞ → 100^{5/8} Γ(9/8) / (2 π^{3/2})` as `n → ∞`. -/
theorem example55_supNorm_limit :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 8 : ℝ) * latSupNorm (convPower introPhi n))
      atTop (𝓝 ((100 : ℝ) ^ (5 / 8 : ℝ) * (Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ))))) := by
  obtain ⟨hP1, hP2, hQ, hE1, hE2, hHom1, hHom2, hcomm, hc⟩ := scaled_motivating_setup
  have hR_o : Asymptotics.IsLittleO (𝓝 (0 : E2)) introPhiRem
      (fun p => scaledP1 (p.1 + motQ p.2) + scaledP2 p.1) :=
    introPhi_gamma_isLittleO.congr_right fun ξ => (scaledP_eq_motivatingSym ξ).symm
  have h := cor_convSupNorm_trueAsymptotic introPhi 0 hP1 hP2 hQ hE1 hE2 hHom1 hHom2 hcomm hc
    (by rw [introPhi_fourierTransform_zero, norm_one])
    introPhi_fourierTransform_norm_le_one introPhi_unique_max_eq
    isOpen_univ (Set.mem_univ 0) introPhiRem introPhiRem_continuous.continuousOn hR_o
    (fun ξ _ => introPhi_exp_repr ξ)
  dsimp only at h
  rw [scaled_homOrder_eq] at h
  have hlim : onDiag (fun p : E2 => scaledP1 p.1 + scaledP2 (-motQ p.2)) 1 =
      (100 : ℝ) ^ (5 / 8 : ℝ) * (Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ))) := by
    let G : E2 →L[ℝ] E2 := motE1.prodMap motF2
    have htr : LinearMap.trace ℝ E2 G.toLinearMap = (5 / 8 : ℝ) := by
      change LinearMap.trace ℝ E2 (motE1.toLinearMap.prodMap motF2.toLinearMap) = (5 / 8 : ℝ)
      rw [LinearMap.trace_prodMap', motE1, motF2, trace_diagCLM, trace_diagCLM,
        Fin.sum_univ_one, Fin.sum_univ_one]
      norm_num
    have h100 : (0 : ℝ) < 100 := by norm_num
    have : (volume : Measure E2).IsAddHaarMeasure := volume_isAddHaarMeasure_prod
    have hch := integral_comp_oneParamGroup (μ := (volume : Measure E2)) G h100
      (fun ξ : E2 => Real.exp (-((ξ.1 0) ^ 2 / 100 + (ξ.2 0) ^ 8 / 100)))
    rw [htr, smul_eq_mul] at hch
    have hcomp : (fun ξ : E2 => Real.exp (-(((oneParamGroup G 100 ξ).1 0) ^ 2 / 100 +
        ((oneParamGroup G 100 ξ).2 0) ^ 8 / 100))) =
        fun ξ : E2 => Real.exp (-((ξ.1 0) ^ 2)) * Real.exp (-((ξ.2 0) ^ 8)) := by
      funext ξ
      dsimp only [G]
      rw [oneParamGroup_prodMap]
      change Real.exp (-((oneParamGroup (diagCLM (![(1 / 2 : ℝ)])) 100 ξ.1 0) ^ 2 / 100 +
          (oneParamGroup (diagCLM (![(1 / 8 : ℝ)])) 100 ξ.2 0) ^ 8 / 100)) = _
      rw [oneParamGroup_diagCLM _ h100 ξ.1 0, oneParamGroup_diagCLM _ h100 ξ.2 0]
      have h12 : ((100 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 100 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h100.le]; norm_num
      have h18 : ((100 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = 100 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h100.le]; norm_num
      simp only [Matrix.cons_val_zero, mul_pow, h12, h18, ← Real.exp_add]
      congr 1; ring
    rw [hcomp] at hch
    have hint_eq : (∫ ξ : E2, Real.exp (-((ξ.1 0) ^ 2 / 100 + (ξ.2 0) ^ 8 / 100))) =
        (100 : ℝ) ^ (5 / 8 : ℝ) *
          ((∫ η : EuclideanSpace ℝ (Fin 1), Real.exp (-((η 0) ^ 2))) *
            (∫ ζ : EuclideanSpace ℝ (Fin 1), Real.exp (-((ζ 0) ^ 8)))) := by
      have hprod : (∫ ξ : E2, Real.exp (-((ξ.1 0) ^ 2)) * Real.exp (-((ξ.2 0) ^ 8))) =
          (∫ η : EuclideanSpace ℝ (Fin 1), Real.exp (-((η 0) ^ 2))) *
            (∫ ζ : EuclideanSpace ℝ (Fin 1), Real.exp (-((ζ 0) ^ 8))) := by
        rw [Measure.volume_eq_prod]
        exact MeasureTheory.integral_prod_mul (L := ℝ)
          (fun η : EuclideanSpace ℝ (Fin 1) => Real.exp (-((η 0) ^ 2)))
          (fun ζ : EuclideanSpace ℝ (Fin 1) => Real.exp (-((ζ 0) ^ 8)))
      rw [← hprod, hch, ← mul_assoc, ← Real.rpow_add h100, add_neg_cancel, Real.rpow_zero, one_mul]
    have honDiag_eq : onDiag (fun p : E2 => scaledP1 p.1 + scaledP2 (-motQ p.2)) 1 =
        ((2 * Real.pi) ^ (1 + 1))⁻¹ *
          ∫ ξ : E2, Real.exp (-((ξ.1 0) ^ 2 / 100 + (ξ.2 0) ^ 8 / 100)) := by
      rw [onDiag_apply]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [scaledP1, scaledP2, motQ, PiLp.neg_apply, canonicalNMH_apply, id_eq]
      congr 1; ring
    rw [honDiag_eq, hint_eq, integral_exp_neg_even_pow_fin1 (by norm_num) ⟨1, rfl⟩,
      integral_exp_neg_even_pow_fin1 (by norm_num) ⟨4, rfl⟩]
    have hgam32 : Real.Gamma (1 + ((2 : ℕ) : ℝ)⁻¹) = Real.sqrt Real.pi / 2 := by
      have hadd : (1 + ((2 : ℕ) : ℝ)⁻¹ : ℝ) = 1 / 2 + 1 := by norm_num
      rw [hadd, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have h98 : (1 + ((8 : ℕ) : ℝ)⁻¹ : ℝ) = 9 / 8 := by norm_num
    rw [hgam32, h98]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsqrt : Real.sqrt Real.pi = Real.pi ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow Real.pi
    have hpow : Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (3 / 2 : ℝ) = Real.pi ^ 2 := by
      rw [← Real.rpow_add hpi_pos]; norm_num
    rw [hsqrt]
    have hne2 : Real.pi ^ 2 ≠ 0 := by positivity
    have hne32 : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpi_pos _).ne'
    have hpi_id : ((2 * Real.pi) ^ (1 + 1))⁻¹ * (2 * (Real.pi ^ (1 / 2 : ℝ) / 2) *
        (2 * Real.Gamma (9 / 8))) = Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ)) := by
      field_simp [hne2, hne32]
      nlinarith [hpow]
    calc ((2 * Real.pi) ^ (1 + 1))⁻¹ *
          ((100 : ℝ) ^ (5 / 8 : ℝ) *
            (2 * (Real.pi ^ (1 / 2 : ℝ) / 2) * (2 * Real.Gamma (9 / 8))))
        = (100 : ℝ) ^ (5 / 8 : ℝ) *
            (((2 * Real.pi) ^ (1 + 1))⁻¹ *
              (2 * (Real.pi ^ (1 / 2 : ℝ) / 2) * (2 * Real.Gamma (9 / 8)))) := by ring
      _ = (100 : ℝ) ^ (5 / 8 : ℝ) * (Real.Gamma (9 / 8) / (2 * Real.pi ^ (3 / 2 : ℝ))) := by
          rw [hpi_id]
  rwa [hlim] at h

end Example55

/-! ### 2. Example 5.6: The Nearby Non-Example `ψ` and Its Fourier Symbol -/

section IntroPsi

private noncomputable def introPsi1 : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  s2 0 0 862318 + s2 1 0 (22500 + 19200 * Complex.I) +
  s2 (-1) 0 (22500 - 19200 * Complex.I) + s2 2 0 (-3412) + s2 (-2) 0 (-3412) +
  s2 3 0 1500 + s2 (-3) 0 1500 + s2 4 0 (-797) + s2 (-4) 0 (-797)

private noncomputable def introPsi2 : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  s2 0 1 38400 + s2 0 (-1) 38400 + s2 0 2 (-9225) + s2 0 (-2) (-9225) +
  s2 0 4 (-150) + s2 0 (-4) (-150) + s2 0 6 25 + s2 0 (-6) 25

private noncomputable def introPsi3 : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  s2 (-1) 1 (9600 * Complex.I) + s2 (-1) (-1) (9600 * Complex.I) +
  s2 1 1 (-9600 * Complex.I) + s2 1 (-1) (-9600 * Complex.I)

/-- The nearby non-example `ψ : ℤ² → ℂ` from Example 5.6. -/
noncomputable def introPsi : (Fin 1 → ℤ) × (Fin 1 → ℤ) →₀ ℂ :=
  ((960000 : ℂ)⁻¹) • (introPsi1 + introPsi2 + introPsi3)

/-- Exact real-valued Fourier symbol `ψ̂(η, ζ)` of `introPsi`. -/
noncomputable def psiHatReal (η ζ : ℝ) : ℝ :=
  (100 - (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 -
    (797 / 600) * Real.sin η ^ 4 - 10 * Real.sin (η / 2) ^ 6 -
    (1 / 6) * Real.sin ζ ^ 6) / 100

theorem psiHatReal_def :
    psiHatReal = fun η ζ =>
      (100 - (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 -
        (797 / 600) * Real.sin η ^ 4 - 10 * Real.sin (η / 2) ^ 6 -
        (1 / 6) * Real.sin ζ ^ 6) / 100 := by rfl

theorem psiHatReal_apply (η ζ : ℝ) :
    psiHatReal η ζ =
      (100 - (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 -
        (797 / 600) * Real.sin η ^ 4 - 10 * Real.sin (η / 2) ^ 6 -
        (1 / 6) * Real.sin ζ ^ 6) / 100 := by rfl

/-- The literal printed formula for `ψ̂(η, ζ)` in Example 5.6 (which omits
`-(797/600) sin⁴ η - 10 sin⁶(η/2)`). -/
noncomputable def psiHatLiteral (η ζ : ℝ) : ℝ :=
  (100 - (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 - (1 / 6) * Real.sin ζ ^ 6) / 100

theorem psiHatLiteral_def :
    psiHatLiteral = fun η ζ =>
      (100 - (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 - (1 / 6) * Real.sin ζ ^ 6) / 100 := by
  rfl

theorem psiHatLiteral_apply (η ζ : ℝ) :
    psiHatLiteral η ζ =
      (100 - (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 - (1 / 6) * Real.sin ζ ^ 6) / 100 := by
  rfl

/-- Exact Fourier transform identity for `introPsi`. -/
theorem fourierTransform_introPsi
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fourierTransform introPsi ξ = (psiHatReal (ξ.1 0) (ξ.2 0) : ℂ) := by
  set η : ℝ := ξ.1 0
  set ζ : ℝ := ξ.2 0
  set z : ℂ := Complex.exp (Complex.I * (η : ℂ))
  set w : ℂ := Complex.exp (Complex.I * (ζ : ℂ))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hL : fourierTransform introPsi ξ =
      (960000 : ℂ)⁻¹ *
        (((862318 : ℂ) + (22500 + 19200 * Complex.I) * z +
          (22500 - 19200 * Complex.I) * z⁻¹ + (-3412 : ℂ) * z ^ 2 +
          (-3412 : ℂ) * (z ^ 2)⁻¹ + (1500 : ℂ) * z ^ 3 + (1500 : ℂ) * (z ^ 3)⁻¹ +
          (-797 : ℂ) * z ^ 4 + (-797 : ℂ) * (z ^ 4)⁻¹) +
        ((38400 : ℂ) * w + (38400 : ℂ) * w⁻¹ + (-9225 : ℂ) * w ^ 2 +
          (-9225 : ℂ) * (w ^ 2)⁻¹ + (-150 : ℂ) * w ^ 4 + (-150 : ℂ) * (w ^ 4)⁻¹ +
          (25 : ℂ) * w ^ 6 + (25 : ℂ) * (w ^ 6)⁻¹) +
        ((9600 * Complex.I) * (z⁻¹ * w) + (9600 * Complex.I) * (z⁻¹ * w⁻¹) +
          (-9600 * Complex.I) * (z * w) + (-9600 * Complex.I) * (z * w⁻¹))) := by
    simp only [introPsi, introPsi1, introPsi2, introPsi3, fourierTransform_smul,
      fourierTransform_add, fourierTransform_s2, zpow_neg, zpow_ofNat, pow_zero, pow_one,
      mul_one, one_mul]
    rfl
  have hsη : (Real.sin η : ℂ) = -Complex.I * (z - z⁻¹) / 2 := complex_sin_of_exp η
  have hsη2 : (Real.sin η : ℂ) ^ 2 = -(z - z⁻¹) ^ 2 / 4 := complex_sin_sq_of_exp η
  have hsζ2 : (Real.sin ζ : ℂ) ^ 2 = -(w - w⁻¹) ^ 2 / 4 := complex_sin_sq_of_exp ζ
  have hbζ : (4 * Real.sin (ζ / 2) ^ 2 : ℂ) = 2 - w - w⁻¹ :=
    complex_four_sin_sq_half_of_exp ζ
  have hdη : (Real.sin (η / 2) : ℂ) ^ 2 = (2 - z - z⁻¹) / 4 := complex_sin_sq_half_of_exp η
  have hR : (psiHatReal η ζ : ℂ) =
      (100 - ((Real.sin η : ℂ) ^ 2 + 2 * (Real.sin η : ℂ) * (4 * Real.sin (ζ / 2) ^ 2 : ℂ) +
        (4 * Real.sin (ζ / 2) ^ 2 : ℂ) ^ 2) -
      (797 / 600 : ℂ) * ((Real.sin η : ℂ) ^ 2) ^ 2 -
      10 * ((Real.sin (η / 2) : ℂ) ^ 2) ^ 3 -
      (1 / 6 : ℂ) * ((Real.sin ζ : ℂ) ^ 2) ^ 3) / 100 := by
    rw [psiHatReal_apply]; push_cast; ring
  rw [hL, hR, hsη2, hsζ2, hsη, hbζ, hdη]
  field_simp [hz, hw]
  ring

/-- Erratum counterexample for Example 5.6: at `(π, 0)`, `ψ̂(π, 0) = 9/10 ≠ 1`, disagreeing with
the printed display `psiHatLiteral`. -/
theorem fourierTransform_introPsi_ne_psiHatLiteral :
    fourierTransform introPsi (e2 Real.pi 0) ≠ (psiHatLiteral Real.pi 0 : ℂ) := by
  rw [fourierTransform_introPsi, e2_fst, e2_snd]
  have h1 : psiHatReal Real.pi 0 = 9 / 10 := by
    rw [psiHatReal_apply, Real.sin_pi, Real.sin_pi_div_two]
    norm_num
  have h2 : psiHatLiteral Real.pi 0 = 1 := by
    rw [psiHatLiteral_apply, Real.sin_pi]
    norm_num
  rw [h1, h2]
  intro heq
  have hreal : (9 / 10 : ℝ) = (1 : ℝ) := Complex.ofReal_injective heq
  norm_num at hreal

/-- Erratum witness: the literal printed display `psiHatLiteral` attains `1` at `(π, 0) ∈ 𝕋² \ {0}`,
failing the unique-maximum property on `𝕋²`. -/
theorem psiHatLiteral_pi_zero_eq_one :
    e2 Real.pi 0 ∈ torusBox 1 1 ∧ e2 Real.pi 0 ≠ 0 ∧ psiHatLiteral Real.pi 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_torusBox_iff]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [e2_fst]; exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    · rw [e2_snd]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  · intro h0
    have hpi : Real.pi = 0 := by
      have := congr_arg (fun v : E2 => v.1 0) h0
      simp at this
    exact Real.pi_ne_zero hpi
  · rw [psiHatLiteral_apply, Real.sin_pi]; norm_num

@[simp] theorem psiHatReal_zero : psiHatReal 0 0 = 1 := by
  rw [psiHatReal_apply]; norm_num

theorem introPsi_fourierTransform_zero : fourierTransform introPsi 0 = 1 := by
  rw [fourierTransform_introPsi]; simp [psiHatReal_zero]

/-- Strict positivity `ψ̂(η, ζ) > 0` everywhere on `ℝ²`. -/
theorem psiHatReal_pos (η ζ : ℝ) : 0 < psiHatReal η ζ := by
  rw [psiHatReal_apply]
  have hsη : |Real.sin η| ≤ 1 := Real.abs_sin_le_one η
  have hsζ : |Real.sin ζ| ≤ 1 := Real.abs_sin_le_one ζ
  have hshη : |Real.sin (η / 2)| ≤ 1 := Real.abs_sin_le_one (η / 2)
  have hshζ : |Real.sin (ζ / 2)| ≤ 1 := Real.abs_sin_le_one (ζ / 2)
  have h1 : Real.sin η ^ 2 ≤ 1 := by nlinarith [abs_le.mp hsη]
  have h2 : Real.sin ζ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hsζ]
  have h3 : Real.sin (η / 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hshη]
  have h4 : Real.sin (ζ / 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hshζ]
  have hsum_abs : |Real.sin η + 4 * Real.sin (ζ / 2) ^ 2| ≤ 5 := by
    calc |Real.sin η + 4 * Real.sin (ζ / 2) ^ 2|
        ≤ |Real.sin η| + |4 * Real.sin (ζ / 2) ^ 2| := abs_add_le _ _
      _ = |Real.sin η| + 4 * Real.sin (ζ / 2) ^ 2 := by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.sin (ζ / 2) ^ 2)]
      _ ≤ 1 + 4 * 1 := by linarith
      _ = 5 := by norm_num
  have hsq : (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 ≤ 25 := by
    nlinarith [abs_le.mp hsum_abs]
  have hη4 : Real.sin η ^ 4 ≤ 1 := by nlinarith [sq_nonneg (Real.sin η)]
  have hη6 : Real.sin (η / 2) ^ 6 ≤ 1 := by
    have hnn := sq_nonneg (Real.sin (η / 2))
    have h4' : Real.sin (η / 2) ^ 4 ≤ 1 := by nlinarith
    nlinarith
  have hζ6 : Real.sin ζ ^ 6 ≤ 1 := by
    have hnn := sq_nonneg (Real.sin ζ)
    have h4' : Real.sin ζ ^ 4 ≤ 1 := by nlinarith
    nlinarith
  linarith

/-- Upper bound `ψ̂(η, ζ) ≤ 1` everywhere on `ℝ²`. -/
theorem psiHatReal_le_one (η ζ : ℝ) : psiHatReal η ζ ≤ 1 := by
  rw [psiHatReal_apply]
  have h1 : 0 ≤ (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ Real.sin η ^ 4 := by positivity
  have h3 : 0 ≤ Real.sin (η / 2) ^ 6 := by positivity
  have h4 : 0 ≤ Real.sin ζ ^ 6 := by positivity
  linarith

/-- Global Fourier bound `‖ψ̂(ξ)‖ ≤ 1` on `ℝ²`. -/
theorem introPsi_fourierTransform_norm_le_one
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ‖fourierTransform introPsi ξ‖ ≤ 1 := by
  rw [fourierTransform_introPsi, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (psiHatReal_pos _ _)]
  exact psiHatReal_le_one _ _

/-- Unique maximum of `|ψ̂|` on `𝕋² = (-π, π]²` at the origin `0`. -/
theorem introPsi_fourierTransform_unique_max
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (hξ : ξ ∈ torusBox 1 1)
    (h1 : ‖fourierTransform introPsi ξ‖ = 1) : ξ = 0 := by
  rw [fourierTransform_introPsi, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (psiHatReal_pos _ _), psiHatReal_apply] at h1
  set η : ℝ := ξ.1 0
  set ζ : ℝ := ξ.2 0
  have ha : 0 ≤ (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 := sq_nonneg _
  have hb : 0 ≤ Real.sin η ^ 4 := by positivity
  have hc : 0 ≤ Real.sin (η / 2) ^ 6 := by positivity
  have hd : 0 ≤ Real.sin ζ ^ 6 := by positivity
  have hshη0 : Real.sin (η / 2) ^ 6 = 0 := by linarith
  have hsum0 : (Real.sin η + 4 * Real.sin (ζ / 2) ^ 2) ^ 2 = 0 := by linarith
  rw [mem_torusBox_iff] at hξ
  have hη0 : η = 0 := sin_half_eq_zero_of_Ioc (hξ.1 0) (eq_zero_of_pow_eq_zero hshη0)
  have hshζ0 : Real.sin (ζ / 2) = 0 := by
    have hlin : Real.sin η + 4 * Real.sin (ζ / 2) ^ 2 = 0 := eq_zero_of_pow_eq_zero hsum0
    rw [hη0, Real.sin_zero, zero_add] at hlin
    exact eq_zero_of_pow_eq_zero (by linarith : Real.sin (ζ / 2) ^ 2 = 0)
  have hζ0 : ζ = 0 := sin_half_eq_zero_of_Ioc (hξ.2 0) hshζ0
  ext i
  · fin_cases i; exact hη0
  · fin_cases i; exact hζ0

end IntroPsi

/-! ### 3. Remainder Decomposition `R = R₁ + R₂` for `ψ` (`eq:RBadDecomposition`) -/

section IntroPsiRemainder

/-- Remainder `R(ξ) = log(ψ̂(ξ)) + P(ξ)/100` for the non-example `ψ`. -/
noncomputable def introPsiRem
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.log (psiHatReal (ξ.1 0) (ξ.2 0)) + motivatingSym ξ / 100

theorem introPsiRem_def :
    introPsiRem = fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      Real.log (psiHatReal (ξ.1 0) (ξ.2 0)) + motivatingSym ξ / 100 := by rfl

theorem introPsiRem_apply
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    introPsiRem ξ = Real.log (psiHatReal (ξ.1 0) (ξ.2 0)) + motivatingSym ξ / 100 := by rfl

/-- The non-subhomogeneous part `R₁(ξ)` of `R(ξ)` in `eq:RBadDecomposition`. -/
noncomputable def introPsiR1
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ((179 / 1200) * (ξ.2 0) ^ 8 + (1 / 6) * (ξ.1 0) * (ξ.2 0) ^ 4 -
    (23 / 900) * (ξ.1 0) * (ξ.2 0) ^ 6 - (3 / 100) * (ξ.1 0) ^ 2 * (ξ.2 0) ^ 4 +
    (47 / 150) * (ξ.1 0) ^ 3 * (ξ.2 0) ^ 2) / 100

theorem introPsiR1_def :
    introPsiR1 = fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      ((179 / 1200) * (ξ.2 0) ^ 8 + (1 / 6) * (ξ.1 0) * (ξ.2 0) ^ 4 -
        (23 / 900) * (ξ.1 0) * (ξ.2 0) ^ 6 - (3 / 100) * (ξ.1 0) ^ 2 * (ξ.2 0) ^ 4 +
        (47 / 150) * (ξ.1 0) ^ 3 * (ξ.2 0) ^ 2) / 100 := by rfl

theorem introPsiR1_apply
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    introPsiR1 ξ =
      ((179 / 1200) * (ξ.2 0) ^ 8 + (1 / 6) * (ξ.1 0) * (ξ.2 0) ^ 4 -
        (23 / 900) * (ξ.1 0) * (ξ.2 0) ^ 6 - (3 / 100) * (ξ.1 0) ^ 2 * (ξ.2 0) ^ 4 +
        (47 / 150) * (ξ.1 0) ^ 3 * (ξ.2 0) ^ 2) / 100 := by rfl

/-- The subhomogeneous part `R₂(ξ) = R(ξ) - R₁(ξ)` in `eq:RBadDecomposition`. -/
noncomputable def introPsiR2
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  introPsiRem ξ - introPsiR1 ξ

theorem introPsiR2_def :
    introPsiR2 = fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      introPsiRem ξ - introPsiR1 ξ := by rfl

theorem introPsiR2_apply
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    introPsiR2 ξ = introPsiRem ξ - introPsiR1 ξ := by rfl

/-- Little-o decay `R₂(ξ) = o(P(ξ)/100)` as `ξ → 0`. -/
theorem introPsiR2_isLittleO :
    Asymptotics.IsLittleO
      (𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (fun ξ => (introPsiR2 ξ : ℂ)) (fun ξ => motivatingSym ξ / 100) := by
  let Q : E2 → ℝ := fun ξ => 100 * (1 - psiHatReal (ξ.1 0) (ξ.2 0))
  have h1c : Continuous (fun ξ : E2 => ξ.1 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
  have h2c : Continuous (fun ξ : E2 => ξ.2 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
  have hQ_cont : Continuous Q := by
    dsimp only [Q]; simp_rw [psiHatReal_apply]; fun_prop
  have hQ0 : Q 0 = 0 := by dsimp only [Q]; simp [psiHatReal_zero]
  have hQ8 : (fun ξ : E2 => Q ξ - psiQ8 (ξ.1 0) (ξ.2 0)) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    isBigO_psiQ_sub_psiQ8.congr_left fun ξ => by
      dsimp only [Q]; rw [psiHatReal_apply]; ring
  have hq86 : (fun ξ : E2 => psiQ8 (ξ.1 0) (ξ.2 0) - psiQ6 (ξ.1 0) (ξ.2 0)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 7) :=
    (((((isBigO_monom (a := 1) (b := 6) (by norm_num)).const_mul_left (1 / 180)).add
      ((isBigO_monom (a := 3) (b := 4) (by norm_num)).const_mul_left (1 / 36))).add
      ((isBigO_monom (a := 5) (b := 2) (by norm_num)).const_mul_left (1 / 60))).add
      (((isBigO_monom (a := 0) (b := 8) (by norm_num)).const_mul_left (-37 / 240)).add
      ((isBigO_monom (a := 8) (b := 0) (by norm_num)).const_mul_left (225217 / 1008000))))
      |>.congr_left fun ξ => by rw [psiQ8_apply, psiQ6_apply]; ring
  have hq64 : (fun ξ : E2 => psiQ6 (ξ.1 0) (ξ.2 0) - sharedQ4 (ξ.1 0) (ξ.2 0)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 5) :=
    ((((isBigO_monom (a := 1) (b := 4) (by norm_num)).const_mul_left (-1 / 6)).add
      ((isBigO_monom (a := 3) (b := 2) (by norm_num)).const_mul_left (-1 / 3))).add
      ((isBigO_monom (a := 6) (b := 0) (by norm_num)).const_mul_left (-4931 / 7200))).congr_left
      fun ξ => by rw [psiQ6_apply, sharedQ4_apply]; ring
  have hlog := isBigO_log_one_sub_div100 hQ_cont hQ0 hQ8 hq86 hq64
  let r2Poly : E2 → ℝ := fun ξ =>
    (1 / 30000) * (ξ.1 0) ^ 2 * (ξ.2 0) ^ 6 - (47 / 180000) * (ξ.1 0) ^ 3 * (ξ.2 0) ^ 4 -
    (227 / 6000000) * (ξ.1 0) ^ 4 * (ξ.2 0) ^ 4 - (1003 / 3000000) * (ξ.1 0) ^ 5 * (ξ.2 0) ^ 2 +
    (60739 / 9000000) * (ξ.1 0) ^ 6 - (37233979 / 16800000000) * (ξ.1 0) ^ 8
  have htail : (fun ξ : E2 =>
      (motivatingSym ξ / 100 -
        (psiQ8 (ξ.1 0) (ξ.2 0) / 100 + psiQ6 (ξ.1 0) (ξ.2 0) ^ 2 / 20000 +
          sharedQ4 (ξ.1 0) (ξ.2 0) ^ 3 / 3000000 + (ξ.1 0) ^ 8 / 400000000) -
        introPsiR1 ξ) - r2Poly ξ) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) := by
    have hb0 := isBigO_monom_mul_cont (a := 0) (b := 9) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-1 / 3000000 : ℝ) * (ξ.2 0) ^ 3) (by fun_prop)
    have hb1 := isBigO_monom_mul_cont (a := 1) (b := 8) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (1 / 60000 : ℝ) - (1 / 500000) * (ξ.2 0) ^ 2) (by fun_prop)
    have hb2 := isBigO_monom_mul_cont (a := 2) (b := 7) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-23 / 3600000 : ℝ) * ξ.2 0) (by fun_prop)
    have hb3 := isBigO_monom_mul_cont (a := 3) (b := 6) (k := 9) (by norm_num)
      (q := fun _ : E2 => (1 / 37500 : ℝ)) continuous_const
    have hb4 := isBigO_monom_mul_cont (a := 4) (b := 5) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-1 / 180000 : ℝ) * ξ.2 0 - (199 / 200000000) * (ξ.2 0) ^ 3)
      (by fun_prop)
    have hb5 := isBigO_monom_mul_cont (a := 5) (b := 4) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (199 / 12000000 : ℝ) - (199 / 50000000) * (ξ.2 0) ^ 2) (by fun_prop)
    have hb6 := isBigO_monom_mul_cont (a := 6) (b := 3) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (102529 / 1800000000 : ℝ) * ξ.2 0) (by fun_prop)
    have hb7 := isBigO_monom_mul_cont (a := 7) (b := 2) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (149543 / 900000000 : ℝ) - (4931 / 432000000) * (ξ.2 0) ^ 2)
      (by fun_prop)
    have hb8 := isBigO_monom_mul_cont (a := 8) (b := 1) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-39601 / 40000000000 : ℝ) * (ξ.2 0) ^ 3) (by fun_prop)
    have hb9 := isBigO_monom_mul_cont (a := 9) (b := 0) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-13396727 / 540000000000 : ℝ) * (ξ.2 0) ^ 2 +
        (6043829 / 90000000000) * ξ.1 0 - (7704750899 / 324000000000000) * (ξ.1 0) ^ 3)
      (by fun_prop)
    exact (((((((((hb0.add hb1).add hb2).add hb3).add hb4).add hb5).add hb6).add hb7).add
      hb8).add hb9).congr_left fun ξ => by
      rw [psiQ8_apply, psiQ6_apply, sharedQ4_apply, motivatingSym_apply, introPsiR1_apply]
      dsimp only [r2Poly]; ring
  have hdiff_O : (fun ξ : E2 => ((introPsiR2 ξ - r2Poly ξ : ℝ) : ℂ)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => (‖ξ‖ ^ 9 : ℂ)) := by
    have hreal : (fun ξ : E2 => introPsiR2 ξ - r2Poly ξ) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) :=
      (hlog.add htail).congr_left fun ξ => by
        rw [introPsiR2_apply, introPsiRem_apply]
        have h1 : 1 - Q ξ / 100 = psiHatReal (ξ.1 0) (ξ.2 0) := by dsimp only [Q]; ring
        rw [h1]; ring
    rw [Asymptotics.isBigO_iff] at hreal ⊢
    obtain ⟨C, hC⟩ := hreal
    refine ⟨C, hC.mono fun ξ hξ => ?_⟩
    simpa only [Complex.norm_real, Complex.norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hξ
  have hdiff_o : (fun ξ : E2 => ((introPsiR2 ξ - r2Poly ξ : ℝ) : ℂ)) =o[𝓝 (0 : E2)]
      motivatingSym := hdiff_O.trans_isLittleO isLittleO_norm_pow_nine_motivatingSym
  have hr2_o : (fun ξ : E2 => (r2Poly ξ : ℂ)) =o[𝓝 (0 : E2)] motivatingSym := by
    have hm1 := (isLittleO_monomial_motivatingSym (a := 2) (b := 6) (by norm_num)).const_mul_left
      (1 / 30000 : ℂ)
    have hm2 := (isLittleO_monomial_motivatingSym (a := 3) (b := 4) (by norm_num)).const_mul_left
      (-(47 / 180000 : ℂ))
    have hm3 := (isLittleO_monomial_motivatingSym (a := 4) (b := 4) (by norm_num)).const_mul_left
      (-(227 / 6000000 : ℂ))
    have hm4 := (isLittleO_monomial_motivatingSym (a := 5) (b := 2) (by norm_num)).const_mul_left
      (-(1003 / 3000000 : ℂ))
    have hm5 := (isLittleO_monomial_motivatingSym (a := 6) (b := 0) (by norm_num)).const_mul_left
      (60739 / 9000000 : ℂ)
    have hm6 := (isLittleO_monomial_motivatingSym (a := 8) (b := 0) (by norm_num)).const_mul_left
      (-(37233979 / 16800000000 : ℂ))
    exact (((((hm1.add hm2).add hm3).add hm4).add hm5).add hm6).congr_left fun ξ => by
      dsimp only [r2Poly]; push_cast; ring
  have htot : (fun ξ : E2 => (introPsiR2 ξ : ℂ)) =o[𝓝 (0 : E2)] motivatingSym :=
    (hdiff_o.add hr2_o).congr_left fun ξ => by push_cast; ring
  exact (htot.const_mul_right (show (1 / 100 : ℝ) ≠ 0 by norm_num)).congr_right fun _ => by ring

/-- Divergence `t⁻¹ R̃₁(t^G ξ) → -∞` as `t → 0⁺` whenever `ζ ≠ 0` (`eq:R1TildeBad`). -/
theorem introPsiR1_tilde_tendsto_atBot
    {ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} (hζ : ξ.2 0 ≠ 0) :
    let G := (diagCLM (![(1 / 2 : ℝ)])).prodMap (diagCLM (![(1 / 8 : ℝ)]))
    let T := shearMap (canonicalNMH (id : Fin 1 → Fin 1) (fun _ => 2))
    Tendsto (fun t : ℝ => t⁻¹ * introPsiR1 (T (oneParamGroup G t ξ))) (𝓝[>] 0) atBot := by
  dsimp only
  set η : ℝ := ξ.1 0
  set ζ : ℝ := ξ.2 0
  let G := (diagCLM (![(1 / 2 : ℝ)])).prodMap (diagCLM (![(1 / 8 : ℝ)]))
  let T := shearMap (canonicalNMH (id : Fin 1 → Fin 1) (fun _ => 2))
  let g : ℝ → ℝ := fun s =>
    ((179 / 1200) * ζ ^ 8 + (1 / 6) * η * ζ ^ 4 - (23 / 900) * (s * η - ζ ^ 2) * ζ ^ 6 -
      (3 / 100) * (s * η - ζ ^ 2) ^ 2 * ζ ^ 4 +
      (47 / 150) * (s * η - ζ ^ 2) ^ 3 * ζ ^ 2) / 100
  have heq : ∀ t : ℝ, 0 < t →
      t⁻¹ * introPsiR1 (T (oneParamGroup G t ξ)) =
        (-(1 / 600) * ζ ^ 6) * t ^ (-(1 / 4 : ℝ)) + g (t ^ (1 / 4 : ℝ)) := by
    intro t ht
    set s : ℝ := t ^ (1 / 4 : ℝ)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos ht _
    have hs4 : s ^ 4 = t := by
      dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    have ht12 : t ^ (1 / 2 : ℝ) = s ^ 2 := by
      dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    have ht18_2 : (t ^ (1 / 8 : ℝ)) ^ 2 = s := by
      dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    have ht18_4 : (t ^ (1 / 8 : ℝ)) ^ 4 = s ^ 2 := by
      calc (t ^ (1 / 8 : ℝ)) ^ 4 = ((t ^ (1 / 8 : ℝ)) ^ 2) ^ 2 := by ring
        _ = s ^ 2 := by rw [ht18_2]
    have ht18_6 : (t ^ (1 / 8 : ℝ)) ^ 6 = s ^ 3 := by
      calc (t ^ (1 / 8 : ℝ)) ^ 6 = ((t ^ (1 / 8 : ℝ)) ^ 2) ^ 3 := by ring
        _ = s ^ 3 := by rw [ht18_2]
    have ht18_8 : (t ^ (1 / 8 : ℝ)) ^ 8 = s ^ 4 := by
      calc (t ^ (1 / 8 : ℝ)) ^ 8 = ((t ^ (1 / 8 : ℝ)) ^ 2) ^ 4 := by ring
        _ = s ^ 4 := by rw [ht18_2]
    have htm14 : t ^ (-(1 / 4 : ℝ)) = s⁻¹ := by
      dsimp only [s]; rw [Real.rpow_neg ht.le]
    have hcoord1 : (T (oneParamGroup G t ξ)).1 0 = s * (s * η - ζ ^ 2) := by
      dsimp only [T, G]
      rw [oneParamGroup_prodMap, shearMap_apply, PiLp.sub_apply, canonicalNMH_apply, id_eq,
        oneParamGroup_diagCLM _ ht ξ.1 0, oneParamGroup_diagCLM _ ht ξ.2 0]
      simp only [Matrix.cons_val_zero, mul_pow, ht12, ht18_2]
      ring
    have hcoord2 : (T (oneParamGroup G t ξ)).2 0 = t ^ (1 / 8 : ℝ) * ζ := by
      dsimp only [T, G]
      rw [oneParamGroup_prodMap, shearMap_apply, oneParamGroup_diagCLM _ ht ξ.2 0]
      simp only [Matrix.cons_val_zero]; rfl
    rw [introPsiR1_apply, hcoord1, hcoord2]
    simp only [mul_pow, ht18_2, ht18_4, ht18_6, ht18_8]
    rw [htm14, ← hs4]
    dsimp only [g]
    field_simp [hs_pos.ne']
    ring
  have hpow_top : Tendsto (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have h14 : Tendsto (fun u : ℝ => u ^ (1 / 4 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    refine (h14.comp hinv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply]
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  have hcoeff_neg : -(1 / 600 : ℝ) * ζ ^ 6 < 0 := by
    have hζ6 : 0 < ζ ^ 6 := by
      have hζ2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ
      calc (0 : ℝ) < (ζ ^ 2) ^ 3 := pow_pos hζ2 3
        _ = ζ ^ 6 := by ring
    linarith
  have hmain : Tendsto (fun t : ℝ => (-(1 / 600) * ζ ^ 6) * t ^ (-(1 / 4 : ℝ)))
      (𝓝[>] 0) atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg hcoeff_neg hpow_top
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hs_zero : Tendsto (fun t : ℝ => t ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ (1 / 4 : ℝ)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hg_lim : Tendsto (fun t : ℝ => g (t ^ (1 / 4 : ℝ))) (𝓝[>] 0) (𝓝 (g 0)) :=
    (hg_cont.tendsto 0).comp hs_zero
  exact (hmain.atBot_add hg_lim).congr'
    (by filter_upwards [self_mem_nhdsWithin] with t ht using (heq t ht).symm)

/-- Failure of little-o decay for `ψ`: `R(ξ) ≠ o(P(ξ)/100)` as `ξ → 0`. -/
theorem not_introPsiRem_isLittleO :
    ¬ Asymptotics.IsLittleO
        (𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
        (fun ξ => (introPsiRem ξ : ℂ)) (fun ξ => motivatingSym ξ / 100) := by
  intro hrem
  have hR1_o : Asymptotics.IsLittleO (𝓝 (0 : E2)) (fun ξ => (introPsiR1 ξ : ℂ))
      (fun ξ => motivatingSym ξ / 100) :=
    (hrem.sub introPsiR2_isLittleO).congr_left fun ξ => by
      rw [introPsiR2_apply]; push_cast; ring
  have hR1_P : Asymptotics.IsLittleO (𝓝 (0 : E2)) (fun ξ => (introPsiR1 ξ : ℂ))
      (fun p => scaledP1 (p.1 + motQ p.2) + scaledP2 p.1) :=
    hR1_o.congr_right fun ξ => (scaledP_eq_motivatingSym ξ).symm
  obtain ⟨hP1, hP2, hQ, hE1, hE2, _, hHom2, hcomm, hc⟩ := scaled_motivating_setup
  have hQ0 : motQ 0 = 0 := by
    ext i; fin_cases i; simp [motQ, canonicalNMH_apply]
  have hR1_T : Asymptotics.IsLittleO (𝓝 (0 : E2)) ((fun ξ => (introPsiR1 ξ : ℂ)) ∘ shearMap motQ)
      ((fun p => scaledP1 (p.1 + motQ p.2) + scaledP2 p.1) ∘ shearMap motQ) :=
    (isLittleO_shearMap_iff (continuous_canonicalNMH id (fun _ => 2)) hQ0).mp hR1_P
  have hSub := isSubhomogeneous_of_isLittleO hP1 hP2 hQ hE1 hE2 hHom2 hcomm hc.isNonExpanding hR1_T
  obtain ⟨t₀, ht₀_pos, ht₀⟩ := (isSubhomogeneous_iff.mp hSub) 1 zero_lt_one {e2 0 1}
    isCompact_singleton
  have hdiv := introPsiR1_tilde_tendsto_atBot (ξ := e2 0 1) (by simp)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * introPsiR1 (shearMap motQ (oneParamGroup (motE1.prodMap motF2) t (e2 0 1))) < -2 :=
    hdiv.eventually (Iio_mem_atBot (-2))
  have hIoo : Set.Ioo (0 : ℝ) t₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT ht₀_pos
  obtain ⟨t, ht_lt, ht_mem⟩ := (hev.and hIoo).exists
  have hbd := ht₀ t ⟨ht_mem.1, ht_mem.2.le⟩ (e2 0 1) (Set.mem_singleton _)
  simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, one_mul] at hbd
  set v : ℝ := introPsiR1 (shearMap motQ (oneParamGroup (motE1.prodMap motF2) t (e2 0 1)))
  have hge : -1 ≤ t⁻¹ * v := by
    have h2 : -t ≤ v := by linarith [neg_abs_le v]
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr ht_mem.1).le
    rwa [mul_neg, inv_mul_cancel₀ ht_mem.1.ne'] at h3
  linarith

end IntroPsiRemainder

/-! ### 4. Lemma 5.7 and Proposition 5.8 (`lem:PsiNotAymptotic`, `prop:PsiNotAsymptitic`) -/

section Lemma57AndProp58

private lemma introPsiR1_upper_bound_ball :
    ∀ ξ : E2, ‖ξ‖ < 1 / 18 → introPsiR1 ξ ≤ (7 / 900) * motivatingSym ξ := by
  intro ξ hξ
  set η : ℝ := ξ.1 0
  set ζ : ℝ := ξ.2 0
  have hη_abs : |η| < 1 / 18 := lt_of_le_of_lt (abs_fst_le_norm ξ) hξ
  have hζ_abs : |ζ| < 1 / 18 := lt_of_le_of_lt (abs_snd_le_norm ξ) hξ
  have hζ2_le1 : ζ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hζ_abs.le]
  have hP_def : motivatingSym ξ = (η + ζ ^ 2) ^ 2 + η ^ 4 := motivatingSym_apply ξ
  have hη4_le_P : η ^ 4 ≤ motivatingSym ξ := by rw [hP_def]; linarith [sq_nonneg (η + ζ ^ 2)]
  have hP_nn : 0 ≤ motivatingSym ξ := motivatingSym_nonneg ξ
  rw [introPsiR1_apply]
  suffices h100 : (179 / 1200) * ζ ^ 8 + (1 / 6) * η * ζ ^ 4 - (23 / 900) * η * ζ ^ 6 -
      (3 / 100) * η ^ 2 * ζ ^ 4 + (47 / 150) * η ^ 3 * ζ ^ 2 ≤ (7 / 9) * motivatingSym ξ by
    linarith
  by_cases hcase : |η + ζ ^ 2| ≤ (1 / 4) * ζ ^ 2
  · have hlow := abs_le.mp hcase
    have hζ2_le : ζ ^ 2 ≤ (4 / 3) * (-η) := by linarith
    have hη_nonpos : η ≤ 0 := by nlinarith [sq_nonneg ζ]
    have hζ4 : ζ ^ 4 ≤ (16 / 9) * η ^ 2 := by
      have := sq_le_sq' (by nlinarith [sq_nonneg ζ]) hζ2_le; nlinarith
    have hζ6 : ζ ^ 6 ≤ (64 / 27) * (-η) ^ 3 := by
      have := mul_le_mul hζ4 hζ2_le (sq_nonneg ζ) (by positivity); nlinarith
    have hζ8 : ζ ^ 8 ≤ (256 / 81) * η ^ 4 := by
      have := mul_le_mul hζ4 hζ4 (by positivity) (by positivity); nlinarith
    have ht2 : (1 / 6) * η * ζ ^ 4 ≤ 0 := by nlinarith [sq_nonneg (ζ ^ 2)]
    have ht3 : -(23 / 900) * η * ζ ^ 6 ≤ (23 / 900) * (64 / 27) * η ^ 4 := by
      have := mul_le_mul_of_nonneg_left hζ6 (neg_nonneg.mpr hη_nonpos); nlinarith
    have ht4 : -(3 / 100) * η ^ 2 * ζ ^ 4 ≤ 0 := by nlinarith [sq_nonneg η, sq_nonneg (ζ ^ 2)]
    have ht5 : (47 / 150) * η ^ 3 * ζ ^ 2 ≤ 0 := by
      have : η ^ 3 ≤ 0 := by nlinarith [sq_nonneg η]
      nlinarith [sq_nonneg ζ]
    have hη4_nn : 0 ≤ η ^ 4 := by positivity
    linarith
  · push Not at hcase
    have hsq_ge : ((1 / 4) * ζ ^ 2) ^ 2 ≤ (η + ζ ^ 2) ^ 2 := by
      have := sq_le_sq' (by nlinarith [sq_nonneg ζ, abs_nonneg (η + ζ ^ 2)]) hcase.le
      rwa [sq_abs] at this
    have hζ4_le_P : ζ ^ 4 ≤ 16 * motivatingSym ξ := by
      rw [hP_def]; nlinarith [pow_nonneg (sq_nonneg η) 2]
    have hη2ζ2_le_P : η ^ 2 * ζ ^ 2 ≤ 4 * motivatingSym ξ := by
      nlinarith [sq_nonneg (η ^ 2 - ζ ^ 2 / 4), hη4_le_P, hζ4_le_P]
    have ht1 : (179 / 1200) * ζ ^ 8 ≤ (179 / 1200) * (1 / 18) * (16 * motivatingSym ξ) := by
      have hζ2_sm : ζ ^ 2 ≤ 1 / 18 := by nlinarith [abs_le.mp hζ_abs.le]
      have hζ4_sm : ζ ^ 4 ≤ 1 / 18 := by nlinarith [sq_nonneg ζ]
      have hmul := mul_le_mul hζ4_sm hζ4_le_P (by positivity) (by norm_num)
      have heq : ζ ^ 4 * ζ ^ 4 = ζ ^ 8 := by ring
      linarith
    have ht2 : (1 / 6) * η * ζ ^ 4 ≤ (1 / 6) * (1 / 18) * (16 * motivatingSym ξ) := by
      have hη_ub : η ≤ 1 / 18 := (le_abs_self η).trans hη_abs.le
      have hmul := mul_le_mul_of_nonneg_right hη_ub (by positivity : 0 ≤ ζ ^ 4)
      have hmul2 := mul_le_mul_of_nonneg_left hζ4_le_P (by norm_num : (0 : ℝ) ≤ 1 / 18)
      linarith
    have ht3 : -(23 / 900) * η * ζ ^ 6 ≤ (23 / 900) * (1 / 18) * (16 * motivatingSym ξ) := by
      have hneg_ub : -η ≤ 1 / 18 := (neg_le_abs η).trans hη_abs.le
      have hζ6_le : ζ ^ 6 ≤ 16 * motivatingSym ξ := by
        have := mul_le_mul hζ2_le1 hζ4_le_P (by positivity) zero_le_one
        have : ζ ^ 6 = ζ ^ 2 * ζ ^ 4 := by ring
        linarith
      have hmul : -η * ζ ^ 6 ≤ (1 / 18) * (16 * motivatingSym ξ) :=
        (mul_le_mul_of_nonneg_right hneg_ub (by positivity)).trans
          (mul_le_mul_of_nonneg_left hζ6_le (by norm_num))
      linarith
    have ht4 : -(3 / 100) * η ^ 2 * ζ ^ 4 ≤ 0 := by nlinarith [sq_nonneg η, sq_nonneg (ζ ^ 2)]
    have ht5 : (47 / 150) * η ^ 3 * ζ ^ 2 ≤ (47 / 150) * (1 / 18) * (4 * motivatingSym ξ) := by
      have hη_ub : η ≤ 1 / 18 := (le_abs_self η).trans hη_abs.le
      have hmul : η * (η ^ 2 * ζ ^ 2) ≤ (1 / 18) * (4 * motivatingSym ξ) :=
        (mul_le_mul_of_nonneg_right hη_ub (by positivity)).trans
          (mul_le_mul_of_nonneg_left hη2ζ2_le_P (by norm_num))
      have heq : η ^ 3 * ζ ^ 2 = η * (η ^ 2 * ζ ^ 2) := by ring
      linarith
    linarith

/-- Lemma 5.7 (`lem:PsiNotAymptotic`): there exist `δ ∈ (0, 1)` and an open neighborhood
`𝒪 ⊆ 𝕋²` of `0` such that `R(ξ) ≤ ((1 - δ) / 100) P(ξ)` for all `ξ ∈ 𝒪`. -/
theorem lem57_psiNotAsymptotic :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ 𝒪 : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
        IsOpen 𝒪 ∧ (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∈ 𝒪 ∧
          𝒪 ⊆ torusBox 1 1 ∧
          ∀ ξ ∈ 𝒪, introPsiRem ξ ≤ ((1 - δ) / 100) * motivatingSym ξ := by
  have hP100_nn : ∀ ξ : E2, 0 ≤ motivatingSym ξ / 100 := fun ξ =>
    div_nonneg (motivatingSym_nonneg ξ) (by norm_num)
  obtain ⟨U, hU_open, hU_zero, hU_le⟩ :=
    (isLittleO_iff_forall_nhds hP100_nn).mp introPsiR2_isLittleO (1 / 9 : ℝ) (by norm_num)
  let 𝒪 : Set E2 := U ∩ Metric.ball (0 : E2) (1 / 18)
  refine ⟨1 / 9, ⟨by norm_num, by norm_num⟩, 𝒪,
    hU_open.inter Metric.isOpen_ball, ⟨hU_zero, Metric.mem_ball_self (by norm_num)⟩, ?_, ?_⟩
  · intro ξ hξ
    have hnorm : ‖ξ‖ < 1 / 18 := by simpa [Metric.mem_ball, dist_zero_right] using hξ.2
    rw [mem_torusBox_iff]
    have hpi : (1 / 18 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      have h := abs_lt.mp (lt_of_le_of_lt (abs_fst_le_norm ξ) (hnorm.trans hpi))
      exact ⟨h.1, h.2.le⟩
    · fin_cases i
      have h := abs_lt.mp (lt_of_le_of_lt (abs_snd_le_norm ξ) (hnorm.trans hpi))
      exact ⟨h.1, h.2.le⟩
  · intro ξ hξ
    have hnorm : ‖ξ‖ < 1 / 18 := by simpa [Metric.mem_ball, dist_zero_right] using hξ.2
    have hR1 : introPsiR1 ξ ≤ (7 / 900) * motivatingSym ξ := introPsiR1_upper_bound_ball ξ hnorm
    have hR2 : introPsiR2 ξ ≤ (1 / 900) * motivatingSym ξ := by
      have h := hU_le ξ hξ.1
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      linarith [le_abs_self (introPsiR2 ξ)]
    have hsplit : introPsiRem ξ = introPsiR1 ξ + introPsiR2 ξ := by
      rw [introPsiR2_apply]; ring
    linarith

private lemma setIntegral_shearMap_preimage_real
    {Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hQ : Continuous Q)
    (S : Set E2) (f : E2 → ℝ) :
    ∫ ξ in shearMap Q ⁻¹' S, f (shearMap Q ξ) = ∫ ξ in S, f ξ := by
  have hfun : ((shearHomeomorph hQ).toMeasurableEquiv : E2 → E2) = shearMap Q :=
    funext (shearHomeomorph_apply hQ)
  have hmp : MeasurePreserving (shearHomeomorph hQ).toMeasurableEquiv
      (volume : Measure E2) volume := by
    rw [Measure.volume_eq_prod, hfun]
    exact shearMap_measurePreserving hQ volume volume
  have heq := hmp.setIntegral_preimage_emb
    (shearHomeomorph hQ).toMeasurableEquiv.measurableEmbedding f S
  rwa [hfun] at heq

private lemma measurableSet_image_oneParamGroup (G : E2 →L[ℝ] E2) {t : ℝ} (ht : 0 < t)
    {S : Set E2} (hS : MeasurableSet S) : MeasurableSet ((oneParamGroup G t) '' S) := by
  have hdet_ne : LinearMap.det (oneParamGroup G t).toLinearMap ≠ 0 :=
    (oneParamGroup_det_pos G ht).ne'
  let e : E2 ≃L[ℝ] E2 :=
    ((oneParamGroup G t).toLinearMap.equivOfDetNeZero hdet_ne).toContinuousLinearEquiv
  have heq : (oneParamGroup G t) '' S = e '' S := rfl
  rw [heq]
  exact e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hS

private lemma oneParamGroup_inv_mul_apply (G : E2 →L[ℝ] E2) {t : ℝ} (ht : 0 < t) (y : E2) :
    oneParamGroup G t⁻¹ (oneParamGroup G t y) = y := by
  have := congr_arg (fun L : E2 →L[ℝ] E2 => L y) (oneParamGroup_mul G (inv_pos.mpr ht) ht)
  simpa [inv_mul_cancel₀ ht.ne', oneParamGroup_one] using this.symm

private lemma setIntegral_image_oneParamGroup_real
    (G : E2 →L[ℝ] E2) {t : ℝ} (ht : 0 < t) {S : Set E2} (hS : MeasurableSet S) (f : E2 → ℝ) :
    ∫ ξ in (oneParamGroup G t) '' S, f ξ =
      t ^ (LinearMap.trace ℝ E2 G.toLinearMap) * ∫ η in S, f (oneParamGroup G t η) := by
  have hbij := oneParamGroup_bijective G ht
  have hmeas_img : MeasurableSet ((oneParamGroup G t) '' S) :=
    measurableSet_image_oneParamGroup G ht hS
  have hind : (fun η => ((oneParamGroup G t) '' S).indicator f (oneParamGroup G t η)) =
      S.indicator (fun η => f (oneParamGroup G t η)) := by
    funext η
    by_cases hη : η ∈ S
    · have hmem : oneParamGroup G t η ∈ (oneParamGroup G t) '' S := ⟨η, hη, rfl⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hη]
    · have hnot : oneParamGroup G t η ∉ (oneParamGroup G t) '' S := by
        rintro ⟨η', hη', heq⟩; exact hη (hbij.1 heq ▸ hη')
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hη]
  have : (volume : Measure E2).IsAddHaarMeasure := volume_isAddHaarMeasure_prod
  have hint := integral_comp_oneParamGroup (μ := (volume : Measure E2)) G ht
    (((oneParamGroup G t) '' S).indicator f)
  rw [hind, integral_indicator hS, integral_indicator hmeas_img, smul_eq_mul] at hint
  have hpow : t ^ (LinearMap.trace ℝ E2 G.toLinearMap) *
      t ^ (-(LinearMap.trace ℝ E2 G.toLinearMap)) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  calc ∫ ξ in (oneParamGroup G t) '' S, f ξ
      = (t ^ (LinearMap.trace ℝ E2 G.toLinearMap) *
          t ^ (-(LinearMap.trace ℝ E2 G.toLinearMap))) *
          ∫ ξ in (oneParamGroup G t) '' S, f ξ := by rw [hpow, one_mul]
    _ = t ^ (LinearMap.trace ℝ E2 G.toLinearMap) *
          (t ^ (-(LinearMap.trace ℝ E2 G.toLinearMap)) *
            ∫ ξ in (oneParamGroup G t) '' S, f ξ) := mul_assoc _ _ _
    _ = t ^ (LinearMap.trace ℝ E2 G.toLinearMap) *
          ∫ η in S, f (oneParamGroup G t η) := by rw [← hint]

private lemma integrable_exp_neg_mul_eta2_zeta4 {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : E2 => Real.exp (-a * ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 4))) := by
  have h1d : Integrable (fun v : EuclideanSpace ℝ (Fin 1) => Real.exp (-a * (v 0) ^ 2)) := by
    let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding (g := fun x : ℝ =>
      Real.exp (-a * x ^ 2))).mpr (integrable_exp_neg_mul_sq ha)
    exact hcomp.congr (Eventually.of_forall fun v => by simp [e, neg_mul])
  have hprod : Integrable (fun ξ : E2 =>
      Real.exp a * (Real.exp (-a * (ξ.1 0) ^ 2) * Real.exp (-a * (ξ.2 0) ^ 2))) := by
    rw [Measure.volume_eq_prod]
    exact (h1d.mul_prod h1d).const_mul (Real.exp a)
  have h1c : Continuous (fun ξ : E2 => ξ.1 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
  have h2c : Continuous (fun ξ : E2 => ξ.2 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
  refine hprod.mono' (by fun_prop : Continuous fun ξ : E2 =>
      Real.exp (-a * ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 4))).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : (ξ.2 0) ^ 2 - 1 ≤ (ξ.2 0) ^ 4 := by nlinarith [sq_nonneg ((ξ.2 0) ^ 2 - 1)]
  nlinarith

private lemma ae_snd_coord_ne_zero : ∀ᵐ ξ : E2, ξ.2 0 ≠ 0 := by
  rw [ae_iff]
  have hset : {ξ : E2 | ¬ ξ.2 0 ≠ 0} = Set.univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, not_not, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff,
      true_and]
    exact ⟨fun h => by ext i; fin_cases i; exact h, fun h => by rw [h]; rfl⟩
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]

private lemma tendsto_rpow_mul_pow_zero (μ : ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ μ * ρ ^ n) atTop (𝓝 0) := by
  have hpos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have hlim :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero μ (-Real.log ρ) hpos).comp
      tendsto_natCast_atTop_atTop
  refine hlim.congr fun n => ?_
  dsimp only [Function.comp_apply]
  congr 1
  rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ0]

/-- Proposition 5.8 (`prop:PsiNotAsymptitic`):
`lim_{n → ∞} n^{5/8} ‖ψ^{(n)}‖_∞ = 0`. -/
theorem prop58_psiNotAsymptotic :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (5 / 8 : ℝ) * latSupNorm (convPower introPsi n))
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, 𝒪, h𝒪_open, h𝒪_zero, h𝒪_sub, h𝒪_bd⟩ := lem57_psiNotAsymptotic
  set γ : ℝ := δ / 100
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith [hδ.1]
  have hmax_torus : ∀ ξ ∈ shiftedTorus (0 : E2), ‖fourierTransform introPsi ξ‖ ≤ 1 :=
    fun ξ _ => introPsi_fourierTransform_norm_le_one ξ
  have huniq_torus : ∀ ξ ∈ shiftedTorus (0 : E2), ‖fourierTransform introPsi ξ‖ = 1 → ξ = 0 := by
    rw [shiftedTorus_zero]; exact introPsi_fourierTransform_unique_max
  obtain ⟨ρ, hρ0, hρ1, hρ_bd⟩ :=
    exists_bound_lt_one_on_shiftedTorus_diff hmax_torus huniq_torus h𝒪_open h𝒪_zero
  rw [shiftedTorus_zero] at hρ_bd
  let G : E2 →L[ℝ] E2 := motE1.prodMap motF2
  let T : E2 → E2 := shearMap motQ
  have hQ_cont : Continuous motQ := continuous_canonicalNMH id (fun _ => 2)
  have hT_cont : Continuous T := by
    have heq : (shearHomeomorph hQ_cont : E2 → E2) = T := funext (shearHomeomorph_apply hQ_cont)
    exact heq ▸ (shearHomeomorph hQ_cont).continuous
  let 𝒰 : Set E2 := T ⁻¹' 𝒪
  have h𝒰_open : IsOpen 𝒰 := h𝒪_open.preimage hT_cont
  have htr : LinearMap.trace ℝ E2 G.toLinearMap = (5 / 8 : ℝ) := by
    change LinearMap.trace ℝ E2 (motE1.toLinearMap.prodMap motF2.toLinearMap) = (5 / 8 : ℝ)
    rw [LinearMap.trace_prodMap', motE1, motF2, trace_diagCLM, trace_diagCLM,
      Fin.sum_univ_one, Fin.sum_univ_one]
    norm_num
  have hpsi_exp_bd : ∀ ξ ∈ 𝒪,
      psiHatReal (ξ.1 0) (ξ.2 0) ≤ Real.exp (-γ * motivatingSym ξ) := fun ξ hξ => by
    have hlog_le : Real.log (psiHatReal (ξ.1 0) (ξ.2 0)) ≤ -γ * motivatingSym ξ := by
      have h := h𝒪_bd ξ hξ; rw [introPsiRem_apply] at h; dsimp only [γ]; linarith
    calc psiHatReal (ξ.1 0) (ξ.2 0)
        = Real.exp (Real.log (psiHatReal (ξ.1 0) (ξ.2 0))) :=
          (Real.exp_log (psiHatReal_pos _ _)).symm
      _ ≤ Real.exp (-γ * motivatingSym ξ) := Real.exp_le_exp.mpr hlog_le
  have hsup_bd : ∀ n : ℕ, 1 ≤ n →
      latSupNorm (convPower introPsi n) ≤
        ρ ^ n + ∫ ξ in 𝒪, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n := by
    intro n _
    refine latSupNorm_le (convPower introPsi n) fun x => ?_
    rw [convPower_fourier_inversion introPsi n x]
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hcd_le1 : ((2 * Real.pi) ^ (1 + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.two_le_pi]))
    have hnorm_cd : ‖((2 * (Real.pi : ℂ)) ^ (1 + 1))⁻¹‖ = ((2 * Real.pi) ^ (1 + 1))⁻¹ := by
      rw [norm_inv, norm_pow,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
    have hpsi_cont : Continuous (fun ξ : E2 => (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n) := by
      have h1 : Continuous (fun ξ : E2 => ξ.1 0) :=
        (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
      have h2 : Continuous (fun ξ : E2 => ξ.2 0) :=
        (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
      simp_rw [psiHatReal_apply]; fun_prop
    have hfin_torus : volume (torusBox 1 1) < ⊤ := by
      rw [volume_torusBox]; exact ENNReal.ofReal_lt_top
    have hpsi_int : IntegrableOn (fun ξ : E2 => (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n) (torusBox 1 1) :=
      (integrableOn_const (C := (1 : ℝ)) hfin_torus.ne).mono' hpsi_cont.aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (pow_nonneg (psiHatReal_pos _ _).le n)]
          exact pow_le_one₀ (psiHatReal_pos _ _).le (psiHatReal_le_one _ _))
    have hnorm_int : ‖∫ ξ in torusBox 1 1, (fourierTransform introPsi ξ) ^ n *
          Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ))‖ ≤
        ∫ ξ in torusBox 1 1, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine setIntegral_congr_fun (measurableSet_torusBox 1 1) fun ξ _ => ?_
      rw [norm_mul, norm_pow, fourierTransform_introPsi, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (psiHatReal_pos _ _), Complex.norm_exp]
      have hre : (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [hre, Real.exp_zero, mul_one]
    have hsplit : ∫ ξ in torusBox 1 1, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n =
        (∫ ξ in torusBox 1 1 \ 𝒪, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n) +
        ∫ ξ in 𝒪, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n := by
      conv_lhs => rw [← Set.sdiff_union_of_subset h𝒪_sub]
      exact setIntegral_union Set.disjoint_sdiff_left h𝒪_open.measurableSet
        (hpsi_int.mono_set Set.sdiff_subset) (hpsi_int.mono_set h𝒪_sub)
    have hfin_diff : volume (torusBox 1 1 \ 𝒪) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) hfin_torus
    have hvol_le : (volume (torusBox 1 1 \ 𝒪)).toReal ≤ (2 * Real.pi) ^ (1 + 1) := by
      rw [← volume_real_torusBox 1 1]
      exact ENNReal.toReal_mono (by rw [volume_torusBox]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.sdiff_subset)
    have hout : ∫ ξ in torusBox 1 1 \ 𝒪, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n ≤
        (2 * Real.pi) ^ (1 + 1) * ρ ^ n := by
      calc ∫ ξ in torusBox 1 1 \ 𝒪, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n
          ≤ ∫ _ in torusBox 1 1 \ 𝒪, ρ ^ n := by
            refine setIntegral_mono_on (hpsi_int.mono_set Set.sdiff_subset)
              (integrableOn_const hfin_diff.ne)
              ((measurableSet_torusBox 1 1).diff h𝒪_open.measurableSet) fun ξ hξ => ?_
            have hle := hρ_bd ξ hξ
            rw [fourierTransform_introPsi, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (psiHatReal_pos _ _)] at hle
            exact pow_le_pow_left₀ (psiHatReal_pos _ _).le hle n
        _ = (volume (torusBox 1 1 \ 𝒪)).toReal * ρ ^ n := by
            rw [setIntegral_const, smul_eq_mul]; rfl
        _ ≤ (2 * Real.pi) ^ (1 + 1) * ρ ^ n :=
            mul_le_mul_of_nonneg_right hvol_le (pow_nonneg hρ0.le n)
    have hin_nn : 0 ≤ ∫ ξ in 𝒪, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n :=
      setIntegral_nonneg h𝒪_open.measurableSet fun ξ _ => pow_nonneg (psiHatReal_pos _ _).le n
    rw [norm_mul, hnorm_cd]
    calc ((2 * Real.pi) ^ (1 + 1))⁻¹ *
          ‖∫ ξ in torusBox 1 1, (fourierTransform introPsi ξ) ^ n *
            Complex.exp (-Complex.I * (prodInner (latToEuclid x) ξ : ℂ))‖
        ≤ ((2 * Real.pi) ^ (1 + 1))⁻¹ *
            ((2 * Real.pi) ^ (1 + 1) * ρ ^ n + ∫ ξ in 𝒪, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n) := by
          refine mul_le_mul_of_nonneg_left (hnorm_int.trans ?_) (by positivity)
          rw [hsplit]; linarith
      _ = ρ ^ n + ((2 * Real.pi) ^ (1 + 1))⁻¹ * ∫ ξ in 𝒪, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_pos hpi_pos _).ne', one_mul]
      _ ≤ ρ ^ n + ∫ ξ in 𝒪, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n := by
          linarith [mul_le_of_le_one_left hin_nn hcd_le1]
  let F : ℕ → E2 → ℝ := fun n ξ =>
    if n = 0 then 0 else
      ((oneParamGroup G (n : ℝ)) '' 𝒰).indicator
        (fun ξ => (psiHatReal ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).1 0)
          ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).2 0)) ^ n) ξ
  have hF_int_eq : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (5 / 8 : ℝ) * ∫ ξ in 𝒪, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n = ∫ ξ, F n ξ := by
    intro n hn
    have hn_ne : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
    let S : Set E2 := (oneParamGroup G (n : ℝ)) '' 𝒰
    have hS_meas : MeasurableSet S :=
      measurableSet_image_oneParamGroup G hn_pos h𝒰_open.measurableSet
    have himg : (oneParamGroup G (n : ℝ)⁻¹) '' S = 𝒰 := by
      ext ξ
      simp only [S, Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [oneParamGroup_inv_mul_apply G hn_pos y],
        fun hξ => ⟨oneParamGroup G (n : ℝ) ξ, ⟨ξ, hξ, rfl⟩,
          oneParamGroup_inv_mul_apply G hn_pos ξ⟩⟩
    have hshear := setIntegral_shearMap_preimage_real hQ_cont 𝒪
      (fun ξ => (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n)
    have hscale := setIntegral_image_oneParamGroup_real G ht_pos hS_meas
      (fun ξ => (psiHatReal ((T ξ).1 0) ((T ξ).2 0)) ^ n)
    rw [himg, htr] at hscale
    have hpow_cancel : (n : ℝ) ^ (5 / 8 : ℝ) * ((n : ℝ)⁻¹) ^ (5 / 8 : ℝ) = 1 := by
      rw [Real.inv_rpow hn_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne']
    have hF_eq : F n = S.indicator (fun ξ =>
        (psiHatReal ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).1 0)
          ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).2 0)) ^ n) := by
      funext ξ; simp only [F, hn_ne, ↓reduceIte, S]
    rw [hF_eq, integral_indicator hS_meas, ← hshear, hscale, ← mul_assoc, hpow_cancel, one_mul]
  obtain ⟨C, _, M, _, hC_pos, _, hM_pos, _, hlarge⟩ := motivatingP_p2p1Estimates.2
  let bound : E2 → ℝ := fun ξ =>
    Real.exp (γ * M) * Real.exp (-(γ * C) * ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 4))
  have hbound_int : Integrable bound :=
    (integrable_exp_neg_mul_eta2_zeta4 (mul_pos hγ_pos hC_pos)).const_mul (Real.exp (γ * M))
  have hP_scale : ∀ (t : ℝ), 0 < t → ∀ ξ : E2,
      t⁻¹ * motivatingSym (T (oneParamGroup G t ξ)) =
        (ξ.1 0) ^ 2 + (t ^ (1 / 4 : ℝ) * (ξ.1 0) - (ξ.2 0) ^ 2) ^ 4 := by
    intro t ht ξ
    set η : ℝ := ξ.1 0
    set ζ : ℝ := ξ.2 0
    have ht12 : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    have ht14 : (t ^ (1 / 4 : ℝ)) ^ 4 = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    have ht18_2 : (t ^ (1 / 8 : ℝ)) ^ 2 = t ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
    have ht12_split : t ^ (1 / 2 : ℝ) = t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    dsimp only [T, G, motQ]
    rw [motivatingSym_apply, oneParamGroup_prodMap, shearMap_apply, PiLp.sub_apply,
      canonicalNMH_apply, id_eq]
    change t⁻¹ * (((oneParamGroup (diagCLM (![(1 / 2 : ℝ)])) t ξ.1 0 -
        (oneParamGroup (diagCLM (![(1 / 8 : ℝ)])) t ξ.2 0) ^ 2 +
        (oneParamGroup (diagCLM (![(1 / 8 : ℝ)])) t ξ.2 0) ^ 2) ^ 2 +
      (oneParamGroup (diagCLM (![(1 / 2 : ℝ)])) t ξ.1 0 -
        (oneParamGroup (diagCLM (![(1 / 8 : ℝ)])) t ξ.2 0) ^ 2) ^ 4)) = _
    rw [oneParamGroup_diagCLM _ ht ξ.1 0, oneParamGroup_diagCLM _ ht ξ.2 0]
    simp only [Matrix.cons_val_zero]
    rw [sub_add_cancel, mul_pow, ht12]
    have hfactor : t ^ (1 / 2 : ℝ) * η - (t ^ (1 / 8 : ℝ) * ζ) ^ 2 =
        t ^ (1 / 4 : ℝ) * (t ^ (1 / 4 : ℝ) * η - ζ ^ 2) := by
      rw [mul_pow, ht18_2, ht12_split]; ring
    rw [hfactor, mul_pow, ht14, ← mul_add, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  have hDCT : Tendsto (fun n : ℕ => ∫ ξ, F n ξ) atTop (𝓝 (∫ _ : E2, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      by_cases hn : n = 0
      · simp only [F, hn, ↓reduceIte]; exact aestronglyMeasurable_const
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hcont : Continuous (fun ξ : E2 =>
            (psiHatReal ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).1 0)
              ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).2 0)) ^ n) := by
          have hcomp := hT_cont.comp (oneParamGroup G (n : ℝ)⁻¹).continuous
          have h1 : Continuous (fun ξ : E2 => (T (oneParamGroup G (n : ℝ)⁻¹ ξ)).1 0) :=
            (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_fst.comp hcomp)
          have h2 : Continuous (fun ξ : E2 => (T (oneParamGroup G (n : ℝ)⁻¹ ξ)).2 0) :=
            (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_snd.comp hcomp)
          simp_rw [psiHatReal_apply]; fun_prop
        have hFeq : F n = ((oneParamGroup G (n : ℝ)) '' 𝒰).indicator (fun ξ =>
            (psiHatReal ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).1 0)
              ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).2 0)) ^ n) := by
          funext ξ; simp only [F, hn, ↓reduceIte]
        rw [hFeq]
        exact hcont.aestronglyMeasurable.indicator
          (measurableSet_image_oneParamGroup G hn_pos h𝒰_open.measurableSet)
    · intro n
      refine Eventually.of_forall fun ξ => ?_
      by_cases hn : n = 0
      · simp only [F, hn, ↓reduceIte, norm_zero]; dsimp only [bound]; positivity
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have ht_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
        have ht_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn1)
        simp only [F, hn, ↓reduceIte]
        by_cases hmem : ξ ∈ (oneParamGroup G (n : ℝ)) '' 𝒰
        · rw [Set.indicator_of_mem hmem,
            Real.norm_of_nonneg (pow_nonneg (psiHatReal_pos _ _).le n)]
          have hTmem : T (oneParamGroup G (n : ℝ)⁻¹ ξ) ∈ 𝒪 := by
            rcases hmem with ⟨y, hy, rfl⟩
            rwa [oneParamGroup_inv_mul_apply G hn_pos y]
          have h1 := pow_le_pow_left₀ (psiHatReal_pos _ _).le (hpsi_exp_bd _ hTmem) n
          rw [← Real.exp_nat_mul] at h1
          have h2 : (n : ℝ) * motivatingSym (T (oneParamGroup G (n : ℝ)⁻¹ ξ)) ≥
              C * ((ξ.1 0) ^ 2 + (ξ.2 0) ^ 4) - M := by
            have hs := hP_scale (n : ℝ)⁻¹ ht_pos ξ
            rw [inv_inv] at hs; rw [hs]
            exact (hlarge (ξ.1 0) (ξ.2 0) (n : ℝ)⁻¹ ⟨ht_pos, ht_le1⟩).1
          refine h1.trans ?_
          dsimp only [bound]; rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        · rw [Set.indicator_of_notMem hmem, norm_zero]; dsimp only [bound]; positivity
    · filter_upwards [ae_snd_coord_ne_zero] with ξ hζ
      have hG_c : IsContracting G :=
        isContracting_prodMap (isContracting_diagCLM fun i => by fin_cases i; norm_num)
          (isContracting_diagCLM fun i => by fin_cases i; norm_num)
      have ht_tendsto : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
          eventually_atTop.mpr ⟨1, fun n hn => inv_pos.mpr (Nat.cast_pos.mpr hn)⟩⟩
      have hT0 : T 0 = 0 := by
        dsimp only [T]; rw [Prod.zero_eq_mk, shearMap_apply]
        have hQ0 : motQ 0 = 0 := by ext i; fin_cases i; simp [motQ, canonicalNMH_apply]
        rw [hQ0, sub_zero]
      have hp_zero : Tendsto (fun n : ℕ => T (oneParamGroup G (n : ℝ)⁻¹ ξ)) atTop (𝓝 0) := by
        have h2 := (hT_cont.tendsto 0).comp ((hG_c.tendsto_apply ξ).comp ht_tendsto)
        rwa [hT0] at h2
      have hR2_le : ∀ᶠ n : ℕ in atTop,
          introPsiR2 (T (oneParamGroup G (n : ℝ)⁻¹ ξ)) ≤
            motivatingSym (T (oneParamGroup G (n : ℝ)⁻¹ ξ)) / 100 := by
        have hP100_nn : ∀ p : E2, 0 ≤ motivatingSym p / 100 := fun p =>
          div_nonneg (motivatingSym_nonneg p) (by norm_num)
        obtain ⟨V, hV_open, hV_zero, hV_le⟩ :=
          (isLittleO_iff_forall_nhds hP100_nn).mp introPsiR2_isLittleO 1 zero_lt_one
        filter_upwards [hp_zero.eventually (hV_open.mem_nhds hV_zero)] with n hn
        have h := hV_le _ hn
        rw [Complex.norm_real, Real.norm_eq_abs, one_mul] at h
        exact (le_abs_self _).trans h
      have hR1_bot : Tendsto (fun n : ℕ =>
          (n : ℝ) * introPsiR1 (T (oneParamGroup G (n : ℝ)⁻¹ ξ))) atTop atBot := by
        refine ((introPsiR1_tilde_tendsto_atBot hζ).comp ht_tendsto).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n _
        simp only [Function.comp_apply, inv_inv]; rfl
      have hlog_bot : Tendsto (fun n : ℕ =>
          (n : ℝ) * Real.log (psiHatReal ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).1 0)
            ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).2 0))) atTop atBot := by
        refine tendsto_atBot_mono' atTop ?_ hR1_bot
        filter_upwards [hR2_le, eventually_ge_atTop 1] with n hR2 _
        have hident : Real.log (psiHatReal ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).1 0)
              ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).2 0)) =
            -(motivatingSym (T (oneParamGroup G (n : ℝ)⁻¹ ξ)) / 100) +
              introPsiR1 (T (oneParamGroup G (n : ℝ)⁻¹ ξ)) +
              introPsiR2 (T (oneParamGroup G (n : ℝ)⁻¹ ξ)) := by
          rw [introPsiR2_apply, introPsiRem_apply]; ring
        rw [hident]
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hexp_zero : Tendsto (fun n : ℕ =>
          (psiHatReal ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).1 0)
            ((T (oneParamGroup G (n : ℝ)⁻¹ ξ)).2 0)) ^ n) atTop (𝓝 0) := by
        refine (Real.tendsto_exp_atBot.comp hlog_bot).congr fun n => ?_
        dsimp only [Function.comp_apply]
        rw [Real.exp_nat_mul, Real.exp_log (psiHatReal_pos _ _)]
      refine squeeze_zero' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
        hexp_zero
      · by_cases hn : n = 0
        · simp [F, hn]
        · simp only [F, hn, ↓reduceIte]
          exact Set.indicator_nonneg (fun _ _ => pow_nonneg (psiHatReal_pos _ _).le n) _
      · by_cases hn : n = 0
        · simp only [F, hn, ↓reduceIte, pow_zero]; exact zero_le_one
        · simp only [F, hn, ↓reduceIte]
          by_cases hmem : ξ ∈ (oneParamGroup G (n : ℝ)) '' 𝒰
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem]; exact pow_nonneg (psiHatReal_pos _ _).le n
  rw [integral_zero] at hDCT
  have hsum_zero : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (5 / 8 : ℝ) * ρ ^ n + ∫ ξ, F n ξ) atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_rpow_mul_pow_zero (5 / 8 : ℝ) hρ0 hρ1).add hDCT
  refine squeeze_zero' ?_ ?_ hsum_zero
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).le (latSupNorm_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc (n : ℝ) ^ (5 / 8 : ℝ) * latSupNorm (convPower introPsi n)
        ≤ (n : ℝ) ^ (5 / 8 : ℝ) * (ρ ^ n + ∫ ξ in 𝒪, (psiHatReal (ξ.1 0) (ξ.2 0)) ^ n) :=
          mul_le_mul_of_nonneg_left (hsup_bd n hn) (Real.rpow_pos_of_pos hn_pos _).le
      _ = (n : ℝ) ^ (5 / 8 : ℝ) * ρ ^ n + ∫ ξ, F n ξ := by
          rw [mul_add, hF_int_eq n hn]

end Lemma57AndProp58

end

end Papers.arxiv_2206_05865
