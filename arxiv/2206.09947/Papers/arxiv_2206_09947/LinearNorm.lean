module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "Norms of
   polynomials of the Volterra operator", arXiv:2206.09947, https://arxiv.org/abs/2206.09947,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126626. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.VolterraL2
public import Papers.arxiv_2206_09947.LinearRadius

import PaperLib.Analysis.ODE.HarmonicOscillator
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear Polynomials of the Classical Volterra Operator

Formalization of , conjugation symmetry, ,
`\eqref{E:Halmos}` recovery, and  in Section 2 of
Thomas Ransford and Nathan Walsh, *Norms of polynomials of the Volterra operator*
(`arXiv:2206.09947v2`, `manuscript2.tex`), on the canonical complex
$L^2([0, 1], dx; \mathbb{C})$ Volterra operator `MeasureTheory.volterraL2CLM ℂ`.

Halmos's operator norm identity $\|V\| = 2 / \pi$ (`\eqref{E:Halmos}`) and time-reversal adjoint
duality $U V U^{-1} = V^*$ are established in `MeasureTheory.norm_volterraL2CLM` and
`MeasureTheory.unitIccRevLIE_conj_volterraL2CLM`, re-exported inside `Papers.arxiv_2206_09947`,
and $\|V\| = 2 / \pi$ is also recovered at $\beta = 0$ from  in
`Papers.arxiv_2206_09947.norm_volterraL2CLM_complex_of_imagnorm`.

## Main declarations

- `Papers.arxiv_2206_09947.norm_volterraL2CLM_eq_two_div_pi`,
  `Papers.arxiv_2206_09947.unitIccRevLIE_conj_volterraL2CLM_eq`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_smul_one`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_smul_one_eq_of_spec`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_star_smul_one`.
- `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_I_mul_smul_one`,
  `Papers.arxiv_2206_09947.norm_volterraL2CLM_complex_of_imagnorm`,
  `Papers.arxiv_2206_09947.one_lt_norm_one_add_smul_volterraL2CLM`.

## Source correspondence

- `manuscript2.tex`, Section 2:
  - `\eqref{E:Halmos}`: `Papers.arxiv_2206_09947.norm_volterraL2CLM_eq_two_div_pi` and
    `Papers.arxiv_2206_09947.norm_volterraL2CLM_complex_of_imagnorm`.
  -  & lines 176–179:
    `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_smul_one`,
    `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_smul_one_eq_of_spec`,
    `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_star_smul_one`,
    `Papers.arxiv_2206_09947.unitIccRevLIE_conj_volterraL2CLM_eq`.
  - : `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_I_mul_smul_one`.
  - : `Papers.arxiv_2206_09947.one_lt_norm_one_add_smul_volterraL2CLM`.

## Formalization notes

None.
-/

public section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2206_09947

open MeasureTheory

section LinearNormTheorem

/-- Halmos's operator norm identity $\|V\| = 2 / \pi$ on $L^2([0, 1]; \mathbb{K})$. -/
theorem norm_volterraL2CLM_eq_two_div_pi (𝕜 : Type*) [RCLike 𝕜] :
    ‖volterraL2CLM 𝕜‖ = 2 / Real.pi :=
  MeasureTheory.norm_volterraL2CLM 𝕜

/-- Time-reversal unitary conjugation identity $U V U^{-1} = V^*$ on $L^2([0, 1]; \mathbb{K})$. -/
theorem unitIccRevLIE_conj_volterraL2CLM_eq (𝕜 : Type*) [RCLike 𝕜] :
    (unitIccRevLIE 𝕜).toContinuousLinearEquiv.toContinuousLinearMap ∘L volterraL2CLM 𝕜 ∘L
      (unitIccRevLIE 𝕜).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      (volterraL2CLM 𝕜).adjoint :=
  MeasureTheory.unitIccRevLIE_conj_volterraL2CLM 𝕜

private lemma ae_restrict_uIoc_of_ae_unitIcc {α : Type*} {f g : ℝ → α}
    (h : f =ᵐ[unitIccMeasure] g) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → f t = g t :=
  (ae_restrict_iff' measurableSet_uIoc).1 (ae_restrict_of_ae_restrict_of_subset
    (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb)) h)

private lemma integrableOn_unitIcc_of_lp {𝕜 : Type*} [RCLike 𝕜] (u : Lp 𝕜 2 unitIccMeasure) :
    IntegrableOn (u : ℝ → 𝕜) (Set.Icc 0 1) volume :=
  (Lp.memLp u).integrable one_le_two

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  simpa only [mul_comm _ (Complex.exp _)] using hlin.cexp

private lemma hasDerivAt_ofReal_sin_mul (φ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sin (φ * t) : ℂ)) ((φ * Real.cos (φ * x) : ℝ) : ℂ) x := by
  have hr : HasDerivAt (fun t : ℝ ↦ Real.sin (φ * t)) (Real.cos (φ * x) * φ) x := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_sin (φ * x)).comp x ((hasDerivAt_id x).const_mul φ)
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr).congr_deriv
    (by rw [Complex.ofRealCLM_apply, mul_comm])

private lemma hasDerivAt_ofReal_cos_mul (φ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cos (φ * t) : ℂ)) ((-φ * Real.sin (φ * x) : ℝ) : ℂ) x := by
  have hr : HasDerivAt (fun t : ℝ ↦ Real.cos (φ * t)) (-Real.sin (φ * x) * φ) x := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_cos (φ * x)).comp x ((hasDerivAt_id x).const_mul φ)
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr).congr_deriv
    (by rw [Complex.ofRealCLM_apply]; congr 1; ring)

private lemma isCompactOperator_volterraShiftCombo (μ : ℂ) :
    let V := volterraL2CLM ℂ
    IsCompactOperator (V.adjoint ∘L V + μ • V.adjoint + star μ • V) := by
  intro V
  have hV : IsCompactOperator V := isCompactOperator_volterraL2CLM ℂ
  have hVadj : IsCompactOperator V.adjoint := by
    rw [← unitIccRevLIE_conj_volterraL2CLM ℂ]; exact (hV.comp_clm _).clm_comp _
  exact ((hV.clm_comp V.adjoint).add (hVadj.smul μ)).add (hV.smul (star μ))

private lemma volterraShiftSelfAdjoint_eq (μ : ℂ) :
    let V := volterraL2CLM ℂ
    let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
    (V + μ • Iop).adjoint ∘L (V + μ • Iop) =
      (V.adjoint ∘L V + μ • V.adjoint + star μ • V) +
        ((μ.re ^ 2 + μ.im ^ 2 : ℝ) : ℂ) • Iop := by
  intro V Iop
  have hadj_smul : (μ • Iop).adjoint = star μ • Iop := by
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_one, Complex.star_def]
  have hmul : star μ * μ = ((μ.re ^ 2 + μ.im ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.re_add_im μ]; apply Complex.ext <;> simp [sq]; ring
  dsimp only [Iop] at hadj_smul ⊢
  rw [ContinuousLinearMap.one_def] at hadj_smul ⊢
  rw [map_add, hadj_smul, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp,
    smul_smul, hmul]
  abel

private lemma linearVolterra_eigenvector_exists (μ : ℂ) :
    let V := volterraL2CLM ℂ
    let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
    let A := (V + μ • Iop).adjoint ∘L (V + μ • Iop)
    let ρ := volterraLinearRadius μ
    ∃ u₀ : Lp ℂ 2 unitIccMeasure, u₀ ≠ 0 ∧
      A u₀ = ((μ.re ^ 2 + 1 / ρ ^ 2 : ℝ) : ℂ) • u₀ := by
  intro V Iop A ρ
  let α : ℝ := μ.re
  let β : ℝ := μ.im
  have hρ0 : 0 < ρ := volterraLinearRadius_pos μ
  have hβρ : β ^ 2 * ρ ^ 2 < 1 := volterraLinearRadius_sq_mul_im_sq_lt_one μ
  have hφ_mem : ρ / (1 - β ^ 2 * ρ ^ 2) ∈ Set.Ioo 0 Real.pi :=
    volterraLinearRadius_angle_mem_Ioo μ
  let φ : ℝ := ρ / (1 - β ^ 2 * ρ ^ 2)
  let δ : ℝ := 1 / ρ ^ 2 - β ^ 2
  have hδ0 : 0 < δ := by
    rw [show δ = (1 - β ^ 2 * ρ ^ 2) / ρ ^ 2 by dsimp only [δ]; field_simp [hρ0.ne']]
    exact div_pos (sub_pos.2 hβρ) (sq_pos_of_pos hρ0)
  have hden' : 1 - ρ ^ 2 * β ^ 2 ≠ 0 := by linarith [hβρ]
  have hδφ : δ * φ = 1 / ρ := by
    dsimp only [δ, φ]; field_simp [hρ0.ne', (sub_pos.2 hβρ).ne', hden']
  let r : ℝ := β / δ
  have hδr : δ * r = β := by dsimp only [r]; field_simp [hδ0.ne']
  have hδφr : δ * φ ^ 2 - δ * r ^ 2 = 1 := by
    dsimp only [r]
    rw [show δ * φ ^ 2 = (δ * φ) ^ 2 / δ by field_simp [hδ0.ne'], hδφ]
    dsimp only [δ]; field_simp [hρ0.ne', hδ0.ne']
  let eigVal : ℝ := α ^ 2 + 1 / ρ ^ 2
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (Real.sin (φ * x) : ℂ)
  let u : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) *
    ((φ * Real.cos (φ * x) : ℂ) - Complex.I * (r : ℂ) * (Real.sin (φ * x) : ℂ))
  have hu_cont_all : Continuous u := by fun_prop
  have hu_cont : ContinuousOn u (Set.Icc 0 1) := hu_cont_all.continuousOn
  let u₀ : Lp ℂ 2 unitIccMeasure := (memLp_unitIcc_of_continuousOn hu_cont).toLp u
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hae : u =ᵐ[unitIccMeasure] (0 : ℝ → ℂ) := by
      filter_upwards [(memLp_unitIcc_of_continuousOn hu_cont).coeFn_toLp,
        Lp.coeFn_zero ℂ 2 unitIccMeasure] with x hx1 hx2
      dsimp only [u₀] at h0; rw [← hx1, h0, hx2]
    have h0' := (Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1) hae
      hu_cont continuousOn_const) (Set.left_mem_Icc.2 zero_le_one)
    simp only [u, mul_zero, Complex.ofReal_zero, Complex.exp_zero, Real.cos_zero,
      Complex.ofReal_one, mul_one, Real.sin_zero, sub_zero, one_mul, Pi.zero_apply,
      Complex.ofReal_eq_zero] at h0'
    exact hφ_mem.1.ne' h0'
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (u x) x := fun x ↦ by
    convert (hasDerivAt_cexp_mul_ofReal (-Complex.I * (r : ℂ)) x).mul
      (hasDerivAt_ofReal_sin_mul φ x) using 1
    simp only [u, Complex.ofReal_mul]; ring
  have hg_int : ∀ x : ℝ, l2VolterraFun u x = g x := fun x ↦ by
    rw [l2VolterraFun_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hg_deriv t) (hu_cont_all.intervalIntegrable 0 x)]
    simp [g]
  let v : ℝ → ℂ := fun x ↦ g x + μ * u x
  have hv_cont_all : Continuous v := by fun_prop
  have hv_cont : ContinuousOn v (Set.Icc 0 1) := hv_cont_all.continuousOn
  have hTu : (V + μ • Iop) u₀ = (memLp_unitIcc_of_continuousOn hv_cont).toLp v := by
    rw [add_apply, smul_apply]; dsimp only [Iop]
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, volterraL2CLM_toLp_eq hu_cont]
    refine Lp.ext ?_
    filter_upwards
      [Lp.coeFn_add ((memLp_unitIcc_of_continuousOn (continuousOn_l2VolterraFun hu_cont)).toLp
          (l2VolterraFun u)) (μ • u₀),
        (memLp_unitIcc_of_continuousOn (continuousOn_l2VolterraFun hu_cont)).coeFn_toLp,
        Lp.coeFn_smul μ u₀, (memLp_unitIcc_of_continuousOn hu_cont).coeFn_toLp,
        (memLp_unitIcc_of_continuousOn hv_cont).coeFn_toLp] with x hadd h1 hsmul h2 h3
    rw [hadd, Pi.add_apply, h1, hsmul, Pi.smul_apply, h2, h3, hg_int x, smul_eq_mul]
  let F : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) *
    ((α : ℂ) * (Real.sin (φ * x) : ℂ) - ((δ * φ : ℝ) : ℂ) * (Real.cos (φ * x) : ℂ))
  have hF_eq : ∀ x : ℝ, F x = star μ * v x - (eigVal : ℂ) * u x := fun x ↦ by
    have hμ_eq : μ = (α : ℂ) + (β : ℂ) * Complex.I := (Complex.re_add_im μ).symm
    have hstar : star μ = (α : ℂ) - (β : ℂ) * Complex.I := by
      rw [Complex.star_def, hμ_eq]; simp; ring
    have hsm : star μ * μ - (eigVal : ℂ) = -(δ : ℂ) := by
      rw [hstar, hμ_eq]; dsimp only [eigVal, δ]; push_cast
      linear_combination -((β : ℂ) ^ 2) * Complex.I_sq
    have hst_id : star μ + Complex.I * (δ : ℂ) * (r : ℂ) = (α : ℂ) := by
      rw [hstar]; have hdr : (δ : ℂ) * (r : ℂ) = (β : ℂ) := by exact_mod_cast hδr
      linear_combination Complex.I * hdr
    calc F x = Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) *
          ((star μ + Complex.I * (δ : ℂ) * (r : ℂ)) * (Real.sin (φ * x) : ℂ) -
            ((δ * φ : ℝ) : ℂ) * (Real.cos (φ * x) : ℂ)) := by rw [hst_id]
      _ = star μ * g x - (δ : ℂ) * u x := by
          dsimp only [g, u]; simp only [Complex.ofReal_mul]; ring
      _ = star μ * v x - (eigVal : ℂ) * u x := by dsimp only [v]; linear_combination -u x * hsm
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (v x) x := fun x ↦ by
    have hbr := ((hasDerivAt_ofReal_sin_mul φ x).const_mul (α : ℂ)).sub
      ((hasDerivAt_ofReal_cos_mul φ x).const_mul ((δ * φ : ℝ) : ℂ))
    convert (hasDerivAt_cexp_mul_ofReal (-Complex.I * (r : ℂ)) x).mul hbr using 1
    have hμ_eq : μ = (α : ℂ) + (β : ℂ) * Complex.I := (Complex.re_add_im μ).symm
    have hc1 : (δ : ℂ) * (φ : ℂ) * (r : ℂ) = (β : ℂ) * (φ : ℂ) := by
      exact_mod_cast (show δ * φ * r = β * φ by calc δ * φ * r = δ * r * φ := by ring
        _ = β * φ := by rw [hδr])
    have hc2 : (δ : ℂ) * (φ : ℂ) * (φ : ℂ) = (1 : ℂ) + (β : ℂ) * (r : ℂ) := by
      exact_mod_cast (show δ * φ * φ = 1 + β * r by
        calc δ * φ * φ = δ * φ ^ 2 := by ring
          _ = 1 + δ * r ^ 2 := by linarith [hδφr]
          _ = 1 + (δ * r) * r := by ring
          _ = 1 + β * r := by rw [hδr])
    dsimp only [v, g, u]; rw [hμ_eq]
    simp only [Pi.sub_apply, Complex.ofReal_mul, Complex.ofReal_neg]
    calc Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (Real.sin (φ * x) : ℂ) +
          ((α : ℂ) + (β : ℂ) * Complex.I) *
            (Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) *
              ((φ : ℂ) * (Real.cos (φ * x) : ℂ) - Complex.I * (r : ℂ) * (Real.sin (φ * x) : ℂ)))
        = Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) *
            ((1 + (β : ℂ) * (r : ℂ)) * (Real.sin (φ * x) : ℂ) +
              ((α : ℂ) * (φ : ℂ) + Complex.I * ((β : ℂ) * (φ : ℂ))) * (Real.cos (φ * x) : ℂ) -
              Complex.I * (r : ℂ) * (α : ℂ) * (Real.sin (φ * x) : ℂ)) := by
          linear_combination -Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) *
            (Real.sin (φ * x) : ℂ) * (β : ℂ) * (r : ℂ) * Complex.I_sq
      _ = -Complex.I * (r : ℂ) * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) *
            ((α : ℂ) * (Real.sin (φ * x) : ℂ) - (δ : ℂ) * (φ : ℂ) * (Real.cos (φ * x) : ℂ)) +
          Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) *
            ((α : ℂ) * ((φ : ℂ) * (Real.cos (φ * x) : ℂ)) -
              (δ : ℂ) * (φ : ℂ) * (-(φ : ℂ) * (Real.sin (φ * x) : ℂ))) := by
          rw [← hc1, ← hc2]; ring
  have hF_one : F 1 = 0 := by
    have hcot := cot_volterraLinearRadius_angle_eq μ
    change Real.cot φ = α * ρ at hcot
    have hsin0 : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ_mem.1 hφ_mem.2).ne'
    rw [Real.cot_eq_cos_div_sin, div_eq_iff hsin0] at hcot
    have hc : (α : ℂ) * (Real.sin φ : ℂ) - ((δ * φ : ℝ) : ℂ) * (Real.cos φ : ℂ) = 0 := by
      exact_mod_cast (show α * Real.sin φ - (δ * φ) * Real.cos φ = 0 by
        rw [hδφ, hcot]; field_simp [hρ0.ne']; ring)
    dsimp only [F]; simp only [Complex.ofReal_one, mul_one, hc, mul_zero]
  have hadj_int : ∀ x : ℝ, l2VolterraAdjFun v x = (eigVal : ℂ) * u x - star μ * v x := fun x ↦ by
    rw [l2VolterraAdjFun_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hF_deriv t) (hv_cont_all.intervalIntegrable x 1), hF_one, zero_sub, hF_eq x]
    ring
  refine ⟨u₀, hu₀_ne, ?_⟩
  have hA_apply : A u₀ = (V.adjoint + star μ • Iop) ((V + μ • Iop) u₀) := by
    have hadj_smul : (μ • Iop).adjoint = star μ • Iop := by
      rw [map_smulₛₗ, ContinuousLinearMap.adjoint_one, Complex.star_def]
    dsimp only [A]; rw [ContinuousLinearMap.comp_apply, map_add, hadj_smul]
  rw [hA_apply, hTu, add_apply, smul_apply]; dsimp only [Iop]
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    adjoint_volterraL2CLM_toLp_eq hv_cont]
  refine Lp.ext ?_
  filter_upwards
    [Lp.coeFn_add ((memLp_unitIcc_of_continuousOn (continuousOn_l2VolterraAdjFun hv_cont)).toLp
        (l2VolterraAdjFun v)) (star μ • (memLp_unitIcc_of_continuousOn hv_cont).toLp v),
      (memLp_unitIcc_of_continuousOn (continuousOn_l2VolterraAdjFun hv_cont)).coeFn_toLp,
      Lp.coeFn_smul (star μ) ((memLp_unitIcc_of_continuousOn hv_cont).toLp v),
      (memLp_unitIcc_of_continuousOn hv_cont).coeFn_toLp,
      Lp.coeFn_smul ((eigVal : ℝ) : ℂ) u₀,
      (memLp_unitIcc_of_continuousOn hu_cont).coeFn_toLp] with x hadd h1 hsmul h2 hsmul2 h3
  rw [hadd, Pi.add_apply, h1, hsmul, Pi.smul_apply, h2, hadj_int x, hsmul2, Pi.smul_apply, h3,
    smul_eq_mul, smul_eq_mul]
  ring

private lemma eqOn_sin_of_complexHarmonic_zero {lam : ℝ} (hlam : 0 < lam)
    {w w' : ℝ → ℂ} (hw0 : w 0 = 0)
    (hw_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w (w' x) (Set.Icc 0 1) x)
    (hw'_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt w' ((-lam ^ 2 : ℝ) • w x) (Set.Icc 0 1) x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      w x = (w' 0 / (lam : ℂ)) * (Real.sin (lam * x) : ℂ) ∧
      w' x = w' 0 * (Real.cos (lam * x) : ℂ) := by
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcomp : ∀ (L : ℂ →L[ℝ] ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      L (w x) = (L (w' 0) / lam) * Real.sin (lam * x) ∧
      L (w' x) = L (w' 0) * Real.cos (lam * x) := fun L ↦ by
    let φ : ℝ → ℝ := fun x ↦ L (w x)
    let ψ : ℝ → ℝ := fun x ↦ L (w' x)
    have hφ_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (ψ x) (Set.Icc 0 1) x := fun x hx ↦
      L.hasFDerivAt.comp_hasDerivWithinAt x (hw_deriv x hx)
    have hψ_d : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (-lam ^ 2 * φ x) (Set.Icc 0 1) x :=
      fun x hx ↦ by
        simpa only [Function.comp_def, map_smul, smul_eq_mul] using
          L.hasFDerivAt.comp_hasDerivWithinAt x (hw'_deriv x hx)
    have hφ_sol : PaperLib.ODE.IsForcedHarmonicSolOn (Set.Icc 0 1) lam 0 0 (ψ 0) φ :=
      (PaperLib.ODE.isForcedHarmonicSolOn_iff _ _ _ _ _ _).2
        ⟨Set.left_mem_Icc.2 zero_le_one, ψ, hφ_d,
          fun x hx ↦ by simpa only [Pi.zero_apply, sub_zero] using hψ_d x hx,
          by simp [φ, hw0], rfl⟩
    let y₁ : ℝ → ℝ := fun x ↦ (ψ 0 / lam) * Real.sin (lam * x)
    let y₁' : ℝ → ℝ := fun x ↦ ψ 0 * Real.cos (lam * x)
    have hy₁_d : ∀ x : ℝ, HasDerivAt y₁ (y₁' x) x := fun x ↦ by
      have hs : HasDerivAt (fun t ↦ Real.sin (lam * t)) (Real.cos (lam * x) * lam) x := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_sin (lam * x)).comp x ((hasDerivAt_id x).const_mul lam)
      convert hs.const_mul (ψ 0 / lam) using 1; simp only [y₁']; field_simp [hlam.ne']
    have hy₁_sol : PaperLib.ODE.IsForcedHarmonicSolOn (Set.Icc 0 1) lam 0 0 (ψ 0) y₁ := by
      refine (PaperLib.ODE.isForcedHarmonicSolOn_iff _ _ _ _ _ _).2
        ⟨Set.left_mem_Icc.2 zero_le_one, y₁', fun x _ ↦ (hy₁_d x).hasDerivWithinAt,
          fun x _ ↦ ?_, by simp [y₁], by simp [y₁']⟩
      have hc : HasDerivAt (fun t ↦ Real.cos (lam * t)) (-Real.sin (lam * x) * lam) x := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_cos (lam * x)).comp x ((hasDerivAt_id x).const_mul lam)
      convert (hc.const_mul (ψ 0)).hasDerivWithinAt using 1
      simp only [y₁, Pi.zero_apply, sub_zero]; field_simp [hlam.ne']
    have heq : Set.EqOn φ y₁ (Set.Icc 0 1) := hφ_sol.eqOn_Icc hy₁_sol
    intro x hx
    refine ⟨heq hx, ?_⟩
    have h1 := (hφ_d x hx).derivWithin (hud x hx)
    have h3 : derivWithin φ (Set.Icc 0 1) x = derivWithin y₁ (Set.Icc 0 1) x :=
      derivWithin_congr heq (heq hx)
    have hy1' : y₁' x = derivWithin y₁ (Set.Icc 0 1) x :=
      ((hy₁_d x).hasDerivWithinAt.derivWithin (hud x hx)).symm
    change ψ x = y₁' x; rw [← h1, h3, ← hy1']
  intro x hx
  have hre := hcomp Complex.reCLM x hx
  have him := hcomp Complex.imCLM x hx
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  constructor
  · apply Complex.ext
    · rw [Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im]; linarith [hre.1]
    · rw [Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im]; linarith [him.1]
  · apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; linarith [hre.2]
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; linarith [him.2]

private noncomputable def eigAdjTerm (μ : ℂ) (U : Lp ℂ 2 unitIccMeasure) (x : ℝ) : ℂ :=
  l2VolterraAdjFun (l2VolterraFun (U : ℝ → ℂ)) x + μ * l2VolterraAdjFun (U : ℝ → ℂ) x

private noncomputable def eigRep (μ : ℂ) (δ₁ : ℝ) (U : Lp ℂ 2 unitIccMeasure) (x : ℝ) : ℂ :=
  ((δ₁⁻¹ : ℝ) : ℂ) * (eigAdjTerm μ U x + star μ * l2VolterraFun (U : ℝ → ℂ) x)

private lemma volterraEig_deriv_of_eigenvector {μ : ℂ} {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁)
    {U : Lp ℂ 2 unitIccMeasure}
    (hU_eig :
      ((volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
        (volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) U =
      (((μ.re ^ 2 + μ.im ^ 2 + δ₁ : ℝ) : ℂ)) • U) :
    (U : ℝ → ℂ) =ᵐ[unitIccMeasure] eigRep μ δ₁ U ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (l2VolterraFun (U : ℝ → ℂ)) (eigRep μ δ₁ U x) (Set.Icc 0 1) x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (eigRep μ δ₁ U)
          (-((δ₁⁻¹ : ℝ) : ℂ) * l2VolterraFun (U : ℝ → ℂ) x -
            2 * Complex.I * ((μ.im / δ₁ : ℝ) : ℂ) * eigRep μ δ₁ U x)
          (Set.Icc 0 1) x) ∧
      eigRep μ δ₁ U 1 = ((δ₁⁻¹ : ℝ) : ℂ) * star μ * l2VolterraFun (U : ℝ → ℂ) 1 := by
  let V := volterraL2CLM ℂ
  let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  let A := (V + μ • Iop).adjoint ∘L (V + μ • Iop)
  let c : ℝ := μ.re ^ 2 + μ.im ^ 2
  let r₁ : ℝ := μ.im / δ₁
  let g : ℝ → ℂ := l2VolterraFun (U : ℝ → ℂ)
  let h : ℝ → ℂ := eigAdjTerm μ U
  let u : ℝ → ℂ := eigRep μ δ₁ U
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := continuousOn_l2VolterraFun_lp U
  have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
    (continuousOn_l2VolterraAdjFun hg_cont).add
      (continuousOn_const.mul (continuousOn_l2VolterraAdjFun_lp U))
  have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
    continuousOn_const.mul (hh_cont.add (continuousOn_const.mul hg_cont))
  have hVU_ae : (V U : ℝ → ℂ) =ᵐ[unitIccMeasure] g := coeFn_volterraL2CLM U
  have hTU_ae : ((V + μ • Iop) U : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x ↦ g x + μ * U x := by
    filter_upwards [Lp.coeFn_add (V U) (μ • Iop U), hVU_ae, Lp.coeFn_smul μ U]
      with x hadd hg hsm
    rw [add_apply, smul_apply, hadd, Pi.add_apply, hg]
    dsimp only [Iop]; rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, hsm,
      Pi.smul_apply, smul_eq_mul]
  have hVadj_ae : (V.adjoint ((V + μ • Iop) U) : ℝ → ℂ) =ᵐ[unitIccMeasure] h := by
    filter_upwards [coeFn_adjoint_volterraL2CLM ((V + μ • Iop) U),
      ae_restrict_mem (μ := volume) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc]
      with x hx hx_icc
    rw [hx]
    have hcongr : ∫ t in x..(1 : ℝ), ((V + μ • Iop) U) t = ∫ t in x..(1 : ℝ), (g t + μ * U t) :=
      intervalIntegral.integral_congr_ae
        (ae_restrict_uIoc_of_ae_unitIcc hTU_ae hx_icc ⟨zero_le_one, le_rfl⟩)
    have hg_int : IntervalIntegrable g volume x 1 :=
      (hg_cont.mono (Set.Icc_subset_Icc hx_icc.1 le_rfl)).intervalIntegrable_of_Icc hx_icc.2
    have hU_int : IntervalIntegrable (fun t ↦ μ * U t) volume x 1 :=
      (IntegrableOn.mono_set ((integrableOn_unitIcc_of_lp U).const_mul μ)
        (Set.uIcc_subset_Icc hx_icc ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
    rw [hcongr, intervalIntegral.integral_add hg_int hU_int, intervalIntegral.integral_const_mul]
    rfl
  have hAU_ae : (A U : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x ↦ ((c + δ₁ : ℝ) : ℂ) * U x := by
    change A U = ((c + δ₁ : ℝ) : ℂ) • U at hU_eig
    rw [hU_eig]; exact Lp.coeFn_smul ((c + δ₁ : ℝ) : ℂ) U
  have hA_expand : A U = V.adjoint ((V + μ • Iop) U) + star μ • ((V + μ • Iop) U) := by
    have hadj_smul : (μ • Iop).adjoint = star μ • Iop := by
      rw [map_smulₛₗ, ContinuousLinearMap.adjoint_one, Complex.star_def]
    dsimp only [A]; rw [ContinuousLinearMap.comp_apply, map_add, hadj_smul, add_apply, smul_apply]
    dsimp only [Iop]; rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  have hU_ae : (U : ℝ → ℂ) =ᵐ[unitIccMeasure] u := by
    filter_upwards [hAU_ae,
      Lp.coeFn_add (V.adjoint ((V + μ • Iop) U)) (star μ • ((V + μ • Iop) U)),
      hVadj_ae, Lp.coeFn_smul (star μ) ((V + μ • Iop) U), hTU_ae]
      with x hAu hadd hVadj hsm hTu
    have heq : ((c + δ₁ : ℝ) : ℂ) * U x = h x + star μ * (g x + μ * U x) := by
      calc ((c + δ₁ : ℝ) : ℂ) * U x = A U x := hAu.symm
        _ = (V.adjoint ((V + μ • Iop) U) + star μ • ((V + μ • Iop) U)) x := by rw [hA_expand]
        _ = h x + star μ * (g x + μ * U x) := by
            rw [hadd, Pi.add_apply, hVadj, hsm, Pi.smul_apply, smul_eq_mul, hTu]
    have hst : ((c + δ₁ : ℝ) : ℂ) - star μ * μ = (δ₁ : ℂ) := by
      rw [Complex.star_def, ← Complex.re_add_im μ]; apply Complex.ext
      · simp [c, sq]
      · simp; ring
    have hmul_u : (δ₁ : ℂ) * U x = h x + star μ * g x := by linear_combination heq - U x * hst
    have hδne : (δ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ₁_pos.ne'
    calc U x = ((δ₁ : ℂ)⁻¹ * (δ₁ : ℂ)) * U x := by rw [inv_mul_cancel₀ hδne, one_mul]
      _ = ((δ₁⁻¹ : ℝ) : ℂ) * (h x + star μ * g x) := by rw [mul_assoc, hmul_u, Complex.ofReal_inv]
  have hg_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = l2VolterraFun u x := fun x hx ↦ by
    dsimp only [g]; rw [l2VolterraFun_apply, l2VolterraFun_apply]
    exact intervalIntegral.integral_congr_ae
      (ae_restrict_uIoc_of_ae_unitIcc hU_ae ⟨le_rfl, zero_le_one⟩ hx)
  have hh_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      h x = l2VolterraAdjFun g x + μ * l2VolterraAdjFun u x := fun x hx ↦ by
    dsimp only [h, eigAdjTerm]; congr 2; rw [l2VolterraAdjFun_apply, l2VolterraAdjFun_apply]
    exact intervalIntegral.integral_congr_ae
      (ae_restrict_uIoc_of_ae_unitIcc hU_ae hx ⟨zero_le_one, le_rfl⟩)
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (u x) (Set.Icc 0 1) x :=
    fun x hx ↦ (hasDerivWithinAt_l2VolterraFun hu_cont hx).congr hg_eq (hg_eq x hx)
  have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt h (-g x - μ * u x) (Set.Icc 0 1) x := fun x hx ↦ by
    have hd := (hasDerivWithinAt_l2VolterraAdjFun hg_cont hx).add
      ((hasDerivWithinAt_l2VolterraAdjFun hu_cont hx).const_mul μ)
    rw [show -g x + μ * -u x = -g x - μ * u x by ring] at hd
    exact hd.congr hh_eq (hh_eq x hx)
  refine ⟨hU_ae, hg_deriv, fun x hx ↦ ?_, ?_⟩
  · have hd := ((hh_deriv x hx).add ((hg_deriv x hx).const_mul (star μ))).const_mul
      ((δ₁⁻¹ : ℝ) : ℂ)
    have hfun : (fun y ↦ ((δ₁⁻¹ : ℝ) : ℂ) * (h + fun y ↦ star μ * g y) y) = eigRep μ δ₁ U :=
      rfl
    rw [hfun] at hd
    convert hd using 1
    have hst : star μ - μ = -2 * Complex.I * (μ.im : ℂ) := by
      rw [Complex.star_def, ← Complex.re_add_im μ]; apply Complex.ext <;> simp; ring
    have hδr : ((δ₁⁻¹ : ℝ) : ℂ) * (μ.im : ℂ) = (r₁ : ℂ) := by
      exact_mod_cast (by dsimp only [r₁]; rw [div_eq_inv_mul] : δ₁⁻¹ * μ.im = r₁)
    have hprod : ((δ₁⁻¹ : ℝ) : ℂ) * (star μ - μ) = -2 * Complex.I * (r₁ : ℂ) := by
      rw [hst]; linear_combination -2 * Complex.I * hδr
    rw [show ((δ₁⁻¹ : ℝ) : ℂ) * (-g x - μ * u x + star μ * u x) =
      -((δ₁⁻¹ : ℝ) : ℂ) * g x + ((δ₁⁻¹ : ℝ) : ℂ) * (star μ - μ) * u x by ring, hprod]
    ring
  · have hh1 : h 1 = 0 := by dsimp only [h, eigAdjTerm]; simp [l2VolterraAdjFun_one]
    dsimp only [u, eigRep]; change ((δ₁⁻¹ : ℝ) : ℂ) * (h 1 + star μ * g 1) = _
    rw [hh1, zero_add, mul_assoc]

private lemma false_of_eigenvector_gt {μ : ℂ} {δ₁ : ℝ}
    (hδ₁_gt : 1 / volterraLinearRadius μ ^ 2 - μ.im ^ 2 < δ₁)
    {U : Lp ℂ 2 unitIccMeasure} (hU_ne : U ≠ 0)
    (hU_eig :
      ((volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).adjoint ∘L
        (volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure))) U =
      (((μ.re ^ 2 + μ.im ^ 2 + δ₁ : ℝ) : ℂ)) • U) : False := by
  let α : ℝ := μ.re
  let β : ℝ := μ.im
  let ρ : ℝ := volterraLinearRadius μ
  let φ : ℝ := ρ / (1 - β ^ 2 * ρ ^ 2)
  have hρ0 : 0 < ρ := volterraLinearRadius_pos μ
  have hβρ : β ^ 2 * ρ ^ 2 < 1 := volterraLinearRadius_sq_mul_im_sq_lt_one μ
  have hφ_mem : φ ∈ Set.Ioo 0 Real.pi := volterraLinearRadius_angle_mem_Ioo μ
  let δ : ℝ := 1 / ρ ^ 2 - β ^ 2
  have hδ0 : 0 < δ := by
    rw [show δ = (1 - β ^ 2 * ρ ^ 2) / ρ ^ 2 by dsimp only [δ]; field_simp [hρ0.ne']]
    exact div_pos (sub_pos.2 hβρ) (sq_pos_of_pos hρ0)
  have hδ₁_pos : 0 < δ₁ := hδ0.trans hδ₁_gt
  let ρ₁ : ℝ := 1 / Real.sqrt (β ^ 2 + δ₁)
  have hβδ₁ : 0 < β ^ 2 + δ₁ := by positivity
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hρ₁_sq : 1 / ρ₁ ^ 2 = β ^ 2 + δ₁ := by
    dsimp only [ρ₁]; rw [one_div, one_div, inv_pow, inv_inv, Real.sq_sqrt hβδ₁.le]
  have hρ₁_lt : ρ₁ < ρ := by
    have hinv : 1 / ρ ^ 2 < 1 / ρ₁ ^ 2 := by
      rw [hρ₁_sq]; change 1 / ρ ^ 2 - β ^ 2 < δ₁ at hδ₁_gt; linarith
    have hsq := (one_div_lt_one_div (sq_pos_of_pos hρ0) (sq_pos_of_pos hρ₁0)).1 hinv
    nlinarith [hρ₁0, hρ0]
  have hβρ₁ : β ^ 2 * ρ₁ ^ 2 < 1 := by
    have : β ^ 2 * ρ₁ ^ 2 ≤ β ^ 2 * ρ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁0.le hρ₁_lt.le 2) (sq_nonneg β)
    linarith
  let φ₁ : ℝ := ρ₁ / (1 - β ^ 2 * ρ₁ ^ 2)
  have hφ₁_pos : 0 < φ₁ := div_pos hρ₁0 (sub_pos.2 hβρ₁)
  have hφ₁_lt : φ₁ < φ := by
    have hden1 : 0 < 1 - β ^ 2 * ρ ^ 2 := sub_pos.2 hβρ
    have hden_le : 1 - β ^ 2 * ρ ^ 2 ≤ 1 - β ^ 2 * ρ₁ ^ 2 := by
      have : β ^ 2 * ρ₁ ^ 2 ≤ β ^ 2 * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁0.le hρ₁_lt.le 2) (sq_nonneg β)
      linarith
    calc ρ₁ / (1 - β ^ 2 * ρ₁ ^ 2)
        < ρ / (1 - β ^ 2 * ρ₁ ^ 2) := div_lt_div_of_pos_right hρ₁_lt (sub_pos.2 hβρ₁)
      _ ≤ ρ / (1 - β ^ 2 * ρ ^ 2) := div_le_div_of_nonneg_left hρ0.le hden1 hden_le
  have hφ₁_mem : φ₁ ∈ Set.Ioo 0 Real.pi := ⟨hφ₁_pos, hφ₁_lt.trans hφ_mem.2⟩
  have hδ₁φ₁ : δ₁ * φ₁ = 1 / ρ₁ := by
    have hδ₁_eq : δ₁ = 1 / ρ₁ ^ 2 - β ^ 2 := by linarith [hρ₁_sq]
    have hden1' : 1 - ρ₁ ^ 2 * β ^ 2 ≠ 0 := by linarith [hβρ₁]
    dsimp only [φ₁]; rw [hδ₁_eq]; field_simp [hρ₁0.ne', (sub_pos.2 hβρ₁).ne', hden1']
  let r₁ : ℝ := β / δ₁
  obtain ⟨hU_ae, hg_deriv, hu_deriv, hu1⟩ := volterraEig_deriv_of_eigenvector hδ₁_pos hU_eig
  let g : ℝ → ℂ := l2VolterraFun (U : ℝ → ℂ)
  let u : ℝ → ℂ := eigRep μ δ₁ U
  let w : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (r₁ : ℂ) * (x : ℂ)) * g x
  let w' : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (r₁ : ℂ) * (x : ℂ)) * (u x + Complex.I * (r₁ : ℂ) * g x)
  have hw_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt w (w' x) (Set.Icc 0 1) x :=
    fun x hx ↦ by
      convert (hasDerivAt_cexp_mul_ofReal (Complex.I * (r₁ : ℂ)) x).hasDerivWithinAt.mul
        (hg_deriv x hx) using 1
      dsimp only [w']; ring
  have hw'_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt w' ((-φ₁ ^ 2 : ℝ) • w x) (Set.Icc 0 1) x := fun x hx ↦ by
    have hd_br := (hu_deriv x hx).add ((hg_deriv x hx).const_mul (Complex.I * (r₁ : ℂ)))
    convert (hasDerivAt_cexp_mul_ofReal (Complex.I * (r₁ : ℂ)) x).hasDerivWithinAt.mul hd_br using 1
    have h1 : (1 / ρ₁) ^ 2 = β ^ 2 + δ₁ := by rw [one_div, inv_pow, ← one_div, hρ₁_sq]
    have hφ₁_sq : r₁ ^ 2 + δ₁⁻¹ = φ₁ ^ 2 := by
      calc r₁ ^ 2 + δ₁⁻¹ = (β ^ 2 + δ₁) / δ₁ ^ 2 := by dsimp only [r₁]; field_simp [hδ₁_pos.ne']
        _ = (1 / ρ₁) ^ 2 / δ₁ ^ 2 := by rw [h1]
        _ = φ₁ ^ 2 := by rw [← hδ₁φ₁]; field_simp [hδ₁_pos.ne']
    have hc : (r₁ : ℂ) ^ 2 + ((δ₁⁻¹ : ℝ) : ℂ) = ((φ₁ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hφ₁_sq
    have halg : -((φ₁ ^ 2 : ℝ) : ℂ) * g x =
        (-((δ₁⁻¹ : ℝ) : ℂ) * g x - 2 * Complex.I * (r₁ : ℂ) * u x + Complex.I * (r₁ : ℂ) * u x) +
          Complex.I * (r₁ : ℂ) * (u x + Complex.I * (r₁ : ℂ) * g x) := by
      rw [← hc]; ring_nf; rw [Complex.I_sq]; ring
    rw [neg_smul, Complex.real_smul]; dsimp only [w]; simp only [Pi.add_apply]
    linear_combination Complex.exp (Complex.I * (r₁ : ℂ) * (x : ℂ)) * halg
  have hw_sol := eqOn_sin_of_complexHarmonic_zero hφ₁_pos
    (by simp [w, g, l2VolterraFun_zero]) hw_deriv hw'_deriv
  have hw'0_ne : w' 0 ≠ 0 := by
    intro h0
    have hu_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = 0 := fun x hx ↦ by
      obtain ⟨hwx, hw'x⟩ := hw_sol x hx
      rw [h0, zero_div, zero_mul] at hwx; rw [h0, zero_mul] at hw'x
      have hexp_ne := Complex.exp_ne_zero (Complex.I * (r₁ : ℂ) * (x : ℂ))
      have hgx0 : g x = 0 := (mul_eq_zero.1 hwx).resolve_left hexp_ne
      simpa [hgx0] using (mul_eq_zero.1 hw'x).resolve_left hexp_ne
    have hU0_ae : (U : ℝ → ℂ) =ᵐ[unitIccMeasure] (0 : ℝ → ℂ) :=
      hU_ae.trans (ae_restrict_mem measurableSet_Icc |>.mono fun x hx ↦ hu_zero x hx)
    exact hU_ne (Lp.ext (hU0_ae.trans (Lp.coeFn_zero ℂ 2 unitIccMeasure).symm))
  have hw1_bc : w' 1 = ((α * ρ₁ * φ₁ : ℝ) : ℂ) * w 1 := by
    have hst : ((δ₁⁻¹ : ℝ) : ℂ) * star μ + Complex.I * (r₁ : ℂ) = ((α / δ₁ : ℝ) : ℂ) := by
      dsimp only [α]; rw [Complex.star_def, ← Complex.re_add_im μ]; apply Complex.ext
      · simp [div_eq_inv_mul]
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, mul_zero,
          zero_mul, add_zero, mul_one, mul_neg, zero_add]
        have hβ_eq : δ₁⁻¹ * μ.im = r₁ := by dsimp only [r₁, β]; rw [div_eq_inv_mul]
        linarith
    have hα_eq : α / δ₁ = α * ρ₁ * φ₁ := by
      dsimp only [α]; rw [div_eq_iff hδ₁_pos.ne']
      calc μ.re = μ.re * (δ₁ * φ₁ * ρ₁) := by rw [hδ₁φ₁, one_div_mul_cancel hρ₁0.ne', mul_one]
        _ = μ.re * ρ₁ * φ₁ * δ₁ := by ring
    have hcomb : u 1 + Complex.I * (r₁ : ℂ) * g 1 = ((α * ρ₁ * φ₁ : ℝ) : ℂ) * g 1 := by
      dsimp only [u, g]; rw [hu1, ← hα_eq, ← hst]; ring
    dsimp only [w', w]; rw [hcomb]; ring
  obtain ⟨hw1, hw'1⟩ := hw_sol 1 (Set.right_mem_Icc.2 zero_le_one)
  rw [hw1, hw'1, mul_one] at hw1_bc
  have hcos_eq : (Real.cos φ₁ : ℂ) = ((α * ρ₁ : ℝ) : ℂ) * (Real.sin φ₁ : ℂ) := by
    have hφ₁_c : (φ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hφ₁_pos.ne'
    have heq : w' 0 * (Real.cos φ₁ : ℂ) = w' 0 * (((α * ρ₁ : ℝ) : ℂ) * (Real.sin φ₁ : ℂ)) := by
      calc w' 0 * (Real.cos φ₁ : ℂ)
          = ((α * ρ₁ * φ₁ : ℝ) : ℂ) * (w' 0 / (φ₁ : ℂ) * (Real.sin φ₁ : ℂ)) := hw1_bc
        _ = w' 0 * (((α * ρ₁ : ℝ) : ℂ) * (Real.sin φ₁ : ℂ)) := by
            simp only [Complex.ofReal_mul]; field_simp [hφ₁_c]
    exact mul_left_cancel₀ hw'0_ne heq
  have hcot_eq : Real.cot φ₁ = α * ρ₁ := by
    have hreal := congr_arg Complex.re hcos_eq
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hreal
    rw [Real.cot_eq_cos_div_sin, hreal, mul_div_cancel_right₀ _
      (Real.sin_pos_of_pos_of_lt_pi hφ₁_mem.1 hφ₁_mem.2).ne']
  have hρ₁_eq_ρ : ρ = ρ₁ := (existsUnique_volterraLinearRadius μ).unique
    (volterraLinearRadius_spec μ) ⟨hρ₁0, hφ₁_mem, hcot_eq⟩
  linarith

private lemma norm_volterraL2CLM_add_smul_one_le (μ : ℂ) :
    ‖volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ≤
      Real.sqrt (μ.re ^ 2 + 1 / volterraLinearRadius μ ^ 2) := by
  let V := volterraL2CLM ℂ
  let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  let T := V + μ • Iop
  let A := T.adjoint ∘L T
  let α : ℝ := μ.re
  let β : ℝ := μ.im
  let c : ℝ := α ^ 2 + β ^ 2
  let ρ : ℝ := volterraLinearRadius μ
  have hρ0 : 0 < ρ := volterraLinearRadius_pos μ
  have hβρ : β ^ 2 * ρ ^ 2 < 1 := volterraLinearRadius_sq_mul_im_sq_lt_one μ
  let δ : ℝ := 1 / ρ ^ 2 - β ^ 2
  have hδ0 : 0 < δ := by
    rw [show δ = (1 - β ^ 2 * ρ ^ 2) / ρ ^ 2 by dsimp only [δ]; field_simp [hρ0.ne']]
    exact div_pos (sub_pos.2 hβρ) (sq_pos_of_pos hρ0)
  by_contra! hgt
  have hAnorm : ‖A‖ = ‖T‖ ^ 2 := by
    dsimp only [A]; rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
  have hlt_sq : α ^ 2 + 1 / ρ ^ 2 < ‖A‖ := by
    have hsq : Real.sqrt (α ^ 2 + 1 / ρ ^ 2) ^ 2 = α ^ 2 + 1 / ρ ^ 2 := Real.sq_sqrt (by positivity)
    change Real.sqrt (α ^ 2 + 1 / ρ ^ 2) < ‖T‖ at hgt
    have hsq_lt : α ^ 2 + 1 / ρ ^ 2 < ‖T‖ ^ 2 := by
      rw [← hsq]; exact pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
    linarith
  have hAK := volterraShiftSelfAdjoint_eq μ
  have hAsa : IsSelfAdjoint A := by
    dsimp only [A]; rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hAnn : ∀ x : Lp ℂ 2 unitIccMeasure, 0 ≤ RCLike.re ⟪x, A x⟫_ℂ := fun x ↦ by
    dsimp only [A]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast; exact sq_nonneg _
  have hop := ContinuousLinearMap.opNorm_eq_of_isCompactOperator_sub_smul_one
    (not_finiteDimensional_Lp_unitIccMeasure ℂ) (by positivity : 0 ≤ c) hAsa hAnn
    (isCompactOperator_volterraShiftCombo μ) hAK
  obtain ⟨u₀, hu₀_ne, hu₀_eig⟩ := linearVolterra_eigenvector_exists μ
  have hS_ne : {δ' : ℝ | 0 < δ' ∧
      Module.End.eigenspace (A : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
        ((c + δ' : ℝ) : ℂ) ≠ ⊥}.Nonempty := by
    refine ⟨δ, hδ0, fun hbot ↦ hu₀_ne ?_⟩
    have hmem : u₀ ∈ Module.End.eigenspace (A : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
        ((c + δ : ℝ) : ℂ) := by
      rw [Module.End.mem_eigenspace_iff]
      convert hu₀_eig using 2; dsimp only [c, δ]; push_cast; ring
    rwa [hbot, Submodule.mem_bot] at hmem
  have hmax := hop.2.2.1 hS_ne
  let δ₁ : ℝ := ‖A‖ - c
  have hδ₁_gt : δ < δ₁ := by
    dsimp only [δ₁]; have : c + δ = α ^ 2 + 1 / ρ ^ 2 := by dsimp only [c, δ]; ring
    linarith
  obtain ⟨U, hU_mem, hU_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmax.1.2
  have hU_eig : A U = ((c + δ₁ : ℝ) : ℂ) • U := Module.End.mem_eigenspace_iff.1 hU_mem
  exact false_of_eigenvector_gt hδ₁_gt hU_ne (by simpa only [c] using hU_eig)

private lemma le_norm_volterraL2CLM_add_smul_one (μ : ℂ) :
    Real.sqrt (μ.re ^ 2 + 1 / volterraLinearRadius μ ^ 2) ≤
      ‖volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ := by
  let V := volterraL2CLM ℂ
  let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  let T := V + μ • Iop
  let A := T.adjoint ∘L T
  obtain ⟨u₀, hu₀_ne, hu₀_eig⟩ := linearVolterra_eigenvector_exists μ
  let eigVal : ℝ := μ.re ^ 2 + 1 / volterraLinearRadius μ ^ 2
  have hnorm_sq : eigVal * ‖u₀‖ ≤ ‖T‖ ^ 2 * ‖u₀‖ := by
    calc eigVal * ‖u₀‖ = ‖(eigVal : ℂ) • u₀‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ = ‖A u₀‖ := by rw [hu₀_eig]
      _ ≤ ‖A‖ * ‖u₀‖ := A.le_opNorm u₀
      _ = ‖T‖ ^ 2 * ‖u₀‖ := by dsimp only [A]; rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]
  exact Real.sqrt_le_iff.2
    ⟨norm_nonneg T, le_of_mul_le_mul_right hnorm_sq (norm_pos_iff.2 hu₀_ne)⟩

/-- Ransford–Walsh linear-polynomial operator norm: for every
$\mu \in \mathbb{C}$,
$$\|V + \mu I\| = \sqrt{(\mathrm{Re}\,\mu)^2 + \frac{1}{\rho(\mu)^2}},$$
where $\rho(\mu) = \mathrm{volterraLinearRadius}\,\mu$. -/
theorem norm_volterraL2CLM_add_smul_one (μ : ℂ) :
    ‖volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      Real.sqrt (μ.re ^ 2 + 1 / volterraLinearRadius μ ^ 2) :=
  le_antisymm (norm_volterraL2CLM_add_smul_one_le μ) (le_norm_volterraL2CLM_add_smul_one μ)

/-- Explicit specification form of Ransford–Walsh linear-polynomial norm: if $\rho > 0$ solves
$\rho / (1 - (\mathrm{Im}\,\mu)^2 \rho^2) \in (0, \pi)$ and
$\cot(\rho / (1 - (\mathrm{Im}\,\mu)^2 \rho^2)) = (\mathrm{Re}\,\mu)\,\rho$, then
$\|V + \mu I\| = \sqrt{(\mathrm{Re}\,\mu)^2 + 1/\rho^2}$. -/
theorem norm_volterraL2CLM_add_smul_one_eq_of_spec {μ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hφ : ρ / (1 - μ.im ^ 2 * ρ ^ 2) ∈ Set.Ioo 0 Real.pi)
    (hcot : Real.cot (ρ / (1 - μ.im ^ 2 * ρ ^ 2)) = μ.re * ρ) :
    ‖volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      Real.sqrt (μ.re ^ 2 + 1 / ρ ^ 2) := by
  have hrad : volterraLinearRadius μ = ρ := volterraLinearRadius_eq_iff.2 ⟨hρ, hφ, hcot⟩
  rw [norm_volterraL2CLM_add_smul_one, hrad]

/-- Conjugation symmetry of `‖V + μ I‖`: `‖V + (star μ) • 1‖ = ‖V + μ • 1‖`. -/
theorem norm_volterraL2CLM_add_star_smul_one (μ : ℂ) :
    ‖volterraL2CLM ℂ + star μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      ‖volterraL2CLM ℂ + μ • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ := by
  rw [norm_volterraL2CLM_add_smul_one, norm_volterraL2CLM_add_smul_one,
    volterraLinearRadius_conj]
  simp

end LinearNormTheorem

/-! ### 3. Imaginary-axis norm (`T:imagnorm`), Halmos recovery, and strict bound (`T:strict`) -/

section ImagAxisAndStrict

/-- Ransford–Walsh imaginary-axis norm: for every $\beta \in \mathbb{R}$,
$$\|V + i\beta I\| = \frac{1}{\pi} + \sqrt{\beta^2 + \frac{1}{\pi^2}}.$$ -/
theorem norm_volterraL2CLM_add_I_mul_smul_one (β : ℝ) :
    ‖volterraL2CLM ℂ + (Complex.I * (β : ℂ)) •
        (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      1 / Real.pi + Real.sqrt (β ^ 2 + 1 / Real.pi ^ 2) := by
  let μ : ℂ := Complex.I * (β : ℂ)
  have hre : μ.re = 0 := by simp [μ]
  have him : μ.im = β := by simp [μ]
  let ρ : ℝ := volterraLinearRadius μ
  have hρ0 : 0 < ρ := volterraLinearRadius_pos μ
  have hβρ : β ^ 2 * ρ ^ 2 < 1 := by simpa [him] using volterraLinearRadius_sq_mul_im_sq_lt_one μ
  let φ : ℝ := ρ / (1 - β ^ 2 * ρ ^ 2)
  have hφ_mem : φ ∈ Set.Ioo 0 Real.pi := by simpa [him] using volterraLinearRadius_angle_mem_Ioo μ
  have hcot : Real.cot φ = 0 := by
    simpa [hre, him, zero_mul] using cot_volterraLinearRadius_angle_eq μ
  have hcos : Real.cos φ = 0 := by
    rw [Real.cot_eq_cos_div_sin] at hcot
    exact (div_eq_zero_iff.1 hcot).resolve_right
      (Real.sin_pos_of_pos_of_lt_pi hφ_mem.1 hφ_mem.2).ne'
  have hφ_eq : φ = Real.pi / 2 := by
    rcases lt_trichotomy φ (Real.pi / 2) with hlt | heq | hgt
    · exact False.elim ((Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ_mem.1], hlt⟩).ne' hcos)
    · exact heq
    · have hpos := Real.cos_pos_of_mem_Ioo (x := Real.pi - φ)
        ⟨by linarith [hφ_mem.2, Real.pi_pos], by linarith⟩
      rw [Real.cos_pi_sub, hcos, neg_zero] at hpos; exact False.elim (lt_irrefl 0 hpos)
  have hquad_lin : 1 / ρ = 2 / Real.pi + β ^ 2 * ρ := by
    have hden : 1 - β ^ 2 * ρ ^ 2 ≠ 0 := (sub_pos.2 hβρ).ne'
    have hmul : ρ / (1 - β ^ 2 * ρ ^ 2) = Real.pi / 2 := hφ_eq
    rw [div_eq_iff hden] at hmul
    field_simp [hρ0.ne', Real.pi_pos.ne']
    linarith [hmul]
  have hdiff_pos : 0 < 1 / ρ - 1 / Real.pi := by
    have hnn : 0 ≤ β ^ 2 * ρ := mul_nonneg (sq_nonneg β) hρ0.le
    have h1 : 0 < 1 / Real.pi := by positivity
    have h2 : 2 / Real.pi = 2 * (1 / Real.pi) := by ring
    linarith [hquad_lin]
  have hsq : (1 / ρ - 1 / Real.pi) ^ 2 = β ^ 2 + 1 / Real.pi ^ 2 := by
    have hmul : (1 / ρ) * (1 / ρ - 2 / Real.pi) = β ^ 2 := by
      rw [show 1 / ρ - 2 / Real.pi = β ^ 2 * ρ by linarith]; field_simp [hρ0.ne']
    linarith [show (1 / ρ - 1 / Real.pi) ^ 2 =
      (1 / ρ) * (1 / ρ - 2 / Real.pi) + 1 / Real.pi ^ 2 by ring]
  have hsqrt : 1 / ρ - 1 / Real.pi = Real.sqrt (β ^ 2 + 1 / Real.pi ^ 2) := by
    rw [← Real.sqrt_sq hdiff_pos.le, hsq]
  rw [norm_volterraL2CLM_add_smul_one μ, hre, zero_pow two_ne_zero, zero_add,
    Real.sqrt_div' _ (sq_nonneg ρ), Real.sqrt_one, Real.sqrt_sq hρ0.le]
  change 1 / ρ = 1 / Real.pi + Real.sqrt (β ^ 2 + 1 / Real.pi ^ 2)
  linarith

/-- Recovery of Halmos's norm `‖volterraL2CLM ℂ‖ = 2 / Real.pi` (`MeasureTheory.norm_volterraL2CLM`)
at $\beta = 0$ from `norm_volterraL2CLM_add_I_mul_smul_one`. -/
theorem norm_volterraL2CLM_complex_of_imagnorm : ‖volterraL2CLM ℂ‖ = 2 / Real.pi := by
  have h0 := norm_volterraL2CLM_add_I_mul_smul_one 0
  simp only [Complex.ofReal_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_one,
    Real.sqrt_sq Real.pi_pos.le] at h0
  have hzero : (0 : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) = 0 :=
    zero_smul ℂ (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  rw [hzero, add_zero, ← add_div, one_add_one_eq_two] at h0
  exact h0

/-- Ransford–Walsh strict positivity: $\|I + \nu V\| > 1$ for every
$\nu \in \mathbb{C} \setminus \{0\}$. -/
theorem one_lt_norm_one_add_smul_volterraL2CLM {ν : ℂ} (hν : ν ≠ 0) :
    1 < ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) + ν • volterraL2CLM ℂ‖ := by
  let V := volterraL2CLM ℂ
  let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  let μ : ℂ := ν⁻¹
  have hfac : Iop + ν • V = ν • (V + μ • Iop) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hν, one_smul, add_comm]
  rw [hfac, norm_smul, norm_volterraL2CLM_add_smul_one μ]
  have hρ0 : 0 < volterraLinearRadius μ := volterraLinearRadius_pos μ
  have him_lt : μ.im ^ 2 < 1 / volterraLinearRadius μ ^ 2 :=
    (lt_div_iff₀ (sq_pos_of_pos hρ0)).2 (volterraLinearRadius_sq_mul_im_sq_lt_one μ)
  have hnorm_μ : ‖μ‖ = Real.sqrt (μ.re ^ 2 + μ.im ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg μ), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq,
      ← sq]
  have hlt : ‖μ‖ < Real.sqrt (μ.re ^ 2 + 1 / volterraLinearRadius μ ^ 2) := by
    rw [hnorm_μ]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  calc 1 = ‖ν‖ * ‖μ‖ := by rw [← norm_mul, mul_inv_cancel₀ hν, norm_one]
    _ < ‖ν‖ * Real.sqrt (μ.re ^ 2 + 1 / volterraLinearRadius μ ^ 2) :=
        mul_lt_mul_of_pos_left hlt (norm_pos_iff.2 hν)

end ImagAxisAndStrict

end Papers.arxiv_2206_09947

end
