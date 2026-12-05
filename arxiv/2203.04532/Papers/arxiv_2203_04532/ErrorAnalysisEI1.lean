module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lili Ju, Xiao Li, and Zhonghua Qiao, "Generalized SAV-Exponential Integrator Schemes for
Allen--Cahn Type Gradient Flows", arXiv:2203.04532, https://arxiv.org/abs/2203.04532
(journal version: SIAM Journal on Numerical Analysis (2022), DOI: 10.1137/21M1446496).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_04532.ErrorAnalysisHelpers
public import Papers.arxiv_2203_04532.Schemes

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Temporal Error Analysis of GSAV-EI1 and GSAV-EI2 Predictor Estimate

This module formalizes the first-order GSAV-EI1 temporal convergence theory and the second-order
GSAV-EI2 predictor error bound from Section 3.1.2 and Appendix B of `arXiv:2203.04532`:

1. **Lemma 3.6**: uniform-in-`(v, r)` local Lipschitz estimates for
   $g(v, r) f(v)$ and $N_\kappa^{\mathrm{ref}}(v, r)$ on $\{v \mid \|v\|_\infty \le \beta\} \times
   [S_{\min}, S_{\max}]$, together with the concrete $\tau$-independent Lipschitz estimate
   `gsavEI1_nonlinear_lipschitz` along `gsavEI1Iter`.
2. **ODE Equivalence and Truncation Residuals**:
   `etd1_eqv`, the exact truncation residuals `gsavEI1TruncU` and
   `gsavEI1TruncS`, the Duhamel step identity for $u_{h,e}$, the scalar identity
   , and uniform $O(\tau)$ truncation bounds .
3. **Theorem 3.7**: `gsavEI1_error_estimate` and its
   floor-index form `gsavEI1_error_estimate_of_le_floor`, proving optimal
   first-order temporal convergence $\|u^n - u_{h,e}(t_n)\| + |s^n - E_{1h}(u_{h,e}(t_n))| \le
   C_{h,1} \tau$.
4. **Lemma 3.13 / Appendix B**:
   `gsavEI2_pred_error_sq_le` and
   `gsavEI2_pred_error_sq_le_of_le_floor`, bounding the GSAV-EI2 predictor error
   $\|\widetilde{e}_u^{n+1}\|^2 + |\widetilde{e}_s^{n+1}|^2$.

## Main declarations

* `gsav_nonlinear_lipschitz`,
  `discL2Norm_gsavNonlinearOp_sub_le`,
  `gsavEI1_nonlinear_lipschitz`,
  `gsavEI1_nonlinear_lipschitz_of_le_floor`.
* `etd1_eqv`,
  `gsavEI1TruncU`, `gsavEI1TruncS`,
  `gsavEI1TruncU_ode`, `duhamel_step_semidiscrete`,
  `gsavEI1TruncS_step_eq`, `gsavEI1_trunc_error_bounds`.
* `gsavEI1_error_estimate`,
  `gsavEI1_error_estimate_of_le_floor`.
* `gsavEI2_pred_error_sq_le`,
  `gsavEI2_pred_error_sq_le_of_le_floor`.

## Source correspondence

* `GSAV-EI_f.tex` (`arXiv:2203.04532`):
  * Section 3.1.2, Eqs. (3.13)--(3.16): `etd1_eqv`, `gsavEI1TruncU`,
    `gsavEI1TruncS`, `gsavEI1TruncU_ode`,
    `duhamel_step_semidiscrete`, `gsavEI1TruncS_step_eq`,
    `gsavEI1_trunc_error_bounds`.
  * Lemma 3.6: `gsav_nonlinear_lipschitz`,
    `gsavEI1_nonlinear_lipschitz`,
    `gsavEI1_nonlinear_lipschitz_of_le_floor`.
  * Theorem 3.7 (, Eq. (3.18) ):
    `gsavEI1_error_estimate`, `gsavEI1_error_estimate_of_le_floor`.
  * Lemma 3.13 / Appendix B (, Eq. (3.37) ):
    `gsavEI2_pred_error_sq_le`,
    `gsavEI2_pred_error_sq_le_of_le_floor`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2203_04532

open NumericalAnalysis

/-! ### 1. Lemma 3.6: Uniform Local Lipschitz Estimate -/

section Lemma34

variable {M : ℕ} [NeZero M]

/-- General uniform-in-`(v, r)` Lipschitz bound for $(v, r) \mapsto g(v, r) f(v)$ on
$\{v \mid \|v\|_\infty \le \beta\} \times [S_{\min}, S_{\max}]$. -/
theorem gsav_nonlinear_lipschitz {h β S_min S_max : ℝ}
    (hh : 0 ≤ h) (hβ : 0 ≤ β) (hS : S_min ≤ S_max) {F f σ : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 1 f) (hσ : IsGSAVSigma σ) :
    ∃ C_g > 0, ∀ (v₁ v₂ : ZMod M × ZMod M → ℝ) (r₁ r₂ : ℝ),
      discLinfNorm v₁ ≤ β → discLinfNorm v₂ ≤ β →
      r₁ ∈ Set.Icc S_min S_max → r₂ ∈ Set.Icc S_min S_max →
      discL2Norm h (fun p ↦
          gsavFactor h F σ v₁ r₁ * f (v₁ p) - gsavFactor h F σ v₂ r₂ * f (v₂ p)) ≤
        C_g * (discL2Norm h (v₁ - v₂) + |r₁ - r₂|) := by
  simpa only [gsavFactor_def] using
    exists_sav_nonlinear_lipschitz (M := M) hh hβ hS hF hf hσ.pos hσ.contDiff

/-- Discrete-$L^2$ Lipschitz estimate for the stabilized operator $N_\kappa^{\mathrm{ref}}$ when
$0 \le g(u_{\mathrm{ref}}, s_{\mathrm{ref}}) \le G^*$ and $0 \le \kappa$:
$\|N_\kappa^{\mathrm{ref}}(v_1, r_1) - N_\kappa^{\mathrm{ref}}(v_2, r_2)\| \le
(C_g + G^* \kappa) \|v_1 - v_2\| + C_g |r_1 - r_2|$. -/
theorem discL2Norm_gsavNonlinearOp_sub_le {h κ G_up C_g : ℝ}
    (hκ : 0 ≤ κ) {F f σ : ℝ → ℝ}
    {u_ref v₁ v₂ : ZMod M × ZMod M → ℝ} {s_ref r₁ r₂ : ℝ}
    (hg_nn : 0 ≤ gsavFactor h F σ u_ref s_ref)
    (hg_up : gsavFactor h F σ u_ref s_ref ≤ G_up)
    (hnonlin : discL2Norm h (fun p ↦
        gsavFactor h F σ v₁ r₁ * f (v₁ p) - gsavFactor h F σ v₂ r₂ * f (v₂ p)) ≤
      C_g * (discL2Norm h (v₁ - v₂) + |r₁ - r₂|)) :
    discL2Norm h (gsavNonlinearOp h F f σ κ u_ref s_ref v₁ r₁ -
        gsavNonlinearOp h F f σ κ u_ref s_ref v₂ r₂) ≤
      (C_g + G_up * κ) * discL2Norm h (v₁ - v₂) + C_g * |r₁ - r₂| := by
  have hsplit : gsavNonlinearOp h F f σ κ u_ref s_ref v₁ r₁ -
      gsavNonlinearOp h F f σ κ u_ref s_ref v₂ r₂ =
      (fun p ↦ gsavFactor h F σ v₁ r₁ * f (v₁ p) - gsavFactor h F σ v₂ r₂ * f (v₂ p)) +
        (κ * gsavFactor h F σ u_ref s_ref) • (v₁ - v₂) := by
    ext p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gsavNonlinearOp_apply]
    ring
  rw [hsplit]
  have htri := discL2Norm_add_le h
    (fun p ↦ gsavFactor h F σ v₁ r₁ * f (v₁ p) - gsavFactor h F σ v₂ r₂ * f (v₂ p))
    ((κ * gsavFactor h F σ u_ref s_ref) • (v₁ - v₂))
  rw [discL2Norm_smul, abs_of_nonneg (mul_nonneg hκ hg_nn)] at htri
  have hlin : κ * gsavFactor h F σ u_ref s_ref * discL2Norm h (v₁ - v₂) ≤
      G_up * κ * discL2Norm h (v₁ - v₂) := by
    rw [mul_comm κ (gsavFactor h F σ u_ref s_ref)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg_up hκ)
      (discL2Norm_nonneg _ _)
  linarith

private lemma floor_le_iff_mul_le {T τ : ℝ} (hτ : 0 < τ) (hT : 0 < T) {n : ℕ} :
    n ≤ Nat.floor (T / τ) → (n : ℝ) * τ ≤ T := fun hn ↦
  (le_div_iff₀ hτ).mp ((Nat.le_floor_iff (div_nonneg hT.le hτ.le)).mp hn)

private lemma neg_bulkEnergyBound_le_discEnergy (h ε β : ℝ)
    {F : ℝ → ℝ} (hF : Continuous F) {uInit : ZMod M × ZMod M → ℝ}
    (hu0 : discLinfNorm uInit ≤ β) :
    -bulkEnergyBound M h β F ≤ discEnergy h ε F uInit := by
  have hbulk := (abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF hu0)).1
  rw [discEnergy_def]
  have hgrad_nn : 0 ≤ (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h uInit) ^ 2 := by positivity
  linarith

private lemma mem_Icc_of_exact_sol {h ε β T : ℝ} {F f : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β))
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (hu_e0 : u_e 0 = uInit) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    discLinfNorm (u_e t) ≤ β ∧
      bulkEnergy h F (u_e t) ∈ Set.Icc (-bulkEnergyBound M h β F) (bulkEnergyBound M h β F) := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hlinf : discLinfNorm (u_e t) ≤ β :=
    discLinfNorm_le_of_isSemidiscreteSolutionOn hf hfβ hfnβ hu_e (hu_e0 ▸ hu0) t ht
  exact ⟨hlinf, abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF_cont hlinf)⟩

/-- Concrete uniform local Lipschitz estimate for GSAV-EI1: there exists a $\tau$-independent
constant $C_g > 0$ such that
$\|g(u^n, s^n) f(u^n) - g(u_{h,e}(t_n), s_{h,e}(t_n)) f(u_{h,e}(t_n))\| \le
C_g (\|e_u^n\| + |e_s^n|)$ for all $\tau > 0$ and $n \tau \le T$. -/
theorem gsavEI1_nonlinear_lipschitz {h ε κ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hσ : IsGSAVSigma σ)
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (hu_e0 : u_e 0 = uInit) :
    ∃ C_g > 0, ∀ τ : ℝ, 0 < τ → ∀ n : ℕ, (n : ℝ) * τ ≤ T →
      let st := gsavEI1Iter h ε κ τ F f σ uInit n
      let t_n := (n : ℝ) * τ
      let s_en := bulkEnergy h F (u_e t_n)
      discL2Norm h (fun p ↦
          gsavFactor h F σ st.1 st.2 * f (st.1 p) -
            gsavFactor h F σ (u_e t_n) s_en * f (u_e t_n p)) ≤
        C_g * (discL2Norm h (st.1 - u_e t_n) + |st.2 - s_en|) := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  let S_min := min (gsavEI1SLower h ε β κ T F f σ uInit) (-bulkEnergyBound M h β F)
  let S_max := max (discEnergy h ε F uInit) (bulkEnergyBound M h β F)
  have hB_nn : 0 ≤ bulkEnergyBound M h β F := bulkEnergyBound_nonneg M h hβ.le F
  have hS : S_min ≤ S_max :=
    (min_le_right _ _).trans ((neg_le_self hB_nn).trans (le_max_right _ _))
  obtain ⟨C_g, hC_g, hlip⟩ :=
    gsav_nonlinear_lipschitz (M := M) hh.le hβ.le hS hF hf hσ
  refine ⟨C_g, hC_g, fun τ hτ n hn ↦ ?_⟩
  have htn_mem : (n : ℝ) * τ ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le, hn⟩
  obtain ⟨hue_inf, hue_E⟩ := mem_Icc_of_exact_sol hF hf hfβ hfnβ hu0 hu_e hu_e0 htn_mem
  have hun_inf : discLinfNorm (gsavEI1Iter h ε κ τ F f σ uInit n).1 ≤ β :=
    gsavEI1_mbp (F := F) hβ hτ.le hσ.pos hf hfβ hfnβ hκ hu0 n
  have hsn_lo := (gsavEI1_s_and_g_bounds (ε := ε) (F := F)
    hh hβ hκpos hτ hσ hf hF_cont hfβ hfnβ hκ hu0 hn).1
  have hsn_hi := gsavEI1_s_le_discEnergy (ε := ε) (F := F) (f := f) hh.ne' hκpos hτ hσ.pos uInit n
  have hsn_mem : (gsavEI1Iter h ε κ τ F f σ uInit n).2 ∈ Set.Icc S_min S_max :=
    ⟨(min_le_left _ _).trans hsn_lo, hsn_hi.trans (le_max_left _ _)⟩
  have hsen_mem : bulkEnergy h F (u_e ((n : ℝ) * τ)) ∈ Set.Icc S_min S_max :=
    ⟨(min_le_right _ _).trans hue_E.1, hue_E.2.trans (le_max_right _ _)⟩
  exact hlip _ _ _ _ hun_inf hue_inf hsn_mem hsen_mem

/-- Floor-index form of the uniform GSAV-EI1 local Lipschitz estimate for
$0 \le n \le \lfloor T / \tau \rfloor$. -/
theorem gsavEI1_nonlinear_lipschitz_of_le_floor {h ε κ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hT : 0 < T) (hσ : IsGSAVSigma σ)
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (hu_e0 : u_e 0 = uInit) :
    ∃ C_g > 0, ∀ τ : ℝ, 0 < τ → ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
      let st := gsavEI1Iter h ε κ τ F f σ uInit n
      let t_n := (n : ℝ) * τ
      let s_en := bulkEnergy h F (u_e t_n)
      discL2Norm h (fun p ↦
          gsavFactor h F σ st.1 st.2 * f (st.1 p) -
            gsavFactor h F σ (u_e t_n) s_en * f (u_e t_n p)) ≤
        C_g * (discL2Norm h (st.1 - u_e t_n) + |st.2 - s_en|) := by
  obtain ⟨C_g, hC_g, hlip⟩ := gsavEI1_nonlinear_lipschitz hh hβ hκpos hσ hF hf hfβ hfnβ hκ
    hu0 hu_e hu_e0
  exact ⟨C_g, hC_g, fun τ hτ n hn ↦ hlip τ hτ n (floor_le_iff_mul_le hτ hT hn)⟩

end Lemma34

/-! ### 2. ODE Equivalence, Semidiscrete Regularity, and Truncation Residuals -/

section EquivalenceAndTruncation

private lemma continuous_exp_smul_mulVec_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (v : ι → ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • L) *ᵥ v := by
  open scoped Matrix.Norms.Operator in
  have hA : Continuous fun s : ℝ ↦ NormedSpace.exp (s • L) :=
    (differentiable_exp_smul_const ℝ L).continuous
  exact continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦ (hA.matrix_elem i j).mul continuous_const

/-- Exact ODE equivalence: the exponential-integrator trajectory
$w(\theta) = e^{-\theta L} u_0 + \theta \varphi_1(-\theta L) N$ solves
$w'(\theta) + L w(\theta) = N$ for all $\theta \in \mathbb{R}$ with $w(0) = u_0$. -/
theorem etd1_eqv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (u0 N : ι → ℝ) :
    let w : ℝ → ι → ℝ := fun θ ↦
      NormedSpace.exp (-θ • L) *ᵥ u0 + θ • (NumericalAnalysis.phiSeries 1 (-θ • L) *ᵥ N)
    (∀ θ : ℝ, HasDerivAt w (-(L *ᵥ w θ) + N) θ) ∧ w 0 = u0 := by
  intro w
  refine ⟨fun θ ↦ ?_, by simp [w]⟩
  let G : ℝ → ι → ℝ := fun θ ↦ u0 + ∫ s in (0 : ℝ)..θ, NormedSpace.exp (s • L) *ᵥ N
  have hG_deriv : ∀ r : ℝ, HasDerivAt G (NormedSpace.exp (r • L) *ᵥ N) r := fun r ↦ by
    have hc := continuous_exp_smul_mulVec_const L N
    simpa only [G] using (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 r) (hc.stronglyMeasurableAtFilter volume (𝓝 r))
      hc.continuousAt).const_add u0
  have hw_eq : w = fun r : ℝ ↦ NormedSpace.exp (-r • L) *ᵥ G r := by
    ext r i
    have hv : NormedSpace.exp (-r • L) *ᵥ G r =
        NormedSpace.exp (-r • L) *ᵥ u0 +
          ∫ s in (0 : ℝ)..r, NormedSpace.exp (-(r - s) • L) *ᵥ N := by
      dsimp only [G]
      rw [Matrix.mulVec_add]
      congr 1
      let T : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
        { toLinearMap := Matrix.mulVecLin (NormedSpace.exp (-r • L))
          cont := continuous_pi fun p ↦
            continuous_finsetSum _ fun q _ ↦ continuous_const.mul (continuous_apply q) }
      have hint : IntervalIntegrable (fun s : ℝ ↦ NormedSpace.exp (s • L) *ᵥ N) volume 0 r :=
        (continuous_exp_smul_mulVec_const L N).intervalIntegrable 0 r
      change T (∫ s in (0 : ℝ)..r, NormedSpace.exp (s • L) *ᵥ N) = _
      rw [← T.intervalIntegral_comp_comm hint]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change NormedSpace.exp (-r • L) *ᵥ (NormedSpace.exp (s • L) *ᵥ N) = _
      rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
        (((Commute.refl L).smul_left (-r)).smul_right s), ← add_smul,
        show -r + s = -(r - s) by ring]
    dsimp only [w]
    rw [hv, duhamel_const_forcing_eq L r N]
  rw [hw_eq]
  open scoped Matrix.Norms.Operator in
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • L))
      ((-L) * NormedSpace.exp (-θ • L)) θ := by
    have h0 := (hasDerivAt_exp_smul_const' L (-θ)).scomp θ (hasDerivAt_id θ).neg
    refine h0.congr_deriv ?_
    have hcomm : Commute L (NormedSpace.exp (-θ • L)) :=
      ((Commute.refl L).smul_right (-θ)).exp_right
    calc (-1 : ℝ) • (L * NormedSpace.exp (-θ • L))
        = -(L * NormedSpace.exp (-θ • L)) := by rw [neg_smul, one_smul]
      _ = -(NormedSpace.exp (-θ • L) * L) := by rw [hcomm.eq]
      _ = (-L) * NormedSpace.exp (-θ • L) := by rw [Matrix.neg_mul, ← hcomm.eq]
  have hG_θ := hasDerivAt_pi.mp (hG_deriv θ)
  rw [hasDerivAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : ι, NormedSpace.exp (-s • L) i j * G s j)
      (∑ j : ι, (((-L) * NormedSpace.exp (-θ • L)) i j * G θ j +
        NormedSpace.exp (-θ • L) i j * (NormedSpace.exp (θ • L) *ᵥ N) j)) θ := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    open scoped Matrix.Norms.Operator in
    let e : Matrix ι ι ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun A ↦ A i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl },
        cont := continuous_id.matrix_elem i j }
    exact (e.hasFDerivAt.comp_hasDerivAt θ hexp_deriv).mul (hG_θ j)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have ht1 : ∑ j : ι, ((-L) * NormedSpace.exp (-θ • L)) i j * G θ j =
      -(L *ᵥ (NormedSpace.exp (-θ • L) *ᵥ G θ)) i := by
    change (((-L) * NormedSpace.exp (-θ • L)) *ᵥ G θ) i = _
    rw [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Pi.neg_apply]
  have ht2 : ∑ j : ι, NormedSpace.exp (-θ • L) i j * (NormedSpace.exp (θ • L) *ᵥ N) j = N i := by
    change (NormedSpace.exp (-θ • L) *ᵥ (NormedSpace.exp (θ • L) *ᵥ N)) i = N i
    rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl L).smul_left (-θ)).smul_right θ), ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, Matrix.one_mulVec]
  rw [ht1, ht2]
  rfl

variable {M : ℕ} [NeZero M]

/-- First-order GSAV-EI1 spatial-semidiscrete truncation residual $R_{1u}^n(\theta)$,
parameterized by an arbitrary reference feedback factor $g_{\mathrm{ref}}$. -/
noncomputable def gsavEI1TruncU (h : ℝ) (F f σ : ℝ → ℝ) (κ g_ref : ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (t_n θ : ℝ) : ZMod M × ZMod M → ℝ :=
  fun p ↦
    gsavFactor h F σ (u_e (t_n + θ)) (bulkEnergy h F (u_e (t_n + θ))) * f (u_e (t_n + θ) p) -
      gsavFactor h F σ (u_e t_n) (bulkEnergy h F (u_e t_n)) * f (u_e t_n p) +
      κ * g_ref * (u_e (t_n + θ) p - u_e t_n p)

theorem gsavEI1TruncU_def (h : ℝ) (F f σ : ℝ → ℝ) (κ g_ref : ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (t_n θ : ℝ) :
    gsavEI1TruncU h F f σ κ g_ref u_e t_n θ = fun p ↦
      gsavFactor h F σ (u_e (t_n + θ)) (bulkEnergy h F (u_e (t_n + θ))) * f (u_e (t_n + θ) p) -
        gsavFactor h F σ (u_e t_n) (bulkEnergy h F (u_e t_n)) * f (u_e t_n p) +
        κ * g_ref * (u_e (t_n + θ) p - u_e t_n p) := rfl

/-- First-order GSAV-EI1 scalar-auxiliary truncation residual $R_{1s}^n$. -/
noncomputable def gsavEI1TruncS (h τ : ℝ) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (t_n : ℝ) : ℝ :=
  τ⁻¹ * (bulkEnergy h F (u_e (t_n + τ)) - bulkEnergy h F (u_e t_n) +
    gsavFactor h F σ (u_e t_n) (bulkEnergy h F (u_e t_n)) *
      discInner h (fun p ↦ f (u_e t_n p)) (u_e (t_n + τ) - u_e t_n))

theorem gsavEI1TruncS_def (h τ : ℝ) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (t_n : ℝ) :
    gsavEI1TruncS h τ F f σ u_e t_n =
      τ⁻¹ * (bulkEnergy h F (u_e (t_n + τ)) - bulkEnergy h F (u_e t_n) +
        gsavFactor h F σ (u_e t_n) (bulkEnergy h F (u_e t_n)) *
          discInner h (fun p ↦ f (u_e t_n p)) (u_e (t_n + τ) - u_e t_n)) := rfl

private lemma gsavEI1TruncU_eq_of_ne_zero {h : ℝ} {F f σ : ℝ → ℝ} (hσ : ∀ x, σ x ≠ 0)
    (κ g_ref : ℝ) (u_e : ℝ → ZMod M × ZMod M → ℝ) (t_n θ : ℝ) :
    gsavEI1TruncU h F f σ κ g_ref u_e t_n θ =
      (fun p ↦ f (u_e (t_n + θ) p) - f (u_e t_n p)) + (κ * g_ref) • (u_e (t_n + θ) - u_e t_n) := by
  ext p
  rw [gsavEI1TruncU_def, gsavFactor_self_bulkEnergy (hσ _), gsavFactor_self_bulkEnergy (hσ _)]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, one_mul]

/-- Continuity of $\theta \mapsto R_{1u}^n(\theta)$ on $[0, \tau]$ for a semidiscrete solution
`u_e` with $t_n, t_n + \tau \in [0, T]$. -/
theorem continuousOn_gsavEI1TruncU {h ε T κ g_ref : ℝ} {F f σ : ℝ → ℝ}
    (hσ : ∀ x, σ x ≠ 0) (hf : Continuous f)
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    {t_n τ : ℝ} (htn : t_n ∈ Set.Icc 0 T) (htnτ : t_n + τ ∈ Set.Icc 0 T) :
    ContinuousOn (gsavEI1TruncU h F f σ κ g_ref u_e t_n) (Set.Icc 0 τ) := by
  have heq : gsavEI1TruncU h F f σ κ g_ref u_e t_n = fun θ ↦
      (fun p ↦ f (u_e (t_n + θ) p) - f (u_e t_n p)) + (κ * g_ref) • (u_e (t_n + θ) - u_e t_n) :=
    funext fun θ ↦ gsavEI1TruncU_eq_of_ne_zero hσ κ g_ref u_e t_n θ
  rw [heq]
  have hcont_u : ContinuousOn (fun θ ↦ u_e (t_n + θ)) (Set.Icc 0 τ) := fun θ hθ ↦
    (hu_e (t_n + θ) ⟨by linarith [htn.1, hθ.1], by linarith [htnτ.2, hθ.2]⟩).continuousAt.comp
      (continuousAt_const.add continuousAt_id) |>.continuousWithinAt
  refine ContinuousOn.add (continuousOn_pi.mpr fun p ↦ ?_)
    ((continuousOn_const (c := κ * g_ref)).smul (hcont_u.sub (continuousOn_const (c := u_e t_n))))
  exact (hf.comp_continuousOn ((continuous_apply p).comp_continuousOn hcont_u)).sub
    continuousOn_const

/-- Exact semidiscrete truncation ODE: for $t_n + \theta \in [0, T]$,
$w_{h,e}(\theta) = u_{h,e}(t_n + \theta)$ satisfies
$w_{h,e}'(\theta) = -L_\kappa^{\mathrm{ref}} w_{h,e}(\theta) +
N_\kappa^{\mathrm{ref}}(u_{h,e}(t_n), E_{1h}(u_{h,e}(t_n))) + R_{1u}^n(\theta)$. -/
theorem gsavEI1TruncU_ode {h ε T κ : ℝ} {F f σ : ℝ → ℝ} (hσ : ∀ x, σ x ≠ 0)
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (u_ref : ZMod M × ZMod M → ℝ) (s_ref : ℝ) {t_n θ : ℝ} (hmem : t_n + θ ∈ Set.Icc 0 T) :
    let g_ref := gsavFactor h F σ u_ref s_ref
    let L := gsavLinearOp M h ε κ g_ref
    let N := gsavNonlinearOp h F f σ κ u_ref s_ref (u_e t_n) (bulkEnergy h F (u_e t_n))
    HasDerivAt (fun s ↦ u_e (t_n + s))
      (-(L *ᵥ u_e (t_n + θ)) + N + gsavEI1TruncU h F f σ κ g_ref u_e t_n θ) θ := by
  intro g_ref L N
  have hd : HasDerivAt (fun s ↦ u_e (t_n + s))
      (ε ^ 2 • (discreteLaplacian M h *ᵥ u_e (t_n + θ)) + fun p ↦ f (u_e (t_n + θ) p)) θ :=
    (hu_e (t_n + θ) hmem).comp_const_add t_n θ
  refine hd.congr_deriv ?_
  ext p
  have h1 := congrFun (neg_gsavLinearOp_mulVec_add_gsavNonlinearOp (M := M) h ε F f σ κ
    u_ref s_ref (u_e t_n) (bulkEnergy h F (u_e t_n))) p
  simp only [Pi.add_apply, Pi.neg_apply, gsavLinearOp_def, gsavNonlinearOp_apply,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at h1 ⊢
  have hLu : (L *ᵥ u_e (t_n + θ)) p =
      κ * g_ref * u_e (t_n + θ) p - ε ^ 2 * (discreteLaplacian M h *ᵥ u_e (t_n + θ)) p := by
    simp only [L, gsavLinearOp_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hN_val : N p =
      gsavFactor h F σ (u_e t_n) (bulkEnergy h F (u_e t_n)) * f (u_e t_n p) +
        κ * g_ref * u_e t_n p := by
    simp only [N, g_ref, gsavNonlinearOp_apply]
  rw [hLu, hN_val, gsavEI1TruncU_def, gsavFactor_self_bulkEnergy (hσ _),
    gsavFactor_self_bulkEnergy (hσ _)]
  ring

/-- Duhamel integral step identity for the exact semidiscrete solution $u_{h,e}$ on
$[t_n, t_n + \tau]$ ($\tau \ge 0$, $t_n, t_n + \tau \in [0, T]$), together with the increment form
for $u_{h,e}(t_n + \tau) - u_{h,e}(t_n)$. -/
theorem duhamel_step_semidiscrete {h ε T κ : ℝ} {F f σ : ℝ → ℝ} (hσ : ∀ x, σ x ≠ 0)
    (hf : Continuous f) {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (u_ref : ZMod M × ZMod M → ℝ) (s_ref : ℝ) {t_n τ : ℝ} (hτ : 0 ≤ τ)
    (htn : t_n ∈ Set.Icc 0 T) (htnτ : t_n + τ ∈ Set.Icc 0 T) :
    let g_ref := gsavFactor h F σ u_ref s_ref
    let L := gsavLinearOp M h ε κ g_ref
    let N := gsavNonlinearOp h F f σ κ u_ref s_ref (u_e t_n) (bulkEnergy h F (u_e t_n))
    let res := ∫ θ in (0 : ℝ)..τ,
      NormedSpace.exp (-(τ - θ) • L) *ᵥ gsavEI1TruncU h F f σ κ g_ref u_e t_n θ
    u_e (t_n + τ) = NormedSpace.exp (-τ • L) *ᵥ u_e t_n +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N) + res ∧
      u_e (t_n + τ) - u_e t_n = (NormedSpace.exp (-τ • L) - 1) *ᵥ u_e t_n +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N) + res := by
  intro g_ref L N res
  let q : ℝ → ZMod M × ZMod M → ℝ := fun θ ↦ N + gsavEI1TruncU h F f σ κ g_ref u_e t_n θ
  have hq_cont : ContinuousOn q (Set.Icc 0 τ) :=
    continuousOn_const.add (continuousOn_gsavEI1TruncU hσ hf hu_e htn htnτ)
  have hderiv : ∀ θ ∈ Set.Icc 0 τ, HasDerivAt (fun s ↦ u_e (t_n + s))
      (-(L *ᵥ u_e (t_n + θ)) + q θ) θ := fun θ hθ ↦ by
    have hmem : t_n + θ ∈ Set.Icc 0 T := ⟨by linarith [htn.1, hθ.1], by linarith [htnτ.2, hθ.2]⟩
    simpa only [q, add_assoc] using gsavEI1TruncU_ode hσ hu_e u_ref s_ref hmem
  have hduh := duhamel_step_of_hasDerivAt_Icc L hτ hq_cont hderiv
  rw [add_zero] at hduh
  have hint_q : ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L) *ᵥ q θ =
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N) + res := by
    have hrew : (fun θ ↦ NormedSpace.exp (-(τ - θ) • L) *ᵥ q θ) =
        (fun θ ↦ NormedSpace.exp (-(τ - θ) • L) *ᵥ N) +
          (fun θ ↦ NormedSpace.exp (-(τ - θ) • L) *ᵥ gsavEI1TruncU h F f σ κ g_ref u_e t_n θ) :=
      funext fun θ ↦ by simp only [q, Matrix.mulVec_add, Pi.add_apply]
    have hc1 : Continuous fun θ : ℝ ↦ NormedSpace.exp (-(τ - θ) • L) *ᵥ N := by
      open scoped Matrix.Norms.Operator in
      have hA : Continuous fun θ : ℝ ↦ NormedSpace.exp (-(τ - θ) • L) :=
        (differentiable_exp_smul_const ℝ L).continuous.comp (continuous_const.sub continuous_id).neg
      exact continuous_pi fun p ↦
        continuous_finsetSum _ fun r _ ↦ (hA.matrix_elem p r).mul continuous_const
    have hc2 : ContinuousOn (fun θ : ℝ ↦
        NormedSpace.exp (-(τ - θ) • L) *ᵥ gsavEI1TruncU h F f σ κ g_ref u_e t_n θ)
        (Set.Icc 0 τ) := by
      open scoped Matrix.Norms.Operator in
      have hA : Continuous fun θ : ℝ ↦ NormedSpace.exp (-(τ - θ) • L) :=
        (differentiable_exp_smul_const ℝ L).continuous.comp (continuous_const.sub continuous_id).neg
      exact continuousOn_pi.mpr fun p ↦ continuousOn_finsetSum _ fun r _ ↦
        (hA.matrix_elem p r).continuousOn.mul
          ((continuous_apply r).comp_continuousOn (continuousOn_gsavEI1TruncU hσ hf hu_e htn htnτ))
    have hadd : (∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L) *ᵥ N) +
        ∫ θ in (0 : ℝ)..τ,
          NormedSpace.exp (-(τ - θ) • L) *ᵥ gsavEI1TruncU h F f σ κ g_ref u_e t_n θ =
        ∫ θ in (0 : ℝ)..τ,
          (NormedSpace.exp (-(τ - θ) • L) *ᵥ N +
            NormedSpace.exp (-(τ - θ) • L) *ᵥ gsavEI1TruncU h F f σ κ g_ref u_e t_n θ) :=
      (intervalIntegral.integral_add (hc1.intervalIntegrable 0 τ)
        (hc2.intervalIntegrable_of_Icc hτ)).symm
    have hcongr : ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L) *ᵥ q θ =
        (∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L) *ᵥ N) +
          ∫ θ in (0 : ℝ)..τ,
            NormedSpace.exp (-(τ - θ) • L) *ᵥ gsavEI1TruncU h F f σ κ g_ref u_e t_n θ := by
      rw [hadd]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        simp only [q, Matrix.mulVec_add]
    rw [hcongr, duhamel_const_forcing_eq L τ N]
  rw [hint_q, ← add_assoc] at hduh
  refine ⟨hduh, ?_⟩
  rw [hduh, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-- Exact scalar auxiliary identity: for $\tau \ne 0$,
$s_{h,e}(t_n + \tau) - s_{h,e}(t_n) =
-g(u_{h,e}(t_n), s_{h,e}(t_n)) \langle f(u_{h,e}(t_n)), u_{h,e}(t_n + \tau) - u_{h,e}(t_n) \rangle
+ \tau R_{1s}^n$ (which also holds trivially at $\tau = 0$). -/
theorem gsavEI1TruncS_step_eq (h : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (t_n : ℝ) :
    bulkEnergy h F (u_e (t_n + τ)) - bulkEnergy h F (u_e t_n) =
      -gsavFactor h F σ (u_e t_n) (bulkEnergy h F (u_e t_n)) *
          discInner h (fun p ↦ f (u_e t_n p)) (u_e (t_n + τ) - u_e t_n) +
        τ * gsavEI1TruncS h τ F f σ u_e t_n := by
  rw [gsavEI1TruncS_def, mul_inv_cancel_left₀ hτ]
  ring

/-- Uniform $\tau$-, $n$-, and $g_{\mathrm{ref}}$-independent $O(\tau)$ truncation error bounds:
for $0 \le g_{\mathrm{ref}} \le G_{\mathrm{upper}}$, both
$\sup_{\theta \in [0, \tau]} \|R_{1u}^n(\theta)\| \le C_{e,h} \tau$ and
$|R_{1s}^n| \le C_{e,h} \tau$. -/
theorem gsavEI1_trunc_error_bounds {h ε κ T G_upper : ℝ}
    (hh : 0 ≤ h) (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hG : 0 ≤ G_upper)
    {F f σ : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 1 f)
    (hσ : ∀ x, σ x ≠ 0) {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hu_e : IsSemidiscreteSolutionOn h ε f T u_e) :
    ∃ C_eh > 0, ∀ τ t_n g_ref : ℝ,
      0 ≤ τ → t_n ∈ Set.Icc 0 T → t_n + τ ∈ Set.Icc 0 T → g_ref ∈ Set.Icc 0 G_upper →
      (∀ θ ∈ Set.Icc 0 τ, discL2Norm h (gsavEI1TruncU h F f σ κ g_ref u_e t_n θ) ≤ C_eh * τ) ∧
        |gsavEI1TruncS h τ F f σ u_e t_n| ≤ C_eh * τ := by
  have hucd : ContDiffOn ℝ 1 u_e (Set.Icc 0 T) := hu_e.contDiffOn_one hf.continuous
  have hfcd : ContDiffOn ℝ 1 (fun t p ↦ f (u_e t p)) (Set.Icc 0 T) :=
    contDiffOn_comp_grid hf hucd
  obtain ⟨K_u, hK_u, hlip_u⟩ := exists_norm_sub_le_of_contDiffOn_one hT hucd
  obtain ⟨K_f, hK_f, hlip_f⟩ := exists_norm_sub_le_of_contDiffOn_one hT hfcd
  let u' : ℝ → ZMod M × ZMod M → ℝ :=
    fun t ↦ ε ^ 2 • (discreteLaplacian M h *ᵥ u_e t) + fun p ↦ f (u_e t p)
  have hcont_u' : ContinuousOn u' (Set.Icc 0 T) := by
    refine ContinuousOn.add (continuousOn_pi.mpr fun p ↦ ?_) (continuousOn_pi.mpr fun p ↦ ?_)
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact continuousOn_const.mul (continuousOn_finsetSum _ fun q _ ↦
        continuousOn_const.mul ((continuous_apply q).comp_continuousOn hucd.continuousOn))
    · exact hf.continuous.comp_continuousOn
        ((continuous_apply p).comp_continuousOn hucd.continuousOn)
  obtain ⟨B_u', hB_u'⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_u'
  let K_u' := ((M : ℝ) * h) * max B_u' 0
  have hK_u'_nn : 0 ≤ K_u' := mul_nonneg (mul_nonneg (Nat.cast_nonneg M) hh) (le_max_right _ _)
  let Mh_val : ℝ := (M : ℝ) * h
  let C_u_bd := Mh_val * K_f + κ * G_upper * (Mh_val * K_u)
  let C_s_bd := Mh_val * K_f * K_u'
  let C_eh := max 1 (max C_u_bd C_s_bd)
  have hC_eh_pos : 0 < C_eh := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCu_le : C_u_bd ≤ C_eh := (le_max_left _ _).trans (le_max_right _ _)
  have hCs_le : C_s_bd ≤ C_eh := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C_eh, hC_eh_pos, fun τ t_n g_ref hτ htn htnτ hg ↦ ⟨fun θ hθ ↦ ?_, ?_⟩⟩
  · have htθ : t_n + θ ∈ Set.Icc 0 T := ⟨by linarith [htn.1, hθ.1], by linarith [htnτ.2, hθ.2]⟩
    have hrew := gsavEI1TruncU_eq_of_ne_zero (h := h) (F := F) (f := f) hσ κ g_ref u_e t_n θ
    rw [hrew]
    have hdu : discL2Norm h (u_e (t_n + θ) - u_e t_n) ≤ Mh_val * K_u * τ := by
      refine (discL2Norm_le_discLinfNorm_mul hh _).trans ?_
      have hinf : discLinfNorm (u_e (t_n + θ) - u_e t_n) ≤ K_u * τ := by
        rw [discLinfNorm_def]
        exact (hlip_u t_n htn (t_n + θ) htθ).trans (by
          rw [show t_n + θ - t_n = θ by ring, abs_of_nonneg hθ.1]
          exact mul_le_mul_of_nonneg_left hθ.2 hK_u)
      nlinarith [mul_nonneg (Nat.cast_nonneg M) hh]
    have hdf : discL2Norm h (fun p ↦ f (u_e (t_n + θ) p) - f (u_e t_n p)) ≤ Mh_val * K_f * τ := by
      refine (discL2Norm_le_discLinfNorm_mul hh _).trans ?_
      have hinf : discLinfNorm (fun p ↦ f (u_e (t_n + θ) p) - f (u_e t_n p)) ≤ K_f * τ := by
        rw [discLinfNorm_def]
        exact (hlip_f t_n htn (t_n + θ) htθ).trans (by
          rw [show t_n + θ - t_n = θ by ring, abs_of_nonneg hθ.1]
          exact mul_le_mul_of_nonneg_left hθ.2 hK_f)
      nlinarith [mul_nonneg (Nat.cast_nonneg M) hh]
    have hsmul_le : discL2Norm h ((κ * g_ref) • (u_e (t_n + θ) - u_e t_n)) ≤
        κ * G_upper * (Mh_val * K_u * τ) := by
      rw [discL2Norm_smul, abs_of_nonneg (mul_nonneg hκ hg.1)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hg.2 hκ) hdu
        (discL2Norm_nonneg _ _) (mul_nonneg hκ hG)
    have htri := (discL2Norm_add_le h _ _).trans (add_le_add hdf hsmul_le)
    calc discL2Norm h ((fun p ↦ f (u_e (t_n + θ) p) - f (u_e t_n p)) +
          (κ * g_ref) • (u_e (t_n + θ) - u_e t_n))
        ≤ Mh_val * K_f * τ + κ * G_upper * (Mh_val * K_u * τ) := htri
      _ = C_u_bd * τ := by dsimp only [C_u_bd]; ring
      _ ≤ C_eh * τ := mul_le_mul_of_nonneg_right hCu_le hτ
  · rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · simp [gsavEI1TruncS_def]
    · rw [gsavEI1TruncS_def, gsavFactor_self_bulkEnergy (hσ _), one_mul, abs_mul,
        abs_inv, abs_of_pos hτ_pos]
      have hs_cont : ContinuousOn (fun θ ↦ bulkEnergy h F (u_e (t_n + θ))) (Set.Icc 0 τ) := by
        have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
        have h_eq : (fun θ ↦ bulkEnergy h F (u_e (t_n + θ))) =
            fun θ ↦ h ^ 2 * ∑ p : ZMod M × ZMod M, F (u_e (t_n + θ) p) :=
          funext fun θ ↦ bulkEnergy_eq_sum h F (u_e (t_n + θ))
        rw [h_eq]
        refine continuousOn_const.mul (continuousOn_finsetSum _ fun p _ ↦ ?_)
        refine hF_cont.comp_continuousOn ((continuous_apply p).comp_continuousOn ?_)
        exact hucd.continuousOn.comp (continuousOn_const.add continuousOn_id) fun θ hθ ↦
          ⟨by linarith [htn.1, hθ.1], by linarith [htnτ.2, hθ.2]⟩
      have hmem_fn : ∀ θ ∈ Set.Icc 0 τ, t_n + θ ∈ Set.Icc 0 T := fun θ hθ ↦
        ⟨by linarith [htn.1, hθ.1], by linarith [htnτ.2, hθ.2]⟩
      have hint1_integrand : ContinuousOn (fun θ ↦
          -discInner h (fun p ↦ f (u_e (t_n + θ) p)) (u' (t_n + θ))) (Set.Icc 0 τ) := by
        refine ContinuousOn.neg ?_
        simp_rw [discInner_def]
        refine continuousOn_const.mul (continuousOn_finsetSum _ fun p _ ↦ ?_)
        exact ((hf.continuous.comp_continuousOn ((continuous_apply p).comp_continuousOn
          (hucd.continuousOn.comp (continuousOn_const.add continuousOn_id) hmem_fn))).mul
          ((continuous_apply p).comp_continuousOn
            (hcont_u'.comp (continuousOn_const.add continuousOn_id) hmem_fn)))
      have hs_ftc : bulkEnergy h F (u_e (t_n + τ)) - bulkEnergy h F (u_e t_n) =
          ∫ θ in (0 : ℝ)..τ, -discInner h (fun p ↦ f (u_e (t_n + θ) p)) (u' (t_n + θ)) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ
          hs_cont (fun θ hθ ↦ by
            have hmem : t_n + θ ∈ Set.Icc 0 T :=
              ⟨by linarith [htn.1, hθ.1.le], by linarith [htnτ.2, hθ.2.le]⟩
            have hu_d : HasDerivAt (fun s ↦ u_e (t_n + s)) (u' (t_n + θ)) θ :=
              (hu_e (t_n + θ) hmem).comp_const_add t_n θ
            exact hasDerivAt_bulkEnergy h hF hu_d)
          (hint1_integrand.intervalIntegrable_of_Icc hτ)
        rw [add_zero] at h
        exact h.symm
      have hu'_int : IntervalIntegrable (fun θ ↦ u' (t_n + θ)) volume 0 τ :=
        (hcont_u'.comp (continuousOn_const.add continuousOn_id)
          hmem_fn).intervalIntegrable_of_Icc hτ
      have hu_ftc : u_e (t_n + τ) - u_e t_n = ∫ θ in (0 : ℝ)..τ, u' (t_n + θ) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ
          (hucd.continuousOn.comp (continuousOn_const.add continuousOn_id) hmem_fn)
          (fun θ hθ ↦ by
            have hmem : t_n + θ ∈ Set.Icc 0 T :=
              ⟨by linarith [htn.1, hθ.1.le], by linarith [htnτ.2, hθ.2.le]⟩
            exact (hu_e (t_n + θ) hmem).comp_const_add t_n θ)
          hu'_int
        change ∫ θ in (0 : ℝ)..τ, u' (t_n + θ) = u_e (t_n + τ) - u_e (t_n + 0) at h
        rw [add_zero] at h
        exact h.symm
      have hinner_int : discInner h (fun p ↦ f (u_e t_n p)) (u_e (t_n + τ) - u_e t_n) =
          ∫ θ in (0 : ℝ)..τ, discInner h (fun p ↦ f (u_e t_n p)) (u' (t_n + θ)) := by
        rw [hu_ftc, discInner_intervalIntegral_right h _ hu'_int]
      have hint2_integrable : IntervalIntegrable
          (fun θ ↦ discInner h (fun p ↦ f (u_e t_n p)) (u' (t_n + θ))) volume 0 τ := by
        simp_rw [discInner_def]
        have hc_in : ContinuousOn (fun θ ↦ h ^ 2 * ∑ p : ZMod M × ZMod M,
            f (u_e t_n p) * (u' (t_n + θ)) p) (Set.Icc 0 τ) :=
          continuousOn_const.mul (continuousOn_finsetSum _ fun p _ ↦
            continuousOn_const.mul ((continuous_apply p).comp_continuousOn
              (hcont_u'.comp (continuousOn_const.add continuousOn_id) hmem_fn)))
        exact hc_in.intervalIntegrable_of_Icc hτ
      have hcomb : bulkEnergy h F (u_e (t_n + τ)) - bulkEnergy h F (u_e t_n) +
          discInner h (fun p ↦ f (u_e t_n p)) (u_e (t_n + τ) - u_e t_n) =
          ∫ θ in (0 : ℝ)..τ,
            discInner h (fun p ↦ f (u_e t_n p) - f (u_e (t_n + θ) p)) (u' (t_n + θ)) := by
        rw [hs_ftc, hinner_int, ← intervalIntegral.integral_add
          (hint1_integrand.intervalIntegrable_of_Icc hτ) hint2_integrable]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hsub_fn : (fun p ↦ f (u_e t_n p) - f (u_e (t_n + θ) p)) =
            (fun p ↦ f (u_e t_n p)) - (fun p ↦ f (u_e (t_n + θ) p)) := rfl
        rw [hsub_fn, discInner_sub_left]; ring
      have hint_abs : |∫ θ in (0 : ℝ)..τ,
          discInner h (fun p ↦ f (u_e t_n p) - f (u_e (t_n + θ) p)) (u' (t_n + θ))| ≤
          (C_s_bd * τ) * τ := by
        refine (intervalIntegral.abs_integral_le_integral_abs hτ).trans ?_
        have hdiff_cont : ContinuousOn (fun θ ↦
            |discInner h (fun p ↦ f (u_e t_n p) - f (u_e (t_n + θ) p)) (u' (t_n + θ))|)
            (Set.Icc 0 τ) := by
          refine ContinuousOn.abs ?_
          simp_rw [discInner_def]
          refine continuousOn_const.mul (continuousOn_finsetSum _ fun p _ ↦ ?_)
          have hmem_fn : ∀ θ ∈ Set.Icc 0 τ, t_n + θ ∈ Set.Icc 0 T := fun θ hθ ↦
            ⟨by linarith [htn.1, hθ.1], by linarith [htnτ.2, hθ.2]⟩
          exact (continuousOn_const.sub (hf.continuous.comp_continuousOn
            ((continuous_apply p).comp_continuousOn (hucd.continuousOn.comp
              (continuousOn_const.add continuousOn_id) hmem_fn)))).mul
            ((continuous_apply p).comp_continuousOn
              (hcont_u'.comp (continuousOn_const.add continuousOn_id) hmem_fn))
        have hmono := intervalIntegral.integral_mono_on hτ (hdiff_cont.intervalIntegrable_of_Icc hτ)
          (intervalIntegrable_const (μ := volume) (a := 0) (b := τ) (c := C_s_bd * τ))
          fun θ hθ ↦ by
            have htθ : t_n + θ ∈ Set.Icc 0 T :=
              ⟨by linarith [htn.1, hθ.1], by linarith [htnτ.2, hθ.2]⟩
            have hdf : discL2Norm h (fun p ↦ f (u_e t_n p) - f (u_e (t_n + θ) p)) ≤
                Mh_val * K_f * τ := by
              refine (discL2Norm_le_discLinfNorm_mul hh _).trans ?_
              have hinf : discLinfNorm (fun p ↦ f (u_e t_n p) - f (u_e (t_n + θ) p)) ≤ K_f * τ := by
                rw [discLinfNorm_def]
                exact (hlip_f (t_n + θ) htθ t_n htn).trans (by
                  rw [show t_n - (t_n + θ) = -θ by ring, abs_neg, abs_of_nonneg hθ.1]
                  exact mul_le_mul_of_nonneg_left hθ.2 hK_f)
              nlinarith [mul_nonneg (Nat.cast_nonneg M) hh]
            have hu'_bd : discL2Norm h (u' (t_n + θ)) ≤ K_u' := by
              refine (discL2Norm_le_discLinfNorm_mul hh _).trans ?_
              have hinf : discLinfNorm (u' (t_n + θ)) ≤ max B_u' 0 :=
                (hB_u' _ htθ).trans (le_max_left _ _)
              calc discLinfNorm (u' (t_n + θ)) * ((M : ℝ) * h)
                  ≤ max B_u' 0 * ((M : ℝ) * h) :=
                    mul_le_mul_of_nonneg_right hinf (mul_nonneg (Nat.cast_nonneg M) hh)
                _ = K_u' := by dsimp only [K_u']; ring
            calc |discInner h (fun p ↦ f (u_e t_n p) - f (u_e (t_n + θ) p)) (u' (t_n + θ))|
                ≤ discL2Norm h (fun p ↦ f (u_e t_n p) - f (u_e (t_n + θ) p)) *
                    discL2Norm h (u' (t_n + θ)) := abs_discInner_le h _ _
              _ ≤ (Mh_val * K_f * τ) * K_u' := mul_le_mul hdf hu'_bd
                  (discL2Norm_nonneg _ _) (by positivity)
              _ = C_s_bd * τ := by dsimp only [C_s_bd]; ring
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        linarith
      rw [hcomb]
      calc τ⁻¹ * |∫ θ in (0 : ℝ)..τ,
            discInner h (fun p ↦ f (u_e t_n p) - f (u_e (t_n + θ) p)) (u' (t_n + θ))|
          ≤ τ⁻¹ * ((C_s_bd * τ) * τ) := mul_le_mul_of_nonneg_left hint_abs (inv_pos.mpr hτ_pos).le
        _ = C_s_bd * τ := by field_simp [hτ_pos.ne']
        _ ≤ C_eh * τ := mul_le_mul_of_nonneg_right hCs_le hτ

end EquivalenceAndTruncation

/-! ### 3. Shared One-Step Error Identities and Theorem 3.7 -/

section Theorem33

variable {M : ℕ} [NeZero M]

private lemma sq_add_mul_le_two_sq {a b x y : ℝ}
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ a * x + b * y) :
    z ^ 2 ≤ 2 * a ^ 2 * x ^ 2 + 2 * b ^ 2 * y ^ 2 := by
  have h1 : z ^ 2 ≤ (a * x + b * y) ^ 2 := pow_le_pow_left₀ hz0 hz 2
  have h2 : (a * x + b * y) ^ 2 ≤ 2 * (a * x) ^ 2 + 2 * (b * y) ^ 2 := by
    nlinarith [sq_nonneg (a * x - b * y)]
  calc z ^ 2 ≤ 2 * (a * x) ^ 2 + 2 * (b * y) ^ 2 := h1.trans h2
    _ = 2 * a ^ 2 * x ^ 2 + 2 * b ^ 2 * y ^ 2 := by ring

private lemma sq_mul_add_le_two_sq {a x y : ℝ} :
    (a * (x + y)) ^ 2 ≤ 2 * a ^ 2 * x ^ 2 + 2 * a ^ 2 * y ^ 2 := by
  have h2 : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  calc (a * (x + y)) ^ 2 = a ^ 2 * (x + y) ^ 2 := by ring
    _ ≤ a ^ 2 * (2 * x ^ 2 + 2 * y ^ 2) := mul_le_mul_of_nonneg_left h2 ha2
    _ = 2 * a ^ 2 * x ^ 2 + 2 * a ^ 2 * y ^ 2 := by ring

private lemma gsavEI1Step_error_eq {h ε κ τ : ℝ} {F f σ : ℝ → ℝ} (hσ : ∀ x, σ x ≠ 0)
    (hf : Continuous f) {T : ℝ} {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (st : (ZMod M × ZMod M → ℝ) × ℝ) {t_n : ℝ} (hτ : 0 ≤ τ)
    (htn : t_n ∈ Set.Icc 0 T) (htnτ : t_n + τ ∈ Set.Icc 0 T) :
    let g_n := gsavFactor h F σ st.1 st.2
    let L := gsavLinearOp M h ε κ g_n
    let dN := gsavNonlinearOp h F f σ κ st.1 st.2 st.1 st.2 -
      gsavNonlinearOp h F f σ κ st.1 st.2 (u_e t_n) (bulkEnergy h F (u_e t_n))
    let res := ∫ θ in (0 : ℝ)..τ,
      NormedSpace.exp (-(τ - θ) • L) *ᵥ gsavEI1TruncU h F f σ κ g_n u_e t_n θ
    (gsavEI1Step h ε κ τ F f σ st).1 - u_e (t_n + τ) =
      NormedSpace.exp (-τ • L) *ᵥ (st.1 - u_e t_n) +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ dN) - res := by
  intro g_n L dN res
  have hduh := (duhamel_step_semidiscrete (F := F) (κ := κ) hσ hf hu_e st.1 st.2 hτ htn htnτ).1
  rw [gsavEI1Step_def]
  dsimp only
  rw [hduh, Matrix.mulVec_sub, Matrix.mulVec_sub]
  simp only [L, g_n, res, smul_sub]
  abel

private lemma gsavEI1Step_s_error_sub_eq {h ε κ τ : ℝ} (hτ : τ ≠ 0) {F f σ : ℝ → ℝ}
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (st : (ZMod M × ZMod M → ℝ) × ℝ) (t_n : ℝ) :
    let u1 := (gsavEI1Step h ε κ τ F f σ st).1
    let s1 := (gsavEI1Step h ε κ τ F f σ st).2
    let g_n := gsavFactor h F σ st.1 st.2
    let g_en := gsavFactor h F σ (u_e t_n) (bulkEnergy h F (u_e t_n))
    let e0 := st.1 - u_e t_n
    let e1 := u1 - u_e (t_n + τ)
    (s1 - bulkEnergy h F (u_e (t_n + τ))) - (st.2 - bulkEnergy h F (u_e t_n)) =
      -discInner h (fun p ↦ g_n * f (st.1 p) - g_en * f (u_e t_n p)) (u_e (t_n + τ) - u_e t_n) -
        g_n * discInner h (fun p ↦ f (st.1 p)) (e1 - e0) -
        τ * gsavEI1TruncS h τ F f σ u_e t_n := by
  intro u1 s1 g_n g_en e0 e1
  have hs_step : s1 - st.2 = -g_n * discInner h (fun p ↦ f (st.1 p)) (u1 - st.1) := by
    have hst : s1 = st.2 - g_n * discInner h (fun p ↦ f (st.1 p)) (u1 - st.1) := by
      dsimp only [s1, u1, g_n]
      rw [gsavEI1Step_def]
    linarith
  have hs_ex := gsavEI1TruncS_step_eq h hτ F f σ u_e t_n
  have hu_diff : u1 - st.1 = (e1 - e0) + (u_e (t_n + τ) - u_e t_n) := by
    dsimp only [e1, e0]; abel
  have hinner_split : g_n * discInner h (fun p ↦ f (st.1 p)) (u1 - st.1) =
      g_n * discInner h (fun p ↦ f (st.1 p)) (e1 - e0) +
        discInner h (fun p ↦ g_n * f (st.1 p)) (u_e (t_n + τ) - u_e t_n) := by
    rw [hu_diff, discInner_add_right, mul_add]
    congr 1
    have heq : (fun p ↦ g_n * f (st.1 p)) = g_n • (fun p ↦ f (st.1 p)) := rfl
    rw [heq, discInner_smul_left]
  have hinner_en : g_en * discInner h (fun p ↦ f (u_e t_n p)) (u_e (t_n + τ) - u_e t_n) =
      discInner h (fun p ↦ g_en * f (u_e t_n p)) (u_e (t_n + τ) - u_e t_n) := by
    have heq : (fun p ↦ g_en * f (u_e t_n p)) = g_en • (fun p ↦ f (u_e t_n p)) := rfl
    rw [heq, discInner_smul_left]
  have hsub_inner : discInner h (fun p ↦ g_n * f (st.1 p)) (u_e (t_n + τ) - u_e t_n) -
      discInner h (fun p ↦ g_en * f (u_e t_n p)) (u_e (t_n + τ) - u_e t_n) =
      discInner h (fun p ↦ g_n * f (st.1 p) - g_en * f (u_e t_n p)) (u_e (t_n + τ) - u_e t_n) := by
    rw [← discInner_sub_left]; rfl
  linarith

private lemma exact_sol_diff_bound {h ε T : ℝ} (hh : 0 ≤ h) (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : Continuous f) {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hu_e : IsSemidiscreteSolutionOn h ε f T u_e) :
    ∃ K_ue ≥ 0, ∀ t_n τ : ℝ, 0 ≤ τ → t_n ∈ Set.Icc 0 T → t_n + τ ∈ Set.Icc 0 T →
      discL2Norm h (u_e (t_n + τ) - u_e t_n) ≤ K_ue * τ := by
  obtain ⟨K_u, hK_u, hlip_u⟩ :=
    exists_norm_sub_le_of_contDiffOn_one hT (hu_e.contDiffOn_one hf)
  refine ⟨((M : ℝ) * h) * K_u, by positivity, fun t_n τ hτ htn htnτ ↦ ?_⟩
  refine (discL2Norm_le_discLinfNorm_mul hh _).trans ?_
  have hinf : discLinfNorm (u_e (t_n + τ) - u_e t_n) ≤ K_u * τ := by
    rw [discLinfNorm_def]
    exact (hlip_u t_n htn (t_n + τ) htnτ).trans (by
      rw [show t_n + τ - t_n = τ by ring, abs_of_nonneg hτ])
  nlinarith [mul_nonneg (Nat.cast_nonneg M) hh]

private lemma gsavEI1Step_s_abs_sub_le {h ε κ τ F0 G_up C_g K_ue : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (hG : 0 ≤ G_up) (hCg : 0 ≤ C_g)
    {F f σ : ℝ → ℝ} (hf : Continuous f)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (st : (ZMod M × ZMod M → ℝ) × ℝ)
    {β t_n abs_Rs : ℝ} (hβ : 0 < β) (hst_inf : discLinfNorm st.1 ≤ β)
    (hF0_eq : F0 = c0NormOn β f)
    (hg_pos : 0 < gsavFactor h F σ st.1 st.2) (hg_up : gsavFactor h F σ st.1 st.2 ≤ G_up)
    (hlip : discL2Norm h (fun p ↦
        gsavFactor h F σ st.1 st.2 * f (st.1 p) -
          gsavFactor h F σ (u_e t_n) (bulkEnergy h F (u_e t_n)) * f (u_e t_n p)) ≤
      C_g * (discL2Norm h (st.1 - u_e t_n) + |st.2 - bulkEnergy h F (u_e t_n)|))
    (hue_diff : discL2Norm h (u_e (t_n + τ) - u_e t_n) ≤ K_ue * τ)
    (hRs : |gsavEI1TruncS h τ F f σ u_e t_n| ≤ abs_Rs) :
    let u1 := (gsavEI1Step h ε κ τ F f σ st).1
    let s1 := (gsavEI1Step h ε κ τ F f σ st).2
    let e0 := st.1 - u_e t_n
    let e1 := u1 - u_e (t_n + τ)
    let es0 := st.2 - bulkEnergy h F (u_e t_n)
    let es1 := s1 - bulkEnergy h F (u_e (t_n + τ))
    |es1 - es0| ≤
      τ * (C_g * K_ue * (discL2Norm h e0 + |es0|)) +
        (G_up * F0 * ((M : ℝ) * h)) * discL2Norm h (e1 - e0) + τ * abs_Rs := by
  intro u1 s1 e0 e1 es0 es1
  have hs_eq := gsavEI1Step_s_error_sub_eq (h := h) (ε := ε) (κ := κ) (F := F) (f := f) (σ := σ)
    hτ.ne' u_e st t_n
  change es1 - es0 = _ at hs_eq
  rw [hs_eq]
  have hf_st : discL2Norm h (fun p ↦ f (st.1 p)) ≤ F0 * ((M : ℝ) * h) := by
    rw [hF0_eq]
    refine (discL2Norm_le_discLinfNorm_mul hh.le _).trans ?_
    refine mul_le_mul_of_nonneg_right ((discLinfNorm_le_iff (c0NormOn_nonneg hβ.le f)).mpr
      fun p ↦ abs_le_c0NormOn hf.continuousOn
        (abs_le.mp ((abs_apply_le_discLinfNorm st.1 p).trans hst_inf)))
      (mul_nonneg (Nat.cast_nonneg M) hh.le)
  have ht1 : |discInner h (fun p ↦ gsavFactor h F σ st.1 st.2 * f (st.1 p) -
        gsavFactor h F σ (u_e t_n) (bulkEnergy h F (u_e t_n)) * f (u_e t_n p))
        (u_e (t_n + τ) - u_e t_n)| ≤
      τ * (C_g * K_ue * (discL2Norm h e0 + |es0|)) := by
    calc |discInner h _ (u_e (t_n + τ) - u_e t_n)|
        ≤ discL2Norm h (fun p ↦ gsavFactor h F σ st.1 st.2 * f (st.1 p) -
              gsavFactor h F σ (u_e t_n) (bulkEnergy h F (u_e t_n)) * f (u_e t_n p)) *
            discL2Norm h (u_e (t_n + τ) - u_e t_n) := abs_discInner_le h _ _
      _ ≤ (C_g * (discL2Norm h e0 + |es0|)) * (K_ue * τ) :=
          mul_le_mul hlip hue_diff (discL2Norm_nonneg _ _)
            (mul_nonneg hCg (add_nonneg (discL2Norm_nonneg _ _) (abs_nonneg _)))
      _ = τ * (C_g * K_ue * (discL2Norm h e0 + |es0|)) := by ring
  have ht2 : |gsavFactor h F σ st.1 st.2 *
        discInner h (fun p ↦ f (st.1 p)) (e1 - e0)| ≤
      (G_up * F0 * ((M : ℝ) * h)) * discL2Norm h (e1 - e0) := by
    rw [abs_mul, abs_of_pos hg_pos]
    calc gsavFactor h F σ st.1 st.2 * |discInner h (fun p ↦ f (st.1 p)) (e1 - e0)|
        ≤ G_up * (discL2Norm h (fun p ↦ f (st.1 p)) * discL2Norm h (e1 - e0)) :=
          mul_le_mul hg_up (abs_discInner_le h _ _) (abs_nonneg _) hG
      _ ≤ G_up * ((F0 * ((M : ℝ) * h)) * discL2Norm h (e1 - e0)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf_st (discL2Norm_nonneg _ _)) hG
      _ = (G_up * F0 * ((M : ℝ) * h)) * discL2Norm h (e1 - e0) := by ring
  have ht3 : |τ * gsavEI1TruncS h τ F f σ u_e t_n| ≤ τ * abs_Rs := by
    rw [abs_mul, abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_left hRs hτ.le
  calc |-discInner h _ (u_e (t_n + τ) - u_e t_n) -
        gsavFactor h F σ st.1 st.2 * discInner h (fun p ↦ f (st.1 p)) (e1 - e0) -
        τ * gsavEI1TruncS h τ F f σ u_e t_n|
      ≤ |-discInner h _ (u_e (t_n + τ) - u_e t_n) -
          gsavFactor h F σ st.1 st.2 * discInner h (fun p ↦ f (st.1 p)) (e1 - e0)| +
          |τ * gsavEI1TruncS h τ F f σ u_e t_n| := abs_sub _ _
    _ ≤ (|discInner h _ (u_e (t_n + τ) - u_e t_n)| +
          |gsavFactor h F σ st.1 st.2 * discInner h (fun p ↦ f (st.1 p)) (e1 - e0)|) +
          |τ * gsavEI1TruncS h τ F f σ u_e t_n| :=
        add_le_add ((abs_sub _ _).trans (by rw [abs_neg])) le_rfl
    _ ≤ _ := by linarith

/-- Optimal first-order temporal error estimate for the GSAV-EI1 scheme: there exist
$\tau$-independent constants $C_{h,1} > 0$ and $\tau_0 > 0$ such that
$\|u^n - u_{h,e}(t_n)\| + |s^n - E_{1h}(u_{h,e}(t_n))| \le C_{h,1} \tau$ whenever
$0 < \tau \le \tau_0$ and $n \tau \le T$. -/
theorem gsavEI1_error_estimate {h ε κ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hT : 0 < T) (hσ : IsGSAVSigma σ)
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (hu_e0 : u_e 0 = uInit) :
    ∃ C_h1 > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ, (n : ℝ) * τ ≤ T →
      discL2Norm h ((gsavEI1Iter h ε κ τ F f σ uInit n).1 - u_e ((n : ℝ) * τ)) +
        |(gsavEI1Iter h ε κ τ F f σ uInit n).2 - bulkEnergy h F (u_e ((n : ℝ) * τ))| ≤
          C_h1 * τ := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  set G_low := gsavEI1GLower h ε β κ T F f σ uInit
  set G_up := gsavGUpper h ε β F σ uInit
  set M_h := gsavMh h ε β κ F σ uInit
  set a_lo := G_low * κ
  set F_0 := c0NormOn β f
  have hG_low_pos : 0 < G_low := gsavEI1GLower_pos h ε β κ T F f hσ.pos uInit
  have hG_up_pos : 0 < G_up := gsavGUpper_pos h ε β F hσ.pos uInit
  have hM_h_pos : 0 < M_h := gsavMh_pos h ε β hκpos F hσ.pos uInit
  have ha_lo_pos : 0 < a_lo := mul_pos hG_low_pos hκpos
  have hF0_nn : 0 ≤ F_0 := c0NormOn_nonneg hβ.le f
  obtain ⟨C_g, hC_g, hlip_iter⟩ := gsavEI1_nonlinear_lipschitz (ε := ε)
    hh hβ hκpos hσ hF hf hfβ hfnβ hκ hu0 hu_e hu_e0
  obtain ⟨C_eh, hC_eh, htrunc⟩ := gsavEI1_trunc_error_bounds
    hh.le hκpos.le hT.le hG_up_pos.le hF hf hσ.ne_zero hu_e
  obtain ⟨K_ue, hK_ue, hue_diff⟩ := exact_sol_diff_bound hh.le hT.le hf.continuous hu_e
  let b_bd := G_up * F_0 * ((M : ℝ) * h)
  let c_u := 8 * M_h ^ 2 + 8 * a_lo ^ 2 + 16 * (C_g + G_up * κ) ^ 2 + 2 * (C_g * K_ue) ^ 2
  let c_s := 16 * C_g ^ 2 + 2 * (C_g * K_ue) ^ 2
  let c_s1 := 2 + 2 * b_bd ^ 2
  let C_gron := max (c_u / a_lo + c_s) c_s1
  have hC_gron_nn : 0 ≤ C_gron :=
    le_trans (by positivity : 0 ≤ c_s1) (le_max_right _ _)
  let τ₀ := min (M_h⁻¹) (1 / (2 * max 1 C_gron))
  have hτ₀_pos : 0 < τ₀ := lt_min (inv_pos.mpr hM_h_pos) (by positivity)
  let K := 18 * T * Real.exp (4 * C_gron * T) * C_eh ^ 2
  have hK_nn : 0 ≤ K := by positivity
  let C_h1 := Real.sqrt (K / a_lo) + Real.sqrt K
  have hC_h1_pos : 0 < C_h1 := by
    have hK_pos : 0 < K := by positivity
    exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (div_pos hK_pos ha_lo_pos))
      (Real.sqrt_nonneg _)
  refine ⟨C_h1, hC_h1_pos, τ₀, hτ₀_pos, fun τ hτ hτ₀ n hn ↦ ?_⟩
  let N := Nat.floor (T / τ)
  have hN_le : (N : ℝ) * τ ≤ T := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg hT.le hτ.le))
  have hn_le_N : n ≤ N := (Nat.le_floor_iff (div_nonneg hT.le hτ.le)).mpr ((le_div_iff₀ hτ).mpr hn)
  have hτM : τ * M_h ≤ 1 := by
    have h1 : τ ≤ M_h⁻¹ := hτ₀.trans (min_le_left _ _)
    calc τ * M_h ≤ M_h⁻¹ * M_h := mul_le_mul_of_nonneg_right h1 hM_h_pos.le
      _ = 1 := inv_mul_cancel₀ hM_h_pos.ne'
  have hCgron_τ : C_gron * τ ≤ 1 / 2 := by
    have h1 : τ ≤ 1 / (2 * max 1 C_gron) := hτ₀.trans (min_le_right _ _)
    have hmax_pos : 0 < max 1 C_gron := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc C_gron * τ ≤ max 1 C_gron * (1 / (2 * max 1 C_gron)) :=
          mul_le_mul (le_max_right _ _) h1 hτ.le hmax_pos.le
      _ = 1 / 2 := by field_simp [hmax_pos.ne']
  let E : ℕ → ℝ := fun k ↦
    a_lo * discL2Norm h ((gsavEI1Iter h ε κ τ F f σ uInit k).1 - u_e ((k : ℝ) * τ)) ^ 2 +
      ((gsavEI1Iter h ε κ τ F f σ uInit k).2 - bulkEnergy h F (u_e ((k : ℝ) * τ))) ^ 2
  have hE0 : E 0 = 0 := by simp [E, hu_e0]
  have hstep : ∀ k < N, E (k + 1) - E k ≤
      C_gron * τ * (E k + E (k + 1)) + τ * (9 * C_eh ^ 2 * τ ^ 2) := by
    intro k hk
    have hk_le_T : (k : ℝ) * τ ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) hτ.le).trans hN_le
    have hk1_le_T : ((k + 1 : ℕ) : ℝ) * τ ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hτ.le).trans hN_le
    set st := gsavEI1Iter h ε κ τ F f σ uInit k
    set st1 := gsavEI1Iter h ε κ τ F f σ uInit (k + 1)
    set t_k := (k : ℝ) * τ
    set t_k1 := ((k + 1 : ℕ) : ℝ) * τ
    have htk1_eq : t_k1 = t_k + τ := by dsimp only [t_k1, t_k]; push_cast; ring
    have htk_mem : t_k ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg k) hτ.le, hk_le_T⟩
    have htk1_mem : t_k + τ ∈ Set.Icc 0 T := by rw [← htk1_eq]; exact ⟨by positivity, hk1_le_T⟩
    obtain ⟨hg_lo, hg_hi⟩ :=
      gsavEI1_g_bounds (ε := ε) hh hβ hκpos hτ hσ hf hF_cont hfβ hfnβ hκ hu0 hk_le_T
    set g_k := gsavFactor h F σ st.1 st.2
    have hg_pos : 0 < g_k := hG_low_pos.trans_le hg_lo
    have ha_lo_le : a_lo ≤ κ * g_k := by
      dsimp only [a_lo]; rw [mul_comm κ g_k]; exact mul_le_mul_of_nonneg_right hg_lo hκpos.le
    have hM_h_ge : κ * g_k + ε ^ 2 * (8 / h ^ 2) ≤ M_h := by
      dsimp only [M_h]
      rw [gsavMh_def, mul_comm κ g_k]
      have hmul := mul_le_mul_of_nonneg_right hg_hi hκpos.le
      have hdiv : ε ^ 2 * (8 / h ^ 2) = 8 * ε ^ 2 / h ^ 2 := by ring
      linarith
    set L_k := gsavLinearOp M h ε κ g_k
    have hL_psd : L_k.PosSemidef := posSemidef_gsavLinearOp M (mul_nonneg hκpos.le hg_pos.le)
    have hspec : ∀ μ ∈ spectrum ℝ L_k, μ ≤ M_h := fun μ hμ ↦ by
      have hb := (spectrum_gsavLinearOp_bounds M h ε κ g_k μ hμ).2
      have hmul := mul_le_mul_of_nonneg_right hg_hi hκpos.le
      rw [mul_comm κ g_k] at hb
      dsimp only [M_h]
      rw [gsavMh_def]
      linarith
    obtain ⟨hR1u_bd, hR1s_bd⟩ :=
      htrunc τ t_k g_k hτ.le htk_mem htk1_mem ⟨hg_pos.le, hg_hi⟩
    set e0 := st.1 - u_e t_k
    set e1 := st1.1 - u_e (t_k + τ)
    set es0 := st.2 - bulkEnergy h F (u_e t_k)
    set es1 := st1.2 - bulkEnergy h F (u_e (t_k + τ))
    set dN := gsavNonlinearOp h F f σ κ st.1 st.2 st.1 st.2 -
      gsavNonlinearOp h F f σ κ st.1 st.2 (u_e t_k) (bulkEnergy h F (u_e t_k))
    set res := ∫ θ in (0 : ℝ)..τ,
      NormedSpace.exp (-(τ - θ) • L_k) *ᵥ gsavEI1TruncU h F f σ κ g_k u_e t_k θ
    have heq_u : e1 = NormedSpace.exp (-τ • ((κ * g_k) • (1 : Matrix (ZMod M × ZMod M)
        (ZMod M × ZMod M) ℝ) - ε ^ 2 • discreteLaplacian M h)) *ᵥ e0 +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • ((κ * g_k) • 1 -
          ε ^ 2 • discreteLaplacian M h)) *ᵥ dN) - res := by
      have h0 : e1 = NormedSpace.exp (-τ • L_k) *ᵥ e0 +
          τ • (NumericalAnalysis.phiSeries 1 (-τ • L_k) *ᵥ dN) - res :=
        gsavEI1Step_error_eq (h := h) (ε := ε) (κ := κ) (F := F) (f := f) hσ.ne_zero
          hf.continuous hu_e st hτ.le htk_mem htk1_mem
      simpa only [L_k, gsavLinearOp_def] using h0
    have hres_bd : discL2Norm h ((1 + τ • ((κ * g_k) • 1 - ε ^ 2 • discreteLaplacian M h)) *ᵥ res) ≤
        2 * τ * (C_eh * τ) := by
      have h0 : discL2Norm h ((1 + τ • L_k) *ᵥ res) ≤ 2 * τ * (C_eh * τ) :=
        discL2Norm_one_add_smul_mulVec_intervalIntegral_exp_neg_smul_mulVec_le
          hh.le hτ.le hM_h_pos.le hτM hL_psd hspec
          (continuousOn_gsavEI1TruncU hσ.ne_zero hf.continuous hu_e htk_mem htk1_mem) hR1u_bd
      simpa only [L_k, gsavLinearOp_def] using h0
    have hu_step := oneStep_u_error_energy_le hτ ha_lo_pos.le ha_lo_le hM_h_ge hτM heq_u hres_bd
    have hlip_k := hlip_iter τ hτ k hk_le_T
    have hdN_le : discL2Norm h dN ≤ (C_g + G_up * κ) * discL2Norm h e0 + C_g * |es0| :=
      discL2Norm_gsavNonlinearOp_sub_le hκpos.le hg_pos.le hg_hi hlip_k
    have hdN_sq : discL2Norm h dN ^ 2 ≤
        2 * (C_g + G_up * κ) ^ 2 * discL2Norm h e0 ^ 2 + 2 * C_g ^ 2 * es0 ^ 2 := by
      have h0 := sq_add_mul_le_two_sq (discL2Norm_nonneg _ _) hdN_le
      rwa [sq_abs] at h0
    have hst_inf : discLinfNorm st.1 ≤ β :=
      gsavEI1_mbp (F := F) hβ hτ.le hσ.pos hf hfβ hfnβ hκ hu0 k
    have hs_diff := gsavEI1Step_s_abs_sub_le (ε := ε) (κ := κ) hh hτ hG_up_pos.le hC_g.le
      hf.continuous u_e st hβ hst_inf rfl hg_pos hg_hi hlip_k
      (hue_diff t_k τ hτ.le htk_mem htk1_mem) hR1s_bd
    have habd_sq : (C_g * K_ue * (discL2Norm h e0 + |es0|)) ^ 2 ≤
        2 * (C_g * K_ue) ^ 2 * discL2Norm h e0 ^ 2 + 2 * (C_g * K_ue) ^ 2 * es0 ^ 2 := by
      have h0 := sq_mul_add_le_two_sq (a := C_g * K_ue) (x := discL2Norm h e0) (y := |es0|)
      rwa [sq_abs] at h0
    have hE_k : E k = a_lo * discL2Norm h e0 ^ 2 + es0 ^ 2 := rfl
    have hE_k1 : E (k + 1) = a_lo * discL2Norm h e1 ^ 2 + es1 ^ 2 := by
      dsimp only [E, e1, es1, st1]
      rw [← htk1_eq]
    have hcu_bound : c_u * discL2Norm h e0 ^ 2 + c_s * es0 ^ 2 ≤ C_gron * E k := by
      have h1 : c_u * discL2Norm h e0 ^ 2 = (c_u / a_lo) * (a_lo * discL2Norm h e0 ^ 2) := by
        field_simp [ha_lo_pos.ne']
      have h2 : c_u / a_lo ≤ C_gron :=
        le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ c_s)) (le_max_left _ _)
      have h3 : c_s ≤ C_gron :=
        le_trans (le_add_of_nonneg_left (by positivity : 0 ≤ c_u / a_lo)) (le_max_left _ _)
      have h_a : (c_u / a_lo) * (a_lo * discL2Norm h e0 ^ 2) ≤
          C_gron * (a_lo * discL2Norm h e0 ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg ha_lo_pos.le (sq_nonneg _))
      have h_b : c_s * es0 ^ 2 ≤ C_gron * es0 ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      rw [hE_k, h1]
      linarith [h_a, h_b]
    have hcs1_bound : c_s1 * es1 ^ 2 ≤ C_gron * E (k + 1) := by
      have h1 : c_s1 ≤ C_gron := le_max_right _ _
      have h2 : c_s1 * es1 ^ 2 ≤ C_gron * es1 ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have h3 : 0 ≤ C_gron * (a_lo * discL2Norm h e1 ^ 2) :=
        mul_nonneg hC_gron_nn (mul_nonneg ha_lo_pos.le (sq_nonneg _))
      rw [hE_k1]
      linarith [h2, h3]
    have hs_step : es1 ^ 2 - es0 ^ 2 ≤
        τ * (2 + 2 * b_bd ^ 2) * es1 ^ 2 +
          τ * (C_g * K_ue * (discL2Norm h e0 + |es0|)) ^ 2 +
          (τ / 2) * discL2Norm h (τ⁻¹ • (e1 - e0)) ^ 2 + τ * (C_eh * τ) ^ 2 := by
      have hnorm_del : discL2Norm h (τ⁻¹ • (e1 - e0)) = τ⁻¹ * discL2Norm h (e1 - e0) := by
        rw [discL2Norm_smul, abs_of_pos (inv_pos.mpr hτ)]
      have hs_diff' : |es1 - es0| ≤ τ * (C_g * K_ue * (discL2Norm h e0 + |es0|) +
          b_bd * discL2Norm h (τ⁻¹ • (e1 - e0)) + C_eh * τ) := by
        have hb' : τ * (b_bd * discL2Norm h (τ⁻¹ • (e1 - e0))) =
            b_bd * discL2Norm h (e1 - e0) := by
          rw [hnorm_del]; field_simp [hτ.ne']
        calc |es1 - es0|
            ≤ τ * (C_g * K_ue * (discL2Norm h e0 + |es0|)) +
                b_bd * discL2Norm h (e1 - e0) + τ * (C_eh * τ) := hs_diff
          _ = τ * (C_g * K_ue * (discL2Norm h e0 + |es0|) +
                b_bd * discL2Norm h (τ⁻¹ • (e1 - e0)) + C_eh * τ) := by linarith
      exact oneStep_s_error_sq_sub_sq_le hτ.le hs_diff'
    have hadd_u_s : a_lo * discL2Norm h e1 ^ 2 - a_lo * discL2Norm h e0 ^ 2 + (es1 ^ 2 - es0 ^ 2) ≤
        τ * (c_u * discL2Norm h e0 ^ 2 + c_s * es0 ^ 2) + τ * (c_s1 * es1 ^ 2) +
          τ * (9 * C_eh ^ 2 * τ ^ 2) := by
      have hadd_raw := add_le_add hu_step hs_step
      have h8τ_dN : 8 * τ * discL2Norm h dN ^ 2 ≤
          8 * τ * (2 * (C_g + G_up * κ) ^ 2 * discL2Norm h e0 ^ 2 + 2 * C_g ^ 2 * es0 ^ 2) :=
        mul_le_mul_of_nonneg_left hdN_sq (by positivity)
      have hτ_abd : τ * (C_g * K_ue * (discL2Norm h e0 + |es0|)) ^ 2 ≤
          τ * (2 * (C_g * K_ue) ^ 2 * discL2Norm h e0 ^ 2 + 2 * (C_g * K_ue) ^ 2 * es0 ^ 2) :=
        mul_le_mul_of_nonneg_left habd_sq hτ.le
      have h_id_rhs : ((8 * M_h ^ 2 + 8 * a_lo ^ 2) * τ * discL2Norm h e0 ^ 2 +
            8 * τ * (2 * (C_g + G_up * κ) ^ 2 * discL2Norm h e0 ^ 2 + 2 * C_g ^ 2 * es0 ^ 2) +
            8 * τ * (C_eh * τ) ^ 2) +
            (τ * (2 + 2 * b_bd ^ 2) * es1 ^ 2 +
              τ * (2 * (C_g * K_ue) ^ 2 * discL2Norm h e0 ^ 2 +
                2 * (C_g * K_ue) ^ 2 * es0 ^ 2) + τ * (C_eh * τ) ^ 2) =
          τ * (c_u * discL2Norm h e0 ^ 2 + c_s * es0 ^ 2) + τ * (c_s1 * es1 ^ 2) +
            τ * (9 * C_eh ^ 2 * τ ^ 2) := by
        dsimp only [c_u, c_s, c_s1]; ring
      have h_cancel := hadd_raw.trans (add_le_add (add_le_add (add_le_add le_rfl h8τ_dN) le_rfl)
        (add_le_add (add_le_add (add_le_add le_rfl hτ_abd) le_rfl) le_rfl))
      have h_clean : a_lo * discL2Norm h e1 ^ 2 - a_lo * discL2Norm h e0 ^ 2 + (es1 ^ 2 - es0 ^ 2) ≤
          ((8 * M_h ^ 2 + 8 * a_lo ^ 2) * τ * discL2Norm h e0 ^ 2 +
            8 * τ * (2 * (C_g + G_up * κ) ^ 2 * discL2Norm h e0 ^ 2 + 2 * C_g ^ 2 * es0 ^ 2) +
            8 * τ * (C_eh * τ) ^ 2) +
            (τ * (2 + 2 * b_bd ^ 2) * es1 ^ 2 +
              τ * (2 * (C_g * K_ue) ^ 2 * discL2Norm h e0 ^ 2 +
                2 * (C_g * K_ue) ^ 2 * es0 ^ 2) + τ * (C_eh * τ) ^ 2) := by
        linarith [h_cancel]
      rwa [← h_id_rhs]
    have h_tau_c : τ * (c_u * discL2Norm h e0 ^ 2 + c_s * es0 ^ 2) + τ * (c_s1 * es1 ^ 2) ≤
        C_gron * τ * (E k + E (k + 1)) := by
      have h1 : τ * (c_u * discL2Norm h e0 ^ 2 + c_s * es0 ^ 2) ≤ τ * (C_gron * E k) :=
        mul_le_mul_of_nonneg_left hcu_bound hτ.le
      have h2 : τ * (c_s1 * es1 ^ 2) ≤ τ * (C_gron * E (k + 1)) :=
        mul_le_mul_of_nonneg_left hcs1_bound hτ.le
      linarith
    have htot_step := hadd_u_s.trans (add_le_add h_tau_c le_rfl)
    rw [show E (k + 1) - E k =
        a_lo * discL2Norm h e1 ^ 2 - a_lo * discL2Norm h e0 ^ 2 + (es1 ^ 2 - es0 ^ 2) by
      rw [hE_k, hE_k1]; ring]
    exact htot_step
  have hgron := discrete_gronwall_implicit_zero (R := 9 * C_eh ^ 2 * τ ^ 2)
    hC_gron_nn (by positivity) hτ.le hCgron_τ hE0 hN_le hstep n hn_le_N
  have hgron' : a_lo * discL2Norm h
        ((gsavEI1Iter h ε κ τ F f σ uInit n).1 - u_e ((n : ℝ) * τ)) ^ 2 +
      |(gsavEI1Iter h ε κ τ F f σ uInit n).2 - bulkEnergy h F (u_e ((n : ℝ) * τ))| ^ 2 ≤
      K * τ ^ 2 := by
    rw [sq_abs]
    refine hgron.trans_eq ?_
    dsimp only [K]; ring
  exact add_le_of_weighted_sq_add_sq_le ha_lo_pos (discL2Norm_nonneg _ _) (abs_nonneg _)
    hK_nn hτ.le hgron'

/-- Floor-index form of the optimal first-order temporal error estimate for GSAV-EI1 on
$0 \le n \le \lfloor T / \tau \rfloor$. -/
theorem gsavEI1_error_estimate_of_le_floor {h ε κ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hT : 0 < T) (hσ : IsGSAVSigma σ)
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (hu_e0 : u_e 0 = uInit) :
    ∃ C_h1 > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ, n ≤ Nat.floor (T / τ) →
      discL2Norm h ((gsavEI1Iter h ε κ τ F f σ uInit n).1 - u_e ((n : ℝ) * τ)) +
        |(gsavEI1Iter h ε κ τ F f σ uInit n).2 - bulkEnergy h F (u_e ((n : ℝ) * τ))| ≤
          C_h1 * τ := by
  obtain ⟨C_h1, hC_h1, τ₀, hτ₀, hest⟩ := gsavEI1_error_estimate hh hβ hκpos hT hσ hF hf hfβ hfnβ hκ
    hu0 hu_e hu_e0
  exact ⟨C_h1, hC_h1, τ₀, hτ₀, fun τ hτ hτ₀ n hn ↦
    hest τ hτ hτ₀ n (floor_le_iff_mul_le hτ hT hn)⟩

end Theorem33

/-! ### 4. Lemma 3.13 / Appendix B: GSAV-EI2 Predictor Error Bound -/

section Lemma36

variable {M : ℕ} [NeZero M]

/-- Quadratic one-step error bound for the GSAV-EI2 prediction stage
$(\widetilde{u}^{n+1}, \widetilde{s}^{n+1}) = \mathrm{gsavEI2Pred}(u^n, s^n)$ relative to
$(u^n, s^n)$ for $(n + 1) \tau \le T$. -/
theorem gsavEI2_pred_error_sq_le {h ε κ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hT : 0 < T) (hσ : IsGSAVSigma σ)
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (hu_e0 : u_e 0 = uInit) :
    ∃ C_tilde > 0, ∃ C_eh > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
        let st := gsavEI2Iter h ε κ τ F f σ uInit n
        let pred := gsavEI2Pred h ε κ τ F f σ st
        discL2Norm h (pred.1 - u_e (((n + 1 : ℕ) : ℝ) * τ)) ^ 2 +
            |pred.2 - bulkEnergy h F (u_e (((n + 1 : ℕ) : ℝ) * τ))| ^ 2 ≤
          C_tilde * (discL2Norm h (st.1 - u_e ((n : ℝ) * τ)) ^ 2 +
              |st.2 - bulkEnergy h F (u_e ((n : ℝ) * τ))| ^ 2) +
            C_tilde * C_eh ^ 2 * τ ^ 4 := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  set G_up := gsavGUpper h ε β F σ uInit
  set F_0 := c0NormOn β f
  have hG_up_pos : 0 < G_up := gsavGUpper_pos h ε β F hσ.pos uInit
  have hF0_nn : 0 ≤ F_0 := c0NormOn_nonneg hβ.le f
  let S_min := min (gsavEI2SLower h ε β κ T F f σ uInit) (-bulkEnergyBound M h β F)
  let S_max := max (discEnergy h ε F uInit) (bulkEnergyBound M h β F)
  have hB_nn : 0 ≤ bulkEnergyBound M h β F := bulkEnergyBound_nonneg M h hβ.le F
  have hS : S_min ≤ S_max :=
    (min_le_right _ _).trans ((neg_le_self hB_nn).trans (le_max_right _ _))
  obtain ⟨C_g, hC_g, hlip_gen⟩ :=
    gsav_nonlinear_lipschitz (M := M) hh.le hβ.le hS hF hf hσ
  obtain ⟨C_eh, hC_eh, htrunc⟩ := gsavEI1_trunc_error_bounds
    hh.le hκpos.le hT.le hG_up_pos.le hF hf hσ.ne_zero hu_e
  obtain ⟨K_ue, hK_ue, hue_diff⟩ := exact_sol_diff_bound hh.le hT.le hf.continuous hu_e
  let b_bd := G_up * F_0 * ((M : ℝ) * h)
  let W := 4 * b_bd ^ 2 + 1
  let c_u0 := W * (51 + 30 * (C_g + G_up * κ) ^ 2) + 32 * (C_g * K_ue) ^ 2
  let c_s0 := W * (30 * C_g ^ 2) + 4 + 32 * (C_g * K_ue) ^ 2
  let c_res := 15 * W + 16
  let C_tilde := max c_u0 (max c_s0 c_res)
  have hC_tilde_pos : 0 < C_tilde := by
    have hW_pos : 0 < W := by dsimp only [W]; positivity
    have hres_pos : 0 < c_res := by dsimp only [c_res]; linarith
    exact lt_of_lt_of_le hres_pos ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C_tilde, hC_tilde_pos, C_eh, hC_eh, 1, zero_lt_one, fun τ hτ hτ1 n hn1 ↦ ?_⟩
  intro st pred
  have hn_le_T : (n : ℝ) * τ ≤ T := by
    have h1 : (n : ℝ) * τ ≤ ((n + 1 : ℕ) : ℝ) * τ := by push_cast; nlinarith [hτ.le]
    exact h1.trans hn1
  set t_n := (n : ℝ) * τ
  set t_n1 := ((n + 1 : ℕ) : ℝ) * τ
  have htn1_eq : t_n1 = t_n + τ := by dsimp only [t_n1, t_n]; push_cast; ring
  have htn_mem : t_n ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le, hn_le_T⟩
  have htn1_mem : t_n + τ ∈ Set.Icc 0 T := by rw [← htn1_eq]; exact ⟨by positivity, hn1⟩
  have hun_inf : discLinfNorm st.1 ≤ β :=
    gsavEI2_mbp (F := F) hβ hτ.le hσ.pos hf hfβ hfnβ hκ hu0 n
  obtain ⟨hsn_lo, _, _, ⟨hg_lo, hg_hi⟩, _⟩ :=
    gsavEI2_s_and_g_bounds (ε := ε) hh hβ hκpos hτ hσ hf hF_cont hfβ hfnβ hκ hu0 hn1
  have hsn_hi := (gsavEI2_s_le_discEnergy (ε := ε) (F := F) (f := f)
    hh.ne' hκpos hτ hσ.pos uInit n).1
  obtain ⟨hue_inf, hue_E⟩ := mem_Icc_of_exact_sol hF hf hfβ hfnβ hu0 hu_e hu_e0 htn_mem
  have hsn_mem : st.2 ∈ Set.Icc S_min S_max :=
    ⟨(min_le_left _ _).trans hsn_lo, hsn_hi.trans (le_max_left _ _)⟩
  have hsen_mem : bulkEnergy h F (u_e t_n) ∈ Set.Icc S_min S_max :=
    ⟨(min_le_right _ _).trans hue_E.1, hue_E.2.trans (le_max_right _ _)⟩
  have hlip := hlip_gen _ _ _ _ hun_inf hue_inf hsn_mem hsen_mem
  set g_n := gsavFactor h F σ st.1 st.2
  have hg_pos : 0 < g_n := gsavFactor_pos hσ.pos st.1 st.2
  set L_n := gsavLinearOp M h ε κ g_n
  have hL_psd : L_n.PosSemidef := posSemidef_gsavLinearOp M (mul_nonneg hκpos.le hg_pos.le)
  obtain ⟨hR1u_bd, hR1s_bd⟩ :=
    htrunc τ t_n g_n hτ.le htn_mem htn1_mem ⟨hg_pos.le, hg_hi⟩
  set e0 := st.1 - u_e t_n
  set e1 := pred.1 - u_e (t_n + τ)
  set es0 := st.2 - bulkEnergy h F (u_e t_n)
  set es1 := pred.2 - bulkEnergy h F (u_e (t_n + τ))
  set dN := gsavNonlinearOp h F f σ κ st.1 st.2 st.1 st.2 -
    gsavNonlinearOp h F f σ κ st.1 st.2 (u_e t_n) (bulkEnergy h F (u_e t_n))
  set res := ∫ θ in (0 : ℝ)..τ,
    NormedSpace.exp (-(τ - θ) • L_n) *ᵥ gsavEI1TruncU h F f σ κ g_n u_e t_n θ
  have heq_u : e1 = NormedSpace.exp (-τ • L_n) *ᵥ e0 +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_n) *ᵥ dN) - res :=
    gsavEI1Step_error_eq (h := h) (ε := ε) (κ := κ) (F := F) (f := f) hσ.ne_zero
      hf.continuous hu_e st hτ.le htn_mem htn1_mem
  have hu_sq := predictor_u_error_sq_le (h := h) hτ.le hL_psd heq_u
  have hdN_le : discL2Norm h dN ≤ (C_g + G_up * κ) * discL2Norm h e0 + C_g * |es0| :=
    discL2Norm_gsavNonlinearOp_sub_le hκpos.le hg_pos.le hg_hi hlip
  have hdN_sq : discL2Norm h dN ^ 2 ≤
      2 * (C_g + G_up * κ) ^ 2 * discL2Norm h e0 ^ 2 + 2 * C_g ^ 2 * es0 ^ 2 := by
    have h0 := sq_add_mul_le_two_sq (discL2Norm_nonneg _ _) hdN_le
    rwa [sq_abs] at h0
  have hres_bd : discL2Norm h res ≤ τ * (C_eh * τ) :=
    discL2Norm_intervalIntegral_exp_neg_smul_mulVec_le hh.le hτ.le hL_psd
      (continuousOn_gsavEI1TruncU hσ.ne_zero hf.continuous hu_e htn_mem htn1_mem) hR1u_bd
  have hres_sq : discL2Norm h res ^ 2 ≤ C_eh ^ 2 * τ ^ 4 := by
    have hsq := pow_le_pow_left₀ (discL2Norm_nonneg _ _) hres_bd 2
    refine hsq.trans_eq (by ring)
  have htau2_le1 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
  have hu_comb : discL2Norm h e1 ^ 2 + 4 * discL2Norm h (e1 - e0) ^ 2 ≤
      (51 + 30 * (C_g + G_up * κ) ^ 2) * discL2Norm h e0 ^ 2 +
        (30 * C_g ^ 2) * es0 ^ 2 + 15 * C_eh ^ 2 * τ ^ 4 := by
    have hmul1 : τ ^ 2 * discL2Norm h dN ^ 2 ≤
        1 * (2 * (C_g + G_up * κ) ^ 2 * discL2Norm h e0 ^ 2 + 2 * C_g ^ 2 * es0 ^ 2) :=
      mul_le_mul htau2_le1 hdN_sq (sq_nonneg _) zero_le_one
    have h15_dN : 15 * τ ^ 2 * discL2Norm h dN ^ 2 ≤
        30 * (C_g + G_up * κ) ^ 2 * discL2Norm h e0 ^ 2 + 30 * C_g ^ 2 * es0 ^ 2 := by
      linarith [hmul1]
    have h15_res : 15 * discL2Norm h res ^ 2 ≤ 15 * C_eh ^ 2 * τ ^ 4 := by
      linarith [hres_sq]
    have h_id_u : 51 * discL2Norm h e0 ^ 2 +
          (30 * (C_g + G_up * κ) ^ 2 * discL2Norm h e0 ^ 2 + 30 * C_g ^ 2 * es0 ^ 2) +
          15 * C_eh ^ 2 * τ ^ 4 =
        (51 + 30 * (C_g + G_up * κ) ^ 2) * discL2Norm h e0 ^ 2 +
          (30 * C_g ^ 2) * es0 ^ 2 + 15 * C_eh ^ 2 * τ ^ 4 := by ring
    rw [← h_id_u]
    exact hu_sq.trans (add_le_add (add_le_add le_rfl h15_dN) h15_res)
  have hs_diff : |es1 - es0| ≤
      τ * (C_g * K_ue * (discL2Norm h e0 + |es0|)) +
        b_bd * discL2Norm h (e1 - e0) + τ * (C_eh * τ) := by
    have h0 := gsavEI1Step_s_abs_sub_le (ε := ε) (κ := κ) hh hτ hG_up_pos.le hC_g.le
      hf.continuous u_e st hβ hun_inf rfl hg_pos hg_hi hlip
      (hue_diff t_n τ hτ.le htn_mem htn1_mem) hR1s_bd
    change |(gsavEI1Step h ε κ τ F f σ st).2 - bulkEnergy h F (u_e (t_n + τ)) - es0| ≤
        τ * (C_g * K_ue * (discL2Norm h e0 + |es0|)) +
          b_bd * discL2Norm h ((gsavEI1Step h ε κ τ F f σ st).1 - u_e (t_n + τ) - e0) +
          τ * (C_eh * τ) at h0
    simpa only [pred, gsavEI2Pred_def, e1, es1] using h0
  have hs_sq := predictor_s_error_sq_le hs_diff
  have habd_sq : τ ^ 2 * (C_g * K_ue * (discL2Norm h e0 + |es0|)) ^ 2 ≤
      2 * (C_g * K_ue) ^ 2 * (discL2Norm h e0 ^ 2 + es0 ^ 2) := by
    have h1 : (C_g * K_ue * (discL2Norm h e0 + |es0|)) ^ 2 ≤
        2 * (C_g * K_ue) ^ 2 * (discL2Norm h e0 ^ 2 + es0 ^ 2) := by
      have h0 := sq_mul_add_le_two_sq (a := C_g * K_ue) (x := discL2Norm h e0) (y := |es0|)
      rw [sq_abs] at h0
      linarith [h0]
    calc τ ^ 2 * (C_g * K_ue * (discL2Norm h e0 + |es0|)) ^ 2
        ≤ 1 * (2 * (C_g * K_ue) ^ 2 * (discL2Norm h e0 ^ 2 + es0 ^ 2)) :=
          mul_le_mul htau2_le1 h1 (sq_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hW_pos : 0 < W := by dsimp only [W]; positivity
  have hW_ge1 : 1 ≤ W := by
    dsimp only [W]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg b_bd))
  have hW_mul : W * (discL2Norm h e1 ^ 2 + 4 * discL2Norm h (e1 - e0) ^ 2) ≤
      W * ((51 + 30 * (C_g + G_up * κ) ^ 2) * discL2Norm h e0 ^ 2 +
        (30 * C_g ^ 2) * es0 ^ 2 + 15 * C_eh ^ 2 * τ ^ 4) :=
    mul_le_mul_of_nonneg_left hu_comb hW_pos.le
  have hcancel : 16 * b_bd ^ 2 * discL2Norm h (e1 - e0) ^ 2 ≤
      W * (4 * discL2Norm h (e1 - e0) ^ 2) := by
    have h4b : 4 * b_bd ^ 2 ≤ W := by
      dsimp only [W]; exact le_add_of_le_of_nonneg le_rfl zero_le_one
    calc 16 * b_bd ^ 2 * discL2Norm h (e1 - e0) ^ 2
        = (4 * b_bd ^ 2) * (4 * discL2Norm h (e1 - e0) ^ 2) := by ring
      _ ≤ W * (4 * discL2Norm h (e1 - e0) ^ 2) :=
          mul_le_mul_of_nonneg_right h4b (mul_nonneg (by norm_num) (sq_nonneg _))
  have hpred_u1 : discL2Norm h e1 ^ 2 ≤ W * discL2Norm h e1 ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hW_ge1
  have h16_abd : 16 * τ ^ 2 * (C_g * K_ue * (discL2Norm h e0 + |es0|)) ^ 2 ≤
      32 * (C_g * K_ue) ^ 2 * (discL2Norm h e0 ^ 2 + es0 ^ 2) := by
    linarith [habd_sq]
  have h16_res : 16 * τ ^ 2 * (C_eh * τ) ^ 2 = 16 * C_eh ^ 2 * τ ^ 4 := by ring
  have htot : discL2Norm h e1 ^ 2 + es1 ^ 2 ≤
      c_u0 * discL2Norm h e0 ^ 2 + c_s0 * es0 ^ 2 + c_res * C_eh ^ 2 * τ ^ 4 := by
    have hu_parts : discL2Norm h e1 ^ 2 + 16 * b_bd ^ 2 * discL2Norm h (e1 - e0) ^ 2 ≤
        W * (discL2Norm h e1 ^ 2 + 4 * discL2Norm h (e1 - e0) ^ 2) := by
      have h_id : W * (discL2Norm h e1 ^ 2 + 4 * discL2Norm h (e1 - e0) ^ 2) =
          W * discL2Norm h e1 ^ 2 + W * (4 * discL2Norm h (e1 - e0) ^ 2) := by ring
      rw [h_id]
      exact add_le_add hpred_u1 hcancel
    have hs_part : es1 ^ 2 ≤
        4 * es0 ^ 2 + 32 * (C_g * K_ue) ^ 2 * (discL2Norm h e0 ^ 2 + es0 ^ 2) +
          16 * b_bd ^ 2 * discL2Norm h (e1 - e0) ^ 2 + 16 * C_eh ^ 2 * τ ^ 4 := by
      linarith [hs_sq, h16_abd, h16_res]
    have hW_rhs : W * ((51 + 30 * (C_g + G_up * κ) ^ 2) * discL2Norm h e0 ^ 2 +
          (30 * C_g ^ 2) * es0 ^ 2 + 15 * C_eh ^ 2 * τ ^ 4) +
        (4 * es0 ^ 2 + 32 * (C_g * K_ue) ^ 2 * (discL2Norm h e0 ^ 2 + es0 ^ 2) +
          16 * C_eh ^ 2 * τ ^ 4) =
        c_u0 * discL2Norm h e0 ^ 2 + c_s0 * es0 ^ 2 + c_res * C_eh ^ 2 * τ ^ 4 := by
      dsimp only [c_u0, c_s0, c_res]; ring
    have hstep1 := add_le_add (hu_parts.trans hW_mul) hs_part
    linarith [hstep1, hW_rhs]
  have hcu_le : c_u0 ≤ C_tilde := le_max_left _ _
  have hcs_le : c_s0 ≤ C_tilde := (le_max_left _ _).trans (le_max_right _ _)
  have hcr_le : c_res ≤ C_tilde := (le_max_right _ _).trans (le_max_right _ _)
  rw [htn1_eq]
  change discL2Norm h e1 ^ 2 + |es1| ^ 2 ≤
    C_tilde * (discL2Norm h e0 ^ 2 + |es0| ^ 2) + C_tilde * C_eh ^ 2 * τ ^ 4
  rw [sq_abs, sq_abs]
  have hfin1 : c_u0 * discL2Norm h e0 ^ 2 + c_s0 * es0 ^ 2 ≤
      C_tilde * (discL2Norm h e0 ^ 2 + es0 ^ 2) := by
    have h1 : c_u0 * discL2Norm h e0 ^ 2 ≤ C_tilde * discL2Norm h e0 ^ 2 :=
      mul_le_mul_of_nonneg_right hcu_le (sq_nonneg _)
    have h2 : c_s0 * es0 ^ 2 ≤ C_tilde * es0 ^ 2 :=
      mul_le_mul_of_nonneg_right hcs_le (sq_nonneg _)
    linarith [h1, h2]
  have hfin2 : c_res * C_eh ^ 2 * τ ^ 4 ≤ C_tilde * C_eh ^ 2 * τ ^ 4 := by
    have h1 : c_res * (C_eh ^ 2 * τ ^ 4) ≤ C_tilde * (C_eh ^ 2 * τ ^ 4) :=
      mul_le_mul_of_nonneg_right hcr_le (mul_nonneg (sq_nonneg C_eh) (pow_nonneg hτ.le 4))
    linarith [h1]
  linarith [htot, hfin1, hfin2]

/-- Floor-index form of the quadratic one-step error bound for the GSAV-EI2 prediction stage on
$n + 1 \le \lfloor T / \tau \rfloor$. -/
theorem gsavEI2_pred_error_sq_le_of_le_floor {h ε κ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hT : 0 < T) (hσ : IsGSAVSigma σ)
    (hF : ∀ x, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {u_e : ℝ → ZMod M × ZMod M → ℝ} (hu_e : IsSemidiscreteSolutionOn h ε f T u_e)
    (hu_e0 : u_e 0 = uInit) :
    ∃ C_tilde > 0, ∃ C_eh > 0, ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ n : ℕ, n + 1 ≤ Nat.floor (T / τ) →
        let st := gsavEI2Iter h ε κ τ F f σ uInit n
        let pred := gsavEI2Pred h ε κ τ F f σ st
        discL2Norm h (pred.1 - u_e (((n + 1 : ℕ) : ℝ) * τ)) ^ 2 +
            |pred.2 - bulkEnergy h F (u_e (((n + 1 : ℕ) : ℝ) * τ))| ^ 2 ≤
          C_tilde * (discL2Norm h (st.1 - u_e ((n : ℝ) * τ)) ^ 2 +
              |st.2 - bulkEnergy h F (u_e ((n : ℝ) * τ))| ^ 2) +
            C_tilde * C_eh ^ 2 * τ ^ 4 := by
  obtain ⟨C_tilde, hC_tilde, C_eh, hC_eh, τ₀, hτ₀, hpred⟩ := gsavEI2_pred_error_sq_le hh hβ hκpos hT
    hσ hF hf hfβ hfnβ hκ hu0 hu_e hu_e0
  exact ⟨C_tilde, hC_tilde, C_eh, hC_eh, τ₀, hτ₀, fun τ hτ hτ₀ n hn ↦
    hpred τ hτ hτ₀ n (floor_le_iff_mul_le hτ hT hn)⟩

end Lemma36

end Papers.arxiv_2203_04532
