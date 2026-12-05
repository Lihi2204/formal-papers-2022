module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10055.GreensTransmission
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Theorem 3.3: Initial Value, Continuous Dependence, and Cauchy Problem Solver

This module formalizes Steps 4, 5, and Theorem 3.3 (`satz_Greensfunction`) from Peter Schlosser,
*Time evolution of superoscillations for the Schrödinger equation on `ℝ \ {0}`*,
`arXiv:2203.10055v1`, together with the formal counterexample to the literal transmission typo
printed in `main.tex:303`.

## Main declarations

* `Papers.«arxiv-2203.10055».tendsto_waveFunction_initial`: Step 4 (`main.tex:531-566`).
* `Papers.«arxiv-2203.10055».tendstoUniformlyOn_waveFunction_of_core`: Step 5
  (`main.tex:570-601`).
* `Papers.«arxiv-2203.10055».thm_greensFunction_cauchy`: Theorem 3.3 (`main.tex:379-389`).
* `Papers.«arxiv-2203.10055».exists_counterexample_transmissionLiteralTypo`: formal counterexample
  for the literal typo `(u(0^+), u(0^+))^T` printed in `main.tex:303`.
-/

public section

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Topology ENNReal Real Interval Matrix ContDiff Pointwise

namespace Papers.arxiv_2203_10055

private lemma ae_ne_zero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
  rw [ae_iff]; exact measure_mono_null (fun (y : ℝ) hy ↦ not_not.mp hy) (measure_singleton 0)

private lemma sin_pos_of_Ioo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])

private lemma cos_pos_of_Ioo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hα.2], hα.2⟩

private lemma rotRayC_eq (α y : ℝ) :
    rotRayC α y = (y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := rfl

/-! ### Step 4: Initial value `t → 0⁺` -/

private lemma shifted_fresnel_bound_pos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {f : ℂ → ℂ} {A B p : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : p ∈ Ioo 0 2)
    (hf_bound : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p))
    (x₀ : ℝ) (hx₀ : 0 < x₀) {z : ℂ} (hz : z ∈ sectorPos α) :
    ‖f ((x₀ : ℂ) + z)‖ ≤ A * Real.exp (B * 2 ^ p * x₀ ^ p) * Real.exp (B * 2 ^ p * ‖z‖ ^ p) := by
  have hz_mem : (x₀ : ℂ) + z ∈ doubleSector α := by
    rcases (mem_sectorPos_iff_cone hα).mp hz with ⟨_, him, hcone⟩
    refine sectorPos_subset_doubleSector α ((mem_sectorPos_iff_cone hα).mpr ⟨?_, ?_, ?_⟩)
    · have hre : 0 < ((x₀ : ℂ) + z).re := by
        have hsin := sin_pos_of_Ioo hα; have hcos := cos_pos_of_Ioo hα
        have : 0 ≤ z.re := by nlinarith
        simp only [Complex.add_re, Complex.ofReal_re]; linarith
      exact fun h0 ↦ by simp [h0] at hre
    · simp only [Complex.add_im, Complex.ofReal_im, zero_add]; exact him
    · have hsin := sin_pos_of_Ioo hα
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re, Complex.ofReal_re]
      nlinarith
  have hnorm_p : ‖(x₀ : ℂ) + z‖ ^ p ≤ 2 ^ p * (x₀ ^ p + ‖z‖ ^ p) := by
    have htri : ‖(x₀ : ℂ) + z‖ ≤ 2 * max x₀ ‖z‖ := by
      calc
        ‖(x₀ : ℂ) + z‖ ≤ ‖(x₀ : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = x₀ + ‖z‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hx₀.le]
        _ ≤ 2 * max x₀ ‖z‖ := by linarith [le_max_left x₀ ‖z‖, le_max_right x₀ ‖z‖]
    have h1 := (Real.rpow_le_rpow (norm_nonneg _) htri hp.1.le).trans_eq
      (Real.mul_rpow zero_le_two (le_max_of_le_left hx₀.le))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p))
    rcases le_total x₀ ‖z‖ with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg hx₀.le p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (norm_nonneg z) p]
  refine ((hf_bound _ hz_mem).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm_p hB)) hA)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tail_integral_tendsto_zero {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {x x₀ : ℝ} (hx : x ≠ 0) (hx₀ : |x| < x₀) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun t : ℝ ↦ Complex.exp ((α : ℂ) * Complex.I) * ∫ y in Ioi (0 : ℝ),
      Gext t x ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y)) *
        F ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y))) (𝓝[>] 0) (𝓝 0) := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨hT, _, _, _, _, _, haPos, haTop,
    p, hp, A₀, _, _, B₀, _, _, _, hbnd, ht0_bnd, _⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨_, AF, hAF, BF, hBF, hF_bnd⟩
  rcases (ht0_bnd x hx).1 with ⟨CA, hCA⟩; rcases (ht0_bnd x hx).2 with ⟨CB, hCB⟩
  set MA : ℝ := max CA 0; set MB₀ : ℝ := max CB 0
  set pq : ℝ := max p q; have hpq : pq ∈ Ioo 0 2 := greensMaxMemIoo hp hq
  set c_s : ℝ := 2 * Real.sin α * Real.cos α
  have hsin := sin_pos_of_Ioo hα; have hcos := cos_pos_of_Ioo hα
  have hc_s : 0 < c_s := by positivity
  have hx₀_pos : 0 < x₀ := (abs_nonneg x).trans_lt hx₀
  have hdiff_pos : 0 < x₀ - σ * x := by
    rcases hσ with rfl | rfl
    · linarith [le_abs_self x]
    · linarith [neg_le_abs x]
  set MB : ℝ := MB₀ + BF
  set M₀ : ℝ := AF * MA * Real.exp MB * Real.exp (MB * 2 ^ pq * x₀ ^ pq)
  have hT_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ timeInterval T := by
    by_cases htop : T = ⊤
    · subst htop; filter_upwards [self_mem_nhdsWithin] with t ht; rw [timeInterval_top]; exact ht
    · have hT_pos : 0 < T.toReal := ENNReal.toReal_pos hT.ne' htop
      filter_upwards [Ioo_mem_nhdsGT hT_pos] with t ⟨ht0, htT⟩
      exact mem_timeInterval_iff.mpr ⟨ht0, (ENNReal.ofReal_lt_iff_lt_toReal ht0.le htop).mpr htT⟩
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ timeInterval T ∧ 1 ≤ a t ∧ A₀ t x / Real.sqrt (a t) ≤ MA ∧ B₀ t x ≤ MB₀ := by
    filter_upwards [hT_nhds, haTop (Ici_mem_atTop 1), hCA, hCB] with t ht ha1 hca hcb
    exact ⟨ht, ha1, hca.trans (le_max_left _ _), hcb.trans (le_max_left _ _)⟩
  have h_rescale_bound : ∀ t : ℝ, t ∈ timeInterval T → 1 ≤ a t →
      A₀ t x / Real.sqrt (a t) ≤ MA → B₀ t x ≤ MB₀ →
      ‖Complex.exp ((α : ℂ) * Complex.I) * ∫ y in Ioi (0 : ℝ),
        Gext t x ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y)) *
          F ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y))‖ ≤
        ∫ v in Ioi (0 : ℝ), M₀ * Real.exp (-c_s * v ^ 2 -
          2 * Real.sqrt (a t) * Real.sin α * (x₀ - σ * x) * v + MB * 2 ^ pq * (x₀ ^ pq + v ^ pq)) :=
    fun t ht ha1 hAt hBt ↦ by
      have hat_pos : 0 < a t := haPos t ht
      have hsq_pos : 0 < Real.sqrt (a t) := Real.sqrt_pos.mpr hat_pos
      have hsq_ge1 : 1 ≤ Real.sqrt (a t) := Real.sqrt_one ▸ Real.sqrt_le_sqrt ha1
      have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hσ_norm : ‖(σ : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; rcases hσ with rfl | rfl <;> norm_num
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      let φ : ℝ → ℂ := fun y ↦
        Gext t x ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y)) *
          F ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y))
      have hcomp := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (μ := volume)
        φ (Ioi (0 : ℝ)) (inv_pos.mpr hsq_pos)
      have hsmul_set : (Real.sqrt (a t))⁻¹ • Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext v; rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hsq_pos.ne'), inv_inv,
          smul_eq_mul, mem_Ioi, mem_Ioi]
        exact ⟨fun hv ↦ (mul_pos_iff_of_pos_left hsq_pos).mp hv, fun hv ↦ mul_pos hsq_pos hv⟩
      rw [Module.finrank_self, pow_one, inv_inv, hsmul_set] at hcomp
      have hrescaled : (∫ v in Ioi (0 : ℝ), φ v) =
          ∫ y in Ioi (0 : ℝ), (Real.sqrt (a t))⁻¹ • φ ((Real.sqrt (a t))⁻¹ * y) := by
        rw [integral_smul]
        change (∫ v in Ioi (0 : ℝ), φ v) =
          (Real.sqrt (a t))⁻¹ • ∫ y in Ioi (0 : ℝ), φ ((Real.sqrt (a t))⁻¹ • y)
        rw [hcomp, inv_smul_smul₀ hsq_pos.ne']
      rw [hrescaled]
      have hMaj_t_int : IntegrableOn (fun v : ℝ ↦
          M₀ * Real.exp (-c_s * v ^ 2 - 2 * Real.sqrt (a t) * Real.sin α * (x₀ - σ * x) * v +
            MB * 2 ^ pq * (x₀ ^ pq + v ^ pq))) (Ioi (0 : ℝ)) volume := by
        have h1 : IntegrableOn (fun v : ℝ ↦ (M₀ * Real.exp (MB * 2 ^ pq * x₀ ^ pq)) *
            Real.exp (-c_s * v ^ 2 + (-2 * Real.sqrt (a t) * Real.sin α * (x₀ - σ * x)) * |v| +
              (MB * 2 ^ pq) * |v| ^ pq)) (Ioi (0 : ℝ)) volume :=
          (integrable_exp_quad_lin_rpow_real hc_s _ (by positivity) hpq).const_mul _ |>.integrableOn
        refine h1.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
        dsimp only
        rw [abs_of_pos (mem_Ioi.mp hv), mul_assoc M₀, ← Real.exp_add]
        congr 2; ring
      have h_pt_bound : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
          ‖(Real.sqrt (a t))⁻¹ • φ ((Real.sqrt (a t))⁻¹ * v)‖ ≤
            M₀ * Real.exp (-c_s * v ^ 2 - 2 * Real.sqrt (a t) * Real.sin α * (x₀ - σ * x) * v +
              MB * 2 ^ pq * (x₀ ^ pq + v ^ pq)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
        set y : ℝ := (Real.sqrt (a t))⁻¹ * v
        have hy_pos : 0 < y := mul_pos (inv_pos.mpr hsq_pos) hv
        have hz_mem : (σ : ℂ) * ((x₀ : ℂ) + rotRayC α y) ∈ doubleSector α := by
          have hsec : (x₀ : ℂ) + rotRayC α y ∈ sectorPos α := by
            refine (mem_sectorPos_iff_cone hα).mpr ⟨?_, ?_, ?_⟩
            · have hre : 0 < ((x₀ : ℂ) + rotRayC α y).re := by
                rw [rotRayC_eq]
                simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                  Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
                  zero_mul, sub_zero]
                nlinarith [hcos.le, hy_pos.le]
              exact fun h0 ↦ by simp [h0] at hre
            · rw [rotRayC_eq]
              simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
                Complex.ofReal_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
              nlinarith
            · rw [rotRayC_eq]
              simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Complex.add_re,
                zero_mul, sub_zero, add_zero]
              nlinarith [hsin.le, hx₀_pos.le]
          rcases hσ with rfl | rfl
          · simpa using sectorPos_subset_doubleSector α hsec
          · rw [show ((-1 : ℝ) : ℂ) * ((x₀ : ℂ) + rotRayC α y) =
              -((x₀ : ℂ) + rotRayC α y) by push_cast; ring, neg_mem_doubleSector_iff]
            exact sectorPos_subset_doubleSector α hsec
        have hph : ‖Complex.exp (Complex.I * (a t : ℂ) *
            ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y) - (x : ℂ)) ^ 2)‖ =
            Real.exp (-c_s * v ^ 2 - 2 * Real.sqrt (a t) * Real.sin α * (x₀ - σ * x) * v) := by
          rw [Complex.norm_exp]; congr 1
          have hre_id : (Complex.I * (a t : ℂ) *
              ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y) - (x : ℂ)) ^ 2).re =
              -(2 * a t * Real.sin α * Real.cos α) * y ^ 2 -
                2 * a t * Real.sin α * (x₀ - σ * x) * y := by
            rw [rotRayC_eq]
            simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
              Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im]
            rcases hσ with rfl | rfl <;> ring
          have hsq_sq : a t * y ^ 2 = v ^ 2 := by
            dsimp [y]; rw [mul_pow, inv_pow, Real.sq_sqrt hat_pos.le]; field_simp [hat_pos.ne']
          have hsq_y : a t * y = Real.sqrt (a t) * v := by
            dsimp [y]
            calc a t * ((Real.sqrt (a t))⁻¹ * v) =
                (Real.sqrt (a t) * Real.sqrt (a t)) * ((Real.sqrt (a t))⁻¹ * v) := by
                  rw [Real.mul_self_sqrt hat_pos.le]
              _ = Real.sqrt (a t) * v := by field_simp [hsq_pos.ne']
          rw [hre_id]; dsimp [c_s]
          linear_combination -2 * Real.sin α * Real.cos α * hsq_sq
            - 2 * Real.sin α * (x₀ - σ * x) * hsq_y
        have hnorm_z : ‖(σ : ℂ) * ((x₀ : ℂ) + rotRayC α y)‖ ≤ x₀ + v := by
          rw [norm_mul, hσ_norm, one_mul]
          have h1 : ‖(x₀ : ℂ) + rotRayC α y‖ ≤ x₀ + y := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le, norm_rotRayC, abs_of_pos hy_pos]
          have hy_le : y ≤ v := by
            dsimp [y]; rw [inv_mul_eq_div]; exact div_le_self hv.le hsq_ge1
          linarith
        have hzn_p := Real.rpow_le_rpow (norm_nonneg _) hnorm_z hp.1.le
        have hzn_q := Real.rpow_le_rpow (norm_nonneg _) hnorm_z hq.1.le
        have hred_b : ‖reducedGreensKernel a Gext t x ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y))‖ ≤
            (MA * Real.sqrt (a t)) * Real.exp (MB₀ * (x₀ + v) ^ p) := by
          have hA_le : A₀ t x ≤ MA * Real.sqrt (a t) := (div_le_iff₀ hsq_pos).mp hAt
          exact (hbnd t ht x hx _ hz_mem).1.trans (mul_le_mul hA_le
            (Real.exp_le_exp.mpr (mul_le_mul hBt hzn_p (Real.rpow_nonneg (norm_nonneg _) p)
              (le_max_right _ _)))
            (Real.exp_nonneg _) (mul_nonneg (le_max_right _ _) hsq_pos.le))
        have hF_b : ‖F ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y))‖ ≤
            AF * Real.exp (BF * (x₀ + v) ^ q) :=
          (hF_bnd _).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzn_q hBF)) hAF)
        have hxv_p := greensRpowLeOneAdd hp.1 (by positivity : 0 ≤ x₀ + v) (le_max_left p q)
        have hxv_q := greensRpowLeOneAdd hq.1 (by positivity : 0 ≤ x₀ + v) (le_max_right p q)
        have hxv_pq : (x₀ + v) ^ pq ≤ 2 ^ pq * (x₀ ^ pq + v ^ pq) := by
          have hmx : x₀ + v ≤ 2 * max x₀ v := by linarith [le_max_left x₀ v, le_max_right x₀ v]
          have hr := (Real.rpow_le_rpow (by positivity) hmx hpq.1.le).trans_eq
            (Real.mul_rpow zero_le_two (le_max_of_le_left hx₀_pos.le))
          refine hr.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two pq))
          rcases le_total x₀ v with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg hx₀_pos.le pq]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg hv.le pq]
        have hpair : (Real.sqrt (a t))⁻¹ *
            (‖reducedGreensKernel a Gext t x ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y))‖ *
              ‖F ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y))‖) ≤
            M₀ * Real.exp (MB * 2 ^ pq * (x₀ ^ pq + v ^ pq)) := by
          have hmul1 : ‖reducedGreensKernel a Gext t x ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y))‖ *
              ‖F ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y))‖ ≤
              (AF * (MA * Real.sqrt (a t))) * Real.exp (MB * (1 + (x₀ + v) ^ pq)) := by
            have := mul_le_mul hred_b hF_b (norm_nonneg _)
              (mul_nonneg (mul_nonneg (le_max_right _ _) hsq_pos.le) (Real.exp_nonneg _))
            refine this.trans ?_
            have hr : MA * Real.sqrt (a t) * Real.exp (MB₀ * (x₀ + v) ^ p) *
                (AF * Real.exp (BF * (x₀ + v) ^ q)) =
                AF * (MA * Real.sqrt (a t)) *
                  Real.exp (MB₀ * (x₀ + v) ^ p + BF * (x₀ + v) ^ q) := by
              rw [Real.exp_add]; ring
            rw [hr]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            nlinarith [mul_le_mul_of_nonneg_left hxv_p (le_max_right CB (0 : ℝ)),
              mul_le_mul_of_nonneg_left hxv_q hBF]
          have hcancel : (Real.sqrt (a t))⁻¹ * (AF * (MA * Real.sqrt (a t))) = AF * MA := by
            field_simp [hsq_pos.ne']
          have hmul2 : (Real.sqrt (a t))⁻¹ *
              (‖reducedGreensKernel a Gext t x ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y))‖ *
                ‖F ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y))‖) ≤
              (AF * MA) * Real.exp (MB * (1 + (x₀ + v) ^ pq)) := by
            refine (mul_le_mul_of_nonneg_left hmul1 (inv_nonneg.mpr hsq_pos.le)).trans_eq ?_
            calc
              (Real.sqrt (a t))⁻¹ *
                  ((AF * (MA * Real.sqrt (a t))) * Real.exp (MB * (1 + (x₀ + v) ^ pq))) =
                ((Real.sqrt (a t))⁻¹ * (AF * (MA * Real.sqrt (a t)))) *
                  Real.exp (MB * (1 + (x₀ + v) ^ pq)) := by ring
              _ = (AF * MA) * Real.exp (MB * (1 + (x₀ + v) ^ pq)) := by rw [hcancel]
          refine hmul2.trans ?_
          dsimp only [M₀]
          rw [mul_assoc (AF * MA * Real.exp MB), ← Real.exp_add, mul_assoc (AF * MA),
            ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hx₀_pq_nn : 0 ≤ MB * 2 ^ pq * x₀ ^ pq :=
            mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg zero_le_two pq))
              (Real.rpow_nonneg hx₀_pos.le pq)
          linarith [mul_le_mul_of_nonneg_left hxv_pq (by positivity : 0 ≤ MB)]
        dsimp only [φ]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le),
          greensExt_eq_exp_mul_reduced a Gext t x ((σ : ℂ) * ((x₀ : ℂ) + rotRayC α y)),
          mul_assoc, norm_mul, norm_mul, hph, mul_left_comm (Real.sqrt (a t))⁻¹]
        refine (mul_le_mul_of_nonneg_left hpair (Real.exp_nonneg _)).trans_eq ?_
        rw [mul_left_comm, ← Real.exp_add]
      exact norm_integral_le_of_norm_le hMaj_t_int h_pt_bound
  have hRHS_lim : Tendsto (fun t : ℝ ↦ ∫ v in Ioi (0 : ℝ),
      M₀ * Real.exp (-c_s * v ^ 2 - 2 * Real.sqrt (a t) * Real.sin α * (x₀ - σ * x) * v +
        MB * 2 ^ pq * (x₀ ^ pq + v ^ pq))) (𝓝[>] 0) (𝓝 0) := by
    have hdom' : IntegrableOn (fun v : ℝ ↦
        M₀ * Real.exp (MB * 2 ^ pq * x₀ ^ pq) *
          Real.exp (-c_s * v ^ 2 + 0 * |v| + (MB * 2 ^ pq) * |v| ^ pq)) (Ioi 0) volume :=
      (integrable_exp_quad_lin_rpow_real hc_s 0 (by positivity) hpq).const_mul _ |>.integrableOn
    have hlim_int : Tendsto (fun t : ℝ ↦ ∫ v in Ioi (0 : ℝ),
        M₀ * Real.exp (-c_s * v ^ 2 - 2 * Real.sqrt (a t) * Real.sin α * (x₀ - σ * x) * v +
          MB * 2 ^ pq * (x₀ ^ pq + v ^ pq))) (𝓝[>] 0) (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun v : ℝ ↦ M₀ * Real.exp (MB * 2 ^ pq * x₀ ^ pq) *
          Real.exp (-c_s * v ^ 2 + 0 * |v| + (MB * 2 ^ pq) * |v| ^ pq)) ?_ ?_ hdom' ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        refine ((Continuous.continuousOn ?_).aestronglyMeasurable measurableSet_Ioi)
        refine continuous_const.mul (Real.continuous_exp.comp ?_)
        exact (((continuous_const.mul (continuous_pow 2)).sub
          (continuous_const.mul continuous_id)).add
          (continuous_const.mul (continuous_const.add (continuous_id.rpow_const fun _ ↦
            Or.inr hpq.1.le))))
      · filter_upwards [h_ev] with t ⟨_, _, _, _⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
        rw [Real.norm_of_nonneg (by positivity), abs_of_pos hv, zero_mul, add_zero,
          mul_assoc M₀, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hpos_v : 0 ≤ 2 * Real.sqrt (a t) * Real.sin α * (x₀ - σ * x) * v := by
          have := Real.sqrt_nonneg (a t); positivity
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
        have hsq_top : Tendsto (fun t : ℝ ↦ Real.sqrt (a t)) (𝓝[>] 0) atTop :=
          Real.tendsto_sqrt_atTop.comp haTop
        have hmul_top : Tendsto (fun t : ℝ ↦
            2 * Real.sqrt (a t) * Real.sin α * (x₀ - σ * x) * v) (𝓝[>] 0) atTop :=
          (Tendsto.atTop_mul_const (by positivity : 0 < 2 * Real.sin α * (x₀ - σ * x) * v)
            hsq_top).congr fun t ↦ by ring
        have hexp_atBot : Tendsto (fun t : ℝ ↦
            -c_s * v ^ 2 - 2 * Real.sqrt (a t) * Real.sin α * (x₀ - σ * x) * v +
              MB * 2 ^ pq * (x₀ ^ pq + v ^ pq)) (𝓝[>] 0) atBot := by
          have hneg := tendsto_neg_atTop_atBot.comp hmul_top
          have h_add := (tendsto_const_nhds
            (x := -c_s * v ^ 2 + MB * 2 ^ pq * (x₀ ^ pq + v ^ pq))).add_atBot hneg
          exact h_add.congr fun t ↦ by dsimp; ring
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hexp_atBot).const_mul M₀
    simpa using hlim_int
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS_lim
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [h_ev] with t ⟨ht, ha1, hAt, hBt⟩
  exact h_rescale_bound t ht ha1 hAt hBt

/-- Step 4 of Theorem 3.3 (`main.tex:531-566`): under `SatisfiesGreensAssumptions`, for every
`q ∈ (0, 2)`, `F ∈ 𝒜_q(ℂ)`, and `x ≠ 0`, `lim_{t → 0^+} Ψ(t, x; F) = F(x)`. -/
theorem tendsto_waveFunction_initial {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ}
    {M N : Matrix (Fin 2) (Fin 2) ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    (hass : SatisfiesGreensAssumptions T V M N G)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun t ↦ waveFunction G F t x) (𝓝[>] 0) (𝓝 (F (x : ℂ))) := by
  rw [satisfiesGreensAssumptions_def] at hass
  rcases hass with ⟨α, hα, Gext, a, hcore, hinit⟩
  rcases hinit x hx with ⟨x₀, hx₀_gt, hinit_phi⟩
  have hx₀_pos : 0 < x₀ := (abs_nonneg x).trans_lt hx₀_gt
  have hcore_orig := hcore
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨hT, hreal, hhol, _, _, _, haPos, _,
    p, hp, A₀, _, _, B₀, _, _, hc, hbnd, _, _⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨hF_diff, AF, hAF, BF, hBF, hF_bnd⟩
  have hsin := sin_pos_of_Ioo hα; have hcos := cos_pos_of_Ioo hα
  have hF_real_smooth : ContDiffOn ℝ ⊤ (fun y : ℝ ↦ F (y : ℂ)) (Icc (-x₀) x₀) :=
    ((hF_diff.contDiff.restrict_scalars ℝ).comp (Complex.ofRealCLM.contDiff)).contDiffOn
  have hlim_I2 : Tendsto (fun t ↦ ∫ y in (-x₀)..x₀, G t x y * F (y : ℂ)) (𝓝[>] 0) (𝓝 (F (x : ℂ))) :=
    hinit_phi (fun y : ℝ ↦ F (y : ℂ)) hF_real_smooth
  let cα : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let I3 : ℝ → ℂ := fun t ↦ cα * ∫ y in Ioi (0 : ℝ),
    Gext t x ((x₀ : ℂ) + rotRayC α y) * F ((x₀ : ℂ) + rotRayC α y)
  let I1 : ℝ → ℂ := fun t ↦ cα * ∫ y in Ioi (0 : ℝ),
    Gext t x (-((x₀ : ℂ) + rotRayC α y)) * F (-((x₀ : ℂ) + rotRayC α y))
  let I2 : ℝ → ℂ := fun t ↦ ∫ y in (-x₀)..x₀, G t x y * F (y : ℂ)
  have hT_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ timeInterval T := by
    by_cases htop : T = ⊤
    · subst htop; filter_upwards [self_mem_nhdsWithin] with t ht; rw [timeInterval_top]; exact ht
    · have hT_pos : 0 < T.toReal := ENNReal.toReal_pos hT.ne' htop
      filter_upwards [Ioo_mem_nhdsGT hT_pos] with t ⟨ht0, htT⟩
      exact mem_timeInterval_iff.mpr ⟨ht0, (ENNReal.ofReal_lt_iff_lt_toReal ht0.le htop).mpr htT⟩
  have hsplit : ∀ t ∈ timeInterval T, waveFunction G F t x = I1 t + I2 t + I3 t := fun t ht ↦ by
    have hat_pos : 0 < a t := haPos t ht
    have hA₀ := (hc A₀ (by simp)).2 t ht x hx; have hB₀ := (hc B₀ (by simp)).2 t ht x hx
    let f : ℂ → ℂ := fun z ↦ reducedGreensKernel a Gext t x z * F z
    have hred_cont : ContinuousOn (fun z ↦ reducedGreensKernel a Gext t x z) (doubleSector α) :=
      ((Continuous.continuousOn (Complex.continuous_exp.comp
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))).mul
        (hhol t ht x hx).1).congr fun z _ ↦ reducedGreensKernel_def a Gext t x z
    have hred_holo : DifferentiableOn ℂ (fun z ↦ reducedGreensKernel a Gext t x z)
        (interior (doubleSector α)) :=
      ((Differentiable.differentiableOn (Complex.differentiable_exp.comp
        (Differentiable.const_mul
          ((differentiable_id.sub_const (x : ℂ)).mul (differentiable_id.sub_const (x : ℂ)))
          (-Complex.I * (a t : ℂ))))).mul
        (hhol t ht x hx).2).congr fun z _ ↦ by
          simp only [reducedGreensKernel_def, Function.comp_apply, Pi.mul_apply, id_eq, sq]
    have hf_cont : ContinuousOn f (doubleSector α) := hred_cont.mul hF_diff.continuous.continuousOn
    have hf_holo : DifferentiableOn ℂ f (interior (doubleSector α)) :=
      hred_holo.mul hF_diff.differentiableOn
    set A_tot : ℝ := AF * A₀ t x * Real.exp (B₀ t x + BF)
    set B_tot : ℝ := B₀ t x + BF; set pq : ℝ := max p q
    have hf_bnd : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A_tot * Real.exp (B_tot * ‖z‖ ^ pq) :=
      fun z hz ↦ greensCombinedExpBound hp hq hA₀ hB₀ hAF hBF (hbnd t ht x hx z hz).1 (hF_bnd z)
    have hA_tot_nn : 0 ≤ A_tot := by positivity
    have hB_tot_nn : 0 ≤ B_tot := by positivity
    have hpq_mem : pq ∈ Ioo 0 2 := greensMaxMemIoo hp hq
    let gR : ℂ → ℂ := fun z ↦ f ((x₀ : ℂ) + z)
    have hgR_cont : ContinuousOn gR (sectorPos α) :=
      hf_cont.comp (by fun_prop) fun z hz ↦ by
        rcases (mem_sectorPos_iff_cone hα).mp hz with ⟨_, him, hcone⟩
        refine sectorPos_subset_doubleSector α ((mem_sectorPos_iff_cone hα).mpr ⟨?_, ?_, ?_⟩)
        · have hre : 0 < ((x₀ : ℂ) + z).re := by
            have : 0 ≤ z.re := by nlinarith
            simp only [Complex.add_re, Complex.ofReal_re]; linarith
          exact fun h0 ↦ by simp [h0] at hre
        · simp only [Complex.add_im, Complex.ofReal_im, zero_add]; exact him
        · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re,
            Complex.ofReal_re]; nlinarith
    have hgR_holo : DifferentiableOn ℂ gR (interior (sectorPos α)) :=
      hf_holo.comp (by fun_prop) fun z hz ↦ by
        rcases (mem_interior_sectorPos_iff_cone hα).mp hz with ⟨him, hcone⟩
        refine interior_sectorPos_subset_interior_doubleSector α
          ((mem_interior_sectorPos_iff_cone hα).mpr ⟨?_, ?_⟩)
        · simp only [Complex.add_im, Complex.ofReal_im, zero_add]; exact him
        · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re,
            Complex.ofReal_re]; nlinarith
    set A_R : ℝ := A_tot * Real.exp (B_tot * 2 ^ pq * x₀ ^ pq)
    set B_R : ℝ := B_tot * 2 ^ pq
    have hgR_bnd : ∀ z ∈ sectorPos α, ‖gR z‖ ≤ A_R * Real.exp (B_R * ‖z‖ ^ pq) := fun z hz ↦
      shifted_fresnel_bound_pos hα hA_tot_nn hB_tot_nn hpq_mem hf_bnd x₀ hx₀_pos hz
    have hprop_R := tendsto_fresnel_integral_pos (a := a t) (x := x - x₀) hat_pos hα hgR_cont
      hgR_holo (by positivity) (by positivity) hpq_mem hgR_bnd (-x₀)
    let gL : ℂ → ℂ := fun z ↦ f (-((x₀ : ℂ) + z))
    have hgL_cont : ContinuousOn gL (sectorPos α) :=
      hf_cont.comp (by fun_prop) fun z hz ↦ by
        rw [neg_mem_doubleSector_iff]
        rcases (mem_sectorPos_iff_cone hα).mp hz with ⟨_, him, hcone⟩
        refine sectorPos_subset_doubleSector α ((mem_sectorPos_iff_cone hα).mpr ⟨?_, ?_, ?_⟩)
        · have hre : 0 < ((x₀ : ℂ) + z).re := by
            have : 0 ≤ z.re := by nlinarith
            simp only [Complex.add_re, Complex.ofReal_re]; linarith
          exact fun h0 ↦ by simp [h0] at hre
        · simp only [Complex.add_im, Complex.ofReal_im, zero_add]; exact him
        · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re,
            Complex.ofReal_re]; nlinarith
    have hgL_holo : DifferentiableOn ℂ gL (interior (sectorPos α)) :=
      hf_holo.comp (by fun_prop) fun z hz ↦ by
        rcases (mem_interior_sectorPos_iff_cone hα).mp hz with ⟨him, hcone⟩
        refine neg_interior_sectorPos_subset_interior_doubleSector α (Set.mem_neg.mpr ?_)
        rw [neg_neg, mem_interior_sectorPos_iff_cone hα]
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re, Complex.ofReal_re]
        exact ⟨him, by nlinarith⟩
    have hgL_bnd : ∀ z ∈ sectorPos α, ‖gL z‖ ≤ A_R * Real.exp (B_R * ‖z‖ ^ pq) := fun z hz ↦
      shifted_fresnel_bound_pos hα hA_tot_nn hB_tot_nn hpq_mem
        (fun w hw ↦ by simpa [norm_neg] using hf_bnd (-w) (neg_mem_doubleSector_iff.mpr hw))
        x₀ hx₀_pos hz
    have hprop_L := tendsto_fresnel_integral_pos (a := a t) (x := -(x + x₀)) hat_pos hα hgL_cont
      hgL_holo (by positivity) (by positivity) hpq_mem hgL_bnd (-x₀)
    let I2_eps : ℝ → ℂ := fun ε ↦ ∫ y in Ioc (-x₀) x₀,
      (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)
    have hI2_meas : ∀ ε : ℝ, AEStronglyMeasurable
        (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))
        (volume.restrict (Ioc (-x₀) x₀)) := fun ε ↦ by
      have hcont : ContinuousOn (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * Gext t x (y : ℂ) *
          F (y : ℂ)) puncturedReal :=
        ((Continuous.continuousOn (by fun_prop)).mul
          ((hhol t ht x hx).1.comp Complex.continuous_ofReal.continuousOn fun y hy ↦
            ofReal_mem_doubleSector hα (mem_puncturedReal_iff.mp hy))).mul
          (hF_diff.continuous.comp Complex.continuous_ofReal).continuousOn
      refine ((measurable_piecewise_punctured_of_continuousOn hcont).aestronglyMeasurable.restrict)
        |>.congr ?_
      filter_upwards [ae_restrict_of_ae ae_ne_zero] with y hy0
      rw [Set.indicator_of_mem (mem_puncturedReal_iff.mpr hy0), hreal t ht x hx y hy0]
    set M_mid : ℝ := A_tot * Real.exp (B_tot * x₀ ^ pq)
    have hI2_lim : Tendsto I2_eps (𝓝[>] 0) (𝓝 (I2 t)) := by
      rw [show I2 t = ∫ y in Ioc (-x₀) x₀, G t x y * F (y : ℂ) by
        dsimp [I2]; exact intervalIntegral.integral_of_le (by linarith)]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_mid)
        (Filter.Eventually.of_forall hI2_meas) ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ae_ne_zero] with
          y ⟨hy_lo, hy_hi⟩ hy0
        rw [← hreal t ht x hx y hy0, greensExt_eq_exp_mul_reduced a Gext t x (y : ℂ),
          norm_mul, norm_mul, norm_mul, greensRealPhaseNormOne, one_mul]
        have hd_le : ‖(Real.exp (-ε * y ^ 2) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
        have hf_le : ‖reducedGreensKernel a Gext t x (y : ℂ)‖ * ‖F (y : ℂ)‖ ≤ M_mid := by
          have hfb := norm_mul (reducedGreensKernel a Gext t x (y : ℂ)) (F (y : ℂ)) ▸
            hf_bnd (y : ℂ) (ofReal_mem_doubleSector hα hy0)
          rw [Complex.norm_real, Real.norm_eq_abs] at hfb
          exact hfb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg y)
              (abs_le.mpr ⟨by linarith, hy_hi⟩) hpq_mem.1.le) hB_tot_nn)) hA_tot_nn)
        rw [mul_assoc]
        exact (mul_le_mul hd_le hf_le (by positivity) zero_le_one).trans_eq (one_mul _)
      · filter_upwards [ae_restrict_of_ae ae_ne_zero] with y _
        have hc0 : Continuous fun ε : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ) := by
          fun_prop
        simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcombine_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) =
          (∫ y in Ioi (0 : ℝ), Complex.exp (-(ε : ℂ) * ((y : ℂ) - (-x₀ : ℝ)) ^ 2) *
            Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - (-(x + x₀) : ℝ)) ^ 2) * gL y) +
          I2_eps ε +
          (∫ y in Ioi (0 : ℝ), Complex.exp (-(ε : ℂ) * ((y : ℂ) - (-x₀ : ℝ)) ^ 2) *
            Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - (x - x₀ : ℝ)) ^ 2) * gR y) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      let φ : ℝ → ℂ := fun y ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)
      have hφ_int : Integrable φ volume :=
        realFresnelIntegrableDamped hα hcore_orig hq hF ht hx hε
      have hsplit_1 : (∫ y : ℝ, φ y) = (∫ y in Iic x₀, φ y) + ∫ y in Ioi x₀, φ y :=
        (intervalIntegral.integral_Iic_add_Ioi hφ_int.integrableOn hφ_int.integrableOn).symm
      have hsplit_2 : (∫ y in Iic x₀, φ y) = (∫ y in Iic (-x₀), φ y) + I2_eps ε := by
        have hsub := intervalIntegral.integral_Iic_sub_Iic (f := φ) (μ := volume)
          (a := -x₀) (b := x₀) hφ_int.integrableOn hφ_int.integrableOn
        rw [intervalIntegral.integral_of_le (by linarith)] at hsub
        exact eq_add_of_sub_eq' hsub
      have htailR : (∫ y in Ioi x₀, φ y) = ∫ y in Ioi (0 : ℝ),
          Complex.exp (-(ε : ℂ) * ((y : ℂ) - (-x₀ : ℝ)) ^ 2) *
            Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - (x - x₀ : ℝ)) ^ 2) * gR y := by
        have heq_m := ((MeasureTheory.measurePreserving_add_right (volume : Measure ℝ)
          x₀).setIntegral_preimage_emb (MeasurableEquiv.addRight x₀).measurableEmbedding
          φ (Ioi x₀)).symm
        have hpre : (fun u : ℝ ↦ u + x₀) ⁻¹' Ioi x₀ = Ioi (0 : ℝ) := by
          ext u; simp
        change (∫ y in Ioi x₀, φ y) =
          ∫ u in (fun u : ℝ ↦ u + x₀) ⁻¹' Ioi x₀, φ (u + x₀) at heq_m
        rw [hpre] at heq_m
        rw [heq_m]
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        dsimp only [φ, gR, f]
        rw [← hreal t ht x hx (y + x₀) (by linarith),
          greensExt_eq_exp_mul_reduced a Gext t x ((y + x₀ : ℝ) : ℂ), Complex.ofReal_exp]
        have hcast : ((y + x₀ : ℝ) : ℂ) = (x₀ : ℂ) + (y : ℂ) := by push_cast; ring
        rw [hcast]
        have he1 : -(ε : ℂ) * ((y : ℂ) - ((-x₀ : ℝ) : ℂ)) ^ 2 = (-(ε * (y + x₀) ^ 2) : ℂ) := by
          push_cast; ring
        have he2 : Complex.I * (a t : ℂ) * ((y : ℂ) - ((x - x₀ : ℝ) : ℂ)) ^ 2 =
            Complex.I * (a t : ℂ) * ((x₀ : ℂ) + (y : ℂ) - (x : ℂ)) ^ 2 := by
          push_cast; ring
        rw [he1, he2]; push_cast; ring
      have htailL : (∫ y in Iic (-x₀), φ y) = ∫ y in Ioi (0 : ℝ),
          Complex.exp (-(ε : ℂ) * ((y : ℂ) - (-x₀ : ℝ)) ^ 2) *
            Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - (-(x + x₀) : ℝ)) ^ 2) * gL y := by
        have heq_neg : (∫ y in Iic (-x₀), φ y) = ∫ y in Ioi x₀, φ (-y) := by
          simp [integral_comp_neg_Ioi]
        have heq_m := ((MeasureTheory.measurePreserving_add_right (volume : Measure ℝ)
          x₀).setIntegral_preimage_emb (MeasurableEquiv.addRight x₀).measurableEmbedding
          (fun u ↦ φ (-u)) (Ioi x₀)).symm
        have hpre : (fun u : ℝ ↦ u + x₀) ⁻¹' Ioi x₀ = Ioi (0 : ℝ) := by
          ext u; simp
        change (∫ y in Ioi x₀, φ (-y)) =
          ∫ u in (fun u : ℝ ↦ u + x₀) ⁻¹' Ioi x₀, φ (-(u + x₀)) at heq_m
        rw [hpre] at heq_m
        rw [heq_neg, heq_m]
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        dsimp only [φ, gL, f]
        rw [← hreal t ht x hx (-(y + x₀)) (by linarith),
          greensExt_eq_exp_mul_reduced a Gext t x ((-(y + x₀) : ℝ) : ℂ), Complex.ofReal_exp]
        have hcast : ((-(y + x₀) : ℝ) : ℂ) = -((x₀ : ℂ) + (y : ℂ)) := by push_cast; ring
        rw [hcast]
        have he1 : -(ε : ℂ) * ((y : ℂ) - ((-x₀ : ℝ) : ℂ)) ^ 2 = (-(ε * (-(y + x₀)) ^ 2) : ℂ) := by
          push_cast; ring
        have he2 : Complex.I * (a t : ℂ) * ((y : ℂ) - ((-(x + x₀) : ℝ) : ℂ)) ^ 2 =
            Complex.I * (a t : ℂ) * (-((x₀ : ℂ) + (y : ℂ)) - (x : ℂ)) ^ 2 := by
          push_cast; ring
        rw [he1, he2]; push_cast; ring
      rw [hsplit_1, hsplit_2, htailR, htailL]
    have hR_lim_eq : cα * (∫ y in Ioi (0 : ℝ), Complex.exp (Complex.I * (a t : ℂ) *
        ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - (x - x₀ : ℝ)) ^ 2) *
        gR ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) = I3 t := by
      dsimp only [I3, cα]; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      dsimp only [gR, f]; rw [← rotRayC_eq]
      have hphase_eq : (rotRayC α y - ((x - x₀ : ℝ) : ℂ)) ^ 2 =
          (((x₀ : ℂ) + rotRayC α y) - (x : ℂ)) ^ 2 := by
        push_cast; ring
      rw [hphase_eq, ← mul_assoc _ (reducedGreensKernel _ _ _ _ _),
        ← greensExt_eq_exp_mul_reduced a Gext t x ((x₀ : ℂ) + rotRayC α y)]
    have hL_lim_eq : cα * (∫ y in Ioi (0 : ℝ), Complex.exp (Complex.I * (a t : ℂ) *
        ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - (-(x + x₀) : ℝ)) ^ 2) *
        gL ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) = I1 t := by
      dsimp only [I1, cα]; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      dsimp only [gL, f]; rw [← rotRayC_eq]
      have hphase_eq : (rotRayC α y - ((-(x + x₀) : ℝ) : ℂ)) ^ 2 =
          (-((x₀ : ℂ) + rotRayC α y) - (x : ℂ)) ^ 2 := by
        push_cast; ring
      rw [hphase_eq, ← mul_assoc _ (reducedGreensKernel _ _ _ _ _),
        ← greensExt_eq_exp_mul_reduced a Gext t x (-((x₀ : ℂ) + rotRayC α y))]
    rw [hR_lim_eq] at hprop_R; rw [hL_lim_eq] at hprop_L
    have hlim_G : Tendsto (fun ε : ℝ ↦ ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))
        (𝓝[>] 0) (𝓝 (waveFunction G F t x)) := by
      have hwf := hasWaveFunctionLimit_of_core hα hcore_orig hq hF ht hx
      have hweq := hwf.waveFunction_eq
      rw [hasWaveFunctionLimit_def] at hwf
      exact hweq ▸ hwf.2
    exact tendsto_nhds_unique hlim_G
      (((hprop_L.add hI2_lim).add hprop_R).congr' (hcombine_eps.mono fun _ h ↦ h.symm))
  have hI3_lim : Tendsto I3 (𝓝[>] 0) (𝓝 0) :=
    (tail_integral_tendsto_zero hα hcore_orig hq hF hx hx₀_gt 1 (Or.inl rfl)).congr fun t ↦ by
      simp [I3, cα]
  have hI1_lim : Tendsto I1 (𝓝[>] 0) (𝓝 0) :=
    (tail_integral_tendsto_zero hα hcore_orig hq hF hx hx₀_gt (-1) (Or.inr rfl)).congr fun t ↦ by
      simp [I1, cα]
  have hcomb_lim : Tendsto (fun t ↦ I1 t + I2 t + I3 t) (𝓝[>] 0) (𝓝 (0 + F (x : ℂ) + 0)) :=
    (hI1_lim.add hlim_I2).add hI3_lim
  rw [zero_add, add_zero] at hcomb_lim
  exact hcomb_lim.congr' (hT_nhds.mono fun t ht ↦ (hsplit t ht).symm)

/-! ### Step 5: Continuous dependence on `F ∈ 𝒜_q(ℂ)` -/

/-- Step 5 of Theorem 3.3 (`main.tex:570-601`): under `SatisfiesGreensCoreOn (doubleSector α)`,
convergence `F_n → F₀` in `𝒜_q(ℂ)` (`q ∈ (0, 2)`) implies `Ψ(t, x; F_n) → Ψ(t, x; F₀)` for
fixed `t ∈ (0, T)` uniformly on every compact subset `K ⊆ ℝ \ {0}`. -/
theorem tendstoUniformlyOn_waveFunction_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {Fseq : ℕ → ℂ → ℂ} {F₀ : ℂ → ℂ}
    (hconv : TendstoInExpGrowthEntire q Fseq F₀) {t : ℝ} (ht : t ∈ timeInterval T)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ puncturedReal) :
    TendstoUniformlyOn (fun n x ↦ waveFunction G (Fseq n) t x)
      (waveFunction G F₀ t) atTop K := by
  have hcore_orig := hcore
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, _, _, _, _, haPos, _, p, hp, A₀, _, _, B₀, _, _, hc, hbnd, _, _⟩
  rw [tendstoInExpGrowthEntire_iff_forall_eps] at hconv
  rcases hconv with ⟨hFseq, hF₀, B, hB, hFeps⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  rcases hK.exists_bound_of_continuousOn
    ((hc A₀ (by simp)).1.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht, hK_sub hx⟩) with ⟨MA₀', hMA₀'⟩
  rcases hK.exists_bound_of_continuousOn
    ((hc B₀ (by simp)).1.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht, hK_sub hx⟩) with ⟨MB₀', hMB₀'⟩
  rcases hK.exists_bound_of_continuousOn continuousOn_id with ⟨Mx', hMx'⟩
  set MA₀ : ℝ := max MA₀' 0; set MB₀ : ℝ := max MB₀' 0; set Mx : ℝ := max Mx' 0
  have hbA₀ : ∀ x ∈ K, A₀ t x ≤ MA₀ := fun x hx ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMA₀' x hx).trans (le_max_left _ _))
  have hbB₀ : ∀ x ∈ K, B₀ t x ≤ MB₀ := fun x hx ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMB₀' x hx).trans (le_max_left _ _))
  have hMx : ∀ x ∈ K, |x| ≤ Mx := fun x hx ↦
    (Real.norm_eq_abs x ▸ hMx' x hx).trans (le_max_left _ _)
  have hsin := sin_pos_of_Ioo hα; have hcos := cos_pos_of_Ioo hα
  have hat_pos : 0 < a t := haPos t ht
  set c : ℝ := 2 * a t * Real.sin α * Real.cos α; have hc_pos : 0 < c := by positivity
  set MB : ℝ := MB₀ + B
  let coreExp : ℝ → ℝ := fun y ↦
    MA₀ * Real.exp MB * Real.exp (-c * y ^ 2 + 2 * a t * Mx * |y| + MB * |y| ^ max p q)
  have hcore_int : Integrable coreExp volume :=
    (integrable_exp_quad_lin_rpow_real hc_pos (2 * a t * Mx) (by positivity)
      (greensMaxMemIoo hp hq)).const_mul _
  set J : ℝ := ∫ y : ℝ, coreExp y
  have hJ_nn : 0 ≤ J := integral_nonneg fun y ↦ by dsimp [coreExp]; positivity
  have hJ_pos : 0 < J + 1 := by linarith
  filter_upwards [hFeps (ε / (J + 1)) (div_pos hε hJ_pos)] with n hn x hxK
  have hx0 : x ≠ 0 := mem_puncturedReal_iff.mp (hK_sub hxK)
  have hdiff_wave : waveFunction G F₀ t x - waveFunction G (Fseq n) t x =
      -(Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
        Gext t x (rotRayC α y) * (Fseq n (rotRayC α y) - F₀ (rotRayC α y))) := by
    have hrot_seq : (fun y : ℝ ↦ Gext t x (rotRayC α y) * Fseq n (rotRayC α y)) =
        fun y : ℝ ↦ Gext t x ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          Fseq n ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := rfl
    have hrot_0 : (fun y : ℝ ↦ Gext t x (rotRayC α y) * F₀ (rotRayC α y)) =
        fun y : ℝ ↦ Gext t x ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          F₀ ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) := rfl
    have hi_seq := hrot_seq ▸ integrable_rotated_greens_of_core hα hcore_orig hq (hFseq n) ht hx0
    have hi_0 := hrot_0 ▸ integrable_rotated_greens_of_core hα hcore_orig hq hF₀ ht hx0
    have hsub : (∫ y : ℝ, Gext t x ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          F₀ ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) -
        (∫ y : ℝ, Gext t x ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
          Fseq n ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) =
        ∫ y : ℝ, Gext t x (rotRayC α y) * (F₀ (rotRayC α y) - Fseq n (rotRayC α y)) := by
      rw [← integral_sub hi_0 hi_seq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [rotRayC_eq]; ring)
    rw [waveFunction_eq_rotated_integral hα hcore_orig hq (hFseq n) ht hx0,
      waveFunction_eq_rotated_integral hα hcore_orig hq hF₀ ht hx0, ← mul_sub, hsub, ← mul_neg]
    congr 1; rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  rw [dist_eq_norm, hdiff_wave, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hbound_le : ‖∫ y : ℝ, Gext t x (rotRayC α y) *
      (Fseq n (rotRayC α y) - F₀ (rotRayC α y))‖ ≤ ∫ y : ℝ, (ε / (J + 1)) * coreExp y := by
    refine norm_integral_le_of_norm_le (hcore_int.const_mul _) ?_
    filter_upwards [ae_ne_zero] with y hy0
    rw [greensExt_eq_exp_mul_reduced a Gext t x (rotRayC α y), mul_assoc, norm_mul]
    have hph : ‖Complex.exp (Complex.I * (a t : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2)‖ ≤
        Real.exp (-c * y ^ 2 + 2 * a t * Mx * |y|) := by
      refine (greensNormPhaseExpRotRayC α (a t) x y).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_pos hat_pos]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMx x hxK)
        (by positivity : 0 ≤ 2 * a t)) (abs_nonneg y)
      dsimp only [c]; linarith
    have hFb : ‖Fseq n (rotRayC α y) - F₀ (rotRayC α y)‖ ≤
        (ε / (J + 1)) * Real.exp (B * |y| ^ q) := by
      simpa only [norm_rotRayC] using hn (rotRayC α y)
    have hred := greensExpRpowPairLe hp hq (le_max_right MA₀' 0) ((hc B₀ (by simp)).2 t ht x hx0)
      (by positivity : 0 ≤ ε / (J + 1)) hB (show B₀ t x + B ≤ MB from by linarith [hbB₀ x hxK])
      (norm_rotRayC α y ▸ (hbnd t ht x hx0 _ (mul_exp_I_mem_doubleSector hα hy0)).1 |>.trans
        (mul_le_mul_of_nonneg_right (hbA₀ x hxK) (Real.exp_nonneg _))) hFb
    rw [norm_mul]
    refine (mul_le_mul hph hred (by positivity) (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [coreExp]
    have hrearr : Real.exp (-c * y ^ 2 + 2 * a t * Mx * |y|) *
        ((ε / (J + 1)) * MA₀ * Real.exp MB * Real.exp (MB * |y| ^ max p q)) =
        (ε / (J + 1)) * (MA₀ * Real.exp MB *
          (Real.exp (-c * y ^ 2 + 2 * a t * Mx * |y|) * Real.exp (MB * |y| ^ max p q))) := by ring
    rw [hrearr, ← Real.exp_add]
  rw [integral_const_mul] at hbound_le
  have hlt_strict : (ε / (J + 1)) * J < (ε / (J + 1)) * (J + 1) :=
    mul_lt_mul_of_pos_left (by linarith) (div_pos hε hJ_pos)
  rw [div_mul_cancel₀ ε hJ_pos.ne'] at hlt_strict
  linarith

/-! ### Headline Theorem 3.3 (`satz_Greensfunction`) and Eq. (3.3b) counterexample -/

/-- Theorem 3.3 (`satz_Greensfunction`, `main.tex:379-389`): under `SatisfiesGreensAssumptions`,
for every `q ∈ (0, 2)` and `F ∈ 𝒜_q(ℂ)`, the wave function `Ψ(t, x) = waveFunction G F t x`
exists as the `ε → 0⁺` Gaussian limit, solves the Cauchy problem (3.3a–c) on
`(0, T) × (ℝ \ {0})`, depends `ℂ`-linearly on `F`, and depends continuously on `F ∈ 𝒜_q(ℂ)`
uniformly on compact subsets of `ℝ \ {0}`. -/
theorem thm_greensFunction_cauchy {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ}
    {M N : Matrix (Fin 2) (Fin 2) ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    (hass : SatisfiesGreensAssumptions T V M N G)
    {q : ℝ} (hq : q ∈ Ioo 0 2) :
    (∀ F ∈ expGrowthEntireSpace q,
      (∀ t ∈ timeInterval T, ∀ x ≠ 0,
        HasWaveFunctionLimit G F t x (waveFunction G F t x)) ∧
      IsSchrodingerSolution T V M N (fun x : ℝ ↦ F (x : ℂ)) (waveFunction G F)) ∧
    (∀ t ∈ timeInterval T, ∀ x ≠ 0,
      (∀ F₁ ∈ expGrowthEntireSpace q, ∀ F₂ ∈ expGrowthEntireSpace q,
        waveFunction G (fun z ↦ F₁ z + F₂ z) t x =
          waveFunction G F₁ t x + waveFunction G F₂ t x) ∧
      (∀ c : ℂ, ∀ F ∈ expGrowthEntireSpace q,
        waveFunction G (fun z ↦ c * F z) t x = c * waveFunction G F t x)) ∧
    (∀ Fseq : ℕ → ℂ → ℂ, ∀ F₀ : ℂ → ℂ, TendstoInExpGrowthEntire q Fseq F₀ →
      ∀ t ∈ timeInterval T, ∀ K : Set ℝ, IsCompact K → K ⊆ puncturedReal →
        TendstoUniformlyOn (fun n x ↦ waveFunction G (Fseq n) t x)
          (waveFunction G F₀ t) atTop K) := by
  have hass_orig := hass
  rw [satisfiesGreensAssumptions_def] at hass
  rcases hass with ⟨α, hα, Gext, a, hcore, _⟩
  refine ⟨fun F hF ↦ ⟨fun t ht x hx ↦ ?_, ?_⟩, fun t ht x hx ↦ ⟨?_, ?_⟩, ?_⟩
  · have hlim := hasWaveFunctionLimit_of_core hα hcore hq hF ht hx
    rwa [← hlim.waveFunction_eq] at hlim
  · rw [isSchrodingerSolution_def]
    exact ⟨memAC12_waveFunction_of_core hα hcore hq hF,
      ae_schrodinger_waveFunction_of_core hα hcore hq hF,
      fun t ht ↦ satisfiesTransmission_waveFunction_of_core hα hcore hq hF ht,
      fun x hx ↦ tendsto_waveFunction_initial hass_orig hq hF hx⟩
  · exact fun F₁ hF₁ F₂ hF₂ ↦ waveFunction_add hα hcore hq hF₁ hF₂ ht hx
  · exact fun c F hF ↦ waveFunction_smul hα hcore hq c hF ht hx
  · exact fun Fseq F₀ hconv t ht K hK hK_sub ↦
      tendstoUniformlyOn_waveFunction_of_core hα hcore hq hconv ht hK hK_sub

/-- Formal counterexample refuting the literal transmission equation `M (u(0^+), u(0^+))^T =
N (u'(0^+), -u'(0^-))^T` in `main.tex:303` (`Eq_Psi_transmission`) vs `M (u(0^+), u(0^-))^T =
N (u'(0^+), -u'(0^-))^T`: taking `M = 1`, `N = 0`, and `u(x) = 0` for `x > 0`, `u(x) = 1` for
`x ≤ 0` satisfies `SatisfiesTransmissionLiteralTypo 1 0 u` but violates
`SatisfiesTransmission 1 0 u`. -/
theorem exists_counterexample_transmissionLiteralTypo :
    ∃ (M N : Matrix (Fin 2) (Fin 2) ℂ) (u : ℝ → ℂ),
      SatisfiesTransmissionLiteralTypo M N u ∧ ¬ SatisfiesTransmission M N u := by
  refine ⟨1, 0, fun x : ℝ ↦ if 0 < x then 0 else 1, ?_, ?_⟩
  · rw [satisfiesTransmissionLiteralTypo_def]
    refine Or.inr (Or.inl ⟨one_ne_zero, rfl, 0, ?_, by simp⟩)
    exact tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); simp [hx])
  · rw [satisfiesTransmission_def]
    rintro (⟨h1, _⟩ | ⟨_, _, uP, uM, hp, hm, hvec⟩ | ⟨hN, _⟩)
    · exact one_ne_zero h1
    · have hp' : Tendsto (fun x : ℝ ↦ if 0 < x then (0 : ℂ) else 1) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); simp [hx])
      have hm' : Tendsto (fun x : ℝ ↦ if 0 < x then (0 : ℂ) else 1) (𝓝[<] 0) (𝓝 1) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0); simp [not_lt.mpr hx.le])
      have h1_eq := congrFun hvec 1
      simp [tendsto_nhds_unique hp hp', tendsto_nhds_unique hm hm'] at h1_eq
    · exact hN rfl

end Papers.arxiv_2203_10055
