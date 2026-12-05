module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13300.Truncation

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Smooth Comparison Elements, Weak/Distributional Solutions, and Disjoint Test Bumps

This module constructs global $C^1 \cap D^{1,2}(\mathbb{R}^N)$ comparison elements
(`D12.ofContDiff`), exterior-domain test-function approximations
(`D12.exists_testFunction_approx_of_ae_zero_ball`) for Lemma 3.3, weak and distributional
solutions of $-\Delta u + V(x)u = f(x, u)$ together with their
compatibility (`IsWeakSol.isDistributionalSol`), arbitrary finite families of disjointly supported
nonnegative test functions inside any ball $B_{r_0}(x_0)$, and explicit
nonnegative and sign-changing admissible potentials.

## Main declarations

* `Papers.arxiv_2212_13300.D12.ofContDiff`,
  `Papers.arxiv_2212_13300.D12.exists_testFunction_approx_of_ae_zero_ball`.
* `Papers.arxiv_2212_13300.IsDistributionalSol`, `Papers.arxiv_2212_13300.IsWeakSol`,
  `Papers.arxiv_2212_13300.IsWeakSol.isDistributionalSol`.
* `Papers.arxiv_2212_13300.exists_disjoint_support_nonneg_testFunctions`,
  `Papers.arxiv_2212_13300.linearIndependent_ofTestFunction_disjoint_support`.
* `Papers.arxiv_2212_13300.isAdmissiblePot_inv_one_add_norm_pow_four`,
  `Papers.arxiv_2212_13300.exists_signChanging_isAdmissiblePot`.

## Source correspondence

* `main.tex` (`arXiv:2212.13300v2`), Section 1 (distributional
  sense), Section 2 (weak solutions in $E$), Section 3, and Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13300

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Smooth `C¹` functions in `D^{1,2}(ℝ^N)` and exterior test-function approximation -/

/-- Any `g ∈ C¹(ℝ^N)` with `g ∈ L^{2^*}(ℝ^N)` and `∇g ∈ L²(ℝ^N, ℝ^N)` belongs to `D^{1,2}(ℝ^N)`. -/
theorem D12.ofContDiff {N : ℕ} (hN : 3 ≤ N) {g : RN N → ℝ}
    (hg_c1 : ContDiff ℝ 1 g) (hg_lp : MemLp g (d12Exp N) volume) (hg_grad : MemLp (∇ g) 2 volume) :
    ∃ u : D12 N, d12Val hN u =ᵐ[volume] g ∧ d12Grad u =ᵐ[volume] ∇ g := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  obtain ⟨C_cut, hC_cut, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := RN N)
  choose ψ hψ_cd hψ_range hψ_one hψ_supp hψ_grad _ using fun k : ℕ ↦
    hcut 0 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (k : ℝ) + 1 < 2 * ((k : ℝ) + 1))
  have hψ_c1 : ∀ k, ContDiff ℝ (1 : ℕ∞) (ψ k) := fun k ↦ (hψ_cd k).of_le (by simp)
  let gSeq : ℕ → RN N → ℝ := fun k x ↦ ψ k x * g x
  have hgSeq_c1 : ∀ k, ContDiff ℝ (1 : ℕ∞) (gSeq k) := fun k ↦
    (hψ_c1 k).mul (hg_c1.of_le (by simp))
  have hgSeq_cpt : ∀ k, HasCompactSupport (gSeq k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * ((k : ℝ) + 1)))
      fun x hx ↦ hψ_supp k (subset_tsupport (ψ k) (Function.mem_support.mpr fun h0 ↦
        hx (by dsimp [gSeq]; rw [h0, zero_mul])))
  have hψ_mem01 : ∀ k x, ψ k x ∈ Icc (0 : ℝ) 1 := fun k x ↦ hψ_range k (mem_range_self x)
  have hψ_tendsto_one : ∀ x : RN N, Tendsto (fun k ↦ ψ k x) atTop (𝓝 1) :=
    fun x ↦ by
      obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
      exact tendsto_const_nhds.congr' (eventually_ge_atTop K |>.mono fun k hk ↦
        (hψ_one k (mem_closedBall_zero_iff.mpr (by
          linarith [show (K : ℝ) ≤ k by exact_mod_cast hk]))).symm)
  have hg_lim : Tendsto (fun k ↦ eLpNorm (gSeq k - g) (d12Exp N) volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) d12Exp_ne_top
      (.of_forall fun k ↦ (hgSeq_c1 k).continuous.aestronglyMeasurable) hg_lp
      (.of_forall fun k ↦ .of_forall fun x ↦ by
        have h01 := hψ_mem01 k x
        rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm,
          show gSeq k x - g x = (ψ k x - 1) * g x from by dsimp [gSeq]; ring,
          Real.norm_eq_abs, abs_mul, abs_of_nonpos (by linarith [h01.2]), neg_sub, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) (by linarith [h01.1])))
      (.of_forall fun x ↦ by
        simpa [gSeq, one_mul] using (hψ_tendsto_one x).mul (tendsto_const_nhds (x := g x)))
  have hgrad1_lim : Tendsto (fun k ↦ eLpNorm ((fun x ↦ ψ k x • ∇ g x) - ∇ g) 2 volume)
      atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofNat_ne_top
      (.of_forall fun k ↦ (hψ_cd k).continuous.aestronglyMeasurable.smul
        hg_grad.aestronglyMeasurable) hg_grad
      (.of_forall fun k ↦ .of_forall fun x ↦ by
        have h01 := hψ_mem01 k x
        rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm,
          show ψ k x • ∇ g x - ∇ g x = (ψ k x - 1) • ∇ g x from by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [h01.2]), neg_sub]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h01.1])))
      (.of_forall fun x ↦ by
        simpa [one_smul] using (hψ_tendsto_one x).smul (tendsto_const_nhds (x := ∇ g x)))
  have hgrad2_lim : Tendsto (fun k ↦ eLpNorm (fun x ↦ g x • ∇ (ψ k) x) 2 volume) atTop (𝓝 0) := by
    have hHolder : ENNReal.HolderTriple (N : ℝ≥0∞) (d12Exp N) 2 := by
      refine ⟨?_⟩; rw [add_comm]; simpa [finrank_euclideanSpace_fin] using d12Exp_eq hN
    set V₁ : ℝ≥0∞ := volume (closedBall (0 : RN N) 1)
    set K_ann : ℝ≥0∞ := ENNReal.ofReal (2 * C_cut) * V₁ ^ (1 / (N : ℝ))
    have hK_ann_top : K_ann ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (isCompact_closedBall _ _).measure_lt_top.ne)
    have hN0 : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hbound_k : ∀ k : ℕ, eLpNorm (fun x ↦ g x • ∇ (ψ k) x) 2 volume ≤
        K_ann * eLpNorm ((ball (0 : RN N) ((k : ℝ) + 1))ᶜ.indicator g)
          (d12Exp N) volume := fun k ↦ by
      set Rk : ℝ := (k : ℝ) + 1
      have hRk_pos : 0 < Rk := by positivity
      set B_out := closedBall (0 : RN N) (2 * Rk)
      set φk : RN N → ℝ := B_out.indicator fun _ ↦ C_cut / Rk
      set Uk : RN N → ℝ := (ball (0 : RN N) Rk)ᶜ.indicator g
      have hgradψ_meas : AEStronglyMeasurable (∇ (ψ k)) volume :=
        ((InnerProductSpace.toDual ℝ (RN N)).symm.continuous.comp
          ((hψ_c1 k).continuous_fderiv one_ne_zero)).aestronglyMeasurable
      have hpt : ∀ x, ‖(fun y ↦ g y • ∇ (ψ k) y) x‖ₑ ≤ ‖(φk • Uk) x‖ₑ := fun x ↦ by
        change ‖g x • ∇ (ψ k) x‖ₑ ≤ ‖φk x * Uk x‖ₑ
        by_cases hx_in : x ∈ ball (0 : RN N) Rk
        · have hev : ψ k =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := mem_of_superset (isOpen_ball.mem_nhds hx_in)
            fun _ hz ↦ hψ_one k (ball_subset_closedBall hz)
          simp [gradient, show fderiv ℝ (ψ k) x = 0 by simpa [fderiv_const] using hev.fderiv_eq]
        · by_cases hx_out : x ∈ B_out
          · rw [show φk x = C_cut / Rk from indicator_of_mem hx_out _,
              show Uk x = g x from indicator_of_mem hx_in _, ← ofReal_norm, ← ofReal_norm,
              norm_smul, norm_mul, Real.norm_of_nonneg (div_nonneg hC_cut hRk_pos.le), mul_comm]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg (g x)))
            have hgb := hψ_grad k x
            rwa [show 2 * ((k : ℝ) + 1) - ((k : ℝ) + 1) = Rk by dsimp [Rk]; ring] at hgb
          · have hf0 : fderiv ℝ (ψ k) x = 0 := image_eq_zero_of_notMem_tsupport
              fun h ↦ hx_out (hψ_supp k (tsupport_fderiv_subset ℝ h))
            simp [gradient, hf0]
      have hφk_norm : eLpNorm φk (N : ℝ≥0∞) volume = K_ann := by
        rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet
          (Nat.cast_ne_zero.mpr hN0) (ENNReal.natCast_ne_top N), ENNReal.toReal_natCast,
          Real.eNorm_eq_ofReal (div_nonneg hC_cut hRk_pos.le)]
        have h1 := Measure.addHaar_closedBall
          (μ := (volume : Measure (RN N))) 0 (r := 2 * Rk) (by positivity)
        have h2 := Measure.addHaar_closedBall
          (μ := (volume : Measure (RN N))) 0 (r := 1) zero_le_one
        rw [one_pow, ENNReal.ofReal_one, one_mul] at h2
        rw [finrank_euclideanSpace_fin, ← h2] at h1
        rw [h1, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          mul_one_div_cancel hN_pos.ne', ENNReal.rpow_one, ← mul_assoc,
          ← ENNReal.ofReal_mul (div_nonneg hC_cut hRk_pos.le),
          show C_cut / Rk * (2 * Rk) = 2 * C_cut by field_simp [hRk_pos.ne']]
      exact (eLpNorm_mono_eNorm (hg_c1.continuous.aestronglyMeasurable.smul hgradψ_meas) hpt).trans
        (hφk_norm ▸ eLpNorm_smul_le_mul_eLpNorm (aestronglyMeasurable_const.indicator
          measurableSet_closedBall) (hg_c1.continuous.aestronglyMeasurable.indicator
            measurableSet_ball.compl))
    have htail_lim : Tendsto (fun k : ℕ ↦
        eLpNorm ((ball (0 : RN N) ((k : ℝ) + 1))ᶜ.indicator g)
          (d12Exp N) volume) atTop (𝓝 0) := by
      simpa only [sub_zero] using TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto
        (g := (0 : RN N → ℝ)) (C := 1) d12Exp_ne_top
        (.of_forall fun k ↦
          hg_c1.continuous.aestronglyMeasurable.indicator measurableSet_ball.compl)
        hg_lp (.of_forall fun k ↦ .of_forall fun x ↦ by
          rw [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul]
          exact eNorm_indicator_le_eNorm_self _ x)
        (.of_forall fun x ↦ by
          obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop K] with k hk
          have hx_ball : x ∈ ball (0 : RN N) ((k : ℝ) + 1) := by
            rw [mem_ball_zero_iff]; linarith [show (K : ℝ) ≤ k by exact_mod_cast hk]
          simp [hx_ball])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul htail_lim (Or.inr hK_ann_top))
      (fun _ ↦ bot_le) hbound_k
  have hgradg_lim : Tendsto (fun k ↦ eLpNorm (∇ (gSeq k) - ∇ g) 2 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hgrad1_lim.add hgrad2_lim) (fun _ ↦ bot_le) fun k ↦ ?_
    rw [show ∇ (gSeq k) - ∇ g = ((fun x ↦ ψ k x • ∇ g x) - ∇ g) + fun x ↦ g x • ∇ (ψ k) x by
      ext x; rw [Pi.sub_apply, Pi.add_apply, Pi.sub_apply]
      have hgr := gradient_mul_eq ((hψ_c1 k).differentiable one_ne_zero x)
        (hg_c1.differentiable one_ne_zero x)
      have hg_eq : ∇ (gSeq k) x = ∇ (fun y ↦ ψ k y * g y) x := rfl
      rw [hg_eq, hgr]; abel_nf]
    exact eLpNorm_add_le one_le_two
  exact D12.exists_of_contDiff_cpt_tendsto hN hg_lp hg_grad gSeq hgSeq_c1 hgSeq_cpt hg_lim
    hgradg_lim

/-- **Exterior test-function approximation**: any `w ∈ D^{1,2}(ℝ^N)` vanishing
a.e. on `ball 0 R₁` (`0 ≤ R < R₁`) can be approximated in `D^{1,2}(ℝ^N)` by smooth test functions
`φ_k ∈ 𝓓(⊤, ℝ)` supported outside `closedBall 0 R`. -/
theorem D12.exists_testFunction_approx_of_ae_zero_ball {N : ℕ} (hN : 3 ≤ N) {R R₁ : ℝ}
    (hR : 0 ≤ R) (hRR₁ : R < R₁) {w : D12 N}
    (hw_zero : ∀ᵐ x, x ∈ ball (0 : RN N) R₁ → d12Val hN w x = 0) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (RN N)), ℝ),
      (∀ k, tsupport (φ k : _ → ℝ) ⊆ {x | R < ‖x‖}) ∧
      Tendsto (fun k ↦ TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 (φ k)) atTop (𝓝 w) := by
  let _ : Fact (1 ≤ d12Exp N) := ⟨one_le_d12Exp hN⟩
  let _ : Nontrivial (RN N) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let Rmid : ℝ := (R + R₁) / 2
  have hR_lt_Rmid : R < Rmid := by dsimp [Rmid]; linarith
  have hRmid_lt_R₁ : Rmid < R₁ := by dsimp [Rmid]; linarith
  obtain ⟨c_cut, hc_cut, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := RN N)
  obtain ⟨ψ, hψ_cd, hψ_range, hψ_one, hψ_supp, hψ_grad, -⟩ := hcut 0 (by linarith) hRmid_lt_R₁
  obtain ⟨φ_raw, -, hφ_val, hφ_grad⟩ := D12.exists_testFunction_approx hN w
  let η : RN N → ℝ := fun x ↦ 1 - ψ x
  have hη_cd : ContDiff ℝ ∞ η := contDiff_const.sub hψ_cd
  have hη_bound : ∀ x, |η x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨by linarith [(hψ_range (mem_range_self x)).2],
      by linarith [(hψ_range (mem_range_self x)).1]⟩
  have hη_one : ∀ x, x ∉ closedBall (0 : RN N) R₁ → η x = 1 := fun x hx ↦ by
    simp [η, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_supp h)]
  have hgrad_η_eq : ∀ x, ∇ η x = -∇ ψ x := fun x ↦ by
    apply ext_inner_right ℝ; intro z
    rw [inner_gradient_left, inner_neg_left, inner_gradient_left]
    have hsub : HasFDerivAt (fun y : RN N ↦ 1 - ψ y) (-fderiv ℝ ψ x) x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub
        (hψ_cd.differentiable (by simp) x).hasGradientAt.hasFDerivAt).congr_fderiv (by simp)
    change fderiv ℝ (fun y ↦ 1 - ψ y) x z = _; rw [hsub.fderiv]; simp
  let Φ : ℕ → 𝓓((⊤ : Opens (RN N)), ℝ) := fun k ↦
    ⟨fun x ↦ η x * (φ_raw k : _ → ℝ) x, hη_cd.mul (φ_raw k).contDiff,
      (φ_raw k).hasCompactSupport.mul_left, subset_univ _⟩
  refine ⟨Φ, fun k ↦ ?_, ?_⟩
  · refine (closure_minimal (fun x hx ↦ by
      by_contra hlt; rw [mem_ofPred_eq, not_le] at hlt
      exact hx (by dsimp [Φ]; simp [η, hψ_one (mem_closedBall_zero_iff.mpr hlt.le)]))
      (isClosed_le continuous_const continuous_norm)).trans fun _ hx ↦ lt_of_lt_of_le hR_lt_Rmid hx
  rw [Metric.tendsto_nhds]; intro ε hε
  have hsphere : volume {x : RN N | ‖x‖ = R₁} = 0 := by
    simpa [Metric.sphere] using
      MeasureTheory.Measure.addHaar_sphere (volume : Measure (RN N)) 0 R₁
  have hη_grad_w : (fun x ↦ η x • d12Grad w x) =ᵐ[volume] d12Grad w := by
    let B_op : Opens (RN N) := ⟨ball 0 R₁, isOpen_ball⟩
    have hw_zero_rest : ⇑(d12ValL hN w) =ᵐ[volume.restrict (B_op : Set _)] 0 :=
      (ae_restrict_iff' measurableSet_ball).mpr hw_zero
    have hae : ∀ᵐ x ∂volume.restrict (ball (0 : RN N) R₁),
        innerSL ℝ (d12Grad w x) = (0 : RN N →L[ℝ] ℝ) :=
      (((TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL d12Exp_ne_top (d12Exp_eq hN) w).mono
        le_top).congr_ae hw_zero_rest).ae_eq TauCeti.hasWeakFDerivOn_zero
    rw [ae_restrict_iff' measurableSet_ball] at hae
    filter_upwards [hae, measure_eq_zero_iff_ae_notMem.mp hsphere] with x hx hns
    rcases lt_or_gt_of_ne hns with hlt | hgt
    · have h0 : d12Grad w x = 0 := by
        have h' : innerSL ℝ (d12Grad w x) = 0 := hx (mem_ball_zero_iff.mpr hlt)
        simpa [innerSL_apply_norm] using congrArg norm h'
      rw [h0, smul_zero]
    · rw [hη_one x (by simpa [mem_closedBall_zero_iff, not_le] using hgt), one_smul]
  have h_eLp_tend :
      Tendsto (fun k ↦ eLpNorm (∇ (Φ k : _ → ℝ) - d12Grad w) 2 volume) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ eLpNorm (fun x ↦ η x • (∇ (φ_raw k : _ → ℝ) x - d12Grad w x))
        2 volume) atTop (𝓝 0) :=
      tendsto_eLpNorm_smul_le zero_le_one (fun _ x ↦ hη_bound x) (fun k ↦
        hη_cd.continuous.aestronglyMeasurable.smul
          (((φ_raw k).contDiff.continuous_gradient (by simp)).aestronglyMeasurable.sub
            (memLp_d12Grad w).aestronglyMeasurable)) hφ_grad
    let C₂ : ℝ≥0∞ := ENNReal.ofReal (c_cut / (R₁ - Rmid)) *
        (volume (closedBall (0 : RN N) R₁)) ^
          (1 / (2 : ℝ) - 1 / TauCeti.sobolevConjugate N 2)
    have hC₂_top : C₂ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two
        (two_lt_sobolevConjugate_two hN).le)) (isCompact_closedBall _ _).measure_lt_top.ne)
    have h2 : Tendsto (fun k ↦ eLpNorm (fun x ↦ (φ_raw k : _ → ℝ) x • ∇ η x) 2 volume)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.mul_const hφ_val (Or.inr hC₂_top)) (fun _ ↦ zero_le)
        fun k ↦ ?_
      have hcongr1 : (fun x ↦ (φ_raw k : _ → ℝ) x • ∇ η x) =
          (closedBall (0 : RN N) R₁).indicator
            (fun x ↦ (φ_raw k : _ → ℝ) x • ∇ η x) := by
        ext x; by_cases hx : x ∈ closedBall (0 : RN N) R₁
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, hgrad_η_eq, gradient, image_eq_zero_of_notMem_tsupport
            (fun h ↦ hx (hψ_supp (tsupport_fderiv_subset ℝ h))), map_zero, neg_zero, smul_zero]
      have hball : eLpNorm (fun x ↦ (φ_raw k : _ → ℝ) x • ∇ η x) 2 volume =
          eLpNorm (fun x ↦ ((φ_raw k : _ → ℝ) x - d12Val hN w x) • ∇ η x) 2
            (volume.restrict (closedBall 0 R₁)) := by
        rw [hcongr1,
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet]
        refine eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_closedBall).mpr ?_)
        filter_upwards [hw_zero, measure_eq_zero_iff_ae_notMem.mp hsphere] with x hzw hns hxcb
        rw [hzw (mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hxcb) hns)),
          sub_zero]
      have hmeas_d : AEStronglyMeasurable (fun x ↦ (φ_raw k : _ → ℝ) x - d12Val hN w x)
          (volume.restrict (closedBall 0 R₁)) :=
        ((φ_raw k).continuous.aestronglyMeasurable.sub
          (memLp_d12Val hN w).aestronglyMeasurable).mono_measure Measure.restrict_le_self
      have hle_pt : eLpNorm (fun x ↦ ((φ_raw k : _ → ℝ) x - d12Val hN w x) • ∇ η x) 2
          (volume.restrict (closedBall 0 R₁)) ≤ ENNReal.ofReal (c_cut / (R₁ - Rmid)) *
            eLpNorm (fun x ↦ (φ_raw k : _ → ℝ) x - d12Val hN w x) 2
              (volume.restrict (closedBall 0 R₁)) := by
        rw [← Real.eNorm_eq_ofReal (div_nonneg hc_cut (sub_pos.mpr hRmid_lt_R₁).le),
          ← eLpNorm_const_smul]
        refine eLpNorm_mono_ae (hmeas_d.smul ((hη_cd.continuous_gradient (by simp))
          |>.aestronglyMeasurable.mono_measure Measure.restrict_le_self)) (.of_forall fun x ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, norm_mul,
          Real.norm_of_nonneg (div_nonneg hc_cut (sub_pos.mpr hRmid_lt_R₁).le),
          Real.norm_eq_abs, mul_comm, hgrad_η_eq, norm_neg]
        exact mul_le_mul_of_nonneg_right (hψ_grad x) (abs_nonneg _)
      rw [hball]
      calc eLpNorm (fun x ↦ ((φ_raw k : _ → ℝ) x - d12Val hN w x) • ∇ η x) 2
            (volume.restrict (closedBall 0 R₁))
          ≤ ENNReal.ofReal (c_cut / (R₁ - Rmid)) *
              eLpNorm (fun x ↦ (φ_raw k : _ → ℝ) x - d12Val hN w x) 2
                (volume.restrict (closedBall 0 R₁)) := hle_pt
        _ ≤ ENNReal.ofReal (c_cut / (R₁ - Rmid)) *
              (eLpNorm (fun x ↦ (φ_raw k : _ → ℝ) x - d12Val hN w x) (d12Exp N) volume *
                (volume (closedBall (0 : RN N) R₁)) ^
                  (1 / (2 : ℝ) - 1 / TauCeti.sobolevConjugate N 2)) :=
            mul_le_mul_of_nonneg_left (eLpNorm_two_restrict_le_l2star hN
              (isCompact_closedBall (0 : RN N) R₁).measure_lt_top.ne hmeas_d)
              bot_le
        _ = eLpNorm (fun x ↦ (φ_raw k : _ → ℝ) x - d12Val hN w x) (d12Exp N) volume * C₂ := by
            dsimp only [C₂]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) (fun _ ↦ zero_le) fun k ↦ ?_
    have hae_split : ∇ (Φ k : _ → ℝ) - d12Grad w =ᵐ[volume]
        (fun x ↦ η x • (∇ (φ_raw k : _ → ℝ) x - d12Grad w x)) +
          fun x ↦ (φ_raw k : _ → ℝ) x • ∇ η x :=
      hη_grad_w.mono fun x hηx ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, smul_sub]
        have hgr := gradient_mul_eq (hη_cd.differentiable (by simp) x)
          ((φ_raw k).contDiff.differentiable (by simp) x)
        have hphi : ∇ (Φ k : _ → ℝ) x = ∇ (fun y ↦ η y * (φ_raw k : _ → ℝ) y) x := rfl
        rw [hphi, hgr]
        conv_lhs => rw [← hηx]
        abel
    rw [eLpNorm_congr_ae hae_split]; exact eLpNorm_add_le one_le_two
  obtain ⟨K, hK⟩ :=
    (h_eLp_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, ← Submodule.norm_coe, Lp.norm_def, Submodule.coe_sub,
    TauCeti.D1p0.coe_ofTestFunctionₗ]
  have hae_tot : ⇑(TauCeti.gradientTestFunctionLp (mu := volume) 2 (Φ k) - w.1) =ᵐ[volume]
      ∇ (Φ k : _ → ℝ) - d12Grad w := by
    filter_upwards [ae_volume_of_restrict_top (Lp.coeFn_sub
        (TauCeti.gradientTestFunctionLp (mu := volume) 2 (Φ k)) w.1),
      ae_volume_of_restrict_top (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 (Φ k))]
      with x h1 h2
    rw [h1, Pi.sub_apply, Pi.sub_apply, h2]; rfl
  have heq_eLp : eLpNorm (⇑(TauCeti.gradientTestFunctionLp (mu := volume) 2 (Φ k) - w.1)) 2
      (volume.restrict ((⊤ : Opens (RN N)) : Set _)) =
      eLpNorm (∇ (Φ k : _ → ℝ) - d12Grad w) 2 volume :=
    (congrArg (fun ν ↦ eLpNorm _ 2 ν) (restrict_top_eq N)).trans (eLpNorm_congr_ae hae_tot)
  change (eLpNorm (⇑(TauCeti.gradientTestFunctionLp (mu := volume) 2 (Φ k) - w.1)) 2
      (volume.restrict _)).toReal < ε
  rw [heq_eLp]
  have hlt := (ENNReal.toReal_lt_toReal ((hK k hk).trans ENNReal.ofReal_lt_top).ne
    ENNReal.ofReal_ne_top).mpr (hK k hk)
  rwa [ENNReal.toReal_ofReal hε.le] at hlt

/-! ### 2. Distributional and weak solutions of `-Δu + V(x)u = f(x, u)` -/

section Solutions

variable {N : ℕ}

/-- Distributional solution `u ∈ D^{1,2}(ℝ^N)` of `-Δu + V(x)u = f(x, u)` in `ℝ^N`, tested against
all smooth compactly supported test functions `φ ∈ 𝓓(⊤, ℝ)`. -/
@[expose] def IsDistributionalSol (hN : 3 ≤ N) (V : RN N → ℝ)
    (f : RN N → ℝ → ℝ) (u : D12 N) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens (RN N)), ℝ),
    Integrable (fun x ↦ ⟪d12Grad u x, ∇ (φ : _ → ℝ) x⟫_ℝ +
      V x * d12Val hN u x * (φ : _ → ℝ) x) volume ∧
    Integrable (fun x ↦ f x (d12Val hN u x) * (φ : _ → ℝ) x) volume ∧
    ∫ x, (⟪d12Grad u x, ∇ (φ : _ → ℝ) x⟫_ℝ + V x * d12Val hN u x * (φ : _ → ℝ) x) =
      ∫ x, f x (d12Val hN u x) * (φ : _ → ℝ) x

/-- Unfolding lemma for `Papers.arxiv_2212_13300.IsDistributionalSol`. -/
theorem isDistributionalSol_def (hN : 3 ≤ N) (V : RN N → ℝ)
    (f : RN N → ℝ → ℝ) (u : D12 N) :
    IsDistributionalSol hN V f u =
      (∀ φ : 𝓓((⊤ : Opens (RN N)), ℝ),
        Integrable (fun x ↦ ⟪d12Grad u x, ∇ (φ : _ → ℝ) x⟫_ℝ +
          V x * d12Val hN u x * (φ : _ → ℝ) x) volume ∧
        Integrable (fun x ↦ f x (d12Val hN u x) * (φ : _ → ℝ) x) volume ∧
        ∫ x, (⟪d12Grad u x, ∇ (φ : _ → ℝ) x⟫_ℝ + V x * d12Val hN u x * (φ : _ → ℝ) x) =
          ∫ x, f x (d12Val hN u x) * (φ : _ → ℝ) x) := by rfl

/-- Weak solution `u ∈ WeightedD12 N V hV` (`E`) of `-Δu + V(x)u = f(x, u)` in `ℝ^N`:
`⟪u, v⟫_E = ∫ f(x, u) v` for every `v ∈ E`. -/
@[expose] def IsWeakSol (V : RN N → ℝ) {hV : IsAdmissiblePot N V}
    (f : RN N → ℝ → ℝ) (u : WeightedD12 N V hV) : Prop :=
  ∀ v : WeightedD12 N V hV,
    Integrable (fun x ↦ f x (u.val x) * v.val x) volume ∧
    ⟪u, v⟫_ℝ = ∫ x, f x (u.val x) * v.val x

/-- Unfolding lemma for `Papers.arxiv_2212_13300.IsWeakSol`. -/
theorem isWeakSol_def (V : RN N → ℝ) {hV : IsAdmissiblePot N V}
    (f : RN N → ℝ → ℝ) (u : WeightedD12 N V hV) :
    IsWeakSol V f u =
      (∀ v : WeightedD12 N V hV,
        Integrable (fun x ↦ f x (u.val x) * v.val x) volume ∧
        ⟪u, v⟫_ℝ = ∫ x, f x (u.val x) * v.val x) := by rfl

/-- Every weak solution in `WeightedD12 N V hV` is a distributional solution in `D^{1,2}(ℝ^N)`. -/
theorem IsWeakSol.isDistributionalSol {V : RN N → ℝ} {hV : IsAdmissiblePot N V}
    {f : RN N → ℝ → ℝ} {u : WeightedD12 N V hV} (hu : IsWeakSol V f u) :
    IsDistributionalSol hV.dim_ge V f u.toD12 := by
  intro φ
  obtain ⟨hint_f, hid⟩ := hu (WeightedD12.ofTestFunctionₗ hV φ)
  have h1' : Integrable (fun x ↦ ⟪d12Grad u.toD12 x, ∇ (φ : _ → ℝ) x⟫_ℝ +
      V x * d12Val hV.dim_ge u.toD12 x * (φ : _ → ℝ) x) volume := by
    refine (WeightedD12.integrable_inner_add_pot u (WeightedD12.ofTestFunctionₗ hV φ)).congr ?_
    filter_upwards [WeightedD12.grad_ofTestFunctionₗ_ae hV φ,
      WeightedD12.val_ofTestFunctionₗ_ae hV φ] with x hg hv
    rw [WeightedD12.grad_def, WeightedD12.val_def, hg, hv]
  have hint_f' : Integrable (fun x ↦ f x (d12Val hV.dim_ge u.toD12 x) * (φ : _ → ℝ) x) volume :=
    hint_f.congr ((WeightedD12.val_ofTestFunctionₗ_ae hV φ).mono fun x hv ↦ by
      change f x (u.val x) * (WeightedD12.ofTestFunctionₗ hV φ).val x = _
      rw [WeightedD12.val_def, hv])
  refine ⟨h1', hint_f', ?_⟩
  have hid_lhs : ⟪u, WeightedD12.ofTestFunctionₗ hV φ⟫_ℝ =
      ∫ x, (⟪d12Grad u.toD12 x, ∇ (φ : _ → ℝ) x⟫_ℝ +
        V x * d12Val hV.dim_ge u.toD12 x * (φ : _ → ℝ) x) := by
    rw [WeightedD12.inner_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [WeightedD12.grad_ofTestFunctionₗ_ae hV φ,
      WeightedD12.val_ofTestFunctionₗ_ae hV φ] with x hg hv
    rw [WeightedD12.grad_def, WeightedD12.val_def, hg, hv]
  have hid_rhs : ∫ x, f x (u.val x) * (WeightedD12.ofTestFunctionₗ hV φ).val x =
      ∫ x, f x (d12Val hV.dim_ge u.toD12 x) * (φ : _ → ℝ) x :=
    integral_congr_ae ((WeightedD12.val_ofTestFunctionₗ_ae hV φ).mono fun x hv ↦ by
      change f x (u.val x) * (WeightedD12.ofTestFunctionₗ hV φ).val x = _
      rw [WeightedD12.val_def, hv])
  rw [← hid_lhs, ← hid_rhs]; exact hid

end Solutions

/-! ### 3. Disjointly supported test functions and non-vacuity witnesses -/

section DisjointBumpsAndWitnesses

/-- Any ball `ball x₀ r₀ ⊆ ℝ^N` (`1 ≤ N`, `r₀ > 0`) contains `l` smooth nonnegative test
functions with unit integral and pairwise disjoint compact supports. -/
theorem exists_disjoint_support_nonneg_testFunctions {N : ℕ} (hN : 1 ≤ N)
    (x₀ : RN N) {r₀ : ℝ} (hr₀ : 0 < r₀) (l : ℕ) :
    ∃ φ : Fin l → 𝓓((⊤ : Opens (RN N)), ℝ),
      (∀ i, tsupport (φ i : _ → ℝ) ⊆ ball x₀ r₀) ∧
      (∀ i, ∀ x, 0 ≤ (φ i : _ → ℝ) x) ∧
      (∀ i, ∫ x, (φ i : _ → ℝ) x = 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport (φ i : _ → ℝ)) (tsupport (φ j : _ → ℝ))) := by
  let _ : Nontrivial (RN N) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let e : RN N := EuclideanSpace.single ⟨0, hN⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let δ : ℝ := r₀ / (8 * ((l : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let c : Fin l → RN N := fun i ↦ x₀ + (((2 * (i : ℝ) + 1) * (2 * δ)) • e)
  have h_sub (i : Fin l) : ball (c i) δ ⊆ ball x₀ r₀ := fun y hy ↦ by
    rw [mem_ball] at hy ⊢
    have hci : dist (c i) x₀ ≤ r₀ / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_of_nonneg (by positivity)]
      have hi : (i : ℝ) + 1 ≤ l := by exact_mod_cast i.isLt
      have hpos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      calc (2 * (i : ℝ) + 1) * (2 * δ) ≤ (2 * (l : ℝ)) * (2 * δ) := by nlinarith
        _ = (r₀ / 2) * ((l : ℝ) / ((l : ℝ) + 1)) := by dsimp [δ]; field_simp [hpos.ne']; ring
        _ ≤ r₀ / 2 := mul_le_of_le_one_right (by positivity) ((div_le_one hpos).mpr (by linarith))
    have hdy := (dist_triangle y (c i) x₀).trans_lt (add_lt_add_of_lt_of_le hy hci)
    have hδ4 : δ ≤ r₀ / 4 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h_disj (i j : Fin l) (hij : i ≠ j) : Disjoint (ball (c i) δ) (ball (c j) δ) := by
    rw [disjoint_left]; intro y hyi hyj; rw [mem_ball] at hyi hyj
    have hdist : 4 * δ ≤ dist (c i) (c j) := by
      rw [dist_eq_norm, show c i - c j = (((2 * ((i : ℝ) - (j : ℝ))) * (2 * δ)) • e) by
        dsimp [c]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring,
        norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg two_pos.le hδ.le)]
      have habs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
        exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr (fun h ↦
          hij (Fin.ext (Int.ofNat.inj h)))) : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)|)
      calc 4 * δ = 2 * 1 * (2 * δ) := by ring
        _ ≤ 2 * |(i : ℝ) - (j : ℝ)| * (2 * δ) := by gcongr
        _ = |2 * ((i : ℝ) - (j : ℝ))| * (2 * δ) := by
            rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have htri := dist_triangle (c i) y (c j); rw [dist_comm (c i) y] at htri; linarith
  choose φ hφ_supp hφ_nn hφ_int using fun i : Fin l ↦
    TestFunction.exists_nonneg_integral_eq_one (n := (⊤ : ℕ∞))
      (Ω := (⊤ : Opens (RN N))) (μ := volume)
      isOpen_ball (nonempty_ball.mpr hδ) (subset_univ (ball (c i) δ))
  exact ⟨φ, fun i ↦ (hφ_supp i).trans (h_sub i), hφ_nn, hφ_int,
    fun i j hij ↦ (h_disj i j hij).mono (hφ_supp i) (hφ_supp j)⟩

/-- Pairwise disjointly supported test functions with unit integral are linearly independent in
`WeightedD12 N V hV`. -/
theorem linearIndependent_ofTestFunction_disjoint_support {N : ℕ}
    {V : RN N → ℝ} (hV : IsAdmissiblePot N V) {l : ℕ}
    {φ : Fin l → 𝓓((⊤ : Opens (RN N)), ℝ)}
    (h_int : ∀ i, ∫ x, (φ i : _ → ℝ) x = 1)
    (h_disj : ∀ i j, i ≠ j → Disjoint (tsupport (φ i : _ → ℝ)) (tsupport (φ j : _ → ℝ))) :
    LinearIndependent ℝ (fun i ↦ WeightedD12.ofTestFunctionₗ hV (φ i)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i₀
  have hval_zero : (∑ i : Fin l, c i • WeightedD12.ofTestFunctionₗ hV (φ i)).val =ᵐ[volume]
      fun _ ↦ 0 := by rw [hc]; exact WeightedD12.val_zero_ae (hV := hV)
  have hsum_ae : (fun x ↦ ∑ i : Fin l, c i * (φ i : _ → ℝ) x) =ᵐ[volume] fun _ ↦ 0 := by
    have hae_each : ∀ i : Fin l, (c i • WeightedD12.ofTestFunctionₗ hV (φ i)).val =ᵐ[volume]
        fun x ↦ c i * (φ i : _ → ℝ) x := fun i ↦
      (WeightedD12.val_smul_ae (c i) (WeightedD12.ofTestFunctionₗ hV (φ i))).trans
        ((WeightedD12.val_ofTestFunctionₗ_ae hV (φ i)).mono fun x hx ↦ by dsimp; rw [hx])
    have hae_sum : ∀ s : Finset (Fin l),
        (∑ i ∈ s, c i • WeightedD12.ofTestFunctionₗ hV (φ i)).val =ᵐ[volume]
          fun x ↦ ∑ i ∈ s, c i * (φ i : _ → ℝ) x := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [WeightedD12.val_zero_ae (hV := hV)] with x hx; simpa using hx
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [WeightedD12.val_add_ae (hV := hV) _ _, hae_each a, ih]
          with x hadd ha_x ih_x
        rw [hadd, ha_x, ih_x, Finset.sum_insert ha]
    filter_upwards [hae_sum Finset.univ, hval_zero] with x h1 h2; rw [← h1, h2]
  have hpt : ∀ x, ∑ i : Fin l, c i * (φ i : _ → ℝ) x = 0 :=
    congrFun (((by fun_prop : Continuous (fun x ↦ ∑ i : Fin l, c i * (φ i : _ → ℝ) x)).ae_eq_iff_eq
      volume continuous_const).mp hsum_ae)
  have hset : ∫ x in tsupport (φ i₀ : _ → ℝ), ∑ i : Fin l, c i * (φ i : _ → ℝ) x = 0 := by
    simp [hpt]
  have heq : ∫ x in tsupport (φ i₀ : _ → ℝ), ∑ i : Fin l, c i * (φ i : _ → ℝ) x = c i₀ := by
    rw [setIntegral_congr_fun (isClosed_tsupport _).measurableSet (fun x hx ↦
        Finset.sum_eq_single i₀ (fun i _ hi ↦ by
          rw [image_eq_zero_of_notMem_tsupport
            (Disjoint.notMem_of_mem_left (h_disj i₀ i hi.symm) hx), mul_zero])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))),
      integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx ↦
        image_eq_zero_of_notMem_tsupport hx), h_int i₀, mul_one]
  linarith

/-- Non-vacuity witness: `V(x) = (1 + ‖x‖⁴)⁻¹` is an admissible vanishing positive potential. -/
theorem isAdmissiblePot_inv_one_add_norm_pow_four {N : ℕ} (hN : 3 ≤ N) :
    IsAdmissiblePot N (fun x : RN N ↦ (1 + ‖x‖ ^ 4)⁻¹) :=
  IsAdmissiblePot.of_nonneg hN
    ((continuous_const.add (continuous_norm.pow 4)).inv₀ fun x ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (norm_nonneg x) 4)).ne')
    fun x ↦ inv_nonneg.mpr (by positivity)

private def negBumpPot (N : ℕ) (r : ℝ) (x : RN N) : ℝ :=
  -2 * max (1 - (‖x‖ / r) ^ 2) 0 + (1 + ‖x‖ ^ 4)⁻¹

private lemma continuous_negBumpPot (N : ℕ) (r : ℝ) : Continuous (negBumpPot N r) :=
  (continuous_const.mul ((continuous_const.sub
    ((continuous_norm.div_const r).pow 2)).max continuous_const)).add
    ((continuous_const.add (continuous_norm.pow 4)).inv₀ fun x ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (norm_nonneg x) 4)).ne')

private lemma negBumpPot_pos_of_le {N : ℕ} {r : ℝ} (hr : 0 < r) {x : RN N}
    (hge : r ≤ ‖x‖) : 0 < negBumpPot N r x := by
  have h1 : 1 ≤ (‖x‖ / r) ^ 2 := by
    simpa using pow_le_pow_left₀ zero_le_one ((one_le_div hr).mpr hge) 2
  rw [negBumpPot, max_eq_right (by linarith : 1 - (‖x‖ / r) ^ 2 ≤ 0), mul_zero, zero_add]
  positivity

private lemma negBumpPot_ge_neg_two {N : ℕ} (r : ℝ) (x : RN N) :
    -(2 : ℝ) ≤ negBumpPot N r x := by
  have hm : max (1 - (‖x‖ / r) ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg (‖x‖ / r)]) zero_le_one
  have hp : 0 ≤ (1 + ‖x‖ ^ 4)⁻¹ := by positivity
  rw [negBumpPot]; linarith

private lemma negBumpPot_neg_subset_ball {N : ℕ} {r : ℝ} (hr : 0 < r) :
    {x : RN N | negBumpPot N r x < 0} ⊆ ball (0 : RN N) r := fun x hx ↦ by
  rw [mem_ball_zero_iff]; by_contra h
  exact not_lt.mpr (negBumpPot_pos_of_le hr (not_lt.mp h)).le hx

private lemma vol_neg_bump_lt {N : ℕ} (hN : 3 ≤ N) {r : ℝ} (hr : 0 < r)
    (hT : r ^ 2 ≤ (TauCeti.sharpSobolevConst N 2)⁻¹ ^ 2 /
      (4 * (volume.real (ball (0 : RN N) 1) + 1))) :
    (2 : ℝ) * (volume.real {x | negBumpPot N r x < 0}) ^ ((2 : ℝ) / (N : ℝ)) <
      (TauCeti.sharpSobolevConst N 2)⁻¹ ^ 2 := by
  let _ : Nontrivial (RN N) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set S0 : Set (RN N) := {x | negBumpPot N r x < 0}
  set B : ℝ := volume.real (ball (0 : RN N) 1)
  have hB0 : 0 ≤ B := measureReal_nonneg
  set T : ℝ := (TauCeti.sharpSobolevConst N 2)⁻¹ ^ 2
  have hS := TauCeti.sharpSobolevConst_pos (n := N) one_lt_two (two_lt_cast_of_three_le hN)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hvol_le : volume.real S0 ≤ volume.real (ball (0 : RN N) r) :=
    measureReal_mono (negBumpPot_neg_subset_ball hr) isBounded_ball.measure_lt_top.ne
  have hvol_ball : volume.real (ball (0 : RN N) r) = r ^ N * B := by
    have h1 := Measure.addHaar_ball
      (μ := (volume : Measure (RN N))) 0 (r := r) hr.le
    have h2 := Measure.addHaar_ball
      (μ := (volume : Measure (RN N))) 0 (r := 1) zero_le_one
    rw [finrank_euclideanSpace_fin, one_pow, ENNReal.ofReal_one, one_mul] at h2
    rw [measureReal_def, h1, finrank_euclideanSpace_fin, ← h2, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]; rfl
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hrpow_le : volume.real S0 ^ ((2 : ℝ) / (N : ℝ)) ≤ r ^ 2 * B ^ ((2 : ℝ) / (N : ℝ)) := by
    have hrp := Real.rpow_le_rpow (z := (2 : ℝ) / (N : ℝ)) measureReal_nonneg
      (hvol_le.trans_eq hvol_ball) (by positivity)
    rwa [Real.mul_rpow (pow_nonneg hr.le _) hB0, ← Real.rpow_natCast r N,
      ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hN_pos.ne', Real.rpow_two] at hrp
  have hB_pow : B ^ ((2 : ℝ) / (N : ℝ)) ≤ B + 1 := by
    have h2N : (2 : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hN_pos).mpr (by exact_mod_cast (by omega : 2 ≤ N))
    rcases le_or_gt B 1 with hB1 | hB1
    · exact (Real.rpow_le_one hB0 hB1 (by positivity)).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le hB1.le h2N).trans (by rw [Real.rpow_one]; linarith)
  have hB1 : B + 1 ≠ 0 := by linarith
  calc 2 * volume.real S0 ^ ((2 : ℝ) / (N : ℝ))
      ≤ 2 * (r ^ 2 * B ^ ((2 : ℝ) / (N : ℝ))) := by gcongr
    _ ≤ 2 * (T / (4 * (B + 1)) * (B + 1)) := by gcongr
    _ = T / 2 := by field_simp [hB1]; ring
    _ < T := by linarith

/-- Non-vacuity witness: in every dimension `3 ≤ N`, there exists a genuinely sign-changing
potential satisfying `IsAdmissiblePot N V`. -/
theorem exists_signChanging_isAdmissiblePot {N : ℕ} (hN : 3 ≤ N) :
    ∃ V : RN N → ℝ, IsAdmissiblePot N V ∧ ∃ x, V x < 0 := by
  have hS := TauCeti.sharpSobolevConst_pos (n := N) one_lt_two (two_lt_cast_of_three_le hN)
  set B : ℝ := volume.real (ball (0 : RN N) 1)
  set T : ℝ := (TauCeti.sharpSobolevConst N 2)⁻¹ ^ 2
  have hB0 : 0 ≤ B := measureReal_nonneg
  have hT_pos : 0 < T := by dsimp [T]; positivity
  set r : ℝ := min 1 ((T / (4 * (B + 1))) ^ (1 / 2 : ℝ))
  have hr : 0 < r := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hT : r ^ 2 ≤ T / (4 * (B + 1)) := by
    calc r ^ 2 ≤ ((T / (4 * (B + 1))) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hr.le (min_le_right _ _) 2
      _ = T / (4 * (B + 1)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  refine ⟨negBumpPot N r,
    ⟨hN, continuous_negBumpPot N r, isBounded_ball.subset (negBumpPot_neg_subset_ball hr),
      ⟨2, by norm_num, fun x _ ↦ negBumpPot_ge_neg_two r x, vol_neg_bump_lt hN hr hT⟩⟩,
    0, by simp [negBumpPot]⟩

end DisjointBumpsAndWitnesses

end Papers.arxiv_2212_13300

end
