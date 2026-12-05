module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith, "The
   Existence and Uniqueness of Solutions for Kernel-Based System Identification",
   arXiv:2204.08092 (v1), https://arxiv.org/abs/2204.08092. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08092.Defs
public import Mathlib.Analysis.Convex.Strong

import PaperLib.Analysis.InnerProductSpace.Tikhonov
import Papers.arxiv_2204_08092.KernelIntegration
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# BIBO Stability Characterization and Representer Theorem for System Identification

This module formalizes the BIBO stability characterization of reproducing kernel Hilbert spaces
(Theorem 2), the implication that integrable Mercer kernels are stable, and the representer
theorem for regularized kernel-based impulse response identification (Theorem 3,
`thm:kernel_based_IR_identification`) in both discrete time ($\mathbb{Z}_+$) and continuous
time ($\mathbb{R}_+$) for `arXiv:2204.08092v1`, entirely under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2204.08092».isDiscStableKernel_iff_rkhs_subset_l1`,
  `Papers.«arxiv-2204.08092».isDiscStableKernel_iff_rkhs_summable`,
  `Papers.«arxiv-2204.08092».isDiscStableKernel_iff_discMercerRKHS_subset_l1`:
  discrete-time Theorem 2 ($\mathscr{H}_{\mathbb{k}} \subseteq \ell^1(\mathbb{Z}_+) \iff$
  $\mathbb{k}$ is stable).
* `Papers.«arxiv-2204.08092».continuous_of_isContMercerKernel`,
  `Papers.«arxiv-2204.08092».isContStableKernel_iff_rkhs_subset_l1`,
  `Papers.«arxiv-2204.08092».isContStableKernel_iff_rkhs_memLp_one`,
  `Papers.«arxiv-2204.08092».isContStableKernel_iff_contMercerRKHS_subset_l1`:
  continuity of elements in a continuous-time Mercer RKHS and continuous-time Theorem 2
  ($\mathscr{H}_{\mathbb{k}} \subseteq L^1(\mathbb{R}_+) \iff \mathbb{k}$ is stable).
* `Papers.«arxiv-2204.08092».IsDiscIntegrableKernel.isDiscStableKernel`,
  `Papers.«arxiv-2204.08092».integral_abs_kernelSection_le_of_isContIntegrableKernel`,
  `Papers.«arxiv-2204.08092».IsContIntegrableKernel.isContStableKernel`:
  integrable Mercer kernels are stable, with the explicit pointwise section bound
  $\int_{\mathbb{R}_+} |\mathbb{k}(t_0, s)|\,\mathrm{d}s \le
  \sqrt{\mathbb{k}(t_0, t_0)} \|\mathbb{k}\|_{L^1(\mathbb{R}_+^2)}^{1/2}$.
* `Papers.«arxiv-2204.08092».discOutputKernelMatrix_posSemidef`,
  `Papers.«arxiv-2204.08092».contOutputKernelMatrix_posSemidef`,
  `Papers.«arxiv-2204.08092».strongConvexOn_discIdentObjective`,
  `Papers.«arxiv-2204.08092».strongConvexOn_contIdentObjective`,
  `Papers.«arxiv-2204.08092».discRepresenter_thm`,
  `Papers.«arxiv-2204.08092».contRepresenter_thm`:
  Theorem 3 (`thm:kernel_based_IR_identification`), output kernel matrix positive
  semidefiniteness, $(2\lambda)$-strong convexity of $\mathcal{J}$, and existence, uniqueness,
  and closed-form representation $g^\star = \sum_i c_i^\star \mathrm{L}_{t_i}^u(\mathbb{k}_\cdot)$
  with $c^\star = (\mathrm{O} + \lambda \mathbb{I}_{n_{\mathscr{D}}})^{-1} y$.

## Source correspondence

* `sec_03_Problem.tex`: Theorem 2 (BIBO stability characterization) and Theorem 3
  (`thm:kernel_based_IR_identification`, Representer Theorem for System Identification).
* `sec_04_ConvolutionContinuity.tex`: integrable kernels form a subclass of stable kernels.
-/

public section

namespace Papers.arxiv_2204_08092

open MeasureTheory Set Filter ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix Topology

/-! ### Shared `lp` / `Lp` and closed-graph helpers -/

/-- Membership in $\ell^1(\alpha)$ for a real function is equivalent to summability. -/
theorem memℓp_one_iff_summable {α : Type*} (f : α → ℝ) :
    Memℓp f 1 ↔ Summable f := by
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  simp only [memℓp_gen_iff h1, ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
    summable_abs_iff]

private theorem abs_lp_top_le {ι : Type*} (f : lp (fun _ : ι ↦ ℝ) ⊤) (s : ι) :
    |f s| ≤ ‖f‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) f s

private theorem abs_lp_one_le {ι : Type*} (h : lp (fun _ : ι ↦ ℝ) 1) (t : ι) :
    |h t| ≤ ‖h‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (1 : ℝ≥0∞) ≠ 0) h t

private theorem norm_lp_one_eq_tsum_abs {ι : Type*} (h : lp (fun _ : ι ↦ ℝ) 1) :
    ∑' s : ι, |h s| = ‖h‖ := by
  simpa [Real.norm_eq_abs] using (lp.norm_eq_tsum_rpow (p := 1) one_pos h).symm

private noncomputable def discLp1CLMOfPointwise {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (fn : E → ℕ → ℝ) (hmem : ∀ x : E, Memℓp (fn x) 1)
    (hadd : ∀ (x y : E) (t : ℕ), fn (x + y) t = fn x t + fn y t)
    (hsmul : ∀ (c : ℝ) (x : E) (t : ℕ), fn (c • x) t = c * fn x t)
    (hpw : ∀ (seq : ℕ → E) (x : E), Tendsto seq atTop (𝓝 x) →
      ∀ t : ℕ, Tendsto (fun n : ℕ ↦ fn (seq n) t) atTop (𝓝 (fn x t))) :
    E →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  let fLin : E →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    { toFun := fun x ↦ ⟨fn x, hmem x⟩
      map_add' := fun x y ↦ by ext t; simp only [lp.coeFn_add, Pi.add_apply, hadd]
      map_smul' := fun c x ↦ by
        ext t; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hsmul] }
  ContinuousLinearMap.ofSeqClosedGraph (g := fLin) fun seq x y hseq hy ↦ by
    ext t
    have hx_t := hpw seq x hseq t
    have hy_t : Tendsto (fun n : ℕ ↦ fn (seq n) t) atTop (𝓝 (y t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hy ⊢
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hy
      have h1 := abs_lp_one_le (fLin (seq n) - y) t
      rw [lp.coeFn_sub, Pi.sub_apply] at h1
      change |fn (seq n) t - y t| ≤ ‖fLin (seq n) - y‖ at h1
      simpa only [Real.norm_eq_abs, Function.comp_apply] using h1
    exact tendsto_nhds_unique hy_t hx_t

private theorem discLp1CLMOfPointwise_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (fn : E → ℕ → ℝ) (hmem : ∀ x : E, Memℓp (fn x) 1)
    (hadd : ∀ (x y : E) (t : ℕ), fn (x + y) t = fn x t + fn y t)
    (hsmul : ∀ (c : ℝ) (x : E) (t : ℕ), fn (c • x) t = c * fn x t)
    (hpw : ∀ (seq : ℕ → E) (x : E), Tendsto seq atTop (𝓝 x) →
      ∀ t : ℕ, Tendsto (fun n : ℕ ↦ fn (seq n) t) atTop (𝓝 (fn x t)))
    (x : E) (t : ℕ) :
    discLp1CLMOfPointwise fn hmem hadd hsmul hpw x t = fn x t := by rfl

private theorem timeContMeasure_compact_lt_top (K : Set TimeCont) (hK : IsCompact K) :
    timeContMeasure K < ⊤ := by
  have hK_coe : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  have heq : timeContMeasure K = (timeContMeasure.map Subtype.val) (Subtype.val '' K) := by
    rw [Measure.map_apply measurable_subtype_coe hK_coe.measurableSet,
      Subtype.val_injective.preimage_image]
  rw [heq, map_coe_timeContMeasure]
  exact lt_of_le_of_lt (Measure.restrict_le_self _) hK_coe.measure_lt_top

private theorem isCompact_Iic_timeCont (M : ℕ) :
    IsCompact (Set.Iic (⟨(M : ℝ), Nat.cast_nonneg M⟩ : TimeCont)) := by
  have hsub : Subtype.val '' (Set.Iic (⟨(M : ℝ), Nat.cast_nonneg M⟩ : TimeCont)) =
      Set.Icc (0 : ℝ) M := by
    ext x
    simp only [Set.mem_image, Set.mem_Iic, Subtype.exists, Set.mem_Icc]
    exact ⟨fun ⟨_, hy0, hyM, rfl⟩ ↦ ⟨hy0, hyM⟩, fun ⟨hx0, hxM⟩ ↦ ⟨x, hx0, hxM, rfl⟩⟩
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by rw [hsub]; exact isCompact_Icc)

private theorem norm_toLp_top_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf : MemLp f ⊤ μ) (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  have h2 : eLpNorm f ⊤ μ ≤ ENNReal.ofReal C :=
    (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable hb).trans (by simp)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq (ENNReal.toReal_ofReal hC)

private theorem norm_L1_eq_integral_abs (h : Lp ℝ 1 timeContMeasure) :
    (∫ t : TimeCont, |h t| ∂timeContMeasure) = ‖h‖ := by
  have h1 := L1.ofReal_norm_eq_lintegral h
  have h2 := (ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn h)).symm
  have hpos : 0 ≤ ∫ t : TimeCont, |h t| ∂timeContMeasure := integral_nonneg fun _ ↦ abs_nonneg _
  exact (ENNReal.ofReal_eq_ofReal_iff hpos (norm_nonneg _)).mp
    (by simpa [Real.norm_eq_abs] using h2.symm.trans h1.symm)

private noncomputable def contL1CLMOfPointwise {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (fn : E → TimeCont → ℝ)
    (hint : ∀ x : E, Integrable (fn x) timeContMeasure)
    (hadd : ∀ (x y : E) (t : TimeCont), fn (x + y) t = fn x t + fn y t)
    (hsmul : ∀ (c : ℝ) (x : E) (t : TimeCont), fn (c • x) t = c * fn x t)
    (hpw : ∀ (seq : ℕ → E) (x : E), Tendsto seq atTop (𝓝 x) →
      ∀ t : TimeCont, Tendsto (fun n : ℕ ↦ fn (seq n) t) atTop (𝓝 (fn x t))) :
    E →L[ℝ] Lp ℝ 1 timeContMeasure :=
  let toL1 : E → Lp ℝ 1 timeContMeasure := fun x ↦
    (memLp_one_iff_integrable.mpr (hint x)).toLp (fn x)
  let htoL1_ae : ∀ x : E, (toL1 x : TimeCont → ℝ) =ᵐ[timeContMeasure] fn x := fun x ↦
    (memLp_one_iff_integrable.mpr (hint x)).coeFn_toLp
  let fLin : E →ₗ[ℝ] Lp ℝ 1 timeContMeasure :=
    { toFun := toL1
      map_add' := fun x y ↦ by
        apply Lp.ext
        filter_upwards [htoL1_ae (x + y), Lp.coeFn_add (toL1 x) (toL1 y),
          htoL1_ae x, htoL1_ae y] with t hxy hadd_ae hx hy
        rw [hxy, hadd_ae, Pi.add_apply, hx, hy, hadd]
      map_smul' := fun c x ↦ by
        apply Lp.ext
        filter_upwards [htoL1_ae (c • x), Lp.coeFn_smul c (toL1 x),
          htoL1_ae x] with t hcx hsmul_ae hx
        simp only [RingHom.id_apply]
        rw [hcx, hsmul_ae, Pi.smul_apply, smul_eq_mul, hx, hsmul] }
  ContinuousLinearMap.ofSeqClosedGraph (g := fLin) fun seq x y hseq hy ↦ by
    apply Lp.ext
    have hae_all : ∀ᵐ t : TimeCont ∂timeContMeasure,
        ∀ n : ℕ, (fLin (seq n) : TimeCont → ℝ) t = fn (seq n) t :=
      ae_all_iff.mpr fun n ↦ htoL1_ae (seq n)
    have hlim_enorm : ∀ᵐ t : TimeCont ∂timeContMeasure,
        liminf (fun n : ℕ ↦ ‖(fLin (seq n) - y : Lp ℝ 1 timeContMeasure) t‖ₑ) atTop =
          ‖fn x t - y t‖ₑ := by
      have hsub_ae : ∀ᵐ t : TimeCont ∂timeContMeasure, ∀ n : ℕ,
          (fLin (seq n) - y : Lp ℝ 1 timeContMeasure) t = fn (seq n) t - y t := by
        have ht := ae_all_iff.mpr fun n ↦ Lp.coeFn_sub (fLin (seq n)) y
        filter_upwards [hae_all, ht] with t ht1 ht2 n
        rw [ht2 n, Pi.sub_apply, ht1 n]
      filter_upwards [hsub_ae] with t ht
      have heq : (fun n : ℕ ↦ ‖(fLin (seq n) - y : Lp ℝ 1 timeContMeasure) t‖ₑ) =
          fun n : ℕ ↦ ‖fn (seq n) t - y t‖ₑ := funext fun n ↦ congrArg (‖·‖ₑ) (ht n)
      rw [heq]
      exact (((hpw seq x hseq t).sub_const (y t)).eNorm).liminf_eq
    have hlint_zero : ∫⁻ t : TimeCont, ‖fn x t - y t‖ₑ ∂timeContMeasure = 0 := by
      have hle1 : (∫⁻ t : TimeCont, ‖fn x t - y t‖ₑ ∂timeContMeasure) ≤
          liminf (fun n : ℕ ↦ ∫⁻ t : TimeCont,
            ‖(fLin (seq n) - y : Lp ℝ 1 timeContMeasure) t‖ₑ ∂timeContMeasure) atTop := by
        rw [← lintegral_congr_ae hlim_enorm]
        exact lintegral_liminf_le' fun n ↦ (Lp.aestronglyMeasurable _).eNorm
      have hten0 : Tendsto (fun n : ℕ ↦ ∫⁻ t : TimeCont,
            ‖(fLin (seq n) - y : Lp ℝ 1 timeContMeasure) t‖ₑ ∂timeContMeasure) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦ ∫⁻ t : TimeCont,
              ‖(fLin (seq n) - y : Lp ℝ 1 timeContMeasure) t‖ₑ ∂timeContMeasure) =
            fun n : ℕ ↦ ENNReal.ofReal ‖fLin (seq n) - y‖ :=
          funext fun n ↦ (L1.ofReal_norm_eq_lintegral _).symm
        rw [heq]
        rw [tendsto_iff_norm_sub_tendsto_zero] at hy
        have hcomp : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ‖fLin (seq n) - y‖)
            atTop (𝓝 (ENNReal.ofReal 0)) := (ENNReal.continuous_ofReal.tendsto 0).comp hy
        rwa [ENNReal.ofReal_zero] at hcomp
      rw [hten0.liminf_eq] at hle1
      exact le_antisymm hle1 bot_le
    have hae_diff : ∀ᵐ t : TimeCont ∂timeContMeasure, ‖fn x t - y t‖ₑ = 0 :=
      (lintegral_eq_zero_iff' ((hint x).aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable y)).eNorm).mp hlint_zero
    filter_upwards [htoL1_ae x, hae_diff] with t ht1 ht2
    change (y : TimeCont → ℝ) t = (toL1 x : TimeCont → ℝ) t
    rw [ht1]
    exact (sub_eq_zero.mp (eNorm_eq_zero.mp ht2)).symm

private theorem contL1CLMOfPointwise_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (fn : E → TimeCont → ℝ)
    (hint : ∀ x : E, Integrable (fn x) timeContMeasure)
    (hadd : ∀ (x y : E) (t : TimeCont), fn (x + y) t = fn x t + fn y t)
    (hsmul : ∀ (c : ℝ) (x : E) (t : TimeCont), fn (c • x) t = c * fn x t)
    (hpw : ∀ (seq : ℕ → E) (x : E), Tendsto seq atTop (𝓝 x) →
      ∀ t : TimeCont, Tendsto (fun n : ℕ ↦ fn (seq n) t) atTop (𝓝 (fn x t)))
    (x : E) :
    (contL1CLMOfPointwise fn hint hadd hsmul hpw x : TimeCont → ℝ) =ᵐ[timeContMeasure] fn x :=
  (memLp_one_iff_integrable.mpr (hint x)).coeFn_toLp

private theorem integrable_of_iic_lintegral_le {f : TimeCont → ℝ}
    (hf_meas : AEStronglyMeasurable f timeContMeasure) (C : ℝ)
    (hbd : ∀ M : ℕ, ∫⁻ t in Set.Iic (⟨(M : ℝ), Nat.cast_nonneg M⟩ : TimeCont),
      ENNReal.ofReal |f t| ∂timeContMeasure ≤ ENNReal.ofReal C) :
    Integrable f timeContMeasure ∧
      ∫⁻ t : TimeCont, ENNReal.ofReal |f t| ∂timeContMeasure ≤ ENNReal.ofReal C := by
  let G : ℕ → TimeCont → ℝ≥0∞ := fun M t ↦
    (Set.Iic (⟨(M : ℝ), Nat.cast_nonneg M⟩ : TimeCont)).indicator
      (fun t ↦ ENNReal.ofReal |f t|) t
  have g_meas : AEMeasurable (fun t ↦ ENNReal.ofReal |f t|) timeContMeasure := by
    simpa [Real.norm_eq_abs] using hf_meas.norm.aemeasurable.ennreal_ofReal
  have hG_meas : ∀ M : ℕ, AEMeasurable (G M) timeContMeasure := fun M ↦
    g_meas.indicator measurableSet_Iic
  have hG_mono : ∀ᵐ t ∂timeContMeasure, Monotone (fun M ↦ G M t) :=
    Eventually.of_forall fun t m n hmn ↦ by
      dsimp [G]; rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs with hm hn hn
      · exact le_rfl
      · exact False.elim (hn (hm.trans (Subtype.mk_le_mk.mpr (Nat.cast_le.mpr hmn))))
      · exact bot_le
      · exact le_rfl
  have hG_sup : ∀ t : TimeCont, ENNReal.ofReal |f t| = ⨆ M : ℕ, G M t := fun t ↦ by
    obtain ⟨M, hM⟩ := exists_nat_ge t.1
    refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
    · have hmem : G M t = ENNReal.ofReal |f t| := by
        dsimp [G]; rw [Set.indicator_of_mem (Subtype.mk_le_mk.mpr hM)]
      exact hmem ▸ le_iSup (fun m ↦ G m t) M
    · dsimp [G]; rw [Set.indicator_apply]; split_ifs <;> simp
  have hlint : ∫⁻ t : TimeCont, ENNReal.ofReal |f t| ∂timeContMeasure ≤ ENNReal.ofReal C := by
    simp_rw [hG_sup]
    rw [lintegral_iSup' hG_meas hG_mono]
    refine iSup_le fun M ↦ ?_
    rw [show (∫⁻ t : TimeCont, G M t ∂timeContMeasure) =
        ∫⁻ t : TimeCont in Set.Iic (⟨(M : ℝ), Nat.cast_nonneg M⟩ : TimeCont),
          ENNReal.ofReal |f t| ∂timeContMeasure from lintegral_indicator measurableSet_Iic _]
    exact hbd M
  refine ⟨⟨hf_meas, ?_⟩, hlint⟩
  change (∫⁻ t : TimeCont, ‖f t‖ₑ ∂timeContMeasure) < ⊤
  simp_rw [Real.eNorm_eq_ofReal_abs]
  exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top

private theorem inner_setIntegral_smul_kerFun {k : TimeCont → TimeCont → ℝ}
    (hk : IsContMercerKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) {I : Set TimeCont}
    (hI_comp : IsCompact I) (hI_meas : MeasurableSet I) {v : TimeCont → ℝ}
    (hv_meas : AEStronglyMeasurable v timeContMeasure) (hv_bd : ∀ s : TimeCont, |v s| ≤ 1) :
    IntegrableOn (fun s : TimeCont ↦ v s • RKHS.kerFun H s 1) I timeContMeasure ∧
      ∀ h : H, ⟪h, ∫ s in I, v s • RKHS.kerFun H s 1 ∂timeContMeasure⟫_ℝ =
        ∫ s in I, v s * h s ∂timeContMeasure := by
  have : IsFiniteMeasureOnCompacts timeContMeasure := ⟨timeContMeasure_compact_lt_top⟩
  have hk_cont := continuous_kerFun_of_isContMercerKernel hH hk
  have hker_int : IntegrableOn (fun s : TimeCont ↦ RKHS.kerFun H s 1) I timeContMeasure :=
    hk_cont.continuousOn.integrableOn_compact hI_comp
  have hv_int : IntegrableOn (fun s : TimeCont ↦ v s • RKHS.kerFun H s 1) I timeContMeasure := by
    refine hker_int.norm.mono' (hv_meas.restrict.smul hk_cont.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun s ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hv_bd s) (norm_nonneg _)).trans_eq (one_mul _)
  refine ⟨hv_int, fun h ↦ ?_⟩
  have hcomp := ((innerSL ℝ h).integral_comp_comm hv_int).symm
  change (innerSL ℝ h) (∫ s in I, v s • RKHS.kerFun H s 1 ∂timeContMeasure) = _ at hcomp
  rw [innerSL_apply_apply] at hcomp
  rw [hcomp]
  exact setIntegral_congr_fun hI_meas fun s _ ↦ by simp [innerSL_apply_apply]

/-! ### Discrete-time BIBO stability characterization (Theorem 2, `ℤ₊`) -/

/-- For a discrete-time stable Mercer kernel $\mathbb{k}$, every section $\mathbb{k}(t, \cdot)$
is absolutely summable. -/
theorem IsDiscStableKernel.summable_abs_kernelSection {k : ℕ → ℕ → ℝ}
    (hk : IsDiscStableKernel k) (t : ℕ) :
    Summable (fun s : ℕ ↦ |k t s|) := by
  let u₀ : ℕ → ℝ := fun s ↦ if 0 ≤ k t s then 1 else -1
  have hu₀ : Memℓp u₀ ⊤ := memℓp_infty ⟨1, by rintro _ ⟨s, rfl⟩; dsimp [u₀]; split_ifs <;> norm_num⟩
  refine (((isDiscStableKernel_iff.mp hk).2 ⟨u₀, hu₀⟩).1 t).congr fun s ↦ ?_
  change u₀ s * k t s = |k t s|
  dsimp [u₀]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

/-- For a discrete-time stable Mercer kernel $\mathbb{k}$, every section $\mathbb{k}_t$ is
summable. -/
theorem IsDiscStableKernel.summable_kernelSection {k : ℕ → ℕ → ℝ}
    (hk : IsDiscStableKernel k) (t : ℕ) :
    Summable (kernelSection k t) :=
  (summable_abs_iff.mp (hk.summable_abs_kernelSection t)).congr fun s ↦ by
    simp [kernelSection_apply]

private noncomputable def discInclusionCLM {k : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hH : IsRKHSWithKernel H k)
    (hsub : ∀ g : H, Memℓp (g : ℕ → ℝ) 1) :
    H →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  discLp1CLMOfPointwise (fun g ↦ (g : ℕ → ℝ)) hsub
    (fun g₁ g₂ t ↦ by rw [RKHS.coe_add, Pi.add_apply])
    (fun c g t ↦ by rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul])
    (fun seq x hseq t ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hseq ⊢
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Real.norm_eq_abs] using hH.abs_apply_le (seq n - x) t)
        (by simpa using hseq.const_mul (Real.sqrt (k t t))))

private theorem discInclusionCLM_apply {k : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hH : IsRKHSWithKernel H k)
    (hsub : ∀ g : H, Memℓp (g : ℕ → ℝ) 1) (g : H) (s : ℕ) :
    discInclusionCLM hH hsub g s = g s := by rfl

private noncomputable def lpTopPairingCLM {ι : Type*} (u : lp (fun _ : ι ↦ ℝ) ⊤) :
    lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∑' s : ι, u s * h s
      map_add' := fun h₁ h₂ ↦ by
        have hs₁ : Summable (fun s : ι ↦ u s * h₁ s) :=
          Summable.of_norm_bounded ((lp.memℓp h₁).summable_of_one.norm.mul_left ‖u‖) fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_lp_top_le u s) (abs_nonneg _)
        have hs₂ : Summable (fun s : ι ↦ u s * h₂ s) :=
          Summable.of_norm_bounded ((lp.memℓp h₂).summable_of_one.norm.mul_left ‖u‖) fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_lp_top_le u s) (abs_nonneg _)
        simp only [lp.coeFn_add, Pi.add_apply, mul_add, hs₁.tsum_add hs₂]
      map_smul' := fun c h ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (u _) c (h _), tsum_mul_left] }
    ‖u‖ fun h ↦ by
      have hh : Summable (fun s : ι ↦ |h s|) := by
        simpa [Real.norm_eq_abs] using (lp.memℓp h).summable_of_one.norm
      have hm : Summable (fun s : ι ↦ u s * h s) :=
        Summable.of_norm_bounded (hh.mul_left ‖u‖) fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_lp_top_le u s) (abs_nonneg _)
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |∑' s : ι, u s * h s|
          ≤ ∑' s : ι, |u s * h s| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hm.norm
        _ ≤ ∑' s : ι, ‖u‖ * |h s| :=
            hm.abs.tsum_le_tsum (fun s ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (abs_lp_top_le u s) (abs_nonneg _))
              (hh.mul_left ‖u‖)
        _ = ‖u‖ * ‖h‖ := by rw [tsum_mul_left, norm_lp_one_eq_tsum_abs]

private noncomputable def discStableRowCLM {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k) (t : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑' s : ℕ, u s * k t s
      map_add' := fun u₁ u₂ ↦ by
        have hs₁ := ((isDiscStableKernel_iff.mp hk).2 u₁).1 t
        have hs₂ := ((isDiscStableKernel_iff.mp hk).2 u₂).1 t
        simp only [lp.coeFn_add, Pi.add_apply, add_mul, hs₁.tsum_add hs₂]
      map_smul' := fun c u ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          RingHom.id_apply, tsum_mul_left] }
    (∑' s : ℕ, |k t s|) fun u ↦ by
      have hk_abs := hk.summable_abs_kernelSection t
      have hm := ((isDiscStableKernel_iff.mp hk).2 u).1 t
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |∑' s : ℕ, u s * k t s|
          ≤ ∑' s : ℕ, |u s * k t s| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hm.norm
        _ ≤ ∑' s : ℕ, |k t s| * ‖u‖ :=
            hm.abs.tsum_le_tsum (fun s ↦ by
              rw [abs_mul, mul_comm |k t s|]
              exact mul_le_mul_of_nonneg_right (abs_lp_top_le u s) (abs_nonneg _))
              (hk_abs.mul_right ‖u‖)
        _ = (∑' s : ℕ, |k t s|) * ‖u‖ := tsum_mul_right

private theorem discStableRowCLM_apply {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k) (t : ℕ)
    (u : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    discStableRowCLM hk t u = ∑' s : ℕ, u s * k t s := by rfl

private noncomputable def discStabilityCLM {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k) :
    lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  discLp1CLMOfPointwise (fun u t ↦ discStableRowCLM hk t u)
    (fun u ↦ by
      have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
      rw [memℓp_gen_iff h1, ENNReal.toReal_one]
      simpa [Real.norm_eq_abs, discStableRowCLM_apply] using ((isDiscStableKernel_iff.mp hk).2 u).2)
    (fun u₁ u₂ t ↦ (discStableRowCLM hk t).map_add u₁ u₂)
    (fun c u t ↦ (discStableRowCLM hk t).map_smul c u)
    (fun _ x hseq t ↦ (discStableRowCLM hk t).continuous.tendsto x |>.comp hseq)

private theorem discStabilityCLM_apply {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k)
    (u : lp (fun _ : ℕ ↦ ℝ) ⊤) (t : ℕ) :
    discStabilityCLM hk u t = ∑' s : ℕ, u s * k t s := by rfl

/-- Every element of a complete RKHS with a discrete-time stable Mercer kernel is absolutely
summable. -/
theorem IsDiscStableKernel.summable_abs_of_isRKHSWithKernel {k : ℕ → ℕ → ℝ}
    (hk : IsDiscStableKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hH : IsRKHSWithKernel H k) (g : H) :
    Summable (fun t : ℕ ↦ |g t|) := by
  let A := discStabilityCLM hk
  refine summable_of_sum_le (c := ‖g‖ * Real.sqrt ‖A‖) (fun _ ↦ abs_nonneg _) fun F ↦ ?_
  let v : ℕ → ℝ := fun t ↦ if t ∈ F then (if 0 ≤ g t then 1 else -1) else 0
  have hv_le : ∀ t : ℕ, |v t| ≤ 1 := fun t ↦ by dsimp [v]; split_ifs <;> norm_num
  let v_lp : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨v, memℓp_infty ⟨1, by
    rintro _ ⟨t, rfl⟩; simpa [Real.norm_eq_abs] using hv_le t⟩⟩
  have hv_norm : ‖v_lp‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun t ↦ by
    simpa [Real.norm_eq_abs] using hv_le t
  let Φ : H := ∑ t ∈ F, v t • RKHS.kerFun H t 1
  have hΦ_sq : ‖Φ‖ ^ 2 ≤ ‖A‖ := by
    have hinner : ‖Φ‖ ^ 2 = ∑ t ∈ F, v t * (A v_lp t) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [Φ, inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.mul_sum, discStabilityCLM_apply hk v_lp t]
      congr 1; symm
      rw [tsum_eq_sum (s := F) fun s hs ↦ by change v s * k t s = 0; simp [v, hs]]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change v s * k t s = v s * ⟪RKHS.kerFun H s 1, RKHS.kerFun H t 1⟫_ℝ
      rw [hH.inner_kerFun_one s t, (isDiscStableKernel_iff.mp hk).1.symm s t]
    rw [hinner]
    calc ∑ t ∈ F, v t * (A v_lp t)
        ≤ ∑ t ∈ F, |A v_lp t| := Finset.sum_le_sum fun t _ ↦ by
          calc v t * (A v_lp t) ≤ |v t * (A v_lp t)| := le_abs_self _
            _ = |v t| * |A v_lp t| := abs_mul _ _
            _ ≤ 1 * |A v_lp t| := mul_le_mul_of_nonneg_right (hv_le t) (abs_nonneg _)
            _ = |A v_lp t| := one_mul _
      _ ≤ ∑' t : ℕ, |A v_lp t| := Summable.sum_le_tsum F (fun _ _ ↦ abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using (lp.memℓp (A v_lp)).summable_of_one.norm)
      _ = ‖A v_lp‖ := norm_lp_one_eq_tsum_abs (A v_lp)
      _ ≤ ‖A‖ * 1 := (A.le_opNorm v_lp).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg A))
      _ = ‖A‖ := mul_one _
  calc ∑ t ∈ F, |g t|
      = ∑ t ∈ F, v t * g t := Finset.sum_congr rfl fun t ht ↦ by
        dsimp [v]; rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
        split_ifs with hg
        · rw [one_mul, abs_of_nonneg hg]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hg)]
    _ = ⟪g, Φ⟫_ℝ := by simp [Φ, inner_sum, real_inner_smul_right]
    _ ≤ ‖g‖ * ‖Φ‖ := real_inner_le_norm g Φ
    _ ≤ ‖g‖ * Real.sqrt ‖A‖ :=
        mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hΦ_sq) (norm_nonneg g)

/-- Every element of a complete RKHS with a discrete-time stable Mercer kernel is summable. -/
theorem IsDiscStableKernel.summable_of_isRKHSWithKernel {k : ℕ → ℕ → ℝ}
    (hk : IsDiscStableKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hH : IsRKHSWithKernel H k) (g : H) :
    Summable (g : ℕ → ℝ) :=
  summable_abs_iff.mp (hk.summable_abs_of_isRKHSWithKernel hH g)

/-- Every element of a complete RKHS with a discrete-time stable Mercer kernel belongs to
$\ell^1(\mathbb{Z}_+)$. -/
theorem IsDiscStableKernel.memℓp_of_isRKHSWithKernel {k : ℕ → ℕ → ℝ}
    (hk : IsDiscStableKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hH : IsRKHSWithKernel H k) (g : H) :
    Memℓp (g : ℕ → ℝ) 1 :=
  (memℓp_one_iff_summable (g : ℕ → ℝ)).mpr (hk.summable_of_isRKHSWithKernel hH g)

/-- **Discrete-Time BIBO Stability Characterization (`sec_03_Problem.tex`)**:
for a discrete-time Mercer kernel $\mathbb{k}$ and any complete RKHS $\mathscr{H}_{\mathbb{k}}$
with kernel $\mathbb{k}$, $\mathscr{H}_{\mathbb{k}} \subseteq \ell^1(\mathbb{Z}_+)$ if and only
if $\mathbb{k}$ is stable. -/
theorem isDiscStableKernel_iff_rkhs_subset_l1 {k : ℕ → ℕ → ℝ} (hk : IsDiscMercerKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H k) :
    (∀ g : H, Memℓp (g : ℕ → ℝ) 1) ↔ IsDiscStableKernel k := by
  refine ⟨fun hsub ↦ ?_, fun hkS g ↦ hkS.memℓp_of_isRKHSWithKernel hH g⟩
  rw [isDiscStableKernel_iff]
  refine ⟨hk, fun u ↦ ?_⟩
  have hk_sum : ∀ t : ℕ, Summable (fun s : ℕ ↦ k t s) := fun t ↦
    ((memℓp_one_iff_summable _).mp (hsub (RKHS.kerFun H t 1))).congr
      fun s ↦ hH.kerFun_one_apply t s
  refine ⟨fun t ↦ Summable.of_norm_bounded ((hk_sum t).norm.mul_left ‖u‖) fun s ↦ by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_lp_top_le u s) (abs_nonneg _), ?_⟩
  let ι := discInclusionCLM hH hsub
  let w : H := (InnerProductSpace.toDual ℝ H).symm ((lpTopPairingCLM u).comp ι)
  have hw_eq : ∀ t : ℕ, w t = ∑' s : ℕ, u s * k t s := fun t ↦ by
    have hrep : w t = ⟪w, RKHS.kerFun H t 1⟫_ℝ := by simp
    rw [hrep, InnerProductSpace.toDual_symm_apply]
    change lpTopPairingCLM u (ι (RKHS.kerFun H t 1)) = ∑' s : ℕ, u s * k t s
    exact tsum_congr fun s ↦ by rw [discInclusionCLM_apply hH hsub, hH.kerFun_one_apply t s]
  exact (summable_abs_iff.mpr ((memℓp_one_iff_summable _).mp (hsub w))).congr
    fun t ↦ by rw [hw_eq t]

/-- Summability formulation of discrete-time BIBO stability characterization for an RKHS. -/
theorem isDiscStableKernel_iff_rkhs_summable {k : ℕ → ℕ → ℝ} (hk : IsDiscMercerKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H k) :
    (∀ g : H, Summable (g : ℕ → ℝ)) ↔ IsDiscStableKernel k := by
  simp only [← memℓp_one_iff_summable]
  exact isDiscStableKernel_iff_rkhs_subset_l1 hk hH

/-- Specialization of discrete-time BIBO stability characterization to `DiscMercerRKHS hk`. -/
theorem isDiscStableKernel_iff_discMercerRKHS_subset_l1 {k : ℕ → ℕ → ℝ}
    (hk : IsDiscMercerKernel k) :
    let : RKHS ℝ (DiscMercerRKHS hk) ℕ ℝ := hk.matrixPosSemidef.rkhs
    (∀ g : DiscMercerRKHS hk, Memℓp (g : ℕ → ℝ) 1) ↔ IsDiscStableKernel k := by
  let : RKHS ℝ (DiscMercerRKHS hk) ℕ ℝ := hk.matrixPosSemidef.rkhs
  exact isDiscStableKernel_iff_rkhs_subset_l1 hk (isRKHSWithKernel_mercerRKHS hk.matrixPosSemidef)

/-- Summability specialization of discrete-time BIBO stability characterization to
`DiscMercerRKHS hk`. -/
theorem isDiscStableKernel_iff_discMercerRKHS_summable {k : ℕ → ℕ → ℝ}
    (hk : IsDiscMercerKernel k) :
    let : RKHS ℝ (DiscMercerRKHS hk) ℕ ℝ := hk.matrixPosSemidef.rkhs
    (∀ g : DiscMercerRKHS hk, Summable (g : ℕ → ℝ)) ↔ IsDiscStableKernel k := by
  let : RKHS ℝ (DiscMercerRKHS hk) ℕ ℝ := hk.matrixPosSemidef.rkhs
  exact isDiscStableKernel_iff_rkhs_summable hk (isRKHSWithKernel_mercerRKHS hk.matrixPosSemidef)

/-! ### Continuous-time regularity and BIBO stability characterization (Theorem 2, `ℝ₊`) -/

/-- For a continuous-time Mercer kernel $\mathbb{k}$, the section map $t \mapsto \mathbb{k}_t$
into any complete RKHS `H` with kernel $\mathbb{k}$ is continuous. -/
theorem continuous_kerFun_one_of_isContMercerKernel {k : TimeCont → TimeCont → ℝ}
    (hk : IsContMercerKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) :
    Continuous (fun t : TimeCont ↦ RKHS.kerFun H t 1) :=
  continuous_kerFun_of_isContMercerKernel hH hk

/-- Every function $g$ in a complete RKHS with a continuous-time Mercer kernel $\mathbb{k}$ is
continuous on $\mathbb{R}_+$. -/
theorem continuous_of_isContMercerKernel {k : TimeCont → TimeCont → ℝ}
    (hk : IsContMercerKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) (g : H) :
    Continuous (g : TimeCont → ℝ) :=
  continuous_coe_of_isContMercerKernel hH hk g

/-- For a continuous-time stable Mercer kernel $\mathbb{k}$, every section $\mathbb{k}(t, \cdot)$
has integrable absolute value on $\mathbb{R}_+$. -/
theorem IsContStableKernel.integrable_abs_kernelSection {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) (t : TimeCont) :
    Integrable (fun s : TimeCont ↦ |k t s|) timeContMeasure := by
  have hkM := (isContStableKernel_iff.mp hk).1
  let u₀ : TimeCont → ℝ := fun s ↦ if 0 ≤ k t s then 1 else -1
  have hu₀_meas : Measurable u₀ := Measurable.ite (measurableSet_le measurable_const
    (hkM.continuous.comp (Continuous.prodMk_right t)).measurable) measurable_const measurable_const
  have hu₀_mem : MemLp u₀ ⊤ timeContMeasure := memLp_top_of_bound hu₀_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun s ↦ by dsimp [u₀]; split_ifs <;> norm_num)
  refine (((isContStableKernel_iff.mp hk).2 (hu₀_mem.toLp u₀)).1 t).congr (by
    filter_upwards [hu₀_mem.coeFn_toLp] with s hs
    rw [hs]; dsimp [u₀]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)])

/-- For a continuous-time stable Mercer kernel $\mathbb{k}$, every section $\mathbb{k}_t$ is
integrable on $\mathbb{R}_+$. -/
theorem IsContStableKernel.integrable_kernelSection {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) (t : TimeCont) :
    Integrable (kernelSection k t) timeContMeasure := by
  have hkM := (isContStableKernel_iff.mp hk).1
  have hmeas : AEStronglyMeasurable (kernelSection k t) timeContMeasure := by
    rw [kernelSection_def]
    exact (hkM.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
  exact (hk.integrable_abs_kernelSection t).mono' hmeas
    (Eventually.of_forall fun s ↦ by simp [kernelSection_apply, Real.norm_eq_abs])

private noncomputable def contStableRowCLM {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) (t : TimeCont) :
    Lp ℝ ⊤ timeContMeasure →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ s : TimeCont, u s * k t s ∂timeContMeasure
      map_add' := fun u₁ u₂ ↦ by
        have h1 := ((isContStableKernel_iff.mp hk).2 u₁).1 t
        have h2 := ((isContStableKernel_iff.mp hk).2 u₂).1 t
        have hae : (fun s : TimeCont ↦ (u₁ + u₂ : Lp ℝ ⊤ timeContMeasure) s * k t s)
            =ᵐ[timeContMeasure] fun s ↦ u₁ s * k t s + u₂ s * k t s := by
          filter_upwards [Lp.coeFn_add u₁ u₂] with s hs; rw [hs, Pi.add_apply, add_mul]
        rw [integral_congr_ae hae, integral_add h1 h2]
      map_smul' := fun c u ↦ by
        have hae : (fun s : TimeCont ↦ (c • u : Lp ℝ ⊤ timeContMeasure) s * k t s)
            =ᵐ[timeContMeasure] fun s ↦ c * (u s * k t s) := by
          filter_upwards [Lp.coeFn_smul c u] with s hs
          rw [hs, Pi.smul_apply, smul_eq_mul, mul_assoc]
        simp only [RingHom.id_apply, smul_eq_mul, integral_congr_ae hae, integral_const_mul] }
    (∫ s : TimeCont, |k t s| ∂timeContMeasure) fun u ↦ by
      have hk_abs := hk.integrable_abs_kernelSection t
      have hm := ((isContStableKernel_iff.mp hk).2 u).1 t
      have hbound : ∀ᵐ s : TimeCont ∂timeContMeasure, |u s * k t s| ≤ |k t s| * ‖u‖ := by
        filter_upwards [ae_norm_le_lp_top u] with s hs
        rw [abs_mul, mul_comm |k t s|]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hs) (abs_nonneg _)
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |∫ s : TimeCont, u s * k t s ∂timeContMeasure|
          ≤ ∫ s : TimeCont, |u s * k t s| ∂timeContMeasure := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun s : TimeCont ↦ u s * k t s)
        _ ≤ ∫ s : TimeCont, |k t s| * ‖u‖ ∂timeContMeasure :=
            integral_mono_ae hm.norm (hk_abs.mul_const ‖u‖) hbound
        _ = (∫ s : TimeCont, |k t s| ∂timeContMeasure) * ‖u‖ := integral_mul_const _ _

private noncomputable def contInclusionCLM {k : TimeCont → TimeCont → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]
    (hH : IsRKHSWithKernel H k)
    (hsub : ∀ g : H, Integrable (g : TimeCont → ℝ) timeContMeasure) :
    H →L[ℝ] Lp ℝ 1 timeContMeasure :=
  contL1CLMOfPointwise (fun g ↦ (g : TimeCont → ℝ)) hsub
    (fun g₁ g₂ t ↦ by rw [RKHS.coe_add, Pi.add_apply])
    (fun c g t ↦ by rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul])
    (fun seq x hseq t ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hseq ⊢
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Real.norm_eq_abs] using hH.abs_apply_le (seq n - x) t)
        (by simpa using hseq.const_mul (Real.sqrt (k t t))))

private theorem contInclusionCLM_ae {k : TimeCont → TimeCont → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]
    (hH : IsRKHSWithKernel H k)
    (hsub : ∀ g : H, Integrable (g : TimeCont → ℝ) timeContMeasure) (g : H) :
    (contInclusionCLM hH hsub g : TimeCont → ℝ) =ᵐ[timeContMeasure] g :=
  contL1CLMOfPointwise_ae _ hsub _ _ _ g

private theorem integrable_contStable_row {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) (u : Lp ℝ ⊤ timeContMeasure) :
    Integrable (fun t : TimeCont ↦ contStableRowCLM hk t u) timeContMeasure := by
  have hkM := (isContStableKernel_iff.mp hk).1
  have hprod_meas : AEStronglyMeasurable
      (fun p : TimeCont × TimeCont ↦ u p.2 * k p.1 p.2) (timeContMeasure.prod timeContMeasure) :=
    (Lp.aestronglyMeasurable u).comp_snd.mul hkM.continuous.measurable.aestronglyMeasurable
  exact (((isContStableKernel_iff.mp hk).2 u).2).mono' hprod_meas.integral_prod_right'
    (Eventually.of_forall fun _ ↦ le_rfl)

private noncomputable def contStabilityCLM {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) :
    Lp ℝ ⊤ timeContMeasure →L[ℝ] Lp ℝ 1 timeContMeasure :=
  contL1CLMOfPointwise (fun u t ↦ contStableRowCLM hk t u) (integrable_contStable_row hk)
    (fun u₁ u₂ t ↦ (contStableRowCLM hk t).map_add u₁ u₂)
    (fun c u t ↦ (contStableRowCLM hk t).map_smul c u)
    (fun _ x hseq t ↦ (contStableRowCLM hk t).continuous.tendsto x |>.comp hseq)

private theorem contStabilityCLM_ae {k : TimeCont → TimeCont → ℝ} (hk : IsContStableKernel k)
    (u : Lp ℝ ⊤ timeContMeasure) :
    (contStabilityCLM hk u : TimeCont → ℝ) =ᵐ[timeContMeasure]
      fun t : TimeCont ↦ ∫ s : TimeCont, u s * k t s ∂timeContMeasure :=
  contL1CLMOfPointwise_ae _ (integrable_contStable_row hk) _ _ _ u

private lemma clamp_mul_mono_iSup (x : ℝ) :
    (∀ n : ℕ, 0 ≤ max (-1) (min 1 ((n : ℝ) * x)) * x) ∧
      Monotone (fun n : ℕ ↦ max (-1) (min 1 ((n : ℝ) * x)) * x) ∧
      (⨆ n : ℕ, ENNReal.ofReal (max (-1) (min 1 ((n : ℝ) * x)) * x)) = ENNReal.ofReal |x| := by
  have hnonneg : ∀ n : ℕ, 0 ≤ max (-1) (min 1 ((n : ℝ) * x)) * x := fun n ↦ by
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg ((le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) hx)).trans
        (le_max_right _ _)) hx
    · exact mul_nonneg_of_nonpos_of_nonpos (max_le (by norm_num)
        (min_le_of_right_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hx))) hx
  have hmono : Monotone (fun n : ℕ ↦ max (-1) (min 1 ((n : ℝ) * x)) * x) := fun m n hmn ↦ by
    have hmnr : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    rcases le_total 0 x with hx | hx
    · exact mul_le_mul_of_nonneg_right
        (max_le_max_left (-1) (min_le_min_left 1 (mul_le_mul_of_nonneg_right hmnr hx))) hx
    · exact mul_le_mul_of_nonpos_right
        (max_le_max_left (-1) (min_le_min_left 1 (mul_le_mul_of_nonpos_right hmnr hx))) hx
  refine ⟨hnonneg, hmono, le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_⟩
  · have hbd : |max (-1) (min 1 ((n : ℝ) * x))| ≤ 1 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    calc max (-1) (min 1 ((n : ℝ) * x)) * x ≤ |max (-1) (min 1 ((n : ℝ) * x)) * x| := le_abs_self _
      _ = |max (-1) (min 1 ((n : ℝ) * x))| * |x| := abs_mul _ _
      _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      _ = |x| := one_mul _
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨N, hN⟩ := exists_nat_ge (|x|⁻¹)
      have hNx : 1 ≤ (N : ℝ) * |x| := by
        have hpos : 0 < |x| := abs_pos.mpr hx
        calc (1 : ℝ) = |x|⁻¹ * |x| := (inv_mul_cancel₀ hpos.ne').symm
          _ ≤ (N : ℝ) * |x| := mul_le_mul_of_nonneg_right hN hpos.le
      have hval : max (-1) (min 1 ((N : ℝ) * x)) * x = |x| := by
        rcases lt_or_gt_of_ne hx with hneg | hpos
        · have hle : (N : ℝ) * x ≤ -1 := by rw [abs_of_neg hneg] at hNx; linarith
          rw [min_eq_right (hle.trans (by norm_num)), max_eq_left hle, neg_one_mul, abs_of_neg hneg]
        · have hge : 1 ≤ (N : ℝ) * x := by rwa [abs_of_pos hpos] at hNx
          rw [min_eq_left hge, max_eq_right (by norm_num), one_mul, abs_of_pos hpos]
      exact hval ▸ le_iSup (fun n : ℕ ↦ ENNReal.ofReal (max (-1) (min 1 ((n : ℝ) * x)) * x)) N

/-- Every element of a complete RKHS with a continuous-time stable Mercer kernel is integrable on
$\mathbb{R}_+$. -/
theorem IsContStableKernel.integrable_of_isRKHSWithKernel {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) (g : H) :
    Integrable (g : TimeCont → ℝ) timeContMeasure := by
  have : IsFiniteMeasureOnCompacts timeContMeasure := ⟨timeContMeasure_compact_lt_top⟩
  have hkM := (isContStableKernel_iff.mp hk).1
  have hg_cont : Continuous (g : TimeCont → ℝ) := continuous_of_isContMercerKernel hkM hH g
  let A := contStabilityCLM hk
  refine (integrable_of_iic_lintegral_le hg_cont.aestronglyMeasurable (‖g‖ * Real.sqrt ‖A‖)
    fun M ↦ ?_).1
  let I_M : Set TimeCont := Set.Iic ⟨(M : ℝ), Nat.cast_nonneg M⟩
  have hI_comp : IsCompact I_M := isCompact_Iic_timeCont M
  have hI_meas : MeasurableSet I_M := measurableSet_Iic
  have hN_bound : ∀ N : ℕ,
      ∫ t in I_M, max (-1) (min 1 ((N : ℝ) * g t)) * g t ∂timeContMeasure ≤
        ‖g‖ * Real.sqrt ‖A‖ := fun N ↦ by
    let cN : TimeCont → ℝ := fun t ↦ max (-1) (min 1 ((N : ℝ) * g t))
    have hcN_cont : Continuous cN :=
      continuous_const.max (continuous_const.min (continuous_const.mul hg_cont))
    have hcN_le : ∀ t : TimeCont, |cN t| ≤ 1 := fun t ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    let v : TimeCont → ℝ := I_M.indicator cN
    have hv_bound : ∀ t : TimeCont, ‖v t‖ ≤ 1 := fun t ↦ by
      rw [Real.norm_eq_abs]; dsimp [v]; rw [Set.indicator_apply]
      split_ifs
      · exact hcN_le t
      · norm_num
    have hv_mem : MemLp v ⊤ timeContMeasure :=
      memLp_top_of_bound (hcN_cont.measurable.indicator hI_meas).aestronglyMeasurable 1
        (Eventually.of_forall hv_bound)
    let v_lp : Lp ℝ ⊤ timeContMeasure := hv_mem.toLp v
    have hv_norm : ‖v_lp‖ ≤ 1 :=
      norm_toLp_top_le zero_le_one hv_mem (Eventually.of_forall hv_bound)
    let Φ : H := ∫ t in I_M, cN t • RKHS.kerFun H t 1 ∂timeContMeasure
    have hinner_Φ := (inner_setIntegral_smul_kerFun hkM hH hI_comp hI_meas
      hcN_cont.aestronglyMeasurable hcN_le).2
    have hΦ_apply : ∀ s : TimeCont,
        Φ s = ∫ t : TimeCont, v_lp t * k s t ∂timeContMeasure := fun s ↦ by
      have hrep : Φ s = ⟪RKHS.kerFun H s 1, Φ⟫_ℝ := by simp
      rw [hrep, hinner_Φ]
      have h1 : (∫ t in I_M, cN t * (RKHS.kerFun H s 1 t) ∂timeContMeasure) =
          ∫ t : TimeCont, v t * k s t ∂timeContMeasure := by
        rw [← integral_indicator hI_meas]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp [v]; rw [Set.indicator_apply, Set.indicator_apply]
        split_ifs with ht
        · rw [hH.kerFun_one_apply s t]
        · simp
      rw [h1]
      exact integral_congr_ae (by filter_upwards [hv_mem.coeFn_toLp] with t ht; rw [ht])
    have hΦ_sq : ‖Φ‖ ^ 2 ≤ ‖A‖ := by
      have hΦ_ae : (fun t : TimeCont ↦ cN t * Φ t) =ᵐ[timeContMeasure.restrict I_M]
          fun t : TimeCont ↦ cN t * (A v_lp t) := by
        filter_upwards [ae_restrict_of_ae (contStabilityCLM_ae hk v_lp)] with t ht
        rw [hΦ_apply t, ht]
      have hint_lhs : IntegrableOn (fun t : TimeCont ↦ cN t * Φ t) I_M timeContMeasure :=
        (hcN_cont.mul (continuous_of_isContMercerKernel hkM hH Φ)).continuousOn.integrableOn_compact
          hI_comp
      have hint_rhs : Integrable (fun t : TimeCont ↦ |A v_lp t|) timeContMeasure :=
        (L1.integrable_coeFn (A v_lp)).norm
      calc ‖Φ‖ ^ 2 = ⟪Φ, Φ⟫_ℝ := (real_inner_self_eq_norm_sq Φ).symm
        _ = ∫ t in I_M, cN t * Φ t ∂timeContMeasure := hinner_Φ Φ
        _ = ∫ t in I_M, cN t * (A v_lp t) ∂timeContMeasure := integral_congr_ae hΦ_ae
        _ ≤ ∫ t in I_M, |A v_lp t| ∂timeContMeasure :=
            integral_mono_ae (hint_lhs.congr hΦ_ae) hint_rhs.integrableOn
              (Eventually.of_forall fun t ↦ by
                calc cN t * (A v_lp t) ≤ |cN t * (A v_lp t)| := le_abs_self _
                  _ = |cN t| * |A v_lp t| := abs_mul _ _
                  _ ≤ 1 * |A v_lp t| := mul_le_mul_of_nonneg_right (hcN_le t) (abs_nonneg _)
                  _ = |A v_lp t| := one_mul _)
        _ ≤ ∫ t : TimeCont, |A v_lp t| ∂timeContMeasure :=
            setIntegral_le_integral hint_rhs (Eventually.of_forall fun _ ↦ abs_nonneg _)
        _ = ‖A v_lp‖ := norm_L1_eq_integral_abs (A v_lp)
        _ ≤ ‖A‖ * 1 := (A.le_opNorm v_lp).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg A))
        _ = ‖A‖ := mul_one _
    calc ∫ t in I_M, cN t * g t ∂timeContMeasure = ⟪g, Φ⟫_ℝ := (hinner_Φ g).symm
      _ ≤ ‖g‖ * ‖Φ‖ := real_inner_le_norm g Φ
      _ ≤ ‖g‖ * Real.sqrt ‖A‖ :=
          mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hΦ_sq) (norm_nonneg g)
  let F : ℕ → TimeCont → ℝ≥0∞ := fun N t ↦
    ENNReal.ofReal (max (-1) (min 1 ((N : ℝ) * g t)) * g t)
  have hF_meas : ∀ N : ℕ, Measurable (F N) := fun N ↦
    ((continuous_const.max (continuous_const.min (continuous_const.mul hg_cont))).mul
      hg_cont).measurable.ennreal_ofReal
  have hF_mono : Monotone F := fun m n hmn t ↦
    ENNReal.ofReal_le_ofReal ((clamp_mul_mono_iSup (g t)).2.1 hmn)
  have hF_sup : ∀ t : TimeCont, ENNReal.ofReal |g t| = ⨆ N : ℕ, F N t := fun t ↦
    ((clamp_mul_mono_iSup (g t)).2.2).symm
  simp_rw [hF_sup]
  rw [lintegral_iSup hF_meas hF_mono]
  refine iSup_le fun N ↦ ?_
  have hint_N : IntegrableOn (fun t : TimeCont ↦ max (-1) (min 1 ((N : ℝ) * g t)) * g t)
      I_M timeContMeasure :=
    ((continuous_const.max (continuous_const.min (continuous_const.mul hg_cont))).mul
      hg_cont).continuousOn.integrableOn_compact hI_comp
  rw [← ofReal_integral_eq_lintegral_ofReal hint_N
    (Eventually.of_forall fun t ↦ (clamp_mul_mono_iSup (g t)).1 N)]
  exact ENNReal.ofReal_le_ofReal (hN_bound N)

/-- Every element of a complete RKHS with a continuous-time stable Mercer kernel belongs to
$L^1(\mathbb{R}_+)$. -/
theorem IsContStableKernel.memLp_of_isRKHSWithKernel {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) (g : H) :
    MemLp (g : TimeCont → ℝ) 1 timeContMeasure :=
  memLp_one_iff_integrable.mpr (hk.integrable_of_isRKHSWithKernel hH g)

private noncomputable def lpTopContPairingCLM (u : Lp ℝ ⊤ timeContMeasure) :
    Lp ℝ 1 timeContMeasure →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ s : TimeCont, u s * h s ∂timeContMeasure
      map_add' := fun h₁ h₂ ↦ by
        have hh₁ := ((L1.integrable_coeFn h₁).mul_bdd (Lp.aestronglyMeasurable u)
          (ae_norm_le_lp_top u)).congr (Eventually.of_forall fun s ↦ mul_comm _ _)
        have hh₂ := ((L1.integrable_coeFn h₂).mul_bdd (Lp.aestronglyMeasurable u)
          (ae_norm_le_lp_top u)).congr (Eventually.of_forall fun s ↦ mul_comm _ _)
        have hae : (fun s : TimeCont ↦ u s * (h₁ + h₂ : Lp ℝ 1 timeContMeasure) s)
            =ᵐ[timeContMeasure] fun s ↦ u s * h₁ s + u s * h₂ s := by
          filter_upwards [Lp.coeFn_add h₁ h₂] with s hs; rw [hs, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add hh₁ hh₂]
      map_smul' := fun c h ↦ by
        have hae : (fun s : TimeCont ↦ u s * (c • h : Lp ℝ 1 timeContMeasure) s)
            =ᵐ[timeContMeasure] fun s ↦ c * (u s * h s) := by
          filter_upwards [Lp.coeFn_smul c h] with s hs
          rw [hs, Pi.smul_apply, smul_eq_mul, mul_left_comm]
        simp only [RingHom.id_apply, smul_eq_mul, integral_congr_ae hae, integral_const_mul] }
    ‖u‖ fun h ↦ by
      have hg := L1.integrable_coeFn h
      have hmul := (hg.mul_bdd (Lp.aestronglyMeasurable u) (ae_norm_le_lp_top u)).congr
        (Eventually.of_forall fun s ↦ mul_comm _ _)
      have hbound : ∀ᵐ s : TimeCont ∂timeContMeasure, ‖u s * h s‖ ≤ ‖u‖ * ‖h s‖ := by
        filter_upwards [ae_norm_le_lp_top u] with s hs
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ s : TimeCont, u s * h s ∂timeContMeasure‖
          ≤ ∫ s : TimeCont, ‖u s * h s‖ ∂timeContMeasure := norm_integral_le_integral_norm _
        _ ≤ ∫ s : TimeCont, ‖u‖ * ‖h s‖ ∂timeContMeasure :=
            integral_mono_ae hmul.norm (hg.norm.const_mul ‖u‖) hbound
        _ = ‖u‖ * ‖h‖ := by
            rw [integral_const_mul]
            congr 1
            simpa only [Real.norm_eq_abs] using norm_L1_eq_integral_abs h

/-- **Continuous-Time BIBO Stability Characterization (`sec_03_Problem.tex`)**:
for a continuous-time Mercer kernel $\mathbb{k}$ and any complete RKHS $\mathscr{H}_{\mathbb{k}}$
with kernel $\mathbb{k}$, $\mathscr{H}_{\mathbb{k}} \subseteq L^1(\mathbb{R}_+)$ if and only if
$\mathbb{k}$ is stable. -/
theorem isContStableKernel_iff_rkhs_subset_l1 {k : TimeCont → TimeCont → ℝ}
    (hk : IsContMercerKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) :
    (∀ g : H, Integrable (g : TimeCont → ℝ) timeContMeasure) ↔ IsContStableKernel k := by
  refine ⟨fun hsub ↦ ?_, fun hkS g ↦ hkS.integrable_of_isRKHSWithKernel hH g⟩
  rw [isContStableKernel_iff]
  refine ⟨hk, fun u ↦ ?_⟩
  have hk_int : ∀ t : TimeCont, Integrable (fun s : TimeCont ↦ k t s) timeContMeasure := fun t ↦
    (hsub (RKHS.kerFun H t 1)).congr (Eventually.of_forall fun s ↦ hH.kerFun_one_apply t s)
  refine ⟨fun t ↦ ((hk_int t).mul_bdd (Lp.aestronglyMeasurable u)
    (ae_norm_le_lp_top u)).congr (Eventually.of_forall fun s ↦ mul_comm _ _), ?_⟩
  let ι := contInclusionCLM hH hsub
  let w : H := (InnerProductSpace.toDual ℝ H).symm ((lpTopContPairingCLM u).comp ι)
  have hw_eq : ∀ t : TimeCont, w t = ∫ s : TimeCont, u s * k t s ∂timeContMeasure := fun t ↦ by
    have hrep : w t = ⟪w, RKHS.kerFun H t 1⟫_ℝ := by simp
    rw [hrep, InnerProductSpace.toDual_symm_apply]
    change ∫ s : TimeCont, u s * (ι (RKHS.kerFun H t 1) : TimeCont → ℝ) s ∂timeContMeasure =
      ∫ s : TimeCont, u s * k t s ∂timeContMeasure
    refine integral_congr_ae ?_
    filter_upwards [contInclusionCLM_ae hH hsub (RKHS.kerFun H t 1)] with s hs
    rw [hs, hH.kerFun_one_apply t s]
  exact (hsub w).norm.congr (Eventually.of_forall fun t ↦ by
    change |w t| = |∫ s : TimeCont, u s * k t s ∂timeContMeasure|; rw [hw_eq t])

/-- `MemLp` formulation of continuous-time BIBO stability characterization for an RKHS. -/
theorem isContStableKernel_iff_rkhs_memLp_one {k : TimeCont → TimeCont → ℝ}
    (hk : IsContMercerKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) :
    (∀ g : H, MemLp (g : TimeCont → ℝ) 1 timeContMeasure) ↔ IsContStableKernel k := by
  simp only [memLp_one_iff_integrable]
  exact isContStableKernel_iff_rkhs_subset_l1 hk hH

/-- Specialization of continuous-time BIBO stability characterization to `ContMercerRKHS hk`. -/
theorem isContStableKernel_iff_contMercerRKHS_subset_l1 {k : TimeCont → TimeCont → ℝ}
    (hk : IsContMercerKernel k) :
    let : RKHS ℝ (ContMercerRKHS hk) TimeCont ℝ := hk.matrixPosSemidef.rkhs
    (∀ g : ContMercerRKHS hk, Integrable (g : TimeCont → ℝ) timeContMeasure) ↔
      IsContStableKernel k := by
  let : RKHS ℝ (ContMercerRKHS hk) TimeCont ℝ := hk.matrixPosSemidef.rkhs
  exact isContStableKernel_iff_rkhs_subset_l1 hk (isRKHSWithKernel_mercerRKHS hk.matrixPosSemidef)

/-- `MemLp` specialization of continuous-time BIBO stability characterization to
`ContMercerRKHS hk`. -/
theorem isContStableKernel_iff_contMercerRKHS_memLp_one {k : TimeCont → TimeCont → ℝ}
    (hk : IsContMercerKernel k) :
    let : RKHS ℝ (ContMercerRKHS hk) TimeCont ℝ := hk.matrixPosSemidef.rkhs
    (∀ g : ContMercerRKHS hk, MemLp (g : TimeCont → ℝ) 1 timeContMeasure) ↔
      IsContStableKernel k := by
  let : RKHS ℝ (ContMercerRKHS hk) TimeCont ℝ := hk.matrixPosSemidef.rkhs
  exact isContStableKernel_iff_rkhs_memLp_one hk (isRKHSWithKernel_mercerRKHS hk.matrixPosSemidef)

/-! ### Integrable Mercer kernels are stable (`sec_04_ConvolutionContinuity.tex`) -/

/-- Every discrete-time integrable Mercer kernel is stable. -/
theorem IsDiscIntegrableKernel.isDiscStableKernel {k : ℕ → ℕ → ℝ}
    (hk : IsDiscIntegrableKernel k) : IsDiscStableKernel k := by
  obtain ⟨hkM, hrow, hsum⟩ := (isDiscIntegrableKernel_iff_iterated k).mp hk
  rw [isDiscStableKernel_iff]
  refine ⟨hkM, fun u ↦ ?_⟩
  have hinner : ∀ t : ℕ, Summable (fun s : ℕ ↦ u s * k t s) := fun t ↦
    Summable.of_norm_bounded ((hrow t).mul_left ‖u‖) fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_lp_top_le u s) (abs_nonneg _)
  refine ⟨hinner, Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun t ↦ ?_)
    (hsum.mul_left ‖u‖)⟩
  calc |∑' s : ℕ, u s * k t s|
      ≤ ∑' s : ℕ, |u s * k t s| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hinner t).norm
    _ ≤ ∑' s : ℕ, ‖u‖ * |k t s| := (hinner t).abs.tsum_le_tsum (fun s ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_lp_top_le u s) (abs_nonneg _))
        ((hrow t).mul_left ‖u‖)
    _ = ‖u‖ * ∑' s : ℕ, |k t s| := tsum_mul_left

/-- Explicit $L^1$ bound for every section $\mathbb{k}(t_0, \cdot)$ of a continuous-time
integrable Mercer kernel:
$\int_{\mathbb{R}_+} |\mathbb{k}(t_0, s)|\,\mathrm{d}s \le
\sqrt{\mathbb{k}(t_0, t_0)} \sqrt{\int_{\mathbb{R}_+^2} |\mathbb{k}|}$. -/
theorem integral_abs_kernelSection_le_of_isContIntegrableKernel {k : TimeCont → TimeCont → ℝ}
    (hk : IsContIntegrableKernel k) (t₀ : TimeCont) :
    Integrable (fun s : TimeCont ↦ |k t₀ s|) timeContMeasure ∧
      ∫ s : TimeCont, |k t₀ s| ∂timeContMeasure ≤
        Real.sqrt (k t₀ t₀) *
          Real.sqrt (∫ p : TimeCont × TimeCont, |Function.uncurry k p|
            ∂(timeContMeasure.prod timeContMeasure)) := by
  have hkM := (isContIntegrableKernel_iff.mp hk).1
  let : RKHS ℝ (ContMercerRKHS hkM) TimeCont ℝ := hkM.matrixPosSemidef.rkhs
  have hH : IsRKHSWithKernel (ContMercerRKHS hkM) k :=
    isRKHSWithKernel_mercerRKHS hkM.matrixPosSemidef
  have hres := integral_abs_le_of_mem_rkhs_of_isContIntegrableKernel hH hk
    (RKHS.kerFun (ContMercerRKHS hkM) t₀ 1)
  have hint_abs : Integrable (fun s : TimeCont ↦ |k t₀ s|) timeContMeasure :=
    hres.1.norm.congr (Eventually.of_forall fun s ↦ by
      dsimp only; rw [Real.norm_eq_abs, hH.kerFun_one_apply t₀ s])
  refine ⟨hint_abs, ?_⟩
  have hnorm_ker : ‖RKHS.kerFun (ContMercerRKHS hkM) t₀ 1‖ = Real.sqrt (k t₀ t₀) := by
    rw [← Real.sqrt_sq (norm_nonneg (RKHS.kerFun (ContMercerRKHS hkM) t₀ 1)),
      hH.norm_kerFun_one_sq t₀]
  have hint_eq : (∫ s : TimeCont, |(RKHS.kerFun (ContMercerRKHS hkM) t₀ 1) s| ∂timeContMeasure) =
      ∫ s : TimeCont, |k t₀ s| ∂timeContMeasure :=
    integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; rw [hH.kerFun_one_apply t₀ s])
  simpa only [hint_eq, hnorm_ker, Function.uncurry_def] using hres.2

/-- Every section $\mathbb{k}(t_0, \cdot)$ of a continuous-time integrable Mercer kernel has
integrable absolute value on $\mathbb{R}_+$. -/
theorem integrable_abs_kernelSection_of_isContIntegrableKernel {k : TimeCont → TimeCont → ℝ}
    (hk : IsContIntegrableKernel k) (t₀ : TimeCont) :
    Integrable (fun s : TimeCont ↦ |k t₀ s|) timeContMeasure :=
  (integral_abs_kernelSection_le_of_isContIntegrableKernel hk t₀).1

/-- Dot-notation wrapper for `integrable_kernelSection_of_isContIntegrableKernel`. -/
theorem IsContIntegrableKernel.integrable_kernelSection {k : TimeCont → TimeCont → ℝ}
    (hk : IsContIntegrableKernel k) (t₀ : TimeCont) :
    Integrable (kernelSection k t₀) timeContMeasure :=
  integrable_kernelSection_of_isContIntegrableKernel hk t₀

/-- Every continuous-time integrable Mercer kernel is stable. -/
theorem IsContIntegrableKernel.isContStableKernel {k : TimeCont → TimeCont → ℝ}
    (hk : IsContIntegrableKernel k) : IsContStableKernel k := by
  have hkM := (isContIntegrableKernel_iff.mp hk).1
  have hkL1 := (isContIntegrableKernel_iff.mp hk).2
  rw [isContStableKernel_iff]
  refine ⟨hkM, fun u ↦ ?_⟩
  have hinner : ∀ t : TimeCont,
      Integrable (fun s : TimeCont ↦ u s * k t s) timeContMeasure := fun t ↦ by
    have hk_t : Integrable (fun s : TimeCont ↦ k t s) timeContMeasure :=
      (hk.integrable_kernelSection t).congr
        (Eventually.of_forall fun s ↦ by simp [kernelSection_apply])
    exact (hk_t.mul_bdd (Lp.aestronglyMeasurable u) (ae_norm_le_lp_top u)).congr
      (Eventually.of_forall fun s ↦ mul_comm _ _)
  refine ⟨hinner, ?_⟩
  have hprod_meas : AEStronglyMeasurable
      (fun p : TimeCont × TimeCont ↦ u p.2 * k p.1 p.2) (timeContMeasure.prod timeContMeasure) :=
    (Lp.aestronglyMeasurable u).comp_snd.mul hkM.continuous.measurable.aestronglyMeasurable
  refine (hkL1.norm.integral_prod_left.const_mul ‖u‖).mono' hprod_meas.integral_prod_right'.norm
    (Eventually.of_forall fun t ↦ ?_)
  have hbound : ∀ᵐ s : TimeCont ∂timeContMeasure, |u s * k t s| ≤ ‖u‖ * |k t s| := by
    filter_upwards [ae_norm_le_lp_top u] with s hs
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hs) (abs_nonneg _)
  have hk_abs_t := integrable_abs_kernelSection_of_isContIntegrableKernel hk t
  rw [Real.norm_eq_abs, abs_abs]
  calc |∫ s : TimeCont, u s * k t s ∂timeContMeasure|
      ≤ ∫ s : TimeCont, |u s * k t s| ∂timeContMeasure := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun s : TimeCont ↦ u s * k t s)
    _ ≤ ∫ s : TimeCont, ‖u‖ * |k t s| ∂timeContMeasure :=
        integral_mono_ae (hinner t).norm (hk_abs_t.const_mul ‖u‖) hbound
    _ = ‖u‖ * ∫ s : TimeCont, |k t s| ∂timeContMeasure := integral_const_mul _ _

/-! ### Representer Theorem for System Identification (Theorem 3) -/

private theorem strongConvexOn_tikhonov_zero {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (T : H →L[ℝ] K) (y : K) (lam : ℝ) :
    StrongConvexOn Set.univ (2 * lam) (T.tikhonovFunctional y 0 lam) := by
  rw [strongConvexOn_iff_convex]
  have hrew : (fun g : H ↦ T.tikhonovFunctional y 0 lam g - 2 * lam / 2 * ‖g‖ ^ 2) =
      fun g : H ↦ ‖T g - y‖ ^ 2 := by
    ext g; rw [ContinuousLinearMap.tikhonovFunctional_def, sub_zero]; ring
  rw [hrew]
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hlin : T (a • x + b • z) - y = a • (T x - y) + b • (T z - y) := by
    rw [map_add, map_smul, map_smul]
    calc a • T x + b • T z - y = a • T x + b • T z - (a + b) • y := by rw [hab, one_smul]
      _ = a • (T x - y) + b • (T z - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hlin, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hdiff : 0 ≤ a * b * ‖(T x - y) - (T z - y)‖ ^ 2 := by positivity
  rw [norm_sub_sq_real] at hdiff
  have ha1 : a * (1 - a) = a * b := by rw [show 1 - a = b by linarith]
  have hb1 : b * (1 - b) = a * b := by rw [show 1 - b = a by linarith, mul_comm]
  simp only [smul_eq_mul]
  nlinarith [sq_nonneg ‖T x - y‖, sq_nonneg ‖T z - y‖]

private theorem strongConvexOn_sum_sq_add_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {nD : ℕ} (L : Fin nD → (H →L[ℝ] ℝ)) (y : Fin nD → ℝ) (lam : ℝ) :
    StrongConvexOn Set.univ (2 * lam)
      (fun g : H ↦ (∑ i : Fin nD, (L i g - y i) ^ 2) + lam * ‖g‖ ^ 2) := by
  let eE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin nD ↦ ℝ)).symm.toContinuousLinearMap
  let T : H →L[ℝ] EuclideanSpace ℝ (Fin nD) := eE.comp (ContinuousLinearMap.pi L)
  have heq : (fun g : H ↦ (∑ i : Fin nD, (L i g - y i) ^ 2) + lam * ‖g‖ ^ 2) =
      T.tikhonovFunctional (eE y) 0 lam := by
    ext g
    rw [ContinuousLinearMap.tikhonovFunctional_def, sub_zero, EuclideanSpace.norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
  rw [heq]
  exact strongConvexOn_tikhonov_zero T (eE y) lam

private theorem hilbert_representer_bridge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {nD : ℕ} (L : Fin nD → (H →L[ℝ] ℝ))
    (y : Fin nD → ℝ) {lam : ℝ} (hlam : 0 < lam) (O : Matrix (Fin nD) (Fin nD) ℝ)
    (hO : ∀ i j : Fin nD,
      O i j = ⟪(InnerProductSpace.toDual ℝ H).symm (L i),
        (InnerProductSpace.toDual ℝ H).symm (L j)⟫_ℝ) :
    O.PosSemidef ∧
      (O + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ)).PosDef ∧
      ∃ gStar : H,
        gStar = ∑ i : Fin nD, ((O + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ))⁻¹ *ᵥ y) i •
          (InnerProductSpace.toDual ℝ H).symm (L i) ∧
        (∀ g : H, (∑ i : Fin nD, (L i gStar - y i) ^ 2) + lam * ‖gStar‖ ^ 2 ≤
          (∑ i : Fin nD, (L i g - y i) ^ 2) + lam * ‖g‖ ^ 2) ∧
        (∀ g : H, (∑ i : Fin nD, (L i g - y i) ^ 2) + lam * ‖g‖ ^ 2 ≤
          (∑ i : Fin nD, (L i gStar - y i) ^ 2) + lam * ‖gStar‖ ^ 2 → g = gStar) := by
  let φ : Fin nD → H := fun i ↦ (InnerProductSpace.toDual ℝ H).symm (L i)
  have hφ_rep : ∀ (i : Fin nD) (g : H), L i g = ⟪g, φ i⟫_ℝ := fun i g ↦ by
    rw [real_inner_comm]; exact (InnerProductSpace.toDual_symm_apply (x := g) (y := L i)).symm
  have hO_psd : O.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j; rw [Matrix.conjTranspose_apply, star_trivial, hO j i, hO i j, real_inner_comm]
    · have hquad : star v ⬝ᵥ (O *ᵥ v) = ‖∑ i : Fin nD, v i • φ i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
          inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hO i j, real_inner_comm]; ring
      rw [hquad]; exact sq_nonneg _
  have hM_posDef : (O + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ)).PosDef := by
    refine ⟨hO_psd.isHermitian.add ?_, fun x hx ↦ ?_⟩
    · ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, @eq_comm _ j i]
    · have h1 := hO_psd.2 x
      have hsum_split : (x.sum fun i xi ↦ x.sum fun j xj ↦
            star xi * (O + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ)) i j * xj) =
          (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * O i j * xj) +
            lam * ∑ i ∈ x.support, x i ^ 2 := by
        simp only [Finsupp.sum, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          star_trivial, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (fun hni ↦ (hni hi).elim)]
        simp; ring
      rw [hsum_split]
      obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
      have hsq_pos : 0 < ∑ i ∈ x.support, x i ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨i₀, hi₀, sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)⟩
      nlinarith
  have hM_det : IsUnit (O + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM_posDef.isUnit
  let cStar : Fin nD → ℝ := (O + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ))⁻¹ *ᵥ y
  have hcStar_eq : ∀ i : Fin nD, (∑ j : Fin nD, O i j * cStar j) + lam * cStar i = y i := by
    have hmul : (O + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ)) *ᵥ cStar = y := by
      dsimp [cStar]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mulVec]
    intro i
    simpa [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      add_mul, smul_eq_mul, Finset.sum_add_distrib] using congrFun hmul i
  let eE := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin nD ↦ ℝ)).symm.toContinuousLinearMap
  let T : H →L[ℝ] EuclideanSpace ℝ (Fin nD) := eE.comp (ContinuousLinearMap.pi L)
  let yE : EuclideanSpace ℝ (Fin nD) := eE y
  have hJ_eq : ∀ g : H, T.tikhonovFunctional yE 0 lam g =
      (∑ i : Fin nD, (L i g - y i) ^ 2) + lam * ‖g‖ ^ 2 := fun g ↦ by
    rw [ContinuousLinearMap.tikhonovFunctional_def, sub_zero, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]; rfl
  have hT_adj : ∀ z : EuclideanSpace ℝ (Fin nD), T.adjoint z = ∑ i : Fin nD, z i • φ i := fun z ↦ by
    refine ext_inner_left ℝ fun g ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, show T g i = L i g from rfl, hφ_rep i g]
    simp [RCLike.inner_apply]
  let gCand : H := ∑ j : Fin nD, cStar j • φ j
  have hnorm_eq : T.adjoint (T gCand) + lam • gCand = T.adjoint yE := by
    rw [hT_adj (T gCand), hT_adj yE]
    have hT_gCand : ∀ i : Fin nD, T gCand i = y i - lam * cStar i := fun i ↦ by
      change L i gCand = _
      rw [hφ_rep i gCand, sum_inner]
      have hsum_O : (∑ j : Fin nD, ⟪cStar j • φ j, φ i⟫_ℝ) = ∑ j : Fin nD, O i j * cStar j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [real_inner_smul_left, hO i j, real_inner_comm]; ring
      rw [hsum_O]; linarith [hcStar_eq i]
    calc (∑ i : Fin nD, T gCand i • φ i) + lam • (∑ i : Fin nD, cStar i • φ i)
        = (∑ i : Fin nD, (y i - lam * cStar i) • φ i) + ∑ i : Fin nD, (lam * cStar i) • φ i := by
          rw [Finset.smul_sum]; congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ by rw [hT_gCand i]
          · exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
      _ = ∑ i : Fin nD, ((y i - lam * cStar i) • φ i + (lam * cStar i) • φ i) :=
          Finset.sum_add_distrib.symm
      _ = ∑ i : Fin nD, yE i • φ i := Finset.sum_congr rfl fun i _ ↦ by
          rw [← add_smul, sub_add_cancel]; rfl
  have hgCand_eq : gCand = T.tikhonovMinimizer hlam yE 0 :=
    T.eq_tikhonovMinimizer_of_normal_eq hlam (by simpa only [smul_zero, add_zero] using hnorm_eq)
  refine ⟨hO_psd, hM_posDef, gCand, rfl, fun g ↦ ?_, fun g hg ↦ ?_⟩
  · rw [← hJ_eq gCand, ← hJ_eq g, hgCand_eq]
    exact T.tikhonovFunctional_tikhonovMinimizer_le hlam yE 0 g
  · by_contra hne
    have hlt := T.tikhonovFunctional_lt_of_ne_tikhonovMinimizer hlam yE 0 (hgCand_eq ▸ hne)
    rw [← hgCand_eq, hJ_eq gCand, hJ_eq g] at hlt
    exact not_lt_of_ge hg hlt

private theorem rkhs_coe_toDual_sum {T H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ] {nD : ℕ}
    (L : Fin nD → (H →L[ℝ] ℝ)) (w : Fin nD → ℝ) {gStar : H}
    (hgStar : gStar = ∑ i : Fin nD, w i • (InnerProductSpace.toDual ℝ H).symm (L i)) (s : T) :
    gStar s = ∑ i : Fin nD, w i * L i (RKHS.kerFun H s 1) := by
  have hrep : gStar s = ⟪gStar, RKHS.kerFun H s 1⟫_ℝ := by simp
  rw [hrep, hgStar, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply]

/-! #### Discrete-time Representer Theorem (`thm:kernel_based_IR_identification`) -/

/-- Promotion of `g ↦ discConvApply u τ g` to a continuous linear functional `H →L[ℝ] ℝ` when `k`
is stable and the evaluation functional is continuous on `H`. -/
noncomputable def discConvRKHSCLM {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H k) (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (τ : ℤ)
    (hcont : Continuous (fun g : H ↦ discConvApply u τ g)) :
    H →L[ℝ] ℝ where
  toFun g := discConvApply u τ g
  map_add' g₁ g₂ := by
    have hs₁ := summable_mul_shift_of_summable u τ (hk.summable_of_isRKHSWithKernel hH g₁)
    have hs₂ := summable_mul_shift_of_summable u τ (hk.summable_of_isRKHSWithKernel hH g₂)
    simp only [discConvApply_def, RKHS.coe_add, Pi.add_apply, add_mul, hs₁.tsum_add hs₂]
  map_smul' c g := by
    simp only [discConvApply_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      RingHom.id_apply, tsum_mul_left]
  cont := hcont

@[simp]
theorem discConvRKHSCLM_apply {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H k) (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (τ : ℤ)
    (hcont : Continuous (fun g : H ↦ discConvApply u τ g)) (g : H) :
    discConvRKHSCLM hk hH u τ hcont g = discConvApply u τ g := by rfl

private theorem discOutputKernelMatrix_eq_inner {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H k) {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ)
    (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ discConvApply u (t i) g)) (i j : Fin nD) :
    discOutputKernelMatrix k u t i j =
      ⟪(InnerProductSpace.toDual ℝ H).symm (discConvRKHSCLM hk hH u (t i) (hL i)),
        (InnerProductSpace.toDual ℝ H).symm (discConvRKHSCLM hk hH u (t j) (hL j))⟫_ℝ := by
  let L : Fin nD → (H →L[ℝ] ℝ) := fun m ↦ discConvRKHSCLM hk hH u (t m) (hL m)
  let φ : Fin nD → H := fun m ↦ (InnerProductSpace.toDual ℝ H).symm (L m)
  have hφ_apply : ∀ (m : Fin nD) (r : ℕ),
      φ m r = ∑' s : ℕ, k s r * u (t m - (s : ℤ)) := fun m r ↦ by
    have hrep : φ m r = ⟪φ m, RKHS.kerFun H r 1⟫_ℝ := by simp
    rw [hrep, InnerProductSpace.toDual_symm_apply]
    change discConvApply u (t m) (RKHS.kerFun H r 1) = _
    rw [discConvApply_def]
    exact tsum_congr fun s ↦ by
      rw [hH.kerFun_one_apply r s, (isDiscStableKernel_iff.mp hk).1.symm r s]
  have hinner_eq : ⟪φ i, φ j⟫_ℝ = L j (φ i) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (x := φ i) (y := L j)
  rw [hinner_eq]
  change discOutputKernelMatrix k u t i j = discConvApply u (t j) (φ i)
  rw [discOutputKernelMatrix_apply, discConvApply_def]
  exact tsum_congr fun r ↦ by rw [hφ_apply i r, ← tsum_mul_right]

/-- The discrete-time output kernel matrix $\mathrm{O}$ is positive semidefinite. -/
theorem discOutputKernelMatrix_posSemidef {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H k) {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ)
    (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ discConvApply u (t i) g)) :
    (discOutputKernelMatrix k u t).PosSemidef :=
  (hilbert_representer_bridge (fun i ↦ discConvRKHSCLM hk hH u (t i) (hL i)) 0 one_pos
    (discOutputKernelMatrix k u t) (discOutputKernelMatrix_eq_inner hk hH u t hL)).1

/-- For $\lambda > 0$, $\mathrm{O} + \lambda \mathbb{I}_{n_{\mathscr{D}}}$ is positive definite
in discrete time. -/
theorem discOutputKernelMatrix_add_smul_one_posDef {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H k) {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ)
    {lam : ℝ} (hlam : 0 < lam)
    (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ discConvApply u (t i) g)) :
    (discOutputKernelMatrix k u t + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ)).PosDef :=
  (hilbert_representer_bridge (fun i ↦ discConvRKHSCLM hk hH u (t i) (hL i)) 0 hlam
    (discOutputKernelMatrix k u t) (discOutputKernelMatrix_eq_inner hk hH u t hL)).2.1

/-- For any regularization weight $\lambda$, the discrete-time objective $\mathcal{J}$ is
$(2\lambda)$-strongly convex on `H`. -/
theorem strongConvexOn_discIdentObjective {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H k) {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ)
    (y : Fin nD → ℝ) (lam : ℝ)
    (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ discConvApply u (t i) g)) :
    StrongConvexOn Set.univ (2 * lam) (discIdentObjective u t y lam : H → ℝ) := by
  have heq : (discIdentObjective u t y lam : H → ℝ) =
      fun g : H ↦ (∑ i : Fin nD, (discConvRKHSCLM hk hH u (t i) (hL i) g - y i) ^ 2) +
        lam * ‖g‖ ^ 2 := by
    ext g; simp only [discIdentObjective_apply, discConvRKHSCLM_apply]
  rw [heq]
  exact strongConvexOn_sum_sq_add_smul _ y lam

/-- For $\lambda > 0$, the discrete-time objective $\mathcal{J}$ is strictly convex on `H`. -/
theorem strictConvexOn_discIdentObjective {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H k) {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ)
    (y : Fin nD → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ discConvApply u (t i) g)) :
    StrictConvexOn ℝ Set.univ (discIdentObjective u t y lam : H → ℝ) :=
  (strongConvexOn_discIdentObjective hk hH u t y lam hL).strictConvexOn (by linarith)

/-- **Discrete-Time Representer Theorem for System Identification
(`thm:kernel_based_IR_identification`)**:
for a discrete-time stable kernel $\mathbb{k}$, continuous convolution operators
$\mathrm{L}_{t_i}^u$ on $\mathscr{H}_{\mathbb{k}}$, and regularization weight $\lambda > 0$,
there exists a unique global minimizer $g^\star \in \mathscr{H}_{\mathbb{k}}$ of
`discIdentObjective`, given pointwise by
$g^\star_s = \sum_{i=1}^{n_{\mathscr{D}}} c_i^\star \mathrm{L}_{t_i}^u(\mathbb{k}_s)$ with
$c^\star = (\mathrm{O} + \lambda \mathbb{I}_{n_{\mathscr{D}}})^{-1} y$. -/
theorem discRepresenter_thm {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H k) {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ)
    (y : Fin nD → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ discConvApply u (t i) g)) :
    ∃ gStar : H,
      ⇑gStar = discRepresenterFun k u t y lam ∧
      (∀ g : H, discIdentObjective u t y lam gStar ≤ discIdentObjective u t y lam g) ∧
      (∀ g : H,
        discIdentObjective u t y lam g ≤ discIdentObjective u t y lam gStar → g = gStar) := by
  let L : Fin nD → (H →L[ℝ] ℝ) := fun i ↦ discConvRKHSCLM hk hH u (t i) (hL i)
  obtain ⟨_, _, gStar, hgStar_sum, hmin, huniq⟩ := hilbert_representer_bridge L y hlam
    (discOutputKernelMatrix k u t) (discOutputKernelMatrix_eq_inner hk hH u t hL)
  have hgStar_coe : ⇑gStar = discRepresenterFun k u t y lam := by
    ext s
    rw [discRepresenterFun_apply, rkhs_coe_toDual_sum L _ hgStar_sum s]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← discRepresenterWeights_def]
    congr 1
    change discConvApply u (t i) (RKHS.kerFun H s 1) = discConvApply u (t i) (kernelSection k s)
    rw [hH.kerFun_one_coe s]
  have hg_obj : ∀ g : H, discIdentObjective u t y lam g =
      (∑ i : Fin nD, (L i g - y i) ^ 2) + lam * ‖g‖ ^ 2 := fun g ↦ by
    simp only [L, discIdentObjective_apply, discConvRKHSCLM_apply]
  refine ⟨gStar, hgStar_coe, fun g ↦ ?_, fun g hg ↦ ?_⟩
  · simpa only [hg_obj] using hmin g
  · exact huniq g (by simpa only [hg_obj] using hg)

/-- `∃!` minimizer formulation of the discrete-time representer theorem. -/
theorem existsUnique_min_discIdentObjective {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H k) {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ)
    (y : Fin nD → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ discConvApply u (t i) g)) :
    ∃! gStar : H,
      ∀ g : H, discIdentObjective u t y lam gStar ≤ discIdentObjective u t y lam g := by
  obtain ⟨gStar, _, hmin, huniq⟩ := discRepresenter_thm hk hH u t y hlam hL
  exact ⟨gStar, hmin, fun g hg ↦ huniq g (hg gStar)⟩

/-- Specialization of the discrete-time representer theorem to `DiscMercerRKHS hk.1`. -/
theorem discRepresenter_thm_discMercerRKHS {k : ℕ → ℕ → ℝ} (hk : IsDiscStableKernel k)
    {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) (y : Fin nD → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    let hkM := (isDiscStableKernel_iff.mp hk).1
    let : RKHS ℝ (DiscMercerRKHS hkM) ℕ ℝ := hkM.matrixPosSemidef.rkhs
    (∀ i : Fin nD, Continuous (fun g : DiscMercerRKHS hkM ↦ discConvApply u (t i) g)) →
      ∃ gStar : DiscMercerRKHS hkM,
        ⇑gStar = discRepresenterFun k u t y lam ∧
        (∀ g : DiscMercerRKHS hkM,
          discIdentObjective u t y lam gStar ≤ discIdentObjective u t y lam g) ∧
        (∀ g : DiscMercerRKHS hkM,
          discIdentObjective u t y lam g ≤ discIdentObjective u t y lam gStar → g = gStar) := by
  intro hkM _ hL
  exact discRepresenter_thm hk (isRKHSWithKernel_mercerRKHS hkM.matrixPosSemidef) u t y hlam hL

/-! #### Continuous-time Representer Theorem (`thm:kernel_based_IR_identification`) -/

/-- Promotion of `g ↦ contConvApply u τ g` to a continuous linear functional `H →L[ℝ] ℝ` when `k`
is stable and the evaluation functional is continuous on `H`. -/
noncomputable def contConvRKHSCLM {k : TimeCont → TimeCont → ℝ} (hk : IsContStableKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) (u : Lp ℝ ⊤ (volume : Measure ℝ))
    (τ : ℝ) (hcont : Continuous (fun g : H ↦ contConvApply u τ g)) :
    H →L[ℝ] ℝ where
  toFun g := contConvApply u τ g
  map_add' g₁ g₂ := by
    have h1 := integrable_mul_shift_of_integrable u τ (hk.integrable_of_isRKHSWithKernel hH g₁)
    have h2 := integrable_mul_shift_of_integrable u τ (hk.integrable_of_isRKHSWithKernel hH g₂)
    simp only [contConvApply_def, RKHS.coe_add, Pi.add_apply, add_mul, integral_add h1 h2]
  map_smul' c g := by
    simp only [contConvApply_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      RingHom.id_apply, integral_const_mul]
  cont := hcont

@[simp]
theorem contConvRKHSCLM_apply {k : TimeCont → TimeCont → ℝ} (hk : IsContStableKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) (u : Lp ℝ ⊤ (volume : Measure ℝ))
    (τ : ℝ) (hcont : Continuous (fun g : H ↦ contConvApply u τ g)) (g : H) :
    contConvRKHSCLM hk hH u τ hcont g = contConvApply u τ g := by rfl

private theorem contOutputKernelMatrix_eq_inner {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ)
    (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ contConvApply u (t i) g)) (i j : Fin nD) :
    contOutputKernelMatrix k u t i j =
      ⟪(InnerProductSpace.toDual ℝ H).symm (contConvRKHSCLM hk hH u (t i) (hL i)),
        (InnerProductSpace.toDual ℝ H).symm (contConvRKHSCLM hk hH u (t j) (hL j))⟫_ℝ := by
  let L : Fin nD → (H →L[ℝ] ℝ) := fun m ↦ contConvRKHSCLM hk hH u (t m) (hL m)
  let φ : Fin nD → H := fun m ↦ (InnerProductSpace.toDual ℝ H).symm (L m)
  have hφ_apply : ∀ (m : Fin nD) (r : TimeCont),
      φ m r = ∫ s : TimeCont, k s r * u (t m - s.1) ∂timeContMeasure := fun m r ↦ by
    have hrep : φ m r = ⟪φ m, RKHS.kerFun H r 1⟫_ℝ := by simp
    rw [hrep, InnerProductSpace.toDual_symm_apply]
    change contConvApply u (t m) (RKHS.kerFun H r 1) = _
    rw [contConvApply_def]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      dsimp only; rw [hH.kerFun_one_apply r s, (isContStableKernel_iff.mp hk).1.symm r s])
  have hinner_eq : ⟪φ i, φ j⟫_ℝ = L j (φ i) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (x := φ i) (y := L j)
  rw [hinner_eq]
  change contOutputKernelMatrix k u t i j = contConvApply u (t j) (φ i)
  rw [contOutputKernelMatrix_apply, contConvApply_def]
  exact integral_congr_ae (Eventually.of_forall fun r ↦ by
    dsimp only; rw [hφ_apply i r, ← integral_mul_const])

/-- The continuous-time output kernel matrix $\mathrm{O}$ is positive semidefinite. -/
theorem contOutputKernelMatrix_posSemidef {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ)
    (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ contConvApply u (t i) g)) :
    (contOutputKernelMatrix k u t).PosSemidef :=
  (hilbert_representer_bridge (fun i ↦ contConvRKHSCLM hk hH u (t i) (hL i)) 0 one_pos
    (contOutputKernelMatrix k u t) (contOutputKernelMatrix_eq_inner hk hH u t hL)).1

/-- For $\lambda > 0$, $\mathrm{O} + \lambda \mathbb{I}_{n_{\mathscr{D}}}$ is positive definite
in continuous time. -/
theorem contOutputKernelMatrix_add_smul_one_posDef {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ contConvApply u (t i) g)) :
    (contOutputKernelMatrix k u t + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ)).PosDef :=
  (hilbert_representer_bridge (fun i ↦ contConvRKHSCLM hk hH u (t i) (hL i)) 0 hlam
    (contOutputKernelMatrix k u t) (contOutputKernelMatrix_eq_inner hk hH u t hL)).2.1

/-- For any regularization weight $\lambda$, the continuous-time objective $\mathcal{J}$ is
$(2\lambda)$-strongly convex on `H`. -/
theorem strongConvexOn_contIdentObjective {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (y : Fin nD → ℝ) (lam : ℝ)
    (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ contConvApply u (t i) g)) :
    StrongConvexOn Set.univ (2 * lam) (contIdentObjective u t y lam : H → ℝ) := by
  have heq : (contIdentObjective u t y lam : H → ℝ) =
      fun g : H ↦ (∑ i : Fin nD, (contConvRKHSCLM hk hH u (t i) (hL i) g - y i) ^ 2) +
        lam * ‖g‖ ^ 2 := by
    ext g; simp only [contIdentObjective_apply, contConvRKHSCLM_apply]
  rw [heq]
  exact strongConvexOn_sum_sq_add_smul _ y lam

/-- For $\lambda > 0$, the continuous-time objective $\mathcal{J}$ is strictly convex on `H`. -/
theorem strictConvexOn_contIdentObjective {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (y : Fin nD → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ contConvApply u (t i) g)) :
    StrictConvexOn ℝ Set.univ (contIdentObjective u t y lam : H → ℝ) :=
  (strongConvexOn_contIdentObjective hk hH u t y lam hL).strictConvexOn (by linarith)

/-- **Continuous-Time Representer Theorem for System Identification
(`thm:kernel_based_IR_identification`)**:
for a continuous-time stable kernel $\mathbb{k}$, continuous convolution operators
$\mathrm{L}_{t_i}^u$ on $\mathscr{H}_{\mathbb{k}}$, and regularization weight $\lambda > 0$,
there exists a unique global minimizer $g^\star \in \mathscr{H}_{\mathbb{k}}$ of
`contIdentObjective`, given pointwise by
$g^\star_s = \sum_{i=1}^{n_{\mathscr{D}}} c_i^\star \mathrm{L}_{t_i}^u(\mathbb{k}_s)$ with
$c^\star = (\mathrm{O} + \lambda \mathbb{I}_{n_{\mathscr{D}}})^{-1} y$. -/
theorem contRepresenter_thm {k : TimeCont → TimeCont → ℝ} (hk : IsContStableKernel k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (y : Fin nD → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ contConvApply u (t i) g)) :
    ∃ gStar : H,
      ⇑gStar = contRepresenterFun k u t y lam ∧
      (∀ g : H, contIdentObjective u t y lam gStar ≤ contIdentObjective u t y lam g) ∧
      (∀ g : H,
        contIdentObjective u t y lam g ≤ contIdentObjective u t y lam gStar → g = gStar) := by
  let L : Fin nD → (H →L[ℝ] ℝ) := fun i ↦ contConvRKHSCLM hk hH u (t i) (hL i)
  obtain ⟨_, _, gStar, hgStar_sum, hmin, huniq⟩ := hilbert_representer_bridge L y hlam
    (contOutputKernelMatrix k u t) (contOutputKernelMatrix_eq_inner hk hH u t hL)
  have hgStar_coe : ⇑gStar = contRepresenterFun k u t y lam := by
    ext s
    rw [contRepresenterFun_apply, rkhs_coe_toDual_sum L _ hgStar_sum s]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← contRepresenterWeights_def]
    congr 1
    change contConvApply u (t i) (RKHS.kerFun H s 1) = contConvApply u (t i) (kernelSection k s)
    rw [hH.kerFun_one_coe s]
  have hg_obj : ∀ g : H, contIdentObjective u t y lam g =
      (∑ i : Fin nD, (L i g - y i) ^ 2) + lam * ‖g‖ ^ 2 := fun g ↦ by
    simp only [L, contIdentObjective_apply, contConvRKHSCLM_apply]
  refine ⟨gStar, hgStar_coe, fun g ↦ ?_, fun g hg ↦ ?_⟩
  · simpa only [hg_obj] using hmin g
  · exact huniq g (by simpa only [hg_obj] using hg)

/-- `∃!` minimizer formulation of the continuous-time representer theorem. -/
theorem existsUnique_min_contIdentObjective {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H k) {nD : ℕ}
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (y : Fin nD → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hL : ∀ i : Fin nD, Continuous (fun g : H ↦ contConvApply u (t i) g)) :
    ∃! gStar : H,
      ∀ g : H, contIdentObjective u t y lam gStar ≤ contIdentObjective u t y lam g := by
  obtain ⟨gStar, _, hmin, huniq⟩ := contRepresenter_thm hk hH u t y hlam hL
  exact ⟨gStar, hmin, fun g hg ↦ huniq g (hg gStar)⟩

/-- Specialization of the continuous-time representer theorem to `ContMercerRKHS hk.1`. -/
theorem contRepresenter_thm_contMercerRKHS {k : TimeCont → TimeCont → ℝ}
    (hk : IsContStableKernel k) {nD : ℕ} (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ)
    (y : Fin nD → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let hkM := (isContStableKernel_iff.mp hk).1
    let : RKHS ℝ (ContMercerRKHS hkM) TimeCont ℝ := hkM.matrixPosSemidef.rkhs
    (∀ i : Fin nD, Continuous (fun g : ContMercerRKHS hkM ↦ contConvApply u (t i) g)) →
      ∃ gStar : ContMercerRKHS hkM,
        ⇑gStar = contRepresenterFun k u t y lam ∧
        (∀ g : ContMercerRKHS hkM,
          contIdentObjective u t y lam gStar ≤ contIdentObjective u t y lam g) ∧
        (∀ g : ContMercerRKHS hkM,
          contIdentObjective u t y lam g ≤ contIdentObjective u t y lam gStar → g = gStar) := by
  intro hkM _ hL
  exact contRepresenter_thm hk (isRKHSWithKernel_mercerRKHS hkM.matrixPosSemidef) u t y hlam hL

end Papers.arxiv_2204_08092
