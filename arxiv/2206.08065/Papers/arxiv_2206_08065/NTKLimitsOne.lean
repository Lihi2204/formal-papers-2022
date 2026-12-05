module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v1), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateStableCLT
public import Papers.arxiv_2206_08065.NTKSpectral
import PaperLib.Probability.CentralLimitTheorem.MultivariateStableAttraction
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Stable.Asymptotics

/-!
# First-Layer NTK Stable Limit (`grad_asy_1`) and Shared Polar-Tail Helpers

This module proves Lemma `grad_asy_1` (`FFP_ntk.tex`, lines 693–754, `\eqref{spectral_1}` with
Erratum #1a corrected leading constant `C_α / C_{α/2}`) and establishes shared scalar-tail,
spherical-frontier continuity, and weak-limit positive semi-definiteness lemmas reused across
`NTKLimits.lean`.

## Main declarations

* `Papers.arxiv_2206_08065.tendsto_rpow_mul_stableMeasure_abs_gt_sqrt_const`,
  `Papers.arxiv_2206_08065.tendsto_rpow_mul_stableMeasure_pos_sqrt_const`,
  `Papers.arxiv_2206_08065.tendsto_rpow_mul_stableMeasure_neg_sqrt_const`,
  `Papers.arxiv_2206_08065.tendsto_stableMeasure_abs_gt_sqrt_zero`,
  `Papers.arxiv_2206_08065.tendsto_stableMeasure_abs_le_sqrt_one`:
  square-root threshold tail asymptotics for the symmetric `α`-stable coordinate law.
* `Papers.arxiv_2206_08065.exists_isOpen_sphere_iff_mem`: constant-membership open
  neighborhood around points outside the relative spherical frontier.
* `Papers.arxiv_2206_08065.ae_posSemidef_of_tendstoInDistribution`: weak limits of symmetric
  positive semi-definite random matrices are almost surely positive semi-definite.
* `Papers.arxiv_2206_08065.hasMultivariateStableTail_ntkOne`,
  `Papers.arxiv_2206_08065.grad_asy_1`,
  `Papers.arxiv_2206_08065.ae_posSemidef_multivariateStableMeasure_one`: Lemma `grad_asy_1`
  and almost-sure positive semi-definiteness of the limiting law.

## Source correspondence

* Section 3.1 (`\eqref{spectral_1}`) and Appendix B.2 (`\label{grad_asy_1}`, lines 693–754):
  `hasMultivariateStableTail_ntkOne`, `grad_asy_1`, `ae_posSemidef_multivariateStableMeasure_one`.

## Formalization Notes

* Equation `\eqref{spectral_1}` (`grad_asy_1`) prints `C_{α/2}` instead of `C_α / C_{α/2}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
open scoped RealInnerProductSpace Topology Papers.arxiv_2206_08065

/-! ### Shared Scalar Tail, Relative Frontier, and Weak-Limit PSD Helpers -/

private lemma tendsto_sqrt_mul_const_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ Real.sqrt (r * c)) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨(max M 0) ^ 2 / c, fun r hr ↦
    (le_max_left M 0).trans (Real.le_sqrt_of_sq_le <| by
      have := mul_le_mul_of_nonneg_right hr hc.le
      rwa [div_mul_cancel₀ _ hc.ne'] at this)⟩

/-- Two-sided `r^(α/2)`-scaled tail limit of `stableMeasure α 0 1 0` at threshold `√(r * c)`. -/
theorem tendsto_rpow_mul_stableMeasure_abs_gt_sqrt_const {α c : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hc : 0 < c) :
    Tendsto
      (fun r : ℝ ↦
        r ^ (α / 2) *
          (TauCeti.Probability.stableMeasure α 0 1 0).real {y : ℝ | Real.sqrt (r * c) < |y|})
      atTop (𝓝 (twoSidedStableTailConst α * c ^ (-(α / 2)))) := by
  have hlim := ((tendsto_rpow_mul_stableMeasure_abs_gt hα).comp
    (tendsto_sqrt_mul_const_atTop hc)).const_mul (c ^ (-(α / 2)))
  rw [mul_comm (c ^ (-(α / 2)))] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  dsimp only [Function.comp_apply]
  have hsq_eq : (Real.sqrt (r * c)) ^ α = r ^ (α / 2) * c ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hr hc).le, Real.mul_rpow hr.le hc.le]
    ring_nf
  rw [hsq_eq]
  calc
    c ^ (-(α / 2)) * (r ^ (α / 2) * c ^ (α / 2) *
        (TauCeti.Probability.stableMeasure α 0 1 0).real {y : ℝ | Real.sqrt (r * c) < |y|})
        = r ^ (α / 2) * ((c ^ (-(α / 2)) * c ^ (α / 2)) *
          (TauCeti.Probability.stableMeasure α 0 1 0).real
            {y : ℝ | Real.sqrt (r * c) < |y|}) := by
          ring
    _ = r ^ (α / 2) *
          (TauCeti.Probability.stableMeasure α 0 1 0).real {y : ℝ | Real.sqrt (r * c) < |y|} := by
          rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Upper `r^(α/2)`-scaled tail limit of `stableMeasure α 0 1 0` at threshold `√(r * c)`. -/
theorem tendsto_rpow_mul_stableMeasure_pos_sqrt_const {α c : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hc : 0 < c) :
    Tendsto
      (fun r : ℝ ↦
        r ^ (α / 2) *
          (TauCeti.Probability.stableMeasure α 0 1 0).real {y : ℝ | Real.sqrt (r * c) < y})
      atTop (𝓝 ((twoSidedStableTailConst α / 2) * c ^ (-(α / 2)))) := by
  have hbase := TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Ioi (β := 0) (s := 1)
    (m := 0) hα (by norm_num)
  simp only [NNReal.coe_one, Real.one_rpow, mul_one, add_zero] at hbase
  rw [show TauCeti.Probability.stableTailConstant α = twoSidedStableTailConst α / 2 by
    rw [twoSidedStableTailConst_def]; ring] at hbase
  have hlim := (hbase.comp (tendsto_sqrt_mul_const_atTop hc)).const_mul (c ^ (-(α / 2)))
  rw [mul_comm (c ^ (-(α / 2)))] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  dsimp only [Function.comp_apply, Set.Ioi_def]
  have hsq_eq : (Real.sqrt (r * c)) ^ α = r ^ (α / 2) * c ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hr hc).le, Real.mul_rpow hr.le hc.le]
    ring_nf
  rw [hsq_eq]
  calc
    c ^ (-(α / 2)) * (r ^ (α / 2) * c ^ (α / 2) *
        (TauCeti.Probability.stableMeasure α 0 1 0).real {y : ℝ | Real.sqrt (r * c) < y})
        = r ^ (α / 2) * ((c ^ (-(α / 2)) * c ^ (α / 2)) *
          (TauCeti.Probability.stableMeasure α 0 1 0).real
            {y : ℝ | Real.sqrt (r * c) < y}) := by
          ring
    _ = r ^ (α / 2) *
          (TauCeti.Probability.stableMeasure α 0 1 0).real {y : ℝ | Real.sqrt (r * c) < y} := by
          rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Lower `r^(α/2)`-scaled tail limit of `stableMeasure α 0 1 0` at threshold `-√(r * c)`. -/
theorem tendsto_rpow_mul_stableMeasure_neg_sqrt_const {α c : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hc : 0 < c) :
    Tendsto
      (fun r : ℝ ↦
        r ^ (α / 2) *
          (TauCeti.Probability.stableMeasure α 0 1 0).real {y : ℝ | Real.sqrt (r * c) < -y})
      atTop (𝓝 ((twoSidedStableTailConst α / 2) * c ^ (-(α / 2)))) := by
  have hbase := TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Iio_neg (β := 0) (s := 1)
    (m := 0) hα (by norm_num)
  simp only [NNReal.coe_one, Real.one_rpow, mul_one, sub_zero] at hbase
  rw [show TauCeti.Probability.stableTailConstant α = twoSidedStableTailConst α / 2 by
    rw [twoSidedStableTailConst_def]; ring] at hbase
  have hlim := (hbase.comp (tendsto_sqrt_mul_const_atTop hc)).const_mul (c ^ (-(α / 2)))
  rw [mul_comm (c ^ (-(α / 2)))] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  dsimp only [Function.comp_apply]
  have hset : Set.Iio (-Real.sqrt (r * c)) = {y : ℝ | Real.sqrt (r * c) < -y} := by
    ext y
    simp [lt_neg]
  rw [hset]
  have hsq_eq : (Real.sqrt (r * c)) ^ α = r ^ (α / 2) * c ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hr hc).le, Real.mul_rpow hr.le hc.le]
    ring_nf
  rw [hsq_eq]
  calc
    c ^ (-(α / 2)) * (r ^ (α / 2) * c ^ (α / 2) *
        (TauCeti.Probability.stableMeasure α 0 1 0).real {y : ℝ | Real.sqrt (r * c) < -y})
        = r ^ (α / 2) * ((c ^ (-(α / 2)) * c ^ (α / 2)) *
          (TauCeti.Probability.stableMeasure α 0 1 0).real
            {y : ℝ | Real.sqrt (r * c) < -y}) := by
          ring
    _ = r ^ (α / 2) *
          (TauCeti.Probability.stableMeasure α 0 1 0).real {y : ℝ | Real.sqrt (r * c) < -y} := by
          rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]

/-- The unscaled symmetric tail `stableMeasure α 0 1 0 {|y| > √(r * c)}` vanishes as `r → ∞`. -/
theorem tendsto_stableMeasure_abs_gt_sqrt_zero {α c : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hc : 0 < c) :
    Tendsto
      (fun r : ℝ ↦
        (TauCeti.Probability.stableMeasure α 0 1 0).real {y : ℝ | Real.sqrt (r * c) < |y|})
      atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_stableMeasure_abs_gt_sqrt_const hα hc
  have h2 : Tendsto (fun r : ℝ ↦ r ^ (-(α / 2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (half_pos hα.1)
  have hmul := h2.mul h1
  rw [zero_mul] at hmul
  refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]

/-- The central mass `stableMeasure α 0 1 0 {|y| ≤ √(r * c)}` tends to `1` as `r → ∞`. -/
theorem tendsto_stableMeasure_abs_le_sqrt_one {α c : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hc : 0 < c) :
    Tendsto
      (fun r : ℝ ↦
        (TauCeti.Probability.stableMeasure α 0 1 0).real {y : ℝ | |y| ≤ Real.sqrt (r * c)})
      atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α 0 1 0) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_stableMeasure_abs_gt_sqrt_zero hα hc)
  rw [sub_zero] at h
  refine h.congr fun r ↦ ?_
  have hcompl : {y : ℝ | |y| ≤ Real.sqrt (r * c)} = {y : ℝ | Real.sqrt (r * c) < |y|}ᶜ := by
    ext y
    simp [not_lt]
  rw [hcompl, measureReal_compl (isOpen_lt continuous_const continuous_abs).measurableSet,
    probReal_univ]

/-- Any unit vector outside the relative spherical frontier of `B` has an open ambient neighborhood
on which membership in `B ∩ sphere 0 1` is constant. -/
theorem exists_isOpen_sphere_iff_mem {E : Type*} [NormedAddCommGroup E]
    (B : Set E) {s : E} (hs : ‖s‖ = 1)
    (hnot : s ∉ Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) :
    ∃ U : Set E, IsOpen U ∧ s ∈ U ∧ ∀ y : E, ‖y‖ = 1 → y ∈ U → (y ∈ B ↔ s ∈ B) := by
  let ι : Metric.sphere (0 : E) 1 → E := Subtype.val
  let s₀ : Metric.sphere (0 : E) 1 := ⟨s, by simp [hs]⟩
  have hs₀_not : s₀ ∉ frontier (ι ⁻¹' B) := fun hmem ↦ hnot ⟨s₀, hmem, rfl⟩
  by_cases hsB : s ∈ B
  · have hs₀_int : s₀ ∈ interior (ι ⁻¹' B) := by
      by_contra hnot_int
      exact hs₀_not ⟨subset_closure (by simpa [s₀, ι] using hsB), hnot_int⟩
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := ι ⁻¹' B))
    refine ⟨U, hU_open, ?_, fun y hy hyU ↦ ?_⟩
    · have : s₀ ∈ ι ⁻¹' U := hU_eq.symm ▸ hs₀_int
      simpa [s₀, ι] using this
    · have hy₀ : (⟨y, by simp [hy]⟩ : Metric.sphere (0 : E) 1) ∈ ι ⁻¹' B :=
        interior_subset (hU_eq ▸ (by simpa [ι] using hyU))
      exact iff_of_true (by simpa [ι] using hy₀) hsB
  · have hs₀_not_front : s₀ ∉ frontier (ι ⁻¹' B)ᶜ := by
      rwa [frontier_compl]
    have hs₀_int : s₀ ∈ interior ((ι ⁻¹' B)ᶜ) := by
      by_contra hnot_int
      exact hs₀_not_front ⟨subset_closure (by simpa [s₀, ι] using hsB), hnot_int⟩
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := (ι ⁻¹' B)ᶜ))
    refine ⟨U, hU_open, ?_, fun y hy hyU ↦ ?_⟩
    · have : s₀ ∈ ι ⁻¹' U := hU_eq.symm ▸ hs₀_int
      simpa [s₀, ι] using this
    · have hy₀ : (⟨y, by simp [hy]⟩ : Metric.sphere (0 : E) 1) ∈ (ι ⁻¹' B)ᶜ :=
        interior_subset (hU_eq ▸ (by simpa [ι] using hyU))
      exact iff_of_false (by simpa [ι] using hy₀) hsB

/-- Any weak limit of positive semi-definite random `k × k` real matrices is almost surely
positive semi-definite. -/
theorem ae_posSemidef_of_tendstoInDistribution {k : ℕ}
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Y : ∀ m, Ω m → Matrix (Fin k) (Fin k) ℝ}
    (hY_psd : ∀ m ω, (Y m ω).PosSemidef)
    {ν : Measure (Matrix (Fin k) (Fin k) ℝ)} [IsProbabilityMeasure ν]
    (htend : TendstoInDistribution Y atTop id P ν) :
    ∀ᵐ M ∂ν, M.PosSemidef := by
  let _ : HasOuterApproxClosed (Matrix (Fin k) (Fin k) ℝ) :=
    (inferInstance : HasOuterApproxClosed (Fin k → Fin k → ℝ))
  let μseq : ℕ → ProbabilityMeasure (Matrix (Fin k) (Fin k) ℝ) := fun m ↦
    ⟨(P m).map (Y m),
      (Measure.isProbabilityMeasure_map_iff (htend.forall_aemeasurable m)).mpr inferInstance⟩
  let μ₀ : ProbabilityMeasure (Matrix (Fin k) (Fin k) ℝ) := ⟨ν, inferInstance⟩
  have hlim : Tendsto μseq atTop (𝓝 μ₀) := by
    simpa [μseq, μ₀, Measure.map_id] using htend.tendsto
  have hcont_entry (j j' : Fin k) :
      Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M j j') :=
    LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ by
      simpa only [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, Matrix.sub_apply] using
        Matrix.norm_apply_le_frobenius_norm (A - B) j j')
  have hct :
      Continuous (Matrix.transpose : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ by
      simp [dist_eq_norm, ← Matrix.transpose_sub]).continuous
  have hsymm_closed : IsClosed {M : Matrix (Fin k) (Fin k) ℝ | Mᵀ = M} :=
    isClosed_eq hct continuous_id
  have hsymm_ae : ∀ᵐ M ∂ν, Mᵀ = M := by
    have hones : ∀ m : ℕ, (μseq m : Measure (Matrix (Fin k) (Fin k) ℝ))
        {M : Matrix (Fin k) (Fin k) ℝ | Mᵀ = M} = 1 := fun m ↦ by
      change ((P m).map (Y m)) {M : Matrix (Fin k) (Fin k) ℝ | Mᵀ = M} = 1
      rw [Measure.map_apply_of_aemeasurable (htend.forall_aemeasurable m)
        hsymm_closed.measurableSet]
      have huniv : Y m ⁻¹' {M : Matrix (Fin k) (Fin k) ℝ | Mᵀ = M} = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ((hY_psd m ω).isHermitian : (Y m ω)ᴴ = Y m ω)
      rw [huniv, measure_univ]
    have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hsymm_closed
    have hone_le : 1 ≤ ν {M : Matrix (Fin k) (Fin k) ℝ | Mᵀ = M} := by
      simpa [μ₀, limsup_const, hones] using hls
    have hprob : ν {M : Matrix (Fin k) (Fin k) ℝ | Mᵀ = M} = 1 :=
      le_antisymm prob_le_one hone_le
    rw [ae_iff]
    exact (measure_compl hsymm_closed.measurableSet (measure_ne_top ν _)).trans (by simp [hprob])
  have hrat_ae : ∀ q : Fin k → ℚ, ∀ᵐ M ∂ν,
      0 ≤ (fun j ↦ (q j : ℝ)) ⬝ᵥ (M *ᵥ (fun j ↦ (q j : ℝ))) := by
    intro q
    let vq : Fin k → ℝ := fun j ↦ (q j : ℝ)
    let Sq : Set (Matrix (Fin k) (Fin k) ℝ) := {M | 0 ≤ vq ⬝ᵥ (M *ᵥ vq)}
    have hSq_closed : IsClosed Sq := by
      have hcont_quad : Continuous (fun M : Matrix (Fin k) (Fin k) ℝ ↦ vq ⬝ᵥ (M *ᵥ vq)) := by
        simp_rw [dotProduct, Matrix.mulVec]
        exact continuous_finsetSum Finset.univ fun i _ ↦
          continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
            (hcont_entry i j).mul continuous_const)
      exact isClosed_le continuous_const hcont_quad
    have hones : ∀ m : ℕ, (μseq m : Measure (Matrix (Fin k) (Fin k) ℝ)) Sq = 1 := fun m ↦ by
      change ((P m).map (Y m)) Sq = 1
      rw [Measure.map_apply_of_aemeasurable (htend.forall_aemeasurable m) hSq_closed.measurableSet]
      have huniv : Y m ⁻¹' Sq = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Sq, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        simpa only [star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hY_psd m ω)).2 vq
      rw [huniv, measure_univ]
    have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hSq_closed
    have hone_le : 1 ≤ ν Sq := by
      simpa [μ₀, limsup_const, hones] using hls
    have hprob : ν Sq = 1 := le_antisymm prob_le_one hone_le
    rw [ae_iff]
    exact (measure_compl hSq_closed.measurableSet (measure_ne_top ν _)).trans (by simp [hprob])
  rw [← ae_all_iff] at hrat_ae
  filter_upwards [hsymm_ae, hrat_ae] with M hM_symm hM_rat
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM_symm, fun v ↦ ?_⟩
  simp only [star_trivial]
  have hdense : DenseRange (fun q : Fin k → ℚ ↦ fun j ↦ (q j : ℝ)) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  have hcont_v : Continuous (fun w : Fin k → ℝ ↦ w ⬝ᵥ (M *ᵥ w)) := by
    simp_rw [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).mul (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_apply j))
  by_contra hneg
  push Not at hneg
  have hopen : IsOpen {w : Fin k → ℝ | w ⬝ᵥ (M *ᵥ w) < 0} :=
    isOpen_lt hcont_v continuous_const
  obtain ⟨q, hq_neg⟩ := hdense.exists_mem_open hopen ⟨v, hneg⟩
  exact absurd (hM_rat q) (not_le_of_gt hq_neg)

/-! ### Lemma `grad_asy_1` -/

/-- Polar `(α / 2)`-stable tail property for the single-neuron first-layer NTK matrix
`ntkOneTerm X p.1 p.2` under `(canonicalFirstLayerLaw α d).prod (stableMeasure α 0 1 0)`. -/
theorem hasMultivariateStableTail_ntkOne {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    let Q := (canonicalFirstLayerLaw α d).prod (TauCeti.Probability.stableMeasure α 0 1 0)
    HasMultivariateStableTail (Q.map (fun p ↦ ntkOneTerm X p.1 p.2)) (α / 2)
      (ntkSpectralMeasureOne α X) := by
  intro Q
  have hα2 : α / 2 ∈ Set.Ioo 0 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  let νw0 : Measure (EuclideanSpace ℝ (Fin d)) := canonicalFirstLayerLaw α d
  let _ : IsProbabilityMeasure νw0 := isProbabilityMeasure_canonicalFirstLayerLaw ⟨hα.1, hα.2.le⟩ d
  let _ : IsProbabilityMeasure Q := inferInstance
  let ntk1Map : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun p ↦ ntkOneTerm X p.1 p.2
  let μ₁ : Measure (Matrix (Fin k) (Fin k) ℝ) := Q.map ntk1Map
  rw [hasMultivariateStableTail_iff]
  intro x hx B hBm _
  have hcont_term : ∀ u : Fin k → Bool,
      Tendsto (fun n : ℕ ↦ (n : ℝ) *
          Q.real ({p : EuclideanSpace ℝ (Fin d) × ℝ |
            (n : ℝ) ^ (1 / (α / 2)) * x < ‖ntk1Map p‖ ∧
            (‖ntk1Map p‖⁻¹ • ntk1Map p) ∈ B} ∩ (activationRegion X u ×ˢ Set.univ)))
        atTop
        (𝓝 (twoSidedStableTailConst α * x ^ (-(α / 2)) *
          (νw0.real (activationRegion X u) * ‖ntkPatternOne X u‖ ^ (α / 2) *
            (unitDiracMat (ntkPatternOne X u)).real B))) := by
    intro u
    by_cases hMu : ntkPatternOne X u = 0
    · have hev : ∀ᶠ n : ℕ in atTop,
          (n : ℝ) * Q.real ({p : EuclideanSpace ℝ (Fin d) × ℝ |
            (n : ℝ) ^ (1 / (α / 2)) * x < ‖ntk1Map p‖ ∧
            (‖ntk1Map p‖⁻¹ • ntk1Map p) ∈ B} ∩ (activationRegion X u ×ˢ Set.univ)) = 0 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hr_pos : 0 < (n : ℝ) ^ (1 / (α / 2)) * x :=
          mul_pos (Real.rpow_pos_of_pos hn_pos _) hx
        have hempty : {p : EuclideanSpace ℝ (Fin d) × ℝ |
            (n : ℝ) ^ (1 / (α / 2)) * x < ‖ntk1Map p‖ ∧
            (‖ntk1Map p‖⁻¹ • ntk1Map p) ∈ B} ∩ (activationRegion X u ×ˢ Set.univ) = ∅ := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hlt, _⟩, hp_u⟩
          have h0 : ntk1Map p = 0 := by
            dsimp only [ntk1Map]
            rw [ntkOneTerm_eq_smul_ntkPatternOne X hp_u, hMu, smul_zero]
          rw [h0, norm_zero] at hlt
          linarith
        rw [hempty, measureReal_empty, mul_zero]
      simpa [hMu] using tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hMu_pos : 0 < ‖ntkPatternOne X u‖ := norm_pos_iff.mpr hMu
      have hdir_eq : ∀ {w : ℝ}, w ≠ 0 →
          ‖(w ^ 2) • ntkPatternOne X u‖⁻¹ • ((w ^ 2) • ntkPatternOne X u) =
            ‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u := by
        intro w hw
        have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
        rw [norm_smul, Real.norm_of_nonneg hw2.le, smul_smul, mul_inv]
        congr 1
        field_simp [hw2.ne', hMu_pos.ne']
      have hc_pos : 0 < x / ‖ntkPatternOne X u‖ := div_pos hx hMu_pos
      have hcomp_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (α / 2)))) atTop atTop :=
        (tendsto_rpow_atTop (one_div_pos.mpr hα2.1)).comp tendsto_natCast_atTop_atTop
      have hlim_σ := (tendsto_rpow_mul_stableMeasure_abs_gt_sqrt_const hα hc_pos).comp hcomp_r
      have hlim_full := hlim_σ.const_mul
        (νw0.real (activationRegion X u) * (unitDiracMat (ntkPatternOne X u)).real B)
      have hlim_val :
          νw0.real (activationRegion X u) * (unitDiracMat (ntkPatternOne X u)).real B *
              (twoSidedStableTailConst α * (x / ‖ntkPatternOne X u‖) ^ (-(α / 2))) =
            twoSidedStableTailConst α * x ^ (-(α / 2)) *
              (νw0.real (activationRegion X u) * ‖ntkPatternOne X u‖ ^ (α / 2) *
                (unitDiracMat (ntkPatternOne X u)).real B) := by
        rw [Real.div_rpow hx.le hMu_pos.le, Real.rpow_neg hx.le, Real.rpow_neg hMu_pos.le,
          div_eq_mul_inv, inv_inv, ← Real.rpow_neg hx.le]
        ring
      rw [hlim_val] at hlim_full
      refine hlim_full.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hr_pos : 0 < (n : ℝ) ^ (1 / (α / 2)) * x :=
        mul_pos (Real.rpow_pos_of_pos hn_pos _) hx
      have hpow_n : ((n : ℝ) ^ (1 / (α / 2))) ^ (α / 2) = n := by
        rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel hα2.1.ne', Real.rpow_one]
      dsimp only [Function.comp_apply]
      rw [hpow_n]
      by_cases hmemB : ‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u ∈ B
      · have hdir_one : (unitDiracMat (ntkPatternOne X u)).real B = 1 := by
          simp [unitDiracMat_of_ne_zero hMu, measureReal_def, Measure.dirac_apply' _ hBm, hmemB]
        have hset :
            {p : EuclideanSpace ℝ (Fin d) × ℝ |
              (n : ℝ) ^ (1 / (α / 2)) * x < ‖ntk1Map p‖ ∧
              (‖ntk1Map p‖⁻¹ • ntk1Map p) ∈ B} ∩ (activationRegion X u ×ˢ Set.univ) =
              (activationRegion X u) ×ˢ
                {w : ℝ | Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / ‖ntkPatternOne X u‖)) <
                  |w|} := by
          ext ⟨v, w⟩
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hlt, _⟩, hvu⟩
            refine ⟨hvu, ?_⟩
            have hntk : ntk1Map (v, w) = (w ^ 2) • ntkPatternOne X u :=
              ntkOneTerm_eq_smul_ntkPatternOne X hvu w
            rw [hntk, norm_smul, Real.norm_of_nonneg (sq_nonneg w)] at hlt
            have hw_ne : w ≠ 0 := by
              intro hz
              rw [hz, zero_pow two_ne_zero, zero_mul] at hlt
              exact absurd hlt (not_lt_of_gt hr_pos)
            rw [Real.sqrt_lt' (abs_pos.mpr hw_ne), sq_abs]
            calc
              (n : ℝ) ^ (1 / (α / 2)) * (x / ‖ntkPatternOne X u‖)
                  = ((n : ℝ) ^ (1 / (α / 2)) * x) / ‖ntkPatternOne X u‖ := by ring
              _ < w ^ 2 := (div_lt_iff₀ hMu_pos).mpr hlt
          · rintro ⟨hvu, hwt⟩
            have hw_ne : w ≠ 0 := by
              intro hz
              rw [hz, abs_zero] at hwt
              exact absurd hwt (not_lt_of_ge (Real.sqrt_nonneg _))
            have hntk : ntk1Map (v, w) = (w ^ 2) • ntkPatternOne X u :=
              ntkOneTerm_eq_smul_ntkPatternOne X hvu w
            refine ⟨⟨?_, ?_⟩, hvu⟩
            · rw [hntk, norm_smul, Real.norm_of_nonneg (sq_nonneg w)]
              rw [Real.sqrt_lt' (abs_pos.mpr hw_ne), sq_abs, mul_div_assoc',
                div_lt_iff₀ hMu_pos] at hwt
              exact hwt
            · rw [hntk, hdir_eq hw_ne]
              exact hmemB
        have hQ_prod :
            Q.real ((activationRegion X u) ×ˢ
              {w : ℝ | Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / ‖ntkPatternOne X u‖)) <
                |w|}) =
            νw0.real (activationRegion X u) *
              σS.real {w : ℝ | Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (x / ‖ntkPatternOne X u‖)) <
                |w|} := by
          rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
            ← measureReal_def]
        rw [hset, hQ_prod, hdir_one, mul_one]
        ring
      · have hdir_zero : (unitDiracMat (ntkPatternOne X u)).real B = 0 := by
          simp [unitDiracMat_of_ne_zero hMu, measureReal_def, Measure.dirac_apply' _ hBm, hmemB]
        have hset :
            {p : EuclideanSpace ℝ (Fin d) × ℝ |
              (n : ℝ) ^ (1 / (α / 2)) * x < ‖ntk1Map p‖ ∧
              (‖ntk1Map p‖⁻¹ • ntk1Map p) ∈ B} ∩ (activationRegion X u ×ˢ Set.univ) = ∅ := by
          ext ⟨v, w⟩
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hlt, hB⟩, hvu⟩
          have hntk : ntk1Map (v, w) = (w ^ 2) • ntkPatternOne X u :=
            ntkOneTerm_eq_smul_ntkPatternOne X hvu w
          have hw_ne : w ≠ 0 := by
            intro hz
            rw [hntk, hz, zero_pow (by decide), zero_smul, norm_zero] at hlt
            linarith
          rw [hntk, hdir_eq hw_ne] at hB
          exact hmemB hB
        rw [hset, measureReal_empty, hdir_zero, mul_zero, zero_mul, mul_zero]
  have hsum_lim : Tendsto
      (fun n : ℕ ↦ ∑ u : Fin k → Bool, (n : ℝ) *
        Q.real ({p : EuclideanSpace ℝ (Fin d) × ℝ |
          (n : ℝ) ^ (1 / (α / 2)) * x < ‖ntk1Map p‖ ∧
          (‖ntk1Map p‖⁻¹ • ntk1Map p) ∈ B} ∩ (activationRegion X u ×ˢ Set.univ)))
      atTop
      (𝓝 (∑ u : Fin k → Bool, twoSidedStableTailConst α * x ^ (-(α / 2)) *
        (νw0.real (activationRegion X u) * ‖ntkPatternOne X u‖ ^ (α / 2) *
          (unitDiracMat (ntkPatternOne X u)).real B))) :=
    tendsto_finsetSum Finset.univ fun u _ ↦ hcont_term u
  have hRHS :
      (∑ u : Fin k → Bool, twoSidedStableTailConst α * x ^ (-(α / 2)) *
        (νw0.real (activationRegion X u) * ‖ntkPatternOne X u‖ ^ (α / 2) *
          (unitDiracMat (ntkPatternOne X u)).real B)) =
      twoSidedStableTailConst (α / 2) * x ^ (-(α / 2)) *
        (ntkSpectralMeasureOne α X).real B := by
    have hC2 : twoSidedStableTailConst (α / 2) ≠ 0 :=
      (twoSidedStableTailConst_pos ⟨hα2.1, hα2.2.trans one_lt_two⟩).ne'
    have hsum_meas : ∀ (s : Finset (Fin k → Bool))
        (μ : (Fin k → Bool) → Measure (Matrix (Fin k) (Fin k) ℝ)),
        (∑ u ∈ s, μ u) B = ∑ u ∈ s, μ u B := by
      intro s μ
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hΓ1_real :
        (ntkSpectralMeasureOne α X).real B =
          (twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)) *
            ∑ u : Fin k → Bool,
              νw0.real (activationRegion X u) * ‖ntkPatternOne X u‖ ^ (α / 2) *
                (unitDiracMat (ntkPatternOne X u)).real B := by
      rw [ntkSpectralMeasureOne_def]
      have hconst_nn : 0 ≤ twoSidedStableTailConst α / twoSidedStableTailConst (α / 2) :=
        div_nonneg (twoSidedStableTailConst_pos hα).le
          (twoSidedStableTailConst_pos ⟨hα2.1, hα2.2.trans one_lt_two⟩).le
      have hfin_u : ∀ u : Fin k → Bool,
          (ENNReal.ofReal (νw0.real (activationRegion X u) * ‖ntkPatternOne X u‖ ^ (α / 2)) •
            unitDiracMat (ntkPatternOne X u)) B ≠ ⊤ := fun u ↦ by
        have := (isAmbientSpectralMeasure_unitDiracMat (ntkPatternOne X u)).isFiniteMeasure
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ B)
      rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hconst_nn, hsum_meas,
        ENNReal.toReal_sum (fun u _ ↦ hfin_u u)]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu_nn : 0 ≤ νw0.real (activationRegion X u) * ‖ntkPatternOne X u‖ ^ (α / 2) :=
        mul_nonneg measureReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hu_nn, ← measureReal_def, mul_assoc]
    rw [hΓ1_real, ← Finset.mul_sum]
    field_simp [hC2]
  rw [hRHS] at hsum_lim
  refine hsum_lim.congr fun n ↦ ?_
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {p : EuclideanSpace ℝ (Fin d) × ℝ |
      (n : ℝ) ^ (1 / (α / 2)) * x < ‖ntk1Map p‖ ∧
      (‖ntk1Map p‖⁻¹ • ntk1Map p) ∈ B}
  have hS_meas : MeasurableSet {M : Matrix (Fin k) (Fin k) ℝ |
      (n : ℝ) ^ (1 / (α / 2)) * x < ‖M‖ ∧ (‖M‖⁻¹ • M) ∈ B} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (hBm.preimage (continuous_norm.measurable.inv.smul measurable_id))
  have hμ₁_eq : μ₁.real {M : Matrix (Fin k) (Fin k) ℝ |
      (n : ℝ) ^ (1 / (α / 2)) * x < ‖M‖ ∧ (‖M‖⁻¹ • M) ∈ B} = Q.real S :=
    map_measureReal_apply (measurable_ntkOneTerm X) hS_meas
  have hpart_disj : Pairwise (Function.onFun Disjoint
      (fun u : Fin k → Bool ↦ S ∩ (activationRegion X u ×ˢ Set.univ))) := by
    intro u u' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨v, w⟩ ⟨_, hv, _⟩ ⟨_, hv', _⟩
    exact Set.disjoint_left.mp (disjoint_activationRegion_of_ne X hne) hv hv'
  have hpart_meas : ∀ u : Fin k → Bool, MeasurableSet (S ∩ (activationRegion X u ×ˢ Set.univ)) :=
    fun u ↦ (hS_meas.preimage (measurable_ntkOneTerm X)).inter
      ((measurableSet_activationRegion X u).prod MeasurableSet.univ)
  have hpart_union : S = ⋃ u : Fin k → Bool, S ∩ (activationRegion X u ×ˢ Set.univ) := by
    rw [← Set.inter_iUnion]
    refine (Set.inter_eq_left.mpr ?_).symm
    rintro ⟨v, w⟩ _
    have hv : v ∈ ⋃ u : Fin k → Bool, activationRegion X u := by
      rw [iUnion_activationRegion]; exact Set.mem_univ v
    rcases Set.mem_iUnion.mp hv with ⟨u, hu⟩
    exact Set.mem_iUnion.mpr ⟨u, hu, Set.mem_univ w⟩
  rw [← Finset.mul_sum, hμ₁_eq]
  congr 1
  rw [hpart_union, measureReal_iUnion_fintype hpart_disj hpart_meas]

/-- **Lemma `grad_asy_1`** (`FFP_ntk.tex`, lines 693–754, with Erratum #1a corrected leading
constant `C_α / C_{α/2}` in `\eqref{spectral_1}`): the first-layer rescaled NTK component
`rescaledNTKOne α m X ((init m).W0 ω)` converges weakly as `m → +∞` to
`multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)`. -/
theorem grad_asy_1 {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d))
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)}
    (init : ∀ m, AlphaStableInit (P m) α d m) :
    let _ : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (init m).isProbabilityMeasure
    TendstoInDistribution
      (fun m ω ↦ rescaledNTKOne α m X ((init m).W0 ω))
      atTop id P (multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)) := by
  intro _
  have hα2 : α / 2 ∈ Set.Ioo 0 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  let νw0 : Measure (EuclideanSpace ℝ (Fin d)) := canonicalFirstLayerLaw α d
  let _ : IsProbabilityMeasure νw0 := isProbabilityMeasure_canonicalFirstLayerLaw ⟨hα.1, hα.2.le⟩ d
  let Q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := νw0.prod σS
  let _ : IsProbabilityMeasure Q := inferInstance
  let ntk1Map : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun p ↦ ntkOneTerm X p.1 p.2
  let μ₁ : Measure (Matrix (Fin k) (Fin k) ℝ) := Q.map ntk1Map
  let _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_ntkOneTerm X).aemeasurable).mpr inferInstance
  let ξ : ∀ m, Fin m → Ω m → Matrix (Fin k) (Fin k) ℝ := fun m i ω ↦
    ntkOneTerm X (((init m).W0 ω).w0 i) (((init m).W0 ω).w i)
  have hξ_indep : ∀ m, iIndepFun (ξ m) (P m) := fun m ↦
    (init m).iIndepFun_neurons.comp (fun _ ↦ ntk1Map) (fun _ ↦ measurable_ntkOneTerm X)
  have hξ_law : ∀ m i, HasLaw (ξ m i) μ₁ (P m) := fun m i ↦ by
    have hn := (init m).hasLaw_neuron i
    refine ⟨(measurable_ntkOneTerm X).comp_aemeasurable hn.aemeasurable, ?_⟩
    change (P m).map (ntk1Map ∘ fun ω ↦ (((init m).W0 ω).w0 i, ((init m).W0 ω).w i)) = Q.map ntk1Map
    rw [← (measurable_ntkOneTerm X).aemeasurable.map_map_of_aemeasurable hn.aemeasurable, hn.map_eq]
    simp only [canonicalFirstLayerLaw_def, νw0, σS, Q, ntk1Map]
  have htail : HasMultivariateStableTail μ₁ (α / 2) (ntkSpectralMeasureOne α X) :=
    hasMultivariateStableTail_ntkOne hα X
  have htail_inner :
      @HasMultivariateStableTail (Matrix (Fin k) (Fin k) ℝ) _
        (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
          ).toNormedSpace _
        μ₁ (α / 2) (ntkSpectralMeasureOne α X) := by
    rw [@hasMultivariateStableTail_iff _ _
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := Fin k) (n := Fin k)
        ).toNormedSpace _]
    intro x hx B hBm hBf
    have horig := (hasMultivariateStableTail_iff _ _ _).mp htail hx hBm hBf
    refine horig.congr fun n ↦ ?_
    congr 2
    ext M
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ iff_of_eq (congrArg (· ∈ B) ?_)
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left]
    simp only [conj_trivial, inner_smul_left, Matrix.frobenius_inner_smul_left]
    rw [sub_self]
  have hclt := tendstoInDistribution_sum_inv_rpow_multivariateStable_of_lt_one
    hξ_indep hξ_law hα2 (isAmbientSpectralMeasure_ntkSpectralMeasureOne α X) htail_inner
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X))
        (multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)))
  refine hclt.congr (fun m ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  rw [frobeniusInnerProductSpace_smul_eq]
  ext j j'
  have hpow : -(1 / (α / 2)) = -(2 / α) := by ring
  simp only [rescaledNTKOne_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hpow,
    ξ, ntkOneTerm_apply]

/-- Almost every sample from `multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X)`
is positive semi-definite. -/
theorem ae_posSemidef_multivariateStableMeasure_one {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ M ∂multivariateStableMeasure (α / 2) (ntkSpectralMeasureOne α X), M.PosSemidef := by
  let _ : ∀ m, IsProbabilityMeasure (canonicalInitMeasure α d m) := fun m ↦
    isProbabilityMeasure_canonicalInitMeasure ⟨hα.1, hα.2.le⟩ d m
  exact ae_posSemidef_of_tendstoInDistribution
    (fun m ω ↦ posSemidef_rescaledNTKOne α m X ((canonicalInit ⟨hα.1, hα.2.le⟩ d m).W0 ω))
    (grad_asy_1 hα X (fun m ↦ canonicalInit ⟨hα.1, hα.2.le⟩ d m))

end Papers.arxiv_2206_08065
