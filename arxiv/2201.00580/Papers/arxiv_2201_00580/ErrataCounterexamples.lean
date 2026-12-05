module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, G. El Guermai, L. Maniar, W.
   Zouhair, "Identification of source terms in wave equation with dynamic boundary conditions",
   arXiv:2201.00580, https://arxiv.org/abs/2201.00580, DOI: https://doi.org/10.1002/mma.8556.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00580.ExistenceUniqueness
public import Papers.arxiv_2201_00580.GradientDescent

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Counterexamples for Source Statement Discrepancies

Constructs compiling, genuine-carrier counterexamples on `HEn`, `L2TSpace`, `admissibleSet`,
`gdSeq`, `costJ`, `gradJ`, `IsWaveClassicalSolution`, and `psiLin` demonstrating every
mathematical discrepancy in `arXiv:2201.00580v1`:

1. **Section 2 (`L119`)**: `D(𝒜) = ℍ² × ℍ¹ ⊊ ℋ_{en}`, so `𝒜` cannot be posed on `𝕃² → 𝕃²` and
   `ℋ_{en}` contains states outside `D(𝒜)` (`not_mem_aDomain_const`).
2. **Section 2, Proposition `(a)` (`L126–L132`)**: piecewise-constant boundary forcing
   `(0, 1_{[1, 2)}) ∈ 𝕃²_T` with `Y₀ = 0 ∈ D(𝒜)` admits no classical solution
   (`not_exists_waveClassicalSolution_step`).
3. **Section 3, Lemma (`L285–L302`)**: nonzero forcing supported on `[1, 2)` produces
   `waveSemiEnergy = 0` identically on `[0, 1]` (`exists_nonzero_forcing_vanishing_waveSemiEnergy`).
4. **Section 3, Lemma (`L457–L475`)**: without projection onto `𝒰_ad` or a step bound:
   (i) unprojected gradient descent exits `𝒰_ad` at `k = 1` for every `α > 0`
   (`gdSeq_one_not_mem_admissibleSet`); (ii) boundary constrained minimizers satisfy
   `‖𝒥'(W_*)‖ > 0` (`isMinOn_zero_admissibleSet_and_gradJ_ne_zero`); (iii) large constant steps
   violate objective monotonicity and the `k = 1` step inequality on `𝒥`
   (`exists_alpha_costJ_gdSeq_not_antitone_and_step_fail`), `α = 3 / L_T` diverges and
   `α = 3 / (2 L_T)` violates the `2 / L_T` step bound on `(L_T / 2) ‖W‖²`
   (`not_exists_tendsto_constStep_lipQuad`, `not_step_bound_constStep_lipQuad`).
5. **Section 4, Lemma `monlem` (`L528`) & `\eqref{eq4.7}` (`L534–L538`)**: the boundary typo
   `2 (δy(T, l))²` disagrees with `‖Ψ_lin δW‖²` (`not_inner_gradJ_eq_double_right`), and
   `‖Ψ_lin W‖² > 0` for all `W ∈ V` does not imply uniqueness on a closed convex subset
   `V ⊂ 𝒰_ad` (`exists_subset_admissibleSet_psiLin_pos_and_two_isMinOn_costJ`).

## Main declarations

* `Papers.arxiv_2201_00580.not_mem_aDomain_const`
* `Papers.arxiv_2201_00580.not_exists_waveClassicalSolution_step`
* `Papers.arxiv_2201_00580.exists_nonzero_forcing_vanishing_waveSemiEnergy`
* `Papers.arxiv_2201_00580.gdSeq_one_not_mem_admissibleSet`
* `Papers.arxiv_2201_00580.isMinOn_zero_admissibleSet_and_gradJ_ne_zero`
* `Papers.arxiv_2201_00580.exists_alpha_costJ_gdSeq_not_antitone_and_step_fail`
* `Papers.arxiv_2201_00580.not_exists_tendsto_constStep_lipQuad`
* `Papers.arxiv_2201_00580.not_step_bound_constStep_lipQuad`
* `Papers.arxiv_2201_00580.not_inner_gradJ_eq_double_right`
* `Papers.arxiv_2201_00580.exists_subset_admissibleSet_psiLin_pos_and_two_isMinOn_costJ`

## Source correspondence

* `Identification_wave_arxiv_v1.tex`: `L119`, `L126–L132`,
  `L285–L302`, `L457–L475`, `L528`, `L534–L538`.

## Formalization Notes

* Every declaration here is a verified counterexample recorded in `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2201_00580

open TauCeti TauCeti.Semigroups SemigroupTheory

private lemma isFiniteMeasure_Ioo_ec (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma prod_isFiniteMeasure_Ioo_ec (T l : ℝ) :
    IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo_ec 0 T
  have : IsFiniteMeasure (volume.restrict (Ioo 0 l)) := isFiniteMeasure_Ioo_ec 0 l
  infer_instance

private lemma sfinite_spatial_ec (l : ℝ) : SFinite (volume.restrict (Ioo 0 l)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 l)) := isFiniteMeasure_Ioo_ec 0 l
  infer_instance

private lemma memLp_continuous_interval (a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  rcases le_or_gt b a with hba | hab
  · have h0 : Ioo a b = ∅ := Ioo_eq_empty_of_le hba
    rw [h0, Measure.restrict_empty]
    exact MemLp.of_bound hf.aestronglyMeasurable 0 (by simp)
  · have : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_Ioo_ec a b
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hB x (Ioo_subset_Icc_self hx)

private lemma memLp_continuous_prod (T l : ℝ) (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) := by
  rcases le_or_gt T 0 with hT | hT
  · have h0 : volume.restrict (Ioo 0 T) = 0 := by rw [Ioo_eq_empty_of_le hT, Measure.restrict_empty]
    rw [h0, Measure.zero_prod]
    exact MemLp.of_bound hf.aestronglyMeasurable 0 (by simp)
  · rcases le_or_gt l 0 with hl | hl
    · have h0 : volume.restrict (Ioo 0 l) = 0 := by
        rw [Ioo_eq_empty_of_le hl, Measure.restrict_empty]
      rw [h0, Measure.prod_zero]
      exact MemLp.of_bound hf.aestronglyMeasurable 0 (by simp)
    · have : IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) :=
        prod_isFiniteMeasure_Ioo_ec T l
      obtain ⟨B, hB⟩ :=
        (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
      refine MemLp.of_bound hf.aestronglyMeasurable B ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))),
          p ∈ Ioo 0 T ×ˢ Ioo 0 l := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hae] with p hp
      exact hB p (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)

private lemma exists_h2_of_contDiff {l : ℝ} (hl : 0 < l) {u u' u'' : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hu' : deriv u = u') (hu'' : iteratedDeriv 2 u = u'') :
    ∃ w : H2Space hl,
      (W1p.value (h1ToW1pL hl (h2ToH1L hl w)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] u ∧
      h1Left (h2ToH1L hl w) = u 0 ∧ h1Right (h2ToH1L hl w) = u l ∧
      h2DerivLeftL hl w = u' 0 ∧ h2DerivRightL hl w = u' l ∧
      (h2SecondDerivL hl w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] u'' := by
  have hu'_cont : Continuous u' := by
    rw [← hu']
    exact hu.continuous_deriv (by norm_num)
  have hu''_cont : Continuous u'' := by
    rw [← hu'']
    exact hu.continuous_iteratedDeriv 2 (by norm_num)
  have h0 : MemLp u 2 (volume.restrict (Ioo 0 l)) := memLp_continuous_interval 0 l u hu.continuous
  have h1 : MemLp (deriv u) 2 (volume.restrict (Ioo 0 l)) :=
    hu' ▸ memLp_continuous_interval 0 l u' hu'_cont
  have h2 : MemLp (iteratedDeriv 2 u) 2 (volume.restrict (Ioo 0 l)) :=
    hu'' ▸ memLp_continuous_interval 0 l u'' hu''_cont
  obtain ⟨wkp, hw0, hw1, hw2⟩ := Wkp.exists_two_of_contDiffOn hu.contDiffOn h0 h1 h2
  let w : H2Space hl := wkpToH2L hl wkp
  have hwkp : h2ToWkpL hl w = wkp := h2ToWkpL_wkpToH2L hl wkp
  have hval_eq : W1p.value (h1ToW1pL hl (h2ToH1L hl w)) = Wkp.value 2 wkp := by
    rw [h1ToW1pL_h2ToH1L, hwkp, Wkp.value_lowerOrder_one]
  let cu : C(Icc 0 l, ℝ) := ContinuousMap.restrict (Icc 0 l) ⟨u, hu.continuous⟩
  have hrep_u : W1p.intervalRepresentativeL hl (h1ToW1pL hl (h2ToH1L hl w)) = cu := by
    rw [W1p.intervalRepresentativeL_eq_iff, hval_eq]
    filter_upwards [hw0, ae_restrict_mem measurableSet_Ioo] with x hx hmx
    have hp : (projIcc 0 l hl.le x : ℝ) = x :=
      congrArg Subtype.val (projIcc_of_mem hl.le (Ioo_subset_Icc_self hmx))
    change (Wkp.value 2 wkp : ℝ → ℝ) x = u (projIcc 0 l hl.le x)
    rw [hp]
    exact hx
  let du : W1p volume (spatialOpens l) 2 := Wkp.derivW1pL 0 l 2 wkp
  let cu' : C(Icc 0 l, ℝ) := ContinuousMap.restrict (Icc 0 l) ⟨u', hu'_cont⟩
  have hrep_u' : W1p.intervalRepresentativeL hl du = cu' := by
    rw [W1p.intervalRepresentativeL_eq_iff]
    have hvd : (W1p.value du : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] u' := by
      have h1 := Wkp.value_derivW1pL wkp
      change (W1p.value (Wkp.derivW1pL 0 l 2 wkp) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] u'
      rw [h1, ← hu']
      exact hw1
    filter_upwards [hvd, ae_restrict_mem measurableSet_Ioo] with x hx hmx
    have hp : (projIcc 0 l hl.le x : ℝ) = x :=
      congrArg Subtype.val (projIcc_of_mem hl.le (Ioo_subset_Icc_self hmx))
    change (W1p.value du : ℝ → ℝ) x = u' (projIcc 0 l hl.le x)
    rw [hp]
    exact hx
  refine ⟨w, hval_eq ▸ hw0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1Left_eq, W1p.intervalTraceL_apply, hrep_u]
    rfl
  · rw [h1Right_eq, W1p.intervalTraceL_apply, hrep_u]
    rfl
  · rw [h2DerivLeftL_apply, hwkp]
    change (W1p.intervalTraceL hl du).1 = u' 0
    rw [W1p.intervalTraceL_apply, hrep_u']
    rfl
  · rw [h2DerivRightL_apply, hwkp]
    change (W1p.intervalTraceL hl du).2 = u' l
    rw [W1p.intervalTraceL_apply, hrep_u']
    rfl
  · have h2d := h2SecondDerivL_ae hl w
    rw [hwkp] at h2d
    exact h2d.trans (hu'' ▸ hw2)

/-! ### Constant spatial profile `u ≡ 1` and explicit backward adjoint trajectory -/

private noncomputable def uConstOneData {l : ℝ} (hl : 0 < l) :
    { w : H2Space hl //
      (W1p.value (h1ToW1pL hl (h2ToH1L hl w)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
        (fun _ ↦ (1 : ℝ)) ∧
      h1Left (h2ToH1L hl w) = 1 ∧ h1Right (h2ToH1L hl w) = 1 ∧
      h2DerivLeftL hl w = 0 ∧ h2DerivRightL hl w = 0 ∧
      (h2SecondDerivL hl w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] 0 } :=
  Classical.indefiniteDescription _ (by
    have hu : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
    have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by ext x; simp
    have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
      ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; simp
    exact exists_h2_of_contDiff hl hu hd1 hd2)

private def uConstOne {l : ℝ} (hl : 0 < l) : H2Space hl := (uConstOneData hl).1

private def vConstOne {l : ℝ} (hl : 0 < l) : L2Space l :=
  h1ToL2L hl (h2ToH1L hl (uConstOne hl))

private lemma bOp_uConstOne {l : ℝ} (hl : 0 < l) : bOp hl (uConstOne hl) = 0 := by
  have hs := (uConstOneData hl).2
  apply l2Space_ext
  · rw [l2Bulk_bOp, l2Bulk_zero, uConstOne]
    apply Lp.ext
    exact hs.2.2.2.2.2.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 l))).symm
  · rw [l2Left_bOp, l2Left_zero, uConstOne]; exact hs.2.2.2.1
  · rw [l2Right_bOp, l2Right_zero, uConstOne, hs.2.2.2.2.1, neg_zero]

private lemma l2Bulk_vConstOne_ae {l : ℝ} (hl : 0 < l) :
    (l2Bulk (vConstOne hl) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] fun _ ↦ (1 : ℝ) := by
  rw [vConstOne, l2Bulk_h1ToL2L, uConstOne]
  exact (uConstOneData hl).2.1

private lemma l2Left_vConstOne {l : ℝ} (hl : 0 < l) : l2Left (vConstOne hl) = 1 := by
  rw [vConstOne, l2Left_h1ToL2L, uConstOne]; exact (uConstOneData hl).2.2.1

private lemma l2Right_vConstOne {l : ℝ} (hl : 0 < l) : l2Right (vConstOne hl) = 1 := by
  rw [vConstOne, l2Right_h1ToL2L, uConstOne]; exact (uConstOneData hl).2.2.2.1

private lemma waveGroup_neg_mkHEn_zero_neg_vConstOne {l : ℝ} (hl : 0 < l) {r : ℝ} (hr : 0 ≤ r) :
    waveGroup hl (-r) (mkHEn 0 (-vConstOne hl)) =
      mkHEn (r • h2ToH1L hl (uConstOne hl)) (-vConstOne hl) := by
  let u₁ : H1Space hl := h2ToH1L hl (uConstOne hl)
  let v₁ : L2Space l := vConstOne hl
  let Y : ℝ → HEn hl := fun s ↦ mkHEn ((r - s) • u₁) (-v₁)
  let Y' : ℝ → HEn hl := fun _ ↦ mkHEn (-u₁) 0
  have hY_eq : Y = fun s ↦ (r - s) • mkHEn u₁ 0 + mkHEn 0 (-v₁) := funext fun s ↦ by
    apply hEn_ext <;> simp [Y]
  have hgen : (waveGroup hl).toSemigroup.generator = aOp hl := by
    rw [← StronglyContinuousGroup.generator_def, waveGroup_generator hl]
  have hY_class : IsInhomogeneousClassicalSolutionOn (waveGroup hl).toSemigroup.generator r
      (0 : ℝ → HEn hl) (Y 0) Y := by
    rw [isInhomogeneousClassicalSolutionOn_iff]
    refine ⟨rfl, Y', continuousOn_const, fun s _ ↦ ?_⟩
    have hmem_a : Y s ∈ aDomain hl := by
      have heq : Y s = mkHEn (h2ToH1L hl ((r - s) • uConstOne hl)) (h1ToL2L hl (-u₁)) := by
        rw [map_smul, map_neg]
        rfl
      rw [heq]
      exact mkHEn_mem_aDomain hl ((r - s) • uConstOne hl) (-u₁)
    have hdom_s : Y s ∈ (waveGroup hl).toSemigroup.generator.domain := by
      rw [hgen, aOp_domain hl]
      exact hmem_a
    have hdY : HasDerivWithinAt Y (Y' s) (Icc 0 r) s := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (r - s) • mkHEn u₁ 0) (-mkHEn u₁ 0) s := by
        have hlin : HasDerivAt (fun s : ℝ ↦ r - s) (-1) s :=
          ((hasDerivAt_const s r).fun_sub (hasDerivAt_id s)).congr_deriv (by norm_num)
        simpa only [neg_one_smul] using hlin.smul_const (mkHEn u₁ 0)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (r - s) • mkHEn u₁ 0 + mkHEn 0 (-v₁)) (Y' s) s := by
        have hneg : -mkHEn u₁ 0 = Y' s := by apply hEn_ext <;> simp [Y']
        simpa only [hneg] using hd1.add_const (mkHEn 0 (-v₁))
      exact (hY_eq ▸ hd2).hasDerivWithinAt
    have hAp : (waveGroup hl).toSemigroup.generator ⟨Y s, hdom_s⟩ = Y' s := by
      have h1 : (waveGroup hl).toSemigroup.generator ⟨Y s, hdom_s⟩ =
          aOp hl ⟨mkHEn (h2ToH1L hl ((r - s) • uConstOne hl)) (h1ToL2L hl (-u₁)),
            (aOp_domain hl).symm ▸ mkHEn_mem_aDomain hl ((r - s) • uConstOne hl) (-u₁)⟩ :=
        linearPMap_congr_apply hgen hdom_s
          ((aOp_domain hl).symm ▸ mkHEn_mem_aDomain hl ((r - s) • uConstOne hl) (-u₁))
          (by rw [map_smul, map_neg]; rfl)
      rw [h1, aOp_apply_mk, map_smul, bOp_uConstOne hl, smul_zero]
    refine ⟨hdom_s, hdY, ?_⟩
    rw [hAp, Pi.zero_apply, add_zero]
  have heq := hY_class.eq_duhamel_of_integrableOn integrableOn_zero (right_mem_Icc.mpr hr)
  rw [(waveGroup hl).toSemigroup_realOperator_of_nonneg hr] at heq
  have hYr : Y r = mkHEn 0 (-v₁) := by simp [Y]
  have hY0 : Y 0 = mkHEn (r • u₁) (-v₁) := by simp [Y]
  have hsimp : (∫ s in Ioc 0 r, (waveGroup hl).toSemigroup.realOperator (r - s)
      ((0 : ℝ → HEn hl) s)) = 0 := by
    simp only [Pi.zero_apply, map_zero, integral_zero]
  rw [hYr, hY0, hsimp, add_zero] at heq
  calc waveGroup hl (-r) (mkHEn 0 (-v₁))
      = waveGroup hl (-r) (waveGroup hl r (mkHEn (r • u₁) (-v₁))) := by rw [heq]
    _ = waveGroup hl (-r + r) (mkHEn (r • u₁) (-v₁)) :=
        ((waveGroup hl).map_add_apply (-r) r _).symm
    _ = mkHEn (r • u₁) (-v₁) := by rw [neg_add_cancel, (waveGroup hl).map_zero_apply]

private lemma psiFull_zero_zero_eq {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) :
    psiFull T hl 0 0 = 0 := by
  rw [psiFull_def, waveMildState_congr_ae hl 0 (forceHEn_zero_ae (T := T) hl)
    (right_mem_Icc.mpr hT), waveMildState_zero_zero, hEnFst_zero, map_zero]

private lemma hEnFst_adjointState_constOne {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (M : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    hEnFst (adjointState T hl 0 (-(M • vConstOne hl)) 0 t) =
      (M * (T - t)) • h2ToH1L hl (uConstOne hl) := by
  rw [adjointState_def, psiFull_zero_zero_eq hT hl, zero_sub, neg_neg]
  have hmk : mkHEn (0 : H1Space hl) (-(M • vConstOne hl)) =
      M • mkHEn (0 : H1Space hl) (-vConstOne hl) := by
    apply hEn_ext <;> simp [smul_neg]
  rw [hmk, map_smul, show t - T = -(T - t) by ring,
    waveGroup_neg_mkHEn_zero_neg_vConstOne hl (sub_nonneg.mpr ht.2), hEnFst_smul, hEnFst_mkHEn,
    smul_smul]

private lemma gradJ_zero_neg_smul_vConstOne {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (M : ℝ) :
    let hcont : ContinuousOn (fun t ↦ (M * (T - t)) • h2ToH1L hl (uConstOne hl)) (Icc 0 T) :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).smul
        continuous_const).continuousOn
    gradJ hT hl 0 (-(M • vConstOne hl)) 0 =
      h1CurveToL2T hT hl (fun t ↦ (M * (T - t)) • h2ToH1L hl (uConstOne hl)) hcont := by
  intro hcont
  rw [gradJ_eq_adjointControl, adjointControl_def]
  exact h1CurveToL2T_ext hT hl _ _ fun t ht ↦ hEnFst_adjointState_constOne hT hl M ht

private lemma inner_vConstOne_forceL2_eq {T l : ℝ} (hl : 0 < l) (Z : L2TSpace T l) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ⟪vConstOne hl, forceL2 Z t⟫_ℝ =
        (∫ x in Ioo 0 l, (bulkTimeSlice (l2TFst Z) t : ℝ → ℝ) x) + l2TSnd Z t := by
  filter_upwards with t
  rw [l2Space_inner_eq, l2Left_vConstOne, l2Right_vConstOne, l2Bulk_forceL2, l2Left_forceL2,
    l2Right_forceL2, one_mul, mul_zero, add_zero]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [l2Bulk_vConstOne_ae hl] with x hx
  rw [hx, one_mul]

private lemma inner_gradJ_zero_neg_smul_vConstOne_ge {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (M : ℝ) (hM : 0 ≤ M) {a c : ℝ} {Z : L2TSpace T l}
    (hZa : ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))), a ≤ l2TFst Z p)
    (hZc : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), c ≤ l2TSnd Z t) :
    M * (a * l + c) * (T ^ 2 / 2) ≤ ⟪gradJ hT hl 0 (-(M • vConstOne hl)) 0, Z⟫_ℝ := by
  have hgrad := gradJ_zero_neg_smul_vConstOne hT hl M
  dsimp only at hgrad
  rw [hgrad, inner_h1CurveToL2T]
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo_ec 0 T
  have : IsFiniteMeasure (volume.restrict (Ioo 0 l)) := isFiniteMeasure_Ioo_ec 0 l
  have : SFinite (volume.restrict (Ioo 0 l)) := sfinite_spatial_ec l
  have hmem_lhs : MemLp (fun t ↦ h1ToL2L hl ((M * (T - t)) • h2ToH1L hl (uConstOne hl)))
      2 (volume.restrict (Ioo 0 T)) := by
    have hc : Continuous fun t ↦ h1ToL2L hl ((M * (T - t)) • h2ToH1L hl (uConstOne hl)) :=
      ((h1ToL2L hl).continuous.comp
        ((continuous_const.mul (continuous_const.sub continuous_id)).smul continuous_const))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hB t (Ioo_subset_Icc_self ht)
  have hi_int : IntegrableOn (fun t ↦
      ⟪h1ToL2L hl ((M * (T - t)) • h2ToH1L hl (uConstOne hl)), forceL2 Z t⟫_ℝ)
      (Ioo 0 T) volume := by
    refine (hmem_lhs.norm.integrable_mul (memLp_forceL2 Z).norm).mono'
      (hmem_lhs.aestronglyMeasurable.inner (aestronglyMeasurable_forceL2 Z)) ?_
    filter_upwards with t
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm _ _
  have hi_rhs : IntegrableOn (fun t ↦ M * (T - t) * (a * l + c)) (Ioo 0 T) volume :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      continuous_const).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      Ioo_subset_Icc_self
  have hprod := Measure.ae_ae_of_ae_prod hZa
  have hae_le : (fun t ↦ M * (T - t) * (a * l + c)) ≤ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ⟪h1ToL2L hl ((M * (T - t)) • h2ToH1L hl (uConstOne hl)), forceL2 Z t⟫_ℝ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, bulkTimeSlice_ae (l2TFst Z), hprod,
      hZc, inner_vConstOne_forceL2_eq hl Z] with t ht hbt hpt htc hinner
    have heq : ⟪h1ToL2L hl ((M * (T - t)) • h2ToH1L hl (uConstOne hl)), forceL2 Z t⟫_ℝ =
        M * (T - t) * ⟪vConstOne hl, forceL2 Z t⟫_ℝ := by
      rw [map_smul, real_inner_smul_left]
      rfl
    rw [heq, hinner]
    have hb_ge : a * l ≤ ∫ x in Ioo 0 l, (bulkTimeSlice (l2TFst Z) t : ℝ → ℝ) x := by
      have hae_x : (fun _ : ℝ ↦ a) ≤ᵐ[volume.restrict (Ioo 0 l)]
          fun x ↦ (bulkTimeSlice (l2TFst Z) t : ℝ → ℝ) x := by
        filter_upwards [hbt, hpt] with x hbx hpx
        rw [hbx]
        exact hpx
      have hi1 : IntegrableOn (fun _ : ℝ ↦ a) (Ioo 0 l) volume :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hi2 : IntegrableOn (fun x ↦ (bulkTimeSlice (l2TFst Z) t : ℝ → ℝ) x) (Ioo 0 l) volume :=
        (Lp.memLp (bulkTimeSlice (l2TFst Z) t)).integrable one_le_two
      have hm := setIntegral_mono_ae_restrict hi1 hi2 hae_x
      have hconst : ∫ _ in Ioo 0 l, a = a * l := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hl.le, smul_eq_mul, mul_comm]
      rwa [hconst] at hm
    have hcoeff : 0 ≤ M * (T - t) := mul_nonneg hM (sub_nonneg.mpr ht.2.le)
    exact mul_le_mul_of_nonneg_left (add_le_add hb_ge htc) hcoeff
  have hint_le := integral_mono_ae hi_rhs hi_int hae_le
  have hcalc : ∫ t in Ioo 0 T, M * (T - t) * (a * l + c) = M * (a * l + c) * (T ^ 2 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
    have hfun : (fun t ↦ M * (T - t) * (a * l + c)) = fun t ↦ (M * (a * l + c)) * (T - t) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    simp only [sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  rwa [hcalc] at hint_le

/-! ### 1b. Quadratic spatial profile `u(x) = (1 - x)²` on `(0, 1)` for time-dependent waves -/

private noncomputable def uQuadData :
    { w : H2Space zero_lt_one //
      (W1p.value (h1ToW1pL zero_lt_one (h2ToH1L zero_lt_one w)) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo 0 1)] (fun x ↦ (1 - x) ^ 2) ∧
      h1Left (h2ToH1L zero_lt_one w) = 1 ∧ h1Right (h2ToH1L zero_lt_one w) = 0 ∧
      h2DerivLeftL zero_lt_one w = -2 ∧ h2DerivRightL zero_lt_one w = 0 ∧
      (h2SecondDerivL zero_lt_one w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ (2 : ℝ) } :=
  Classical.indefiniteDescription _ (by
    have hu : ContDiff ℝ 2 (fun x : ℝ ↦ (1 - x) ^ 2) := (contDiff_const.sub contDiff_id).pow 2
    have hd1 : deriv (fun x : ℝ ↦ (1 - x) ^ 2) = fun x ↦ -2 * (1 - x) := by
      ext x
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by norm_num)
      have h : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - x)) x :=
        (hsub.fun_pow 2).congr_deriv (by simp)
      exact h.deriv
    have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ (1 - x) ^ 2) = fun _ ↦ (2 : ℝ) := by
      ext x
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      have h : HasDerivAt (fun x : ℝ ↦ -2 * (1 - x)) 2 x :=
        (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).const_mul (-2 : ℝ)).congr_deriv
          (by norm_num)
      exact h.deriv
    obtain ⟨w, hval, hl0, hr0, hdl, hdr, h2d⟩ := exists_h2_of_contDiff zero_lt_one hu hd1 hd2
    refine ⟨w, hval, ?_, ?_, ?_, ?_, h2d⟩
    · simpa using hl0
    · simpa using hr0
    · simpa using hdl
    · simpa using hdr)

private def uQuad : H2Space zero_lt_one := uQuadData.1

private def vQuad : L2Space 1 := h1ToL2L zero_lt_one (h2ToH1L zero_lt_one uQuad)

private lemma l2Bulk_vQuad_ae :
    (l2Bulk vQuad : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ (1 - x) ^ 2 := by
  rw [vQuad, l2Bulk_h1ToL2L, uQuad]
  exact uQuadData.2.1

private lemma l2Left_vQuad : l2Left vQuad = 1 := by
  rw [vQuad, l2Left_h1ToL2L, uQuad]; exact uQuadData.2.2.1

private lemma l2Right_vQuad : l2Right vQuad = 0 := by
  rw [vQuad, l2Right_h1ToL2L, uQuad]; exact uQuadData.2.2.2.1

private lemma l2Bulk_bOp_uQuad_ae :
    (l2Bulk (bOp zero_lt_one uQuad) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ (2 : ℝ) := by
  rw [l2Bulk_bOp, uQuad]
  exact uQuadData.2.2.2.2.2.2

private lemma l2Left_bOp_uQuad : l2Left (bOp zero_lt_one uQuad) = -2 := by
  rw [l2Left_bOp, uQuad]; exact uQuadData.2.2.2.2.1

private lemma l2Right_bOp_uQuad : l2Right (bOp zero_lt_one uQuad) = 0 := by
  rw [l2Right_bOp, uQuad, uQuadData.2.2.2.2.2.1, neg_zero]

private lemma psiLin_quadTime_eq {α : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (hα0 : α 0 = 0)
    (hα'0 : deriv α 0 = 0) :
    let F : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv 2 α p.1 * (1 - p.2) ^ 2 - 2 * α p.1
    let G : ℝ → ℝ := fun t ↦ iteratedDeriv 2 α t + 2 * α t
    have hF_cont : Continuous F :=
      ((hα.continuous_iteratedDeriv 2 (by norm_num)).comp continuous_fst |>.mul
        (((continuous_const.sub continuous_snd).pow 2))).sub
        (continuous_const.mul (hα.continuous.comp continuous_fst))
    have hG_cont : Continuous G :=
      (hα.continuous_iteratedDeriv 2 (by norm_num)).add (continuous_const.mul hα.continuous)
    let W : L2TSpace 2 1 :=
      mkL2T ((memLp_continuous_prod 2 1 F hF_cont).toLp F)
        ((memLp_continuous_interval 0 2 G hG_cont).toLp G)
    psiLin (by norm_num : (0 : ℝ) ≤ 2) zero_lt_one W = α 2 • vQuad := by
  intro F G hF_cont hG_cont W
  have hT0 : (0 : ℝ) ≤ 2 := by norm_num
  have hT_mem : (2 : ℝ) ∈ Icc 0 2 := right_mem_Icc.mpr hT0
  let u₁ : H1Space zero_lt_one := h2ToH1L zero_lt_one uQuad
  let y : ℝ → H1Space zero_lt_one := fun t ↦ α t • u₁
  let y₂ : ℝ → H2Space zero_lt_one := fun t ↦ α t • uQuad
  let y' : ℝ → H1Space zero_lt_one := fun t ↦ deriv α t • u₁
  let y'' : ℝ → L2Space 1 := fun t ↦ iteratedDeriv 2 α t • vQuad
  let f₂ : ℝ → L2Space 1 := fun t ↦ y'' t - bOp zero_lt_one (y₂ t)
  have hα_d : Continuous (deriv α) := hα.continuous_deriv (by norm_num)
  have hα_dd : Continuous (iteratedDeriv 2 α) := hα.continuous_iteratedDeriv 2 (by norm_num)
  have hf₂_cont : Continuous f₂ :=
    (hα_dd.smul continuous_const).sub ((bOp zero_lt_one).continuous.comp (hα.continuous.smul
      continuous_const))
  have hf₂_int : IntegrableOn f₂ (Ioc 0 2) volume :=
    (hf₂_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hcl : IsWaveClassicalSolution 2 zero_lt_one 0 f₂ y y₂ := by
    rw [isWaveClassicalSolution_iff]
    refine ⟨by simp [y, hα0], (hα.continuous.smul continuous_const).continuousOn,
      fun t _ ↦ by simp [y, y₂, u₁, map_smul], y',
      (hα_d.smul continuous_const).continuousOn, by simp [y', hα'0], fun t _ ↦ ?_,
      y'', (hα_dd.smul continuous_const).continuousOn, fun t _ ↦ ⟨?_, by simp [f₂]⟩⟩
    · have hd := ((hα.differentiable (by norm_num)).differentiableAt (x := t)).hasDerivAt
      exact (hd.smul_const u₁).hasDerivWithinAt
    · have hd1 : HasDerivAt (deriv α) (iteratedDeriv 2 α t) t := by
        have hdd : ContDiff ℝ 1 (deriv α) := (contDiff_succ_iff_deriv.mp hα).2.2
        have h := ((hdd.differentiable one_ne_zero).differentiableAt (x := t)).hasDerivAt
        rwa [iteratedDeriv_succ, iteratedDeriv_one]
      have hfn : (fun s ↦ h1ToL2L zero_lt_one (y' s)) = fun s ↦ deriv α s • vQuad :=
        funext fun s ↦ by dsimp only [y', u₁]; rw [map_smul, vQuad]
      rw [hfn]
      convert (hd1.smul_const vQuad).hasDerivWithinAt (s := Icc 0 2)
  have hy2 := hcl.eq_waveMildState zero_lt_one hf₂_int hT_mem
  have hae_f₂ : f₂ =ᵐ[volume.restrict (Ioo 0 2)] forceL2 W := by
    have : SFinite (volume.restrict (Ioo (0 : ℝ) 1)) := sfinite_spatial_ec 1
    have hF_ae := Measure.ae_ae_of_ae_prod (memLp_continuous_prod 2 1 F hF_cont).coeFn_toLp
    have hG_ae := (memLp_continuous_interval 0 2 G hG_cont).coeFn_toLp
    filter_upwards [bulkTimeSlice_ae (l2TFst W), hF_ae, hG_ae] with t hbt hpt hgt
    apply l2Space_ext
    · rw [l2Bulk_forceL2]
      apply Lp.ext
      have hbulk_eq : (l2Bulk (f₂ t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ F (t, x) := by
        filter_upwards [Lp.coeFn_sub (l2Bulk (y'' t)) (l2Bulk (bOp zero_lt_one (y₂ t))),
          Lp.coeFn_smul (iteratedDeriv 2 α t) (l2Bulk vQuad),
          Lp.coeFn_smul (α t) (l2Bulk (bOp zero_lt_one uQuad)),
          l2Bulk_vQuad_ae, l2Bulk_bOp_uQuad_ae] with x hsub hsm1 hsm2 hvq hbuq
        have hsub' : (l2Bulk (f₂ t) : ℝ → ℝ) x =
            (iteratedDeriv 2 α t • l2Bulk vQuad) x - (α t • l2Bulk (bOp zero_lt_one uQuad)) x := by
          have hb1 : l2Bulk (f₂ t) = l2Bulk (y'' t) - l2Bulk (bOp zero_lt_one (y₂ t)) := by
            dsimp only [f₂]; rw [l2Bulk_sub]
          have hb2 : l2Bulk (y'' t) = iteratedDeriv 2 α t • l2Bulk vQuad := by
            dsimp only [y'']; rw [l2Bulk_smul]
          have hb3 : l2Bulk (bOp zero_lt_one (y₂ t)) = α t • l2Bulk (bOp zero_lt_one uQuad) := by
            dsimp only [y₂]; rw [map_smul, l2Bulk_smul]
          rw [hb1, hsub, Pi.sub_apply, hb2, hb3]
        rw [hsub', hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hvq, hbuq]
        ring
      filter_upwards [hbulk_eq, hbt, hpt] with x hx1 hx2 hx3
      rw [hx1, hx2]
      have hW_fst : l2TFst W = (memLp_continuous_prod 2 1 F hF_cont).toLp F := l2TFst_mkL2T _ _
      rw [hW_fst]
      exact hx3.symm
    · rw [l2Left_forceL2]
      have hW_snd : l2TSnd W = (memLp_continuous_interval 0 2 G hG_cont).toLp G := l2TSnd_mkL2T _ _
      rw [hW_snd, hgt]
      dsimp only [f₂, y'', y₂, G]
      rw [l2Left_sub, l2Left_smul, map_smul, l2Left_smul, l2Left_vQuad, l2Left_bOp_uQuad]
      ring
    · rw [l2Right_forceL2]
      dsimp only [f₂, y'', y₂]
      rw [l2Right_sub, l2Right_smul, map_smul, l2Right_smul, l2Right_vQuad, l2Right_bOp_uQuad]
      ring
  have hae_HEn : (fun s ↦ mkHEn (0 : H1Space zero_lt_one) (f₂ s)) =ᵐ[
      volume.restrict (Ioo 0 2)] forceHEn zero_lt_one W := by
    filter_upwards [hae_f₂] with s hs
    apply hEn_ext <;> simp [hs]
  rw [waveMildState_congr_ae zero_lt_one 0 hae_HEn hT_mem] at hy2
  rw [psiLin_apply, ← hy2, map_smul]
  rfl

/-! ### 2. Erratum 1 (`L119`): `D(𝒜) ⊊ ℋ_{en}` -/

/-- **Erratum 1 counterexample (`L119`)**: the state `U = (0, (1, 0, 0)) ∈ ℋ_{en}` does not lie
in `D(𝒜) = ℍ² × ℍ¹` because its velocity component `(1, 0, 0) ∈ 𝕃²` has incompatible interior
value and boundary trace at `x = 0`, confirming `D(𝒜) ⊊ ℋ_{en}` and that `𝒜` is posed on
`ℋ_{en}` rather than `𝕃² → 𝕃²`. -/
theorem not_mem_aDomain_const {l : ℝ} (hl : 0 < l) :
    ∃ v : L2Space l,
      (l2Bulk v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] (fun _ ↦ (1 : ℝ)) ∧
      l2Left v = 0 ∧ l2Right v = 0 ∧
      mkHEn (0 : H1Space hl) v ∉ aDomain hl := by
  let bulkOne : SpatialL2 l :=
    (memLp_continuous_interval 0 l (fun _ ↦ (1 : ℝ)) continuous_const).toLp (fun _ ↦ (1 : ℝ))
  have hbulk_ae : (bulkOne : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] (fun _ ↦ (1 : ℝ)) :=
    (memLp_continuous_interval 0 l (fun _ ↦ (1 : ℝ)) continuous_const).coeFn_toLp
  refine ⟨mkL2 bulkOne 0 0, ?_, l2Left_mkL2 bulkOne 0 0, l2Right_mkL2 bulkOne 0 0, fun hmem ↦ ?_⟩
  · rw [l2Bulk_mkL2]; exact hbulk_ae
  · obtain ⟨_, v, hv⟩ := (mem_aDomain_iff _).1 hmem
    have hsnd : mkL2 bulkOne 0 0 = h1ToL2L hl v := by
      simpa [hEnSnd_mkHEn] using congrArg hEnSnd hv
    have hbulk_eq : W1p.value (h1ToW1pL hl v) = bulkOne := by
      have := congrArg l2Bulk hsnd
      simpa [l2Bulk_mkL2, l2Bulk_h1ToL2L] using this.symm
    have hleft_eq : h1Left v = 0 := by
      have := congrArg l2Left hsnd
      simpa [l2Left_mkL2, l2Left_h1ToL2L] using this.symm
    have hae : W1p.value (h1ToW1pL hl v) =ᵐ[volume.restrict (Ioo 0 l)]
        fun x ↦ ContinuousMap.const (Icc 0 l) (1 : ℝ) (projIcc 0 l hl.le x) := by
      rw [hbulk_eq]
      exact hbulk_ae
    have hrep : W1p.intervalRepresentativeL hl (h1ToW1pL hl v) =
        ContinuousMap.const (Icc 0 l) (1 : ℝ) :=
      (W1p.intervalRepresentativeL_eq_iff hl _ _).2 hae
    have h1 : h1Left v = 1 := by
      rw [h1Left_eq, W1p.intervalTraceL_apply, hrep]
      rfl
    linarith

/-! ### 3. Erratum 2 (`L126–L132`): Section 2 Proposition `(a)` fails for general `𝕃²_T` forcing -/

/-- **Erratum 2 counterexample (`L126–L132`)**: for `T = 2`, initial state `Y₀ = 0 ∈ D(𝒜)`, and
piecewise-constant boundary forcing `W_step = (0, 1_{[1, 2)}) ∈ 𝕃²_T`, no representative `f₂`
agreeing with `forceL2 W_step` a.e. on `(0, 2)` admits a classical solution
`IsWaveClassicalSolution 2 hl 0 f₂ y y₂`. -/
theorem not_exists_waveClassicalSolution_step {l : ℝ} (hl : 0 < l) :
    let gStep : ℝ → ℝ := fun t ↦ if 1 ≤ t then 1 else 0
    have hg_mem : MemLp gStep 2 (volume.restrict (Ioo (0 : ℝ) 2)) := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 2)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have hm : Measurable gStep :=
        Measurable.ite measurableSet_Ici measurable_const measurable_const
      refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_)
      dsimp only [gStep]
      split_ifs <;> norm_num
    let W_step : L2TSpace 2 l := mkL2T 0 (hg_mem.toLp gStep)
    ∀ f₂ : ℝ → L2Space l, f₂ =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] forceL2 W_step →
      ¬ ∃ y : ℝ → H1Space hl, ∃ y₂ : ℝ → H2Space hl,
        IsWaveClassicalSolution 2 hl 0 f₂ y y₂ := by
  intro gStep hg_mem W_step f₂ hf₂_ae ⟨y, y₂, hcl⟩
  rw [isWaveClassicalSolution_iff] at hcl
  obtain ⟨_, hy₂_cont, _, _, _, _, _, y'', hy''_cont, hy''_eq⟩ := hcl
  have hf₂_eq : EqOn f₂ (fun t ↦ y'' t - bOp hl (y₂ t)) (Icc 0 2) := fun t ht ↦ by
    have := (hy''_eq t ht).2
    exact eq_sub_of_add_eq' this.symm
  have hf₂_cont : ContinuousOn f₂ (Icc 0 2) :=
    (hy''_cont.sub ((bOp hl).continuous.comp_continuousOn hy₂_cont)).congr fun t ht ↦ hf₂_eq ht
  let ψ : ℝ → ℝ := fun t ↦ l2Left (f₂ t)
  have hψ_cont : ContinuousOn ψ (Icc 0 2) := by
    have hψ_eq : ψ = fun t ↦ l2LeftL l (f₂ t) := funext fun t ↦ (l2LeftL_apply (f₂ t)).symm
    rw [hψ_eq]
    exact (l2LeftL l).continuous.comp_continuousOn hf₂_cont
  have hψ_ae : ψ =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] gStep := by
    filter_upwards [hf₂_ae, hg_mem.coeFn_toLp] with t ht1 ht2
    dsimp only [ψ]
    rw [ht1, l2Left_forceL2, l2TSnd_mkL2T, ht2]
  have hψ_zero : EqOn ψ (fun _ ↦ (0 : ℝ)) (Ioo 0 1) := by
    have h0 : ψ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      have hr : ψ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] gStep :=
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (by norm_num : (1 : ℝ) ≤ 2))
          hψ_ae
      filter_upwards [hr, ae_restrict_mem measurableSet_Ioo] with t ht hmt
      rw [ht]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hmt.2)
    exact Measure.eqOn_open_of_ae_eq h0 isOpen_Ioo
      (hψ_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num))))
      continuousOn_const
  have hψ_one : EqOn ψ (fun _ ↦ (1 : ℝ)) (Ioo 1 2) := by
    have h1 : ψ =ᵐ[volume.restrict (Ioo (1 : ℝ) 2)] fun _ ↦ (1 : ℝ) := by
      have hr : ψ =ᵐ[volume.restrict (Ioo (1 : ℝ) 2)] gStep :=
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1))
          hψ_ae
      filter_upwards [hr, ae_restrict_mem measurableSet_Ioo] with t ht hmt
      rw [ht]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hmt.1.le h
    exact Measure.eqOn_open_of_ae_eq h1 isOpen_Ioo
      (hψ_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)))
      continuousOn_const
  let xL : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let xR : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 2)
  have hxL_mem : ∀ n, xL n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by dsimp [xL]; linarith, by dsimp [xL]; linarith⟩
  have hxR_mem : ∀ n, xR n ∈ Ioo (1 : ℝ) 2 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by dsimp [xR]; linarith, by dsimp [xR]; linarith⟩
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hxL_lim : Tendsto xL atTop (𝓝 1) := by
    simpa only [xL, sub_zero] using tendsto_const_nhds.sub hinv
  have hxR_lim : Tendsto xR atTop (𝓝 1) := by
    simpa only [xR, add_zero] using tendsto_const_nhds.add hinv
  have hcont1 : ContinuousWithinAt ψ (Icc 0 2) 1 := hψ_cont 1 (by norm_num)
  have hL_lim : Tendsto (fun n ↦ ψ (xL n)) atTop (𝓝 (ψ 1)) :=
    hcont1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxL_lim
      (Eventually.of_forall fun n ↦
        Ioo_subset_Icc_self (Ioo_subset_Ioo_right (by norm_num) (hxL_mem n))))
  have hR_lim : Tendsto (fun n ↦ ψ (xR n)) atTop (𝓝 (ψ 1)) :=
    hcont1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxR_lim
      (Eventually.of_forall fun n ↦
        Ioo_subset_Icc_self (Ioo_subset_Ioo_left (by norm_num) (hxR_mem n))))
  have hL0 : Tendsto (fun n ↦ ψ (xL n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ (hψ_zero (hxL_mem n)).symm
  have hR1 : Tendsto (fun n ↦ ψ (xR n)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ (hψ_one (hxR_mem n)).symm
  have h0_eq : ψ 1 = 0 := tendsto_nhds_unique hL_lim hL0
  have h1_eq : ψ 1 = 1 := tendsto_nhds_unique hR_lim hR1
  linarith

/-! ### 4. Section 3 Lemma `lemma3.2` (`L285–L302`): vanishing energy `ℒ(t) = 0` for nonzero `δW` -/

/-- **Section 3 `lemma3.2` proof-step witness (`L285–L302`)**: there exists nonzero forcing
`δW ∈ 𝕃²_2` supported on `[1, 2)` whose sensitivity energy `ℒ²(t) = waveSemiEnergy (δY t)`
vanishes identically on `[0, 1]`, showing that dividing by `ℒ(t)` on `(0, T)` is invalid without
the perturbation `η > 0`. -/
theorem exists_nonzero_forcing_vanishing_waveSemiEnergy {l : ℝ} (hl : 0 < l) :
    ∃ δW : L2TSpace 2 l, δW ≠ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, waveSemiEnergy (waveMildState hl 0 (forceHEn hl δW) t) = 0 := by
  let gStep : ℝ → ℝ := fun t ↦ if 1 ≤ t then 1 else 0
  have hg_mem : MemLp gStep 2 (volume.restrict (Ioo (0 : ℝ) 2)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 2)) := isFiniteMeasure_Ioo_ec 0 2
    have hm : Measurable gStep := Measurable.ite measurableSet_Ici measurable_const measurable_const
    refine MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_)
    dsimp only [gStep]
    split_ifs <;> norm_num
  let δW : L2TSpace 2 l := mkL2T 0 (hg_mem.toLp gStep)
  refine ⟨δW, ?_, fun t ht ↦ ?_⟩
  · intro h0
    have hsnd : (l2TSnd δW : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] 0 := by
      rw [h0, l2TSnd_zero]
      exact Lp.coeFn_zero ℝ 2 _
    have hg0 : gStep =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] 0 := by
      filter_upwards [hsnd, hg_mem.coeFn_toLp] with t ht1 ht2
      have hW_snd : l2TSnd δW = hg_mem.toLp gStep := l2TSnd_mkL2T _ _
      rw [hW_snd] at ht1
      exact ht2.symm.trans ht1
    have h12 : (ae (volume.restrict (Ioo (1 : ℝ) 2))).NeBot :=
      ae_restrict_neBot.2 (by simp)
    have hr := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1)) hg0
    obtain ⟨t, ht0, htm⟩ := (hr.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hval : gStep t = 1 := ite_eq_left_iff.mpr fun h ↦ absurd htm.1.le h
    have hzero : gStep t = 0 := ht0
    linarith
  · have hae : forceHEn hl δW =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
      have hae2 := ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right (by norm_num : (1 : ℝ) ≤ 2)) hg_mem.coeFn_toLp
      have hbt2 := ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right (by norm_num : (1 : ℝ) ≤ 2))
        (bulkTimeSlice_zero_ae (T := 2) (l := l))
      filter_upwards [hae2, hbt2, ae_restrict_mem measurableSet_Ioo] with s hs hb hms
      apply hEn_ext
      · rw [hEnFst_forceHEn, Pi.zero_apply, hEnFst_zero]
      · rw [hEnSnd_forceHEn, Pi.zero_apply, hEnSnd_zero]
        apply l2Space_ext
        · rw [l2Bulk_forceL2, l2Bulk_zero]
          have hW_fst : l2TFst δW = 0 := l2TFst_mkL2T _ _
          rw [hW_fst]
          exact hb
        · rw [l2Left_forceL2, l2Left_zero]
          have hW_snd : l2TSnd δW = hg_mem.toLp gStep := l2TSnd_mkL2T _ _
          rw [hW_snd, hs]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hms.2)
        · rw [l2Right_forceL2, l2Right_zero]
    rw [waveMildState_congr_ae hl 0 hae ht, waveMildState_zero_zero, waveSemiEnergy_def]
    simp

/-! ### 5. Erratum 3 (`L457–L475`): Section 3 gradient-descent lemma counterexamples -/

/-- **Erratum 3a counterexample (`L457–L475`)**: for `T = 2, l = 1`, `U_ad = [0, 1] × [0, 1]`,
`W₀ = 0 ∈ U_ad`, and the constant velocity target `YTd = (-1, -1, -1) ∈ 𝕃²`, the unprojected
iteration `\eqref{2eq2.43}` leaves `U_ad` at step `k = 1` for EVERY constant step size `α > 0`
(in particular `α = 1 / L_T`). -/
theorem gdSeq_one_not_mem_admissibleSet :
    let hT : (0 : ℝ) ≤ 2 := by norm_num
    let hl : (0 : ℝ) < 1 := zero_lt_one
    ∃ YTd : L2Space 1,
      (l2Bulk YTd : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] (fun _ ↦ (-1 : ℝ)) ∧
      l2Left YTd = -1 ∧ l2Right YTd = -1 ∧
      (0 : L2TSpace 2 1) ∈ admissibleSet 2 1 0 1 0 1 ∧
      ∀ {α : ℝ}, 0 < α →
        gdSeq hT hl 0 YTd 0 α 1 ∉ admissibleSet 2 1 0 1 0 1 := by
  intro hT hl
  refine ⟨-(vConstOne hl), ?_, ?_, ?_, ?_, fun {α} hα hmem ↦ ?_⟩
  · filter_upwards [Lp.coeFn_neg (l2Bulk (vConstOne hl)), l2Bulk_vConstOne_ae hl] with x hneg h1
    rw [l2Bulk_neg, hneg, Pi.neg_apply, h1]
  · rw [l2Left_neg, l2Left_vConstOne]
  · rw [l2Right_neg, l2Right_vConstOne]
  · rw [mem_admissibleSet_iff]
    refine ⟨?_, ?_⟩
    · rw [l2TFst_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2
        ((volume.restrict (Ioo (0 : ℝ) 2)).prod (volume.restrict (Ioo (0 : ℝ) 1)))] with p hp
      rw [hp]
      norm_num
    · rw [l2TSnd_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 2))] with t ht
      rw [ht]
      norm_num
  · rw [gdSeq_succ, gdSeq_zero, zero_sub] at hmem
    have hgrad := gradJ_zero_neg_smul_vConstOne hT hl 1
    dsimp only at hgrad
    rw [one_smul] at hgrad
    have hsnd_grad : (l2TSnd (gradJ hT hl 0 (-(vConstOne hl)) 0) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 2)] fun t ↦ 2 - t := by
      rw [hgrad]
      filter_upwards [l2TSnd_h1CurveToL2T_ae hT hl _ _] with t ht
      rw [ht, h1Left_smul, one_mul, uConstOne, (uConstOneData hl).2.2.1, mul_one]
    have hsnd_neg : (l2TSnd (-(α • gradJ hT hl 0 (-(vConstOne hl)) 0)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 2)] fun t ↦ -(α * (2 - t)) := by
      filter_upwards [Lp.coeFn_neg (α • l2TSnd (gradJ hT hl 0 (-(vConstOne hl)) 0)),
        Lp.coeFn_smul α (l2TSnd (gradJ hT hl 0 (-(vConstOne hl)) 0)), hsnd_grad]
        with t hneg hsm hgr
      rw [l2TSnd_neg, l2TSnd_smul]
      rw [hneg, Pi.neg_apply, hsm, Pi.smul_apply, smul_eq_mul, hgr]
    have hmem2 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 2)),
        0 ≤ (l2TSnd (-(α • gradJ hT hl 0 (-(vConstOne hl)) 0)) : ℝ → ℝ) t := by
      filter_upwards [(mem_admissibleSet_iff.mp hmem).2] with t ht
      exact ht.1
    have hne : (ae (volume.restrict (Ioo (0 : ℝ) 2))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨t, ⟨ht0, htn⟩, htm⟩ :=
      ((hmem2.and hsnd_neg).and (ae_restrict_mem measurableSet_Ioo)).exists
    rw [htn] at ht0
    have hpos_val : 0 < α * (2 - t) := mul_pos hα (sub_pos.mpr htm.2)
    linarith

/-- **Erratum 3b counterexample (`L462`)**: for `T = 2, l = 1`, `U_ad = [0, 1] × [0, 1]`, and
`YTd = (-1, -1, -1) ∈ 𝕃²`, `W_* = 0` is a constrained quasi-solution (`IsMinOn costJ U_ad 0`, so
projected gradient descent starting at `0` is identically `0`), yet `gradJ 0 ≠ 0`, refuting
`lim_{k → ∞} ‖𝒥'(W_k)‖ = 0` on constrained iterates. -/
theorem isMinOn_zero_admissibleSet_and_gradJ_ne_zero :
    let hT : (0 : ℝ) ≤ 2 := by norm_num
    let hl : (0 : ℝ) < 1 := zero_lt_one
    let Uad := admissibleSet 2 1 0 1 0 1
    ∃ YTd : L2Space 1,
      (l2Bulk YTd : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] (fun _ ↦ (-1 : ℝ)) ∧
      l2Left YTd = -1 ∧ l2Right YTd = -1 ∧
      (0 : L2TSpace 2 1) ∈ Uad ∧
      IsMinOn (costJ 2 hl 0 YTd) Uad 0 ∧
      gradJ hT hl 0 YTd 0 ≠ 0 ∧
      (∀ α : ℝ, 0 < α → ∀ k : ℕ, projGdSeq hT hl 0 YTd Uad 0 α k = 0) := by
  intro hT hl Uad
  let YTd : L2Space 1 := -(vConstOne hl)
  have hmem0 : (0 : L2TSpace 2 1) ∈ Uad := gdSeq_one_not_mem_admissibleSet.choose_spec.2.2.2.1
  have hvar : ∀ W ∈ Uad, 0 ≤ ⟪gradJ hT hl 0 YTd 0, W - 0⟫_ℝ := fun W hW ↦ by
    rw [sub_zero]
    obtain ⟨hW1, hW2⟩ := mem_admissibleSet_iff.mp hW
    have h1 : ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) 2)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
        0 ≤ l2TFst W p := by
      filter_upwards [hW1] with p hp; exact hp.1
    have h2 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 2)), 0 ≤ l2TSnd W t := by
      filter_upwards [hW2] with t ht; exact ht.1
    have hge := inner_gradJ_zero_neg_smul_vConstOne_ge hT hl 1 zero_le_one h1 h2
    rw [one_smul] at hge
    change 0 ≤ ⟪gradJ hT hl 0 (-(vConstOne hl)) 0, W⟫_ℝ
    linarith
  have hmin0 : IsMinOn (costJ 2 hl 0 YTd) Uad 0 :=
    (isMinOn_costJ_iff_forall_inner_gradJ_nonneg hT hl 0 YTd
      (convex_admissibleSet 2 1 0 1 0 1) hmem0).mpr hvar
  have hne : gradJ hT hl 0 YTd 0 ≠ 0 := by
    intro h0
    let W1 := mkL2T
      ((memLp_continuous_prod 2 1 (fun _ ↦ (1 : ℝ)) continuous_const).toLp _)
      ((memLp_continuous_interval 0 2 (fun _ ↦ (1 : ℝ)) continuous_const).toLp _)
    have h1 : ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) 2)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
        (1 : ℝ) ≤ l2TFst W1 p := by
      rw [l2TFst_mkL2T]
      filter_upwards [(memLp_continuous_prod 2 1 (fun _ ↦ (1 : ℝ))
        continuous_const).coeFn_toLp] with p hp
      rw [hp]
    have h2 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 2)), (1 : ℝ) ≤ l2TSnd W1 t := by
      rw [l2TSnd_mkL2T]
      filter_upwards [(memLp_continuous_interval 0 2 (fun _ ↦ (1 : ℝ))
        continuous_const).coeFn_toLp] with t ht
      rw [ht]
    have hge := inner_gradJ_zero_neg_smul_vConstOne_ge hT hl 1 zero_le_one h1 h2
    rw [one_smul] at hge
    change gradJ hT hl 0 (-(vConstOne hl)) 0 = 0 at h0
    rw [h0, inner_zero_left] at hge
    linarith
  refine ⟨YTd, ?_, ?_, ?_, hmem0, hmin0, hne, fun α hα k ↦ ?_⟩
  · filter_upwards [Lp.coeFn_neg (l2Bulk (vConstOne hl)), l2Bulk_vConstOne_ae hl] with x hneg h1
    rw [l2Bulk_neg, hneg, Pi.neg_apply, h1]
  · rw [l2Left_neg, l2Left_vConstOne]
  · rw [l2Right_neg, l2Right_vConstOne]
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [projGdSeq_succ, ih,
        ← TauCeti.projGradStep_apply (Metric.nearestPointProj Uad) (gradJ hT hl 0 YTd) α 0]
      have hcl := isClosed_admissibleSet 2 1 0 1 0 1
      have hcv := convex_admissibleSet 2 1 0 1 0 1
      have hp := isConvexProj_nearestPointProj ⟨0, hmem0⟩ hcl hcv
      exact (TauCeti.projGradStep_eq_self_iff_isMinOn hcv hp
        (convexOn_costJ hT hl 0 YTd) hmem0 (hasFDerivAt_costJ hT hl 0 YTd 0) hα).mpr hmin0

private lemma inner_gradJ_zero_zero_eq {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (W Z : L2TSpace T l) :
    ⟪gradJ hT hl 0 0 W, Z⟫_ℝ = ⟪psiLin hT hl W, psiLin hT hl Z⟫_ℝ := by
  have hid := costJ_add_sub_eq_inner_adjoint hT hl 0 0 W Z
  have hsq : costJ T hl 0 0 (W + Z) - costJ T hl 0 0 W =
      ⟪psiLin hT hl W, psiLin hT hl Z⟫_ℝ + (1 / 2 : ℝ) * ‖psiLin hT hl Z‖ ^ 2 := by
    have hp : ∀ X : L2TSpace T l, psiFull T hl 0 X = psiLin hT hl X := fun X ↦ by
      rw [psiFull_eq_add_psiLin hT hl 0 X, map_zero, hEnFst_zero, map_zero, zero_add]
    rw [costJ_def, costJ_def, hp (W + Z), hp W, sub_zero, sub_zero, map_add, norm_add_sq_real]
    ring
  rw [gradJ_eq_adjointControl]
  linarith

private lemma gradJ_zero_zero_sub_smul {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (W₁ W₂ : L2TSpace T l) (α : ℝ) :
    gradJ hT hl 0 0 (W₁ - α • W₂) = gradJ hT hl 0 0 W₁ - α • gradJ hT hl 0 0 W₂ := by
  have hinner : ∀ Z : L2TSpace T l,
      ⟪gradJ hT hl 0 0 (W₁ - α • W₂) - (gradJ hT hl 0 0 W₁ - α • gradJ hT hl 0 0 W₂), Z⟫_ℝ =
        0 := fun Z ↦ by
    rw [inner_sub_left, inner_sub_left, inner_smul_left, conj_trivial,
      inner_gradJ_zero_zero_eq, inner_gradJ_zero_zero_eq, inner_gradJ_zero_zero_eq,
      map_sub, map_smul, inner_sub_left, inner_smul_left, conj_trivial, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner _))

/-- **Erratum 3c counterexample on `costJ` (`L460–L468`)**: for `T = 2, l = 1, Y₀ = 0, YTd = 0`,
and initial control `W₀ = (1, 1) ∈ U_ad = [0, 1] × [0, 1]`, there exists a constant step size
`α_* > 0` such that `(costJ ... (gdSeq ... W₀ α_* k))` is NOT monotone decreasing at either `k = 0`
or `k = 1`, and the `k = 1` step inequality `‖W_2 - W_1‖² ≤ (2 / L_T)(𝒥(W_1) - 𝒥(W_2))` fails. -/
theorem exists_alpha_costJ_gdSeq_not_antitone_and_step_fail :
    let hT : (0 : ℝ) ≤ 2 := by norm_num
    let hl : (0 : ℝ) < 1 := zero_lt_one
    ∃ W₀ : L2TSpace 2 1,
      (l2TFst W₀ : ℝ × ℝ → ℝ) =ᵐ[(volume.restrict (Ioo 0 2)).prod (volume.restrict (Ioo 0 1))]
        (fun _ ↦ (1 : ℝ)) ∧
      (l2TSnd W₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 2)] (fun _ ↦ (1 : ℝ)) ∧
      W₀ ∈ admissibleSet 2 1 0 1 0 1 ∧
      ∃ α : ℝ, 0 < α ∧
        costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 0) < costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 1) ∧
        costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 1) < costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 2) ∧
        (2 / lipConst 2 1) *
          (costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 1) - costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 2)) <
          ‖gdSeq hT hl 0 0 W₀ α 2 - gdSeq hT hl 0 0 W₀ α 1‖ ^ 2 := by
  intro hT hl
  let W₀ : L2TSpace 2 1 := mkL2T
    ((memLp_continuous_prod 2 1 (fun _ ↦ (1 : ℝ)) continuous_const).toLp _)
    ((memLp_continuous_interval 0 2 (fun _ ↦ (1 : ℝ)) continuous_const).toLp _)
  have hW₀_fst : (l2TFst W₀ : ℝ × ℝ → ℝ) =ᵐ[
      (volume.restrict (Ioo 0 2)).prod (volume.restrict (Ioo 0 1))] (fun _ ↦ (1 : ℝ)) := by
    rw [l2TFst_mkL2T]
    exact (memLp_continuous_prod 2 1 (fun _ ↦ (1 : ℝ)) continuous_const).coeFn_toLp
  have hW₀_snd : (l2TSnd W₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 2)] (fun _ ↦ (1 : ℝ)) := by
    rw [l2TSnd_mkL2T]
    exact (memLp_continuous_interval 0 2 (fun _ ↦ (1 : ℝ)) continuous_const).coeFn_toLp
  have hmem : W₀ ∈ admissibleSet 2 1 0 1 0 1 := by
    rw [mem_admissibleSet_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hW₀_fst] with p hp; rw [hp]; norm_num
    · filter_upwards [hW₀_snd] with t ht; rw [ht]; norm_num
  have hpsi_ne : psiLin hT hl W₀ ≠ 0 := by
    intro h0
    have h1 : ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) 2)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
        (1 : ℝ) ≤ l2TFst W₀ p := by
      filter_upwards [hW₀_fst] with p hp; rw [hp]
    have h2 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 2)), (1 : ℝ) ≤ l2TSnd W₀ t := by
      filter_upwards [hW₀_snd] with t ht; rw [ht]
    have hge := inner_gradJ_zero_neg_smul_vConstOne_ge hT hl 1 zero_le_one h1 h2
    rw [one_smul] at hge
    have hpair : ⟪gradJ hT hl 0 (-(vConstOne hl)) 0, W₀⟫_ℝ = ⟪vConstOne hl, psiLin hT hl W₀⟫_ℝ := by
      have hid := costJ_add_sub_eq_inner_adjoint hT hl 0 (-(vConstOne hl)) 0 W₀
      have hdiff : costJ 2 hl 0 (-(vConstOne hl)) W₀ - costJ 2 hl 0 (-(vConstOne hl)) 0 =
          ⟪vConstOne hl, psiLin hT hl W₀⟫_ℝ + (1 / 2 : ℝ) * ‖psiLin hT hl W₀‖ ^ 2 := by
        rw [costJ_def, costJ_def, psiFull_eq_add_psiLin hT hl 0 W₀, psiFull_zero_zero_eq hT hl,
          map_zero, hEnFst_zero, map_zero, zero_add, sub_neg_eq_add, zero_sub, norm_neg,
          norm_add_sq_real, real_inner_comm (psiLin hT hl W₀) (vConstOne hl)]
        simp only [norm_neg]
        ring
      rw [zero_add, ← gradJ_eq_adjointControl] at hid
      linarith
    rw [hpair, h0, inner_zero_right] at hge
    linarith
  let g₀ : L2TSpace 2 1 := gradJ hT hl 0 0 W₀
  have hg₀_ne : g₀ ≠ 0 := fun h ↦ by
    have hsq : ‖psiLin hT hl W₀‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_gradJ_zero_zero_eq, show gradJ hT hl 0 0 W₀ = g₀
        from rfl, h, inner_zero_left]
    exact hpsi_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let pg₀ : L2Space 1 := psiLin hT hl g₀
  have hpg₀_ne : pg₀ ≠ 0 := fun h ↦ by
    have hsq : ‖g₀‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪gradJ hT hl 0 0 W₀, g₀⟫_ℝ = 0
      rw [inner_gradJ_zero_zero_eq, show psiLin hT hl g₀ = pg₀ from rfl, h, inner_zero_right]
    exact hg₀_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let h₀ : L2TSpace 2 1 := gradJ hT hl 0 0 g₀
  have hh₀_ne : h₀ ≠ 0 := fun h ↦ by
    have hsq : ‖pg₀‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪psiLin hT hl g₀, psiLin hT hl g₀⟫_ℝ = 0
      rw [← inner_gradJ_zero_zero_eq, show gradJ hT hl 0 0 g₀ = h₀ from rfl, h, inner_zero_left]
    exact hpg₀_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let ph₀ : L2Space 1 := psiLin hT hl h₀
  have hph₀_ne : ph₀ ≠ 0 := fun h ↦ by
    have hsq : ‖h₀‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪gradJ hT hl 0 0 g₀, h₀⟫_ℝ = 0
      rw [inner_gradJ_zero_zero_eq, show psiLin hT hl h₀ = ph₀ from rfl, h, inner_zero_right]
    exact hh₀_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hpg₀_pos : 0 < ‖pg₀‖ := norm_pos_iff.mpr hpg₀_ne
  have hph₀_pos : 0 < ‖ph₀‖ := norm_pos_iff.mpr hph₀_ne
  let α : ℝ := 1 + 2 * ‖g₀‖ ^ 2 / ‖pg₀‖ ^ 2 + 2 * ‖pg₀‖ / ‖ph₀‖ +
    8 * (‖g₀‖ + ‖h₀‖) ^ 2 / ‖ph₀‖ ^ 2
  have hα_pos : 0 < α := by positivity
  have hα_1 : 1 ≤ α := by
    have : 0 ≤ 2 * ‖g₀‖ ^ 2 / ‖pg₀‖ ^ 2 + 2 * ‖pg₀‖ / ‖ph₀‖ +
        8 * (‖g₀‖ + ‖h₀‖) ^ 2 / ‖ph₀‖ ^ 2 := by positivity
    dsimp [α]; linarith
  have hα_0 : 2 * ‖g₀‖ ^ 2 / ‖pg₀‖ ^ 2 < α := by
    have : 0 < 1 + 2 * ‖pg₀‖ / ‖ph₀‖ + 8 * (‖g₀‖ + ‖h₀‖) ^ 2 / ‖ph₀‖ ^ 2 := by positivity
    dsimp [α]; linarith
  have hα_half : 2 * ‖pg₀‖ / ‖ph₀‖ ≤ α := by
    have : 0 ≤ 1 + 2 * ‖g₀‖ ^ 2 / ‖pg₀‖ ^ 2 + 8 * (‖g₀‖ + ‖h₀‖) ^ 2 / ‖ph₀‖ ^ 2 := by positivity
    dsimp [α]; linarith
  have hα_dom : 8 * (‖g₀‖ + ‖h₀‖) ^ 2 / ‖ph₀‖ ^ 2 < α := by
    have : 0 < 1 + 2 * ‖g₀‖ ^ 2 / ‖pg₀‖ ^ 2 + 2 * ‖pg₀‖ / ‖ph₀‖ := by positivity
    dsimp [α]; linarith
  have hstep0 : costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 0) <
      costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 1) := by
    rw [gdSeq_zero, gdSeq_succ, gdSeq_zero]
    have hls := lineSearchObj_eq hT hl 0 0 W₀ α
    rw [lineSearchObj_def] at hls
    have hmul : 2 * ‖g₀‖ ^ 2 < α * ‖pg₀‖ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hpg₀_pos)).mp hα_0
    change _ < costJ 2 hl 0 0 (W₀ - α • g₀)
    rw [hls]
    change costJ 2 hl 0 0 W₀ < costJ 2 hl 0 0 W₀ - α * ‖g₀‖ ^ 2 + α ^ 2 / 2 * ‖pg₀‖ ^ 2
    nlinarith [mul_pos hα_pos (sub_pos.mpr hmul)]
  let W₁ := gdSeq hT hl 0 0 W₀ α 1
  let g₁ := gradJ hT hl 0 0 W₁
  let pg₁ := psiLin hT hl g₁
  have hg₁_eq : g₁ = g₀ - α • h₀ := by
    dsimp only [g₁, W₁]
    rw [gdSeq_succ, gdSeq_zero]
    exact gradJ_zero_zero_sub_smul hT hl W₀ g₀ α
  have hpg₁_eq : pg₁ = pg₀ - α • ph₀ := by
    rw [show pg₁ = psiLin hT hl g₁ from rfl, hg₁_eq, map_sub, map_smul]
  have hnorm_pg₁_ge : (α / 2) * ‖ph₀‖ ≤ ‖pg₁‖ := by
    have hrev : α * ‖ph₀‖ - ‖pg₀‖ ≤ ‖pg₁‖ := by
      have htri : ‖α • ph₀‖ - ‖pg₀‖ ≤ ‖α • ph₀ - pg₀‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev (α • ph₀) pg₀, norm_smul, Real.norm_of_nonneg hα_pos.le] at htri
      rwa [← hpg₁_eq] at htri
    have h2 : ‖pg₀‖ ≤ (α / 2) * ‖ph₀‖ := by
      have hm := (div_le_iff₀ hph₀_pos).mp hα_half
      linarith
    linarith
  have hnorm_g₁_le : ‖g₁‖ ≤ α * (‖g₀‖ + ‖h₀‖) := by
    have htri : ‖g₁‖ ≤ ‖g₀‖ + ‖α • h₀‖ := by
      rw [hg₁_eq]; exact norm_sub_le g₀ (α • h₀)
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le] at htri
    have h1g : ‖g₀‖ ≤ α * ‖g₀‖ := le_mul_of_one_le_left (norm_nonneg _) hα_1
    linarith
  have hstep1 : costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 1) <
      costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 2) := by
    rw [gdSeq_succ hT hl 0 0 W₀ α 1]
    change costJ 2 hl 0 0 W₁ < costJ 2 hl 0 0 (W₁ - α • g₁)
    have hls := lineSearchObj_eq hT hl 0 0 W₁ α
    rw [lineSearchObj_def] at hls
    rw [hls]
    have hsq1 : (α / 2 * ‖ph₀‖) ^ 2 ≤ ‖pg₁‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm_pg₁_ge 2
    have hsq2 : ‖g₁‖ ^ 2 ≤ (α * (‖g₀‖ + ‖h₀‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_g₁_le 2
    have hdom : (‖g₀‖ + ‖h₀‖) ^ 2 < (α / 8) * ‖ph₀‖ ^ 2 := by
      have hm := (div_lt_iff₀ (sq_pos_of_pos hph₀_pos)).mp hα_dom
      linarith
    have hlt_sq : α * ‖g₁‖ ^ 2 < (α ^ 2 / 2) * ‖pg₁‖ ^ 2 := by
      calc α * ‖g₁‖ ^ 2
          ≤ α * (α * (‖g₀‖ + ‖h₀‖)) ^ 2 := mul_le_mul_of_nonneg_left hsq2 hα_pos.le
        _ = α ^ 3 * (‖g₀‖ + ‖h₀‖) ^ 2 := by ring
        _ < α ^ 3 * ((α / 8) * ‖ph₀‖ ^ 2) :=
            mul_lt_mul_of_pos_left hdom (pow_pos hα_pos 3)
        _ = (α ^ 2 / 2) * (α / 2 * ‖ph₀‖) ^ 2 := by ring
        _ ≤ (α ^ 2 / 2) * ‖pg₁‖ ^ 2 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
    change costJ 2 hl 0 0 W₁ < costJ 2 hl 0 0 W₁ - α * ‖g₁‖ ^ 2 + α ^ 2 / 2 * ‖pg₁‖ ^ 2
    linarith
  refine ⟨W₀, hW₀_fst, hW₀_snd, hmem, α, hα_pos, hstep0, hstep1, ?_⟩
  have hL : 0 < lipConst 2 1 := lipConst_pos (by norm_num) hl
  have hrhs_neg : (2 / lipConst 2 1) *
      (costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 1) - costJ 2 hl 0 0 (gdSeq hT hl 0 0 W₀ α 2)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hstep1)
  exact hrhs_neg.trans_le (sq_nonneg _)

/-- **Erratum 3c divergence witness (`L457–L475`)**: even on the `L_T`-smooth convex function
`φ(W) = (L_T / 2) ‖W‖²` on `𝕃²_T`, constant-step gradient descent with `α_* = 3 / L_T` diverges
from every `W₀ ≠ 0`. -/
theorem not_exists_tendsto_constStep_lipQuad {T l : ℝ} (hT : 0 < T) (hl : 0 < l)
    {W₀ : L2TSpace T l} (hW₀ : W₀ ≠ 0) :
    let L := lipConst T l
    let φ : L2TSpace T l → ℝ := fun W ↦ (L / 2) * ‖W‖ ^ 2
    let g : L2TSpace T l → L2TSpace T l := fun W ↦ L • W
    ConvexOn ℝ Set.univ φ ∧ HasLipschitzGrad L φ g ∧
      ¬ ∃ Wlim : L2TSpace T l,
        Tendsto (fun k ↦ (fun W ↦ W - (3 / L) • g W)^[k] W₀) atTop (𝓝 Wlim) := by
  intro L φ g
  have hL : 0 < L := lipConst_pos hT hl
  refine ⟨convexOn_half_mul_norm_sq hL.le, hasLipschitzGrad_half_mul_norm_sq hL.le, ?_⟩
  have hdiv := not_exists_tendsto_projGradIter_half_mul_norm_sq_three_div (H := L2TSpace T l)
    hL hW₀
  have hstep : projGradStep id g (3 / L) = fun W ↦ W - (3 / L) • g W :=
    funext fun W ↦ projGradStep_apply id g (3 / L) W
  dsimp only [g] at hstep ⊢
  simpa only [hstep] using hdiv

/-- **Erratum 3c step-bound failure inside `(1 / L_T, 2 / L_T)` (`L466`)**: even for a convergent
step size `α = 3 / (2 L_T) ∈ (1 / L_T, 2 / L_T)` on `φ(W) = (L_T / 2) ‖W‖²`, the inequality
`‖W_{k+1} - W_k‖² ≤ (2 / L_T)(φ(W_k) - φ(W_{k+1}))` fails at `k = 1` for every `W₀ ≠ 0`. -/
theorem not_step_bound_constStep_lipQuad {T l : ℝ} (hT : 0 < T) (hl : 0 < l)
    {W₀ : L2TSpace T l} (hW₀ : W₀ ≠ 0) :
    let L := lipConst T l
    let φ : L2TSpace T l → ℝ := fun W ↦ (L / 2) * ‖W‖ ^ 2
    let g : L2TSpace T l → L2TSpace T l := fun W ↦ L • W
    let Wseq : ℕ → L2TSpace T l := fun k ↦ (fun W ↦ W - (3 / (2 * L)) • g W)^[k] W₀
    (2 / L) * (φ (Wseq 1) - φ (Wseq 2)) < ‖Wseq 2 - Wseq 1‖ ^ 2 := by
  intro L φ g Wseq
  have hL : 0 < L := lipConst_pos hT hl
  have heq_step : ∀ W : L2TSpace T l, W - (3 / (2 * L)) • g W = (-1 / 2 : ℝ) • W := fun W ↦ by
    dsimp only [g]
    rw [smul_smul, show (3 / (2 * L)) * L = 3 / 2 by field_simp [hL.ne']]
    calc W - (3 / 2 : ℝ) • W = (1 : ℝ) • W - (3 / 2 : ℝ) • W := by rw [one_smul]
      _ = ((1 : ℝ) - 3 / 2) • W := (sub_smul _ _ W).symm
      _ = (-1 / 2 : ℝ) • W := by norm_num
  have hW1 : Wseq 1 = (-1 / 2 : ℝ) • W₀ := by simp [Wseq, heq_step]
  have hW2 : Wseq 2 = (1 / 4 : ℝ) • W₀ := by
    simp only [Wseq, Function.iterate_succ_apply', heq_step, smul_smul]
    norm_num
  have hdiff : Wseq 2 - Wseq 1 = (3 / 4 : ℝ) • W₀ := by
    rw [hW2, hW1, ← sub_smul]
    norm_num
  have hnorm1 : ‖Wseq 1‖ ^ 2 = (1 / 4 : ℝ) * ‖W₀‖ ^ 2 := by
    rw [hW1, norm_smul, Real.norm_eq_abs, mul_pow]
    norm_num
  have hnorm2 : ‖Wseq 2‖ ^ 2 = (1 / 16 : ℝ) * ‖W₀‖ ^ 2 := by
    rw [hW2, norm_smul, Real.norm_eq_abs, mul_pow]
    norm_num
  have hnormd : ‖Wseq 2 - Wseq 1‖ ^ 2 = (9 / 16 : ℝ) * ‖W₀‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow]
    norm_num
  have hlhs : (2 / L) * (φ (Wseq 1) - φ (Wseq 2)) = (3 / 16 : ℝ) * ‖W₀‖ ^ 2 := by
    dsimp only [φ]
    rw [hnorm1, hnorm2]
    field_simp [hL.ne']
    ring
  rw [hlhs, hnormd]
  have hpos : 0 < ‖W₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hW₀)
  linarith

/-! ### 6. Erratum 4 (`L528` & `\eqref{eq4.7}` `L536`): Section 4 discrepancies -/

/-- **Section 4 Lemma `monlem` boundary-typo counterexample (`L528`)**: for `T = 2, l = 1` and
`δW` corresponding to `y(t, x) = t² (1 - x)²`, `l2Right (psiLin δW) = 0 ≠ 4 = l2Left (psiLin δW)`,
so the misprinted RHS `‖l2Bulk (δY T)‖² + 2 (δy(T, l))²` differs strictly from
`⟪gradJ (W + δW) - gradJ W, δW⟫ = ‖psiLin δW‖²`. -/
theorem not_inner_gradJ_eq_double_right (Y₀ : HEn zero_lt_one) (YTd : L2Space 1)
    (W : L2TSpace 2 1) :
    let hT : (0 : ℝ) ≤ 2 := by norm_num
    ∃ δW : L2TSpace 2 1,
      ⟪gradJ hT zero_lt_one Y₀ YTd (W + δW) - gradJ hT zero_lt_one Y₀ YTd W, δW⟫_ℝ ≠
        ‖l2Bulk (psiLin hT zero_lt_one δW)‖ ^ 2 + 2 * (l2Right (psiLin hT zero_lt_one δW)) ^ 2 := by
  intro hT
  let α : ℝ → ℝ := fun t ↦ t ^ 2
  have hα : ContDiff ℝ 2 α := contDiff_id.pow 2
  have hα0 : α 0 = 0 := by norm_num [α]
  have hα'0 : deriv α 0 = 0 := by
    have hd : deriv α = fun t ↦ 2 * t := by ext t; simp [α]
    rw [hd]; norm_num
  have hF_cont : Continuous fun p : ℝ × ℝ ↦ iteratedDeriv 2 α p.1 * (1 - p.2) ^ 2 - 2 * α p.1 :=
    ((hα.continuous_iteratedDeriv 2 (by norm_num)).comp continuous_fst |>.mul
      ((continuous_const.sub continuous_snd).pow 2)).sub
      (continuous_const.mul (hα.continuous.comp continuous_fst))
  have hG_cont : Continuous fun t : ℝ ↦ iteratedDeriv 2 α t + 2 * α t :=
    (hα.continuous_iteratedDeriv 2 (by norm_num)).add (continuous_const.mul hα.continuous)
  let δW : L2TSpace 2 1 :=
    mkL2T ((memLp_continuous_prod 2 1 _ hF_cont).toLp _)
      ((memLp_continuous_interval 0 2 _ hG_cont).toLp _)
  refine ⟨δW, fun hbad ↦ ?_⟩
  have hpsi : psiLin hT zero_lt_one δW = α 2 • vQuad := psiLin_quadTime_eq hα hα0 hα'0
  have hid : ⟪gradJ hT zero_lt_one Y₀ YTd (W + δW) - gradJ hT zero_lt_one Y₀ YTd W, δW⟫_ℝ =
      ‖psiLin hT zero_lt_one δW‖ ^ 2 := inner_gradJ_add_sub_eq hT zero_lt_one Y₀ YTd W δW
  rw [hid, l2Space_norm_sq_eq] at hbad
  have hL4 : l2Left (psiLin hT zero_lt_one δW) = 4 := by
    rw [hpsi, l2Left_smul, l2Left_vQuad]
    norm_num [α]
  have hR0 : l2Right (psiLin hT zero_lt_one δW) = 0 := by
    rw [hpsi, l2Right_smul, l2Right_vQuad, mul_zero]
  rw [hL4, hR0] at hbad
  norm_num at hbad

/-- **Erratum 4 counterexample (`\eqref{eq4.7}`, `L534–L538`)**: for `T = 2, l = 1, Y₀ = 0`, the
closed convex subset `V = admissibleSet 2 1 (1/2) (3/2) (1/2) (3/2) ⊆ admissibleSet 2 1 0 2 0 2`
satisfies the literal condition `\eqref{eq4.7}` (`∀ W ∈ V, 0 < ‖Ψ_lin W‖²`), yet for
`YTd = Ψ(W₁)` (`W₁ = (1, 1) ∈ V`), `costJ` attains its minimum at TWO distinct points `W₁ ≠ W₂`
in `V`, because `Ψ_lin` has a nontrivial kernel element from
`y(t, x) = t² (2 - t)² (1 - x)²`. -/
theorem exists_subset_admissibleSet_psiLin_pos_and_two_isMinOn_costJ :
    let hT : (0 : ℝ) ≤ 2 := by norm_num
    let hl : (0 : ℝ) < 1 := zero_lt_one
    let V : Set (L2TSpace 2 1) := admissibleSet 2 1 (1 / 2) (3 / 2) (1 / 2) (3 / 2)
    V ⊆ admissibleSet 2 1 0 2 0 2 ∧
      V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧
      (∀ W ∈ V, 0 < ‖psiLin hT hl W‖ ^ 2) ∧
      ∃ YTd : L2Space 1, ∃ W₁ ∈ V, ∃ W₂ ∈ V, W₁ ≠ W₂ ∧
        IsMinOn (costJ 2 hl 0 YTd) V W₁ ∧ IsMinOn (costJ 2 hl 0 YTd) V W₂ := by
  intro hT hl V
  have hV_sub : V ⊆ admissibleSet 2 1 0 2 0 2 := fun W hW ↦ by
    obtain ⟨hW1, hW2⟩ := mem_admissibleSet_iff.mp hW
    rw [mem_admissibleSet_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hW1] with p hp; constructor <;> linarith
    · filter_upwards [hW2] with t ht; constructor <;> linarith
  have hV_ne : V.Nonempty := nonempty_admissibleSet (by norm_num) (by norm_num)
  have hV_cl : IsClosed V := isClosed_admissibleSet 2 1 (1 / 2) (3 / 2) (1 / 2) (3 / 2)
  have hV_cv : Convex ℝ V := convex_admissibleSet 2 1 (1 / 2) (3 / 2) (1 / 2) (3 / 2)
  have hV_pos : ∀ W ∈ V, 0 < ‖psiLin hT hl W‖ ^ 2 := fun W hW ↦ by
    obtain ⟨hW1, hW2⟩ := mem_admissibleSet_iff.mp hW
    have h1 : ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) 2)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
        (1 / 2 : ℝ) ≤ l2TFst W p := by
      filter_upwards [hW1] with p hp; exact hp.1
    have h2 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 2)), (1 / 2 : ℝ) ≤ l2TSnd W t := by
      filter_upwards [hW2] with t ht; exact ht.1
    have hge := inner_gradJ_zero_neg_smul_vConstOne_ge hT hl 1 zero_le_one h1 h2
    rw [one_smul] at hge
    have hpair : ⟪gradJ hT hl 0 (-(vConstOne hl)) 0, W⟫_ℝ = ⟪vConstOne hl, psiLin hT hl W⟫_ℝ := by
      have hid := costJ_add_sub_eq_inner_adjoint hT hl 0 (-(vConstOne hl)) 0 W
      have hdiff : costJ 2 hl 0 (-(vConstOne hl)) W - costJ 2 hl 0 (-(vConstOne hl)) 0 =
          ⟪vConstOne hl, psiLin hT hl W⟫_ℝ + (1 / 2 : ℝ) * ‖psiLin hT hl W‖ ^ 2 := by
        rw [costJ_def, costJ_def, psiFull_eq_add_psiLin hT hl 0 W, psiFull_zero_zero_eq hT hl,
          map_zero, hEnFst_zero, map_zero, zero_add, sub_neg_eq_add, zero_sub, norm_neg,
          norm_add_sq_real, real_inner_comm (psiLin hT hl W) (vConstOne hl)]
        simp only [norm_neg]
        ring
      rw [zero_add, ← gradJ_eq_adjointControl] at hid
      linarith
    have hpos_ip : 0 < ⟪vConstOne hl, psiLin hT hl W⟫_ℝ := by
      rw [← hpair]
      linarith
    have hne : psiLin hT hl W ≠ 0 := fun h0 ↦ by
      rw [h0, inner_zero_right] at hpos_ip
      exact lt_irrefl 0 hpos_ip
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  let α : ℝ → ℝ := fun t ↦ t ^ 2 * (2 - t) ^ 2
  have hα : ContDiff ℝ 2 α := (contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)
  have hα_deriv : deriv α = fun t ↦ 2 * t * (2 - t) ^ 2 + t ^ 2 * (-2 * (2 - t)) := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      ((hasDerivAt_id t).fun_pow 2).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ (2 - s) ^ 2) (-2 * (2 - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t :=
        ((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by norm_num)
      exact (hsub.fun_pow 2).congr_deriv (by simp)
    exact (h1.fun_mul h2).deriv
  have hα_deriv2 : iteratedDeriv 2 α = fun t ↦ 12 * t ^ 2 - 24 * t + 8 := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hα_deriv]
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s * (2 - s) ^ 2 + s ^ 2 * (-2 * (2 - s)))
        (12 * t ^ 2 - 24 * t + 8) t := by
      have heq : (fun s : ℝ ↦ 2 * s * (2 - s) ^ 2 + s ^ 2 * (-2 * (2 - s))) =
          fun s ↦ 4 * s ^ 3 - 12 * s ^ 2 + 8 * s := by
        ext s; ring
      rw [heq]
      have hd3 : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3) (12 * t ^ 2) t :=
        (((hasDerivAt_id t).fun_pow 3).const_mul (4 : ℝ)).congr_deriv (by simp; ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ 12 * s ^ 2) (24 * t) t :=
        (((hasDerivAt_id t).fun_pow 2).const_mul (12 : ℝ)).congr_deriv (by simp; ring)
      have hd1 : HasDerivAt (fun s : ℝ ↦ 8 * s) 8 t :=
        ((hasDerivAt_id t).const_mul (8 : ℝ)).congr_deriv (by norm_num)
      exact (hd3.fun_sub hd2).fun_add hd1
    exact h1.deriv
  have hα0 : α 0 = 0 := by norm_num [α]
  have hα2 : α 2 = 0 := by norm_num [α]
  have hα'0 : deriv α 0 = 0 := by rw [hα_deriv]; norm_num
  let Fker : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv 2 α p.1 * (1 - p.2) ^ 2 - 2 * α p.1
  let Gker : ℝ → ℝ := fun t ↦ iteratedDeriv 2 α t + 2 * α t
  have hFker_cont : Continuous Fker :=
    ((hα.continuous_iteratedDeriv 2 (by norm_num)).comp continuous_fst |>.mul
      ((continuous_const.sub continuous_snd).pow 2)).sub
      (continuous_const.mul (hα.continuous.comp continuous_fst))
  have hGker_cont : Continuous Gker :=
    (hα.continuous_iteratedDeriv 2 (by norm_num)).add (continuous_const.mul hα.continuous)
  let Wker : L2TSpace 2 1 :=
    mkL2T ((memLp_continuous_prod 2 1 Fker hFker_cont).toLp Fker)
      ((memLp_continuous_interval 0 2 Gker hGker_cont).toLp Gker)
  have hpsi_ker : psiLin hT hl Wker = 0 := by
    have hq := psiLin_quadTime_eq hα hα0 hα'0
    change psiLin hT hl Wker = α 2 • vQuad at hq
    rw [hq, hα2, zero_smul]
  have hWker_ne : Wker ≠ 0 := by
    intro h0
    have hsnd : (l2TSnd Wker : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] 0 := by
      rw [h0, l2TSnd_zero]; exact Lp.coeFn_zero ℝ 2 _
    have hG_ae : Gker =ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] fun _ ↦ (0 : ℝ) := by
      have hW_snd : l2TSnd Wker = (memLp_continuous_interval 0 2 Gker hGker_cont).toLp Gker :=
        l2TSnd_mkL2T _ _
      exact (memLp_continuous_interval 0 2 Gker hGker_cont).coeFn_toLp.symm.trans (hW_snd ▸ hsnd)
    have hG_eq : EqOn Gker (fun _ ↦ (0 : ℝ)) (Ioo 0 2) :=
      Measure.eqOn_open_of_ae_eq hG_ae isOpen_Ioo hGker_cont.continuousOn continuousOn_const
    have hG_0 : Gker 0 = 0 := by
      have hlim : Tendsto Gker (𝓝[Ioo 0 2] 0) (𝓝 (Gker 0)) :=
        hGker_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim0 : Tendsto Gker (𝓝[Ioo 0 2] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hG_eq ht).symm)
      have : (𝓝[(Ioo (0 : ℝ) 2)] 0).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num)]; norm_num)
      exact tendsto_nhds_unique hlim hlim0
    have hG_val : Gker 0 = 8 := by
      dsimp only [Gker, α]
      rw [hα_deriv2]
      norm_num
    linarith
  obtain ⟨BF, hBF⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFker_cont.continuousOn
  obtain ⟨BG, hBG⟩ := isCompact_Icc.exists_bound_of_continuousOn hGker_cont.continuousOn
  let B : ℝ := max (max |BF| |BG|) 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c : ℝ := 1 / (2 * B)
  have hc_pos : 0 < c := by positivity
  let W₁ : L2TSpace 2 1 := mkL2T
    ((memLp_continuous_prod 2 1 (fun _ ↦ (1 : ℝ)) continuous_const).toLp _)
    ((memLp_continuous_interval 0 2 (fun _ ↦ (1 : ℝ)) continuous_const).toLp _)
  let W₂ : L2TSpace 2 1 := W₁ + c • Wker
  have hW₁_mem : W₁ ∈ V := by
    rw [mem_admissibleSet_iff]
    refine ⟨?_, ?_⟩
    · rw [l2TFst_mkL2T]
      filter_upwards [(memLp_continuous_prod 2 1 (fun _ ↦ (1 : ℝ))
        continuous_const).coeFn_toLp] with p hp
      rw [hp]; norm_num
    · rw [l2TSnd_mkL2T]
      filter_upwards [(memLp_continuous_interval 0 2 (fun _ ↦ (1 : ℝ))
        continuous_const).coeFn_toLp] with t ht
      rw [ht]; norm_num
  have hW₂_mem : W₂ ∈ V := by
    have hW₁_f : l2TFst W₁ = (memLp_continuous_prod 2 1 (fun _ ↦ (1 : ℝ))
        continuous_const).toLp _ := l2TFst_mkL2T _ _
    have hW₁_g : l2TSnd W₁ = (memLp_continuous_interval 0 2 (fun _ ↦ (1 : ℝ))
        continuous_const).toLp _ := l2TSnd_mkL2T _ _
    have hWk_f : l2TFst Wker = (memLp_continuous_prod 2 1 Fker hFker_cont).toLp Fker :=
      l2TFst_mkL2T _ _
    have hWk_g : l2TSnd Wker = (memLp_continuous_interval 0 2 Gker hGker_cont).toLp Gker :=
      l2TSnd_mkL2T _ _
    have hae_p : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo 0 2)).prod (volume.restrict (Ioo 0 1))),
        p ∈ Ioo 0 2 ×ˢ Ioo 0 1 := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [mem_admissibleSet_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_add (l2TFst W₁) (c • l2TFst Wker),
        Lp.coeFn_smul c (l2TFst Wker),
        (memLp_continuous_prod 2 1 (fun _ ↦ (1 : ℝ)) continuous_const).coeFn_toLp,
        (memLp_continuous_prod 2 1 Fker hFker_cont).coeFn_toLp, hae_p]
        with p hadd hsm h1 hpF hmp
      rw [l2TFst_add, l2TFst_smul]
      change (l2TFst W₁ + c • l2TFst Wker) p ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hW₁_f, h1, hWk_f, hpF]
      have hbp : |Fker p| ≤ B :=
        (hBF p (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hmp)).trans
          ((le_abs_self BF).trans ((le_max_left _ _).trans (le_max_left _ _)))
      have hcbd : |c * Fker p| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hc_pos]
        calc c * |Fker p| ≤ (1 / (2 * B)) * B := mul_le_mul_of_nonneg_left hbp hc_pos.le
          _ = 1 / 2 := by field_simp [hB.ne']
      rcases abs_le.mp hcbd with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    · filter_upwards [Lp.coeFn_add (l2TSnd W₁) (c • l2TSnd Wker),
        Lp.coeFn_smul c (l2TSnd Wker),
        (memLp_continuous_interval 0 2 (fun _ ↦ (1 : ℝ)) continuous_const).coeFn_toLp,
        (memLp_continuous_interval 0 2 Gker hGker_cont).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with t hadd hsm h1 htG hmt
      rw [l2TSnd_add, l2TSnd_smul]
      change (l2TSnd W₁ + c • l2TSnd Wker) t ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hW₁_g, h1, hWk_g, htG]
      have hbt : |Gker t| ≤ B :=
        (hBG t (Ioo_subset_Icc_self hmt)).trans
          ((le_abs_self BG).trans ((le_max_right _ _).trans (le_max_left _ _)))
      have hcbd : |c * Gker t| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hc_pos]
        calc c * |Gker t| ≤ (1 / (2 * B)) * B := mul_le_mul_of_nonneg_left hbt hc_pos.le
          _ = 1 / 2 := by field_simp [hB.ne']
      rcases abs_le.mp hcbd with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
  let YTd : L2Space 1 := psiFull 2 hl 0 W₁
  have hc1 : costJ 2 hl 0 YTd W₁ = 0 := by
    rw [costJ_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hc2 : costJ 2 hl 0 YTd W₂ = 0 := by
    dsimp only [YTd]
    rw [costJ_def, psiFull_eq_add_psiLin hT hl 0 W₂, psiFull_eq_add_psiLin hT hl 0 W₁]
    simp only [W₂, map_add, map_smul, hpsi_ker, smul_zero, add_zero, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  have hmin1 : IsMinOn (costJ 2 hl 0 YTd) V W₁ := fun W _ ↦ by
    change costJ 2 hl 0 YTd W₁ ≤ costJ 2 hl 0 YTd W
    rw [hc1]; exact costJ_nonneg 2 hl 0 YTd W
  have hmin2 : IsMinOn (costJ 2 hl 0 YTd) V W₂ := fun W _ ↦ by
    change costJ 2 hl 0 YTd W₂ ≤ costJ 2 hl 0 YTd W
    rw [hc2]; exact costJ_nonneg 2 hl 0 YTd W
  have hne12 : W₁ ≠ W₂ := fun heq ↦ by
    have hsm0 : c • Wker = 0 := by
      have := congrArg (fun X ↦ X - W₁) heq
      simpa [W₂] using this.symm
    exact hWker_ne ((smul_eq_zero.mp hsm0).resolve_left hc_pos.ne')
  exact ⟨hV_sub, hV_ne, hV_cl, hV_cv, hV_pos, YTd, W₁, hW₁_mem, W₂, hW₂_mem, hne12, hmin1, hmin2⟩

end Papers.arxiv_2201_00580

end
