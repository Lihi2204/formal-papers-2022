module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Lalancette, Robert Zimmerman, "A
   new family of smooth copulas with arbitrarily irregular densities", arXiv:2204.04336,
   https://arxiv.org/abs/2204.04336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04336.Construction
public import PaperLib.Probability.Copula.Multivariate.Calculus
public import PaperLib.Probability.Copula.Multivariate.Survival

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Basic

/-!
# Basic Properties of `C_f`: Exchangeability and Stochastic Representation

This module formalizes Proposition 2 of Lalancette and Zimmerman
(`arXiv:2204.04336`, lines 152–180), establishing structural and probabilistic properties of the
copula family $\mathcal{C} = \{C_f : f \in \mathcal{F}_{[0, 1]}\}$ (see
`Papers.arxiv_2204_04336.Archimedean` for Archimedean rigidity and
`Papers.arxiv_2204_04336.Regularity` for partial derivative regularity):

1. **Exchangeability** (, Part 1): every copula
   $C_f \in \mathcal{C}$ is invariant under coordinate permutations, both at the level of copulas
   (`MultivariateCopula.reindex` / `perm`) and at the level of its induced probability measure.
2. **Stochastic representation** (, Part 2): any $(d - 1)$-dimensional
   marginal vector $U_{-i}$ follows the independence copula $\Pi$, its coordinates are mutually
   independent, and $(U_i + \sum_{j \neq i} U_j) \bmod 1$ has law $f$ independently of $U_{-i}$.

## Main declarations

* `Papers.arxiv_2204_04336.copulaOfDensity_reindex`,
  `Papers.arxiv_2204_04336.copulaOfDensity_perm`,
  `Papers.arxiv_2204_04336.map_perm_measure_copulaOfDensity`: exchangeability of $C_f$ and its
  induced probability measure.
* `Papers.arxiv_2204_04336.marginal_copulaOfDensity_succAbove`,
  `Papers.arxiv_2204_04336.map_succAbove_measure_copulaOfDensity`,
  `Papers.arxiv_2204_04336.iIndepFun_succAbove_copulaOfDensity`,
  `Papers.arxiv_2204_04336.map_succAbove_fract_sum_measure_copulaOfDensity`,
  `Papers.arxiv_2204_04336.indepFun_succAbove_fract_sum_copulaOfDensity`: $(d - 1)$-independence
  and the joint product law of $(U_{-i}, \mathrm{fract}(\sum_{k=1}^d U_k))$.

## Source correspondence

Corresponds to `copula_density.tex`, Section 2.2:
*  (lines 152–180):
  `Papers.arxiv_2204_04336.copulaOfDensity_reindex`,
  `Papers.arxiv_2204_04336.copulaOfDensity_perm`,
  `Papers.arxiv_2204_04336.map_perm_measure_copulaOfDensity`,
  `Papers.arxiv_2204_04336.marginal_copulaOfDensity_succAbove`,
  `Papers.arxiv_2204_04336.map_succAbove_measure_copulaOfDensity`,
  `Papers.arxiv_2204_04336.iIndepFun_succAbove_copulaOfDensity`,
  `Papers.arxiv_2204_04336.map_succAbove_fract_sum_measure_copulaOfDensity`,
  `Papers.arxiv_2204_04336.indepFun_succAbove_fract_sum_copulaOfDensity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2204_04336

/-! ### 1. Exchangeability and Stochastic Representation -/

/-- Exchangeability of `copulaOfDensity`: permuting coordinates via `σ : Equiv.Perm (Fin d)`
leaves `copulaOfDensity d hd f hf` unchanged. -/
theorem copulaOfDensity_reindex {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (σ : Equiv.Perm (Fin d)) :
    MultivariateCopula.reindex σ (copulaOfDensity d hd f hf) = copulaOfDensity d hd f hf := by
  ext u
  rw [MultivariateCopula.reindex_apply, copulaOfDensity_eq_setIntegral,
    copulaOfDensity_eq_setIntegral]
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) σ
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) σ
  have he_apply : ∀ v : Fin d → ℝ, e v = fun j ↦ v (σ.symm j) := by
    intro v; funext j
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin d ↦ ℝ) σ v (σ.symm j)
    simpa [e, MeasurableEquiv.coe_piCongrLeft] using h
  have hpre : e ⁻¹' (Set.univ.pi fun i : Fin d ↦ Set.Icc (0 : ℝ) (u i : ℝ)) =
      Set.univ.pi fun j : Fin d ↦ Set.Icc (0 : ℝ) ((u ∘ σ) j : ℝ) := by
    ext v
    simp only [Set.mem_preimage, he_apply, Set.mem_univ_pi, Function.comp_apply]
    exact ⟨fun h j ↦ by simpa using h (σ j), fun h i ↦ by simpa using h (σ.symm i)⟩
  have hdens : ∀ v : Fin d → ℝ, copulaDensityReal f (e v) = copulaDensityReal f v := by
    intro v; simp only [copulaDensityReal_apply, he_apply]; congr 2; exact Equiv.sum_comp σ.symm v
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding (copulaDensityReal f)
    (Set.univ.pi fun i : Fin d ↦ Set.Icc (0 : ℝ) (u i : ℝ)), hpre]
  exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    fun v _ ↦ (hdens v).symm

/-- Permutation invariance of `copulaOfDensity` expressed via `MultivariateCopula.perm`. -/
theorem copulaOfDensity_perm {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (σ : Equiv.Perm (Fin d)) :
    (copulaOfDensity d hd f hf).perm σ = copulaOfDensity d hd f hf := by
  have heq : (copulaOfDensity d hd f hf).perm σ =
      MultivariateCopula.reindex σ (copulaOfDensity d hd f hf) := by
    ext u; rw [MultivariateCopula.perm_apply, MultivariateCopula.reindex_apply]
  rw [heq, copulaOfDensity_reindex hd hf σ]

/-- Exchangeability of the probability measure induced by `copulaOfDensity d hd f hf`: pushing
forward along coordinate permutation `x ↦ fun i ↦ x (σ i)` leaves the law unchanged. -/
theorem map_perm_measure_copulaOfDensity {d : ℕ} [NeZero d] (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (σ : Equiv.Perm (Fin d)) :
    (copulaOfDensity d hd f hf).measure.map (fun x i ↦ x (σ i)) =
      (copulaOfDensity d hd f hf).measure := by
  have hmeas : Measurable (fun (x : Fin d → ℝ) (i : Fin d) ↦ x (σ i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  have : IsProbabilityMeasure ((copulaOfDensity d hd f hf).measure.map (fun x i ↦ x (σ i))) :=
    isProbabilityMeasure_iff.mpr
      (by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ)
  refine eq_of_forall_measureReal_Iic_eq fun x ↦ ?_
  have hpre : (fun (y : Fin d → ℝ) (i : Fin d) ↦ y (σ i)) ⁻¹' Set.Iic x =
      Set.Iic (fun j ↦ x (σ.symm j)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def]
    exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h i ↦ by simpa using h (σ i)⟩
  rw [measureReal_def, Measure.map_apply hmeas measurableSet_Iic, hpre, ← measureReal_def,
    MultivariateCopula.measureReal_Iic, MultivariateCopula.measureReal_Iic]
  have hproj : (fun j : Fin d ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (x (σ.symm j))) =
      (fun i : Fin d ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (x i)) ∘ σ.symm := rfl
  rw [hproj, ← MultivariateCopula.reindex_apply σ.symm, copulaOfDensity_reindex hd hf σ.symm]

/-- Any `(d - 1)`-dimensional marginal copula obtained by deleting coordinate `i : Fin (m + 1)`
from `copulaOfDensity (m + 1) hm f hf` equals `MultivariateCopula.indep m`. -/
theorem marginal_copulaOfDensity_succAbove {m : ℕ} (hm : 2 ≤ m + 1) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (i : Fin (m + 1)) :
    (copulaOfDensity (m + 1) hm f hf).marginal (Fin.succAboveEmb i) =
      MultivariateCopula.indep m := by
  ext u
  have hcomp : (Fin.insertNth i (1 : unitInterval) u) ∘ Fin.succAboveEmb i = u := by
    funext j; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ unitInterval) i 1 u j
  have hslice : (copulaOfDensity (m + 1) hm f hf).marginal (Fin.succAboveEmb i) u =
      copulaOfDensity (m + 1) hm f hf (Fin.insertNth i 1 u) := by
    rw [← hcomp, MultivariateCopula.marginal_apply_comp, MultivariateCopula.marginalSlice_apply]
    congr 1; ext k
    by_cases hk : k = i
    · subst hk; simp [Fin.insertNth_apply_same]
    · have hmem : k ∈ Finset.univ.map (Fin.succAboveEmb i) := by
        simp only [Finset.mem_map, Finset.mem_univ, Fin.succAboveEmb_apply, true_and]
        exact Fin.exists_succAbove_eq hk
      simp [hmem]
  rw [hslice, copulaOfDensity_eq_setIntegral, MultivariateCopula.indep_apply]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  have hpre : e.symm ⁻¹' (Set.univ.pi fun k : Fin (m + 1) ↦
      Set.Icc (0 : ℝ)
        (((Fin.insertNth i (1 : unitInterval) u : Fin (m + 1) → unitInterval) k :
          unitInterval) : ℝ)) =
      Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ.pi fun j : Fin m ↦ Set.Icc (0 : ℝ) (u j : ℝ)) := by
    ext ⟨t, v⟩
    simp only [e, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Set.mem_univ_pi, Set.mem_prod, i.forall_iff_succAbove,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    norm_num
  have hint : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ copulaDensityReal f (e.symm p))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.univ.pi fun j : Fin m ↦ Set.Icc (0 : ℝ) (u j : ℝ)))) := by
    rw [Measure.prod_restrict, ← hpre]
    refine (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr
      ((integrableOn_copulaDensityReal hf (m + 1)).mono_set fun x hx ↦ ?_)
    rw [mem_unitCube]; rw [Set.mem_univ_pi] at hx
    exact fun k ↦ ⟨(hx k).1, (hx k).2.trans (unitInterval.le_one _)⟩
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsFiniteMeasure
      (volume.restrict (Set.univ.pi fun j : Fin m ↦ Set.Icc (0 : ℝ) (u j : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_pi_pi]; exact ENNReal.prod_lt_top fun j _ ↦ by simp⟩
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding (copulaDensityReal f) _, hpre,
    ← Measure.prod_restrict, integral_prod_symm _ hint]
  have hinner : (fun v : Fin m → ℝ ↦
      ∫ t in Set.Icc (0 : ℝ) 1, copulaDensityReal f (e.symm (t, v))) = fun _ ↦ (1 : ℝ) := by
    ext v
    have hupd : ∀ t : ℝ, e.symm (t, v) = Function.update (Fin.insertNth i 0 v) i t := by
      intro t; ext k
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      by_cases hk : k = i
      · subst hk; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simp [Fin.succAbove_ne]
    simp_rw [hupd]
    exact integral_Icc_copulaDensityReal_update hf i (Fin.insertNth i 0 v)
  rw [hinner, setIntegral_const, Measure.real, volume_pi_pi]
  simp [ENNReal.toReal_prod, Real.volume_Icc, unitInterval.nonneg]

private lemma isProbabilityMeasure_withDensity_unitDensity {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    IsProbabilityMeasure
      (volume.withDensity fun t ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator f t)) := by
  refine isProbabilityMeasure_iff.mpr ?_
  have hint : Integrable ((Set.Icc (0 : ℝ) 1).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn
  have hnn : 0 ≤ᵐ[volume] (Set.Icc (0 : ℝ) 1).indicator f :=
    Eventually.of_forall fun t ↦ Set.indicator_nonneg (fun x hx ↦ hf.nonneg hx) t
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_indicator measurableSet_Icc,
    hf.integral_eq_one, ENNReal.ofReal_one]

/-- **Stochastic representation (`prop:basicproperties`, Part 2)**: under
`μ = (copulaOfDensity (m + 1) hm f hf).measure`, the pair `(U_{-i}, Int.fract (∑ k, U_k))`
has the product distribution `(MultivariateCopula.indep m).measure.prod ν`, where `ν` is the
probability measure on `ℝ` with density `f` supported on `[0, 1]`. -/
theorem map_succAbove_fract_sum_measure_copulaOfDensity {m : ℕ} [NeZero m] (hm : 2 ≤ m + 1)
    {f : ℝ → ℝ} (hf : IsUnitDensity f) (i : Fin (m + 1)) :
    (copulaOfDensity (m + 1) hm f hf).measure.map
        (fun x ↦ (fun j : Fin m ↦ x (i.succAbove j), Int.fract (∑ k : Fin (m + 1), x k))) =
      (MultivariateCopula.indep m).measure.prod
        (volume.withDensity fun t ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator f t)) := by
  let μ := (copulaOfDensity (m + 1) hm f hf).measure
  let ν := volume.withDensity fun t ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator f t)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_unitDensity hf
  let Φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ :=
    fun x ↦ (fun j : Fin m ↦ x (i.succAbove j), Int.fract (∑ k : Fin (m + 1), x k))
  have hΦ : Measurable Φ :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply (i.succAbove j)).prodMk
      (Measurable.fract (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k))
  have : IsProbabilityMeasure (μ.map Φ) :=
    isProbabilityMeasure_iff.mpr
      (by rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ]; exact measure_univ)
  symm
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  suffices hreal :
      (μ.map Φ).real (A ×ˢ B) = (MultivariateCopula.indep m).measure.real A * ν.real B by
    simp only [measureReal_def] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.map Φ) (A ×ˢ B)),
      ← ENNReal.ofReal_toReal (measure_ne_top (MultivariateCopula.indep m).measure A),
      ← ENNReal.ofReal_toReal (measure_ne_top ν B), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact congrArg ENNReal.ofReal hreal
  have hμ_eq : μ = copulaMeasure (m + 1) f := measure_copulaOfDensity hm hf
  have hint_cube : Integrable ((unitCube (m + 1)).indicator (copulaDensityReal f)) volume :=
    (integrable_indicator_iff (measurableSet_unitCube (m + 1))).mpr
      (integrableOn_copulaDensityReal hf (m + 1))
  have hnn_cube : 0 ≤ᵐ[volume.restrict (Φ ⁻¹' (A ×ˢ B))]
      (unitCube (m + 1)).indicator (copulaDensityReal f) :=
    Eventually.of_forall fun x ↦
      Set.indicator_nonneg (fun y _ ↦ copulaDensityReal_nonneg hf y) x
  have hpre_meas : MeasurableSet (Φ ⁻¹' (A ×ˢ B)) := hΦ (hA.prod hB)
  rw [measureReal_def, Measure.map_apply hΦ (hA.prod hB)]
  change (μ (Φ ⁻¹' (A ×ˢ B))).toReal = _
  rw [hμ_eq, copulaMeasure_def, withDensity_apply _ hpre_meas,
    ← ofReal_integral_eq_lintegral_ofReal hint_cube.integrableOn hnn_cube,
    ENNReal.toReal_ofReal (setIntegral_nonneg hpre_meas fun x _ ↦
      Set.indicator_nonneg (fun y _ ↦ copulaDensityReal_nonneg hf y) x),
    setIntegral_indicator (measurableSet_unitCube (m + 1))]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  have hpre_prod : e.symm ⁻¹' (Φ ⁻¹' (A ×ˢ B) ∩ unitCube (m + 1)) =
      {p : ℝ × (Fin m → ℝ) | p.2 ∈ A ∩ unitCube m ∧
        Int.fract (p.1 + ∑ j : Fin m, p.2 j) ∈ B ∧ p.1 ∈ Set.Icc (0 : ℝ) 1} := by
    ext ⟨t, v⟩
    simp only [e, Φ, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
      mem_unitCube, i.forall_iff_succAbove, Set.mem_ofPred_eq]
    tauto
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding (copulaDensityReal f) _, hpre_prod]
  let S : Set (ℝ × (Fin m → ℝ)) :=
    {p | p.2 ∈ A ∩ unitCube m ∧ Int.fract (p.1 + ∑ j : Fin m, p.2 j) ∈ B ∧ p.1 ∈ Set.Icc (0 : ℝ) 1}
  have hS_eq : S = (Prod.snd ⁻¹' (A ∩ unitCube m)) ∩
      ((fun p : ℝ × (Fin m → ℝ) ↦ Int.fract (p.1 + ∑ j : Fin m, p.2 j)) ⁻¹' B) ∩
      (Prod.fst ⁻¹' Set.Icc (0 : ℝ) 1) := by
    ext ⟨t, v⟩; simp [S, and_assoc]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact ((measurable_snd (hA.inter (measurableSet_unitCube m))).inter
      ((Measurable.fract (measurable_fst.add
        (Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_pi_apply j).comp measurable_snd))) hB)).inter
      (measurable_fst measurableSet_Icc)
  have hint_prod : Integrable
      (S.indicator fun p : ℝ × (Fin m → ℝ) ↦ copulaDensityReal f (e.symm p))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (A ∩ unitCube m))) := by
    rw [Measure.prod_restrict]
    refine ((integrable_indicator_iff hS_meas).mpr ?_).integrableOn
    have hsub : S ⊆ e.symm ⁻¹' unitCube (m + 1) := by
      intro ⟨t, v⟩ ⟨hv, _, ht⟩
      simp only [e, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, mem_unitCube, i.forall_iff_succAbove,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact ⟨ht, mem_unitCube.mp hv.2⟩
    refine ((hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr
      (integrableOn_copulaDensityReal hf (m + 1))).mono_set hsub
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (A ∩ unitCube m)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp)⟩
  rw [← integral_indicator hS_meas,
    ← setIntegral_univ (f := S.indicator fun p ↦ copulaDensityReal f (e.symm p))]
  have huniv_eq : (Set.univ : Set (ℝ × (Fin m → ℝ))) =
      Set.Icc (0 : ℝ) 1 ×ˢ (A ∩ unitCube m) ∪
        (Set.Icc (0 : ℝ) 1 ×ˢ (A ∩ unitCube m))ᶜ := (Set.union_compl_self _).symm
  have hint_all : Integrable
      (S.indicator fun p : ℝ × (Fin m → ℝ) ↦ copulaDensityReal f (e.symm p))
      (volume.prod volume) := by
    refine (integrable_indicator_iff hS_meas).mpr ?_
    have hsub : S ⊆ e.symm ⁻¹' unitCube (m + 1) := by
      intro ⟨t, v⟩ ⟨hv, _, ht⟩
      simp only [e, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, mem_unitCube, i.forall_iff_succAbove,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact ⟨ht, mem_unitCube.mp hv.2⟩
    exact ((hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr
      (integrableOn_copulaDensityReal hf (m + 1))).mono_set hsub
  have hcompl_zero :
      (∫ p in (Set.Icc (0 : ℝ) 1 ×ˢ (A ∩ unitCube m))ᶜ,
        S.indicator (fun q ↦ copulaDensityReal f (e.symm q)) p ∂(volume.prod volume)) = 0 := by
    rw [setIntegral_congr_fun
      (measurableSet_Icc.prod (hA.inter (measurableSet_unitCube m))).compl
      (fun p hp ↦ Set.indicator_of_notMem (s := S) (fun h ↦ hp ⟨h.2.2, h.1⟩) _)]
    simp
  rw [huniv_eq, setIntegral_union disjoint_compl_right
    (measurableSet_Icc.prod (hA.inter (measurableSet_unitCube m))).compl
    hint_all.integrableOn hint_all.integrableOn, hcompl_zero, add_zero, ← Measure.prod_restrict,
    integral_prod_symm _ hint_prod]
  have hν_real : ν.real B = ∫ t in Set.Icc (0 : ℝ) 1, B.indicator f t := by
    have hint_B : Integrable ((Set.Icc (0 : ℝ) 1).indicator f) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hf.integrableOn
    have hnn_B : 0 ≤ᵐ[volume.restrict B] (Set.Icc (0 : ℝ) 1).indicator f :=
      Eventually.of_forall fun t ↦ Set.indicator_nonneg (fun x hx ↦ hf.nonneg hx) t
    rw [measureReal_def, withDensity_apply _ hB,
      ← ofReal_integral_eq_lintegral_ofReal hint_B.integrableOn hnn_B,
      ENNReal.toReal_ofReal (setIntegral_nonneg hB fun x _ ↦
        Set.indicator_nonneg (fun y hy ↦ hf.nonneg hy) x),
      setIntegral_indicator measurableSet_Icc, setIntegral_indicator hB, Set.inter_comm]
  have hinner : ∀ v ∈ A ∩ unitCube m,
      (∫ t in Set.Icc (0 : ℝ) 1,
        S.indicator (fun p : ℝ × (Fin m → ℝ) ↦ copulaDensityReal f (e.symm p)) (t, v)) =
        ν.real B := by
    intro v hv
    rw [hν_real]
    have hcongr : EqOn
        (fun t : ℝ ↦ S.indicator (fun p ↦ copulaDensityReal f (e.symm p)) (t, v))
        (fun t : ℝ ↦ (B.indicator f) (Int.fract (t + ∑ j : Fin m, v j)))
        (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      by_cases hBmem : Int.fract (t + ∑ j : Fin m, v j) ∈ B
      · have hpS : (t, v) ∈ S := ⟨hv, hBmem, ht⟩
        dsimp only
        rw [Set.indicator_of_mem hpS]
        simp [hBmem, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          copulaDensityReal_apply, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove]
      · simp [show (t, v) ∉ S from fun h ↦ hBmem h.2.1, hBmem]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,
      integral_Icc_fract_add_const (hf.integrableOn.indicator hB) _]
  rw [setIntegral_congr_fun (hA.inter (measurableSet_unitCube m)) hinner, setIntegral_const]
  have hindepA : (MultivariateCopula.indep m).measure.real A = volume.real (A ∩ unitCube m) := by
    rw [MultivariateCopula.measure_indep m]
    have hpi : (Measure.pi fun _ : Fin m ↦ unitUniformMeasure) =
        volume.restrict (unitCube m) := by
      simp_rw [unitUniformMeasure_def]
      rw [← Measure.restrict_pi_pi, unitCube_def]
      rfl
    rw [hpi, measureReal_restrict_apply hA]
  rw [hindepA, smul_eq_mul, mul_comm]

/-- Marginal law of the deleted-coordinate vector `x ↦ fun j ↦ x (i.succAbove j)` under
`(copulaOfDensity (m + 1) hm f hf).measure`: it equals `(MultivariateCopula.indep m).measure`. -/
theorem map_succAbove_measure_copulaOfDensity {m : ℕ} [NeZero m] (hm : 2 ≤ m + 1) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (i : Fin (m + 1)) :
    (copulaOfDensity (m + 1) hm f hf).measure.map (fun x (j : Fin m) ↦ x (i.succAbove j)) =
      (MultivariateCopula.indep m).measure := by
  have : IsProbabilityMeasure
      (volume.withDensity fun t ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator f t)) :=
    isProbabilityMeasure_withDensity_unitDensity hf
  have hmeas : Measurable
      (fun x : Fin (m + 1) → ℝ ↦
        (fun j : Fin m ↦ x (i.succAbove j), Int.fract (∑ k : Fin (m + 1), x k))) :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply (i.succAbove j)).prodMk
      (Measurable.fract (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k))
  have hfst : ((copulaOfDensity (m + 1) hm f hf).measure.map
      (fun x ↦ (fun j : Fin m ↦ x (i.succAbove j),
        Int.fract (∑ k : Fin (m + 1), x k)))).fst =
      (copulaOfDensity (m + 1) hm f hf).measure.map (fun x (j : Fin m) ↦ x (i.succAbove j)) := by
    rw [Measure.fst, Measure.map_map measurable_fst hmeas]; rfl
  rw [← hfst, map_succAbove_fract_sum_measure_copulaOfDensity hm hf i, Measure.fst_prod]

/-- Independence between the deleted-coordinate vector `U_{-i}` and the modular sum
`Int.fract (∑ k, U_k)` under `(copulaOfDensity (m + 1) hm f hf).measure`
(`prop:basicproperties`, Part 2). -/
theorem indepFun_succAbove_fract_sum_copulaOfDensity {m : ℕ} [NeZero m] (hm : 2 ≤ m + 1)
    {f : ℝ → ℝ} (hf : IsUnitDensity f) (i : Fin (m + 1)) :
    (fun (x : Fin (m + 1) → ℝ) (j : Fin m) ↦ x (i.succAbove j)) ⟂ᵢ[
      (copulaOfDensity (m + 1) hm f hf).measure]
      (fun x : Fin (m + 1) → ℝ ↦ Int.fract (∑ k : Fin (m + 1), x k)) := by
  let μ := (copulaOfDensity (m + 1) hm f hf).measure
  let ν := volume.withDensity fun t ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator f t)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_unitDensity hf
  have h1 : Measurable (fun (x : Fin (m + 1) → ℝ) (j : Fin m) ↦ x (i.succAbove j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (i.succAbove j)
  have h2 : Measurable (fun x : Fin (m + 1) → ℝ ↦ Int.fract (∑ k : Fin (m + 1), x k)) :=
    Measurable.fract (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k)
  rw [indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable]
  have hsnd : μ.map (fun x : Fin (m + 1) → ℝ ↦ Int.fract (∑ k : Fin (m + 1), x k)) = ν := by
    have hsnd' : (μ.map (fun x ↦ (fun j : Fin m ↦ x (i.succAbove j),
        Int.fract (∑ k : Fin (m + 1), x k)))).snd =
        μ.map (fun x : Fin (m + 1) → ℝ ↦ Int.fract (∑ k : Fin (m + 1), x k)) := by
      rw [Measure.snd, Measure.map_map measurable_snd (h1.prodMk h2)]; rfl
    rw [← hsnd', map_succAbove_fract_sum_measure_copulaOfDensity hm hf i, Measure.snd_prod]
  rw [map_succAbove_fract_sum_measure_copulaOfDensity hm hf i,
    map_succAbove_measure_copulaOfDensity hm hf i, hsnd]

/-- Mutual independence (`ProbabilityTheory.iIndepFun`) of the `d - 1` coordinates
`j ↦ (fun x ↦ x (i.succAbove j))` under `(copulaOfDensity (m + 1) hm f hf).measure`. -/
theorem iIndepFun_succAbove_copulaOfDensity {m : ℕ} [NeZero m] (hm : 2 ≤ m + 1) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (i : Fin (m + 1)) :
    iIndepFun (fun (j : Fin m) (x : Fin (m + 1) → ℝ) ↦ x (i.succAbove j))
      (copulaOfDensity (m + 1) hm f hf).measure := by
  let μ := (copulaOfDensity (m + 1) hm f hf).measure
  let π : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun x j ↦ x (i.succAbove j)
  have hπ : Measurable π := Measurable.of_eval fun j ↦ measurable_pi_apply (i.succAbove j)
  have hind_pi : iIndepFun (fun (j : Fin m) (y : Fin m → ℝ) ↦ y j)
      (Measure.pi fun _ : Fin m ↦ unitUniformMeasure) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_pi ⊢
  intro S sets hsets
  have hmap := map_succAbove_measure_copulaOfDensity hm hf i
  rw [MultivariateCopula.measure_indep m] at hmap
  have hinter_meas : MeasurableSet (⋂ j ∈ S, (fun y : Fin m → ℝ ↦ y j) ⁻¹' sets j) :=
    MeasurableSet.biInter S.countable_toSet fun j hj ↦ (measurable_pi_apply j) (hsets j hj)
  have hpre_inter : π ⁻¹' (⋂ j ∈ S, (fun y : Fin m → ℝ ↦ y j) ⁻¹' sets j) =
      ⋂ j ∈ S, (fun x : Fin (m + 1) → ℝ ↦ x (i.succAbove j)) ⁻¹' sets j := by
    ext x; simp [π]
  rw [← hpre_inter, ← Measure.map_apply hπ hinter_meas, hmap, hind_pi S hsets]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [← hmap, Measure.map_apply hπ ((measurable_pi_apply j) (hsets j hj))]
  rfl

end Papers.arxiv_2204_04336
