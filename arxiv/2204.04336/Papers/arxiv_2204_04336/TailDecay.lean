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

public import PaperLib.Probability.Copula.Multivariate.Survival
public import Papers.arxiv_2204_04336.Construction

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Measure

/-!
# Lower and Upper Tail Decay Along the Main Diagonal

This module formalizes Proposition 4 and the accompanying upper-tail
survival remark (`copula_density.tex:335`) of Lalancette and
Zimmerman (`arXiv:2204.04336`), proving the simplex bound, explicit paper upper bound, sharp
hypercube upper bound, asymptotic decay $C_f(t, \dots, t) = o(t^{d-1})$ as $t \downarrow 0$,
and the survival copula identity $\widehat{C}_f = C_{x \mapsto f(1 - x)}$ giving
$\widehat{C}_f(t, \dots, t) = o(t^{d-1})$ as $t \downarrow 0$.

## Main declarations

* `Papers.arxiv_2204_04336.copulaOfDensity_diag_le_simplex`: simplex upper bound
  $C_f(t, \dots, t) \le \frac{1}{(d-1)!} \int_0^{dt} r^{d-1} f(r)\,dr$.
* `Papers.arxiv_2204_04336.copulaOfDensity_diag_le_paper`: paper upper bound
  $C_f(t, \dots, t) \le \frac{d^{d-1}}{(d-1)!} t^{d-1} \int_0^{dt} f(r)\,dr$.
* `Papers.arxiv_2204_04336.copulaOfDensity_diag_le`: sharp hypercube upper bound
  $C_f(t, \dots, t) \le t^{d-1} \int_0^{dt} f(r)\,dr$.
* `Papers.arxiv_2204_04336.isLittleO_copulaOfDensity_diag`: asymptotic lower-tail decay
  $C_f(t, \dots, t) = o(t^{d-1})$ as $t \downarrow 0$.
* `Papers.arxiv_2204_04336.isUnitDensity_one_sub`: reflection stability $x \mapsto f(1 - x)$
  of unit densities on $[0, 1]$.
* `Papers.arxiv_2204_04336.survival_copulaOfDensity`: survival copula identity
  $\widehat{C}_f = C_{x \mapsto f(1 - x)}$.
* `Papers.arxiv_2204_04336.isLittleO_copulaOfDensity_survival_diag`: asymptotic upper-tail
  survival decay $\widehat{C}_f(t, \dots, t) = o(t^{d-1})$ as $t \downarrow 0$.

## Source correspondence

Corresponds to `copula_density.tex`, line 335 and
 (lines 337–357):
* `Papers.arxiv_2204_04336.copulaOfDensity_diag_le_simplex`
* `Papers.arxiv_2204_04336.copulaOfDensity_diag_le_paper`
* `Papers.arxiv_2204_04336.copulaOfDensity_diag_le`
* `Papers.arxiv_2204_04336.isLittleO_copulaOfDensity_diag`
* `Papers.arxiv_2204_04336.isUnitDensity_one_sub`
* `Papers.arxiv_2204_04336.survival_copulaOfDensity`
* `Papers.arxiv_2204_04336.isLittleO_copulaOfDensity_survival_diag`

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_2204_04336

/-! ### 2. Lower Tail Decay Along the Main Diagonal -/

private def smallCube (d : ℕ) (t : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) t

private lemma measurableSet_smallCube (d : ℕ) (t : ℝ) : MeasurableSet (smallCube d t) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma volume_smallCube {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) :
    (volume (smallCube d t)).toReal = t ^ d := by
  rw [smallCube, volume_pi_pi]
  simp [Real.volume_Icc, ht0, ENNReal.toReal_pow]

private lemma piFinSuccAbove_zero_symm_apply {m : ℕ} (x : ℝ) (w : Fin m → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (x, w) =
      Fin.cons x w := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma integral_smallCube_succ (m : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    (∫ v in smallCube (m + 1) t, f (∑ j : Fin (m + 1), v j)) =
      ∫ p in Set.Icc (0 : ℝ) t ×ˢ smallCube m t,
        f (p.1 + ∑ j : Fin m, p.2 j) ∂(volume.prod volume) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (0 : Fin (m + 1))
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have hpre : e.symm ⁻¹' smallCube (m + 1) t = Set.Icc (0 : ℝ) t ×ˢ smallCube m t := by
    ext ⟨x, w⟩
    simp only [e, Set.mem_preimage, piFinSuccAbove_zero_symm_apply, smallCube, Set.mem_univ_pi,
      Set.mem_prod, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
    (fun v : Fin (m + 1) → ℝ ↦ f (∑ j : Fin (m + 1), v j)) (smallCube (m + 1) t), hpre]
  congr 1 with ⟨x, w⟩
  simp [e, piFinSuccAbove_zero_symm_apply, Fin.sum_univ_succ]

private lemma copulaDensityReal_ae_eq_sum_smallCube {d : ℕ} (hd : 2 ≤ d) (f : ℝ → ℝ) {t : ℝ}
    (htd : t ≤ 1 / (d : ℝ)) :
    ∀ᵐ v ∂volume, v ∈ smallCube d t →
      copulaDensityReal f v = f (∑ j : Fin d, v j) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have hdt1 : (d : ℝ) * t ≤ 1 := (le_div_iff₀' hd0).mp htd
  have hae_ne : ∀ᵐ v ∂volume, v ≠ (fun _ : Fin d ↦ t) := by
    simp only [ae_iff, Classical.not_not]
    have hsing : {v : Fin d → ℝ | v = fun _ ↦ t} = Set.univ.pi fun _ : Fin d ↦ ({t} : Set ℝ) := by
      ext v; simp [funext_iff]
    rw [hsing, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp)
  filter_upwards [hae_ne] with v hv_ne hv_mem
  rw [copulaDensityReal_apply]
  congr 1
  rw [smallCube, Set.mem_univ_pi] at hv_mem
  obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ t := by
    by_contra h; push Not at h; exact hv_ne (funext h)
  have hsum_lt : ∑ j : Fin d, v j < ∑ _ : Fin d, t :=
    Finset.sum_lt_sum (fun j _ ↦ (hv_mem j).2)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hv_mem i).2 hi⟩
  exact Int.fract_eq_self.mpr ⟨Finset.sum_nonneg fun j _ ↦ (hv_mem j).1, by
    calc ∑ j : Fin d, v j < ∑ _ : Fin d, t := hsum_lt
      _ = (d : ℝ) * t := by simp
      _ ≤ 1 := hdt1⟩

private lemma integrableOn_smallCube_sum {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {t : ℝ} (htd : t ≤ 1 / (d : ℝ)) :
    IntegrableOn (fun v : Fin d → ℝ ↦ f (∑ j : Fin d, v j)) (smallCube d t) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have ht1 : t ≤ 1 := htd.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) hd0.le)
  have hsub : smallCube d t ⊆ unitCube d := by
    intro v hv
    rw [smallCube, Set.mem_univ_pi] at hv
    rw [mem_unitCube]
    exact fun j ↦ ⟨(hv j).1, (hv j).2.trans ht1⟩
  refine ((integrableOn_copulaDensityReal hf d).mono_set hsub).congr_fun_ae ?_
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_smallCube d t)]
  exact copulaDensityReal_ae_eq_sum_smallCube hd f htd

private lemma copulaOfDensity_diag_eq_integral_sum {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) {t : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ 1 / (d : ℝ)) :
    copulaOfDensity d hd f hf (fun _ ↦ Set.projIcc 0 1 zero_le_one t) =
      ∫ v in smallCube d t, f (∑ j : Fin d, v j) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have ht1 : t ≤ 1 := htd.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) hd0.le)
  have hproj : ∀ j : Fin d, ((Set.projIcc 0 1 zero_le_one t : unitInterval) : ℝ) = t := fun _ ↦ by
    rw [Set.coe_projIcc, min_eq_right ht1, max_eq_right ht0]
  rw [copulaOfDensity_eq_setIntegral]
  have hset : (Set.univ.pi fun j : Fin d ↦
      Set.Icc (0 : ℝ) ((Set.projIcc 0 1 zero_le_one t : unitInterval) : ℝ)) = smallCube d t := by
    ext v; simp only [smallCube, Set.mem_univ_pi]
    exact forall_congr' fun j ↦ by rw [hproj j]
  rw [hset]
  exact setIntegral_congr_ae (measurableSet_smallCube d t)
    (copulaDensityReal_ae_eq_sum_smallCube hd f htd)

private def stdSimplex : (m : ℕ) → ℝ → Set (Fin m → ℝ)
  | m, r => {w | (∀ j : Fin m, 0 ≤ w j) ∧ ∑ j : Fin m, w j ≤ r}

private def simplexCone (m : ℕ) (R : ℝ) : Set (ℝ × (Fin m → ℝ)) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) R ∧ p.2 ∈ stdSimplex m p.1}

private lemma measurableSet_simplexCone (m : ℕ) (R : ℝ) :
    MeasurableSet (simplexCone m R) := by
  have hS_eq : simplexCone m R =
      (Set.Icc (0 : ℝ) R ×ˢ Set.univ.pi fun _ : Fin m ↦ Set.Ici (0 : ℝ)) ∩
        {p : ℝ × (Fin m → ℝ) | ∑ j : Fin m, p.2 j ≤ p.1} := by
    ext ⟨x, w⟩
    simp only [simplexCone, stdSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ_pi, Set.mem_Ici]
    tauto
  rw [hS_eq]
  exact (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).inter
    (measurableSet_le (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).comp measurable_snd) measurable_fst)

private lemma stdSimplex_props : ∀ (m : ℕ) {r : ℝ}, 0 ≤ r →
    MeasurableSet (stdSimplex m r) ∧
      (volume (stdSimplex m r)).toReal = r ^ m / (m.factorial : ℝ) ∧
      volume (stdSimplex m r) ≠ ⊤
  | 0, r, hr => by
    have huniv : stdSimplex 0 r = Set.univ := by ext w; simp [stdSimplex, hr]
    rw [huniv]
    refine ⟨MeasurableSet.univ, ?_, by simp⟩
    rw [← Set.pi_univ Set.univ, volume_pi_pi]; simp
  | m + 1, r, hr => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (0 : Fin (m + 1))
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    let S : Set (ℝ × (Fin m → ℝ)) :=
      {p | p.1 ∈ Set.Icc (0 : ℝ) r ∧ p.2 ∈ stdSimplex m (r - p.1)}
    have hpre : e.symm ⁻¹' stdSimplex (m + 1) r = S := by
      ext ⟨x, w⟩
      simp only [e, S, stdSimplex, Set.mem_preimage, piFinSuccAbove_zero_symm_apply,
        Set.mem_ofPred_eq, Set.mem_Icc, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.sum_univ_succ]
      constructor
      · rintro ⟨⟨hx0, hw0⟩, hsum⟩
        have hwsum : 0 ≤ ∑ j : Fin m, w j := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hw0 j
        exact ⟨⟨hx0, by linarith⟩, hw0, by linarith⟩
      · rintro ⟨⟨hx0, _⟩, hw0, hsum⟩
        exact ⟨⟨hx0, hw0⟩, by linarith⟩
    have hmeasS : MeasurableSet S := by
      have hS_eq : S = (Set.Icc (0 : ℝ) r ×ˢ Set.univ.pi fun _ : Fin m ↦ Set.Ici (0 : ℝ)) ∩
          {p : ℝ × (Fin m → ℝ) | p.1 + ∑ j : Fin m, p.2 j ≤ r} := by
        ext ⟨x, w⟩
        simp only [S, stdSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod,
          Set.mem_univ_pi, Set.mem_Ici]
        constructor
        · rintro ⟨hx, hw0, hsum⟩; exact ⟨⟨hx, hw0⟩, by linarith⟩
        · rintro ⟨⟨hx, hw0⟩, hsum⟩; exact ⟨hx, hw0, by linarith⟩
      rw [hS_eq]
      exact (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).inter
        (measurableSet_Iic.preimage (measurable_fst.add
          (Finset.measurable_sum Finset.univ fun j _ ↦
            (measurable_pi_apply j).comp measurable_snd)))
    have hmeas : MeasurableSet (stdSimplex (m + 1) r) := by
      have himg : e.symm '' S = stdSimplex (m + 1) r := by
        rw [← hpre, Set.image_preimage_eq _ e.symm.surjective]
      rw [← himg]
      exact e.symm.measurableEmbedding.measurableSet_image.mpr hmeasS
    have hvol_eq : volume (stdSimplex (m + 1) r) = (volume.prod volume) S := by
      rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
    rw [hvol_eq, Measure.prod_apply hmeasS]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
        ENNReal.ofReal ((Set.Icc (0 : ℝ) r).indicator
          (fun x ↦ (r - x) ^ m / (m.factorial : ℝ)) x) := by
      intro x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) r
      · have hpre_x : Prod.mk x ⁻¹' S = stdSimplex m (r - x) := by
          ext w; simp [S, hx.1, hx.2]
        obtain ⟨_, htoReal, hneTop⟩ := stdSimplex_props m (sub_nonneg.mpr hx.2)
        rw [hpre_x, Set.indicator_of_mem hx, ← htoReal, ENNReal.ofReal_toReal hneTop]
      · have hpre_x : Prod.mk x ⁻¹' S = ∅ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and, S]
          exact fun h ↦ absurd h hx
        rw [hpre_x, measure_empty, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
    simp_rw [hslice]
    have hint_f : IntegrableOn (fun x : ℝ ↦ (r - x) ^ m / (m.factorial : ℝ)) (Set.Icc (0 : ℝ) r) :=
      ((continuous_const.sub continuous_id).pow m |>.div_const _).integrableOn_Icc
    have hnn_f : ∀ x ∈ Set.Icc (0 : ℝ) r, 0 ≤ (r - x) ^ m / (m.factorial : ℝ) :=
      fun x hx ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) m) (Nat.cast_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_f.integrable_indicator measurableSet_Icc)
      (Eventually.of_forall fun x ↦ Set.indicator_nonneg hnn_f x)]
    refine ⟨hmeas, ?_, ENNReal.ofReal_ne_top⟩
    rw [ENNReal.toReal_ofReal (integral_nonneg fun x ↦ Set.indicator_nonneg hnn_f x),
      integral_indicator measurableSet_Icc, integral_div]
    have hpow_int : (∫ x in Set.Icc (0 : ℝ) r, (r - x) ^ m) = r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
        intervalIntegral.integral_comp_sub_left (fun y : ℝ ↦ y ^ m) r, sub_self, sub_zero,
        integral_pow]
      simp
    rw [hpow_int, Nat.factorial_succ, Nat.cast_mul]
    field_simp

private lemma cone_slice_indicator {m : ℕ} {R : ℝ} {α : Type*} [Zero α] (g : ℝ → α) (r : ℝ) :
    (fun w : Fin m → ℝ ↦
      (simplexCone m R).indicator (fun p ↦ g p.1) (r, w)) =
    if r ∈ Set.Icc (0 : ℝ) R then (stdSimplex m r).indicator (fun _ ↦ g r) else 0 := by
  ext w
  by_cases hr : r ∈ Set.Icc (0 : ℝ) R
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    by_cases hw : w ∈ stdSimplex m r
    · rw [Set.indicator_of_mem (show (r, w) ∈ simplexCone m R from ⟨hr, hw⟩),
        Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem (show (r, w) ∉ simplexCone m R from fun h ↦ hw h.2),
        Set.indicator_of_notMem hw]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), Pi.zero_apply,
      Set.indicator_of_notMem (show (r, w) ∉ simplexCone m R from fun h ↦ hr h.1)]

/-- **Proposition, simplex upper bound**: for `d ≥ 2` and
`0 ≤ t ≤ 1 / d`,
`C_f(t, ..., t) ≤ (1 / (d - 1)!) * ∫_{r ∈ [0, d * t]} r^{d - 1} * f(r) dr`. -/
theorem copulaOfDensity_diag_le_simplex {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {t : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ 1 / (d : ℝ)) :
    copulaOfDensity d hd f hf (fun _ ↦ Set.projIcc 0 1 zero_le_one t) ≤
      (1 / ((d - 1).factorial : ℝ)) *
        ∫ r in Set.Icc (0 : ℝ) ((d : ℝ) * t), r ^ (d - 1) * f r := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have hdt1 : (d : ℝ) * t ≤ 1 := (le_div_iff₀' hd0).mp htd
  rw [copulaOfDensity_diag_eq_integral_sum hd hf ht0 htd]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m, rfl⟩
  rw [integral_smallCube_succ]
  let R : ℝ := ((m + 1 : ℕ) : ℝ) * t
  have hR1 : R ≤ 1 := hdt1
  let cone : Set (ℝ × (Fin m → ℝ)) := simplexCone m R
  have hmeas_cone : MeasurableSet cone := measurableSet_simplexCone m R
  let ψ : ℝ × (Fin m → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    { toFun := fun q ↦ (q.1 + ∑ j : Fin m, q.2 j, q.2)
      invFun := fun p ↦ (p.1 - ∑ j : Fin m, p.2 j, p.2)
      left_inv := fun ⟨u, w⟩ ↦ by ext <;> simp
      right_inv := fun ⟨r, w⟩ ↦ by ext <;> simp
      measurable_toFun :=
        (measurable_fst.add (Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_pi_apply j).comp measurable_snd)).prodMk measurable_snd
      measurable_invFun :=
        (measurable_fst.sub (Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_pi_apply j).comp measurable_snd)).prodMk measurable_snd }
  have hmp_ψ : MeasurePreserving ψ (volume.prod volume) (volume.prod volume) := by
    let sw := MeasurableEquiv.prodComm (α := ℝ) (β := Fin m → ℝ)
    have hsw : MeasurePreserving sw (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap
    have hskew : MeasurePreserving
        (fun q : (Fin m → ℝ) × ℝ ↦ (q.1, q.2 + ∑ j : Fin m, q.1 j))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product
        (measurable_snd.add (Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_pi_apply j).comp measurable_fst))
        (Eventually.of_forall fun (w : Fin m → ℝ) ↦
          (measurePreserving_add_right volume (∑ j : Fin m, w j)).map_eq)
    have hcomp : (ψ : ℝ × (Fin m → ℝ) → ℝ × (Fin m → ℝ)) =
        sw.symm ∘ (fun q : (Fin m → ℝ) × ℝ ↦ (q.1, q.2 + ∑ j : Fin m, q.1 j)) ∘ sw := by
      ext ⟨u, w⟩ <;> rfl
    rw [hcomp]
    exact hsw.symm.comp (hskew.comp hsw)
  have hsub_pre : Set.Icc (0 : ℝ) t ×ˢ smallCube m t ⊆ ψ ⁻¹' cone := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    rw [smallCube, Set.mem_univ_pi] at hw
    simp only [ψ, cone, simplexCone, stdSimplex, Set.mem_preimage, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, Set.mem_ofPred_eq, Set.mem_Icc]
    have hw_nn : ∀ j : Fin m, 0 ≤ w j := fun j ↦ (hw j).1
    have hw_sum_le : ∑ j : Fin m, w j ≤ (m : ℝ) * t := by
      calc ∑ j : Fin m, w j ≤ ∑ _ : Fin m, t := Finset.sum_le_sum fun j _ ↦ (hw j).2
        _ = (m : ℝ) * t := by simp
    have hR_eq : R = t + (m : ℝ) * t := by dsimp only [R]; push_cast; ring
    exact ⟨⟨by linarith [hu.1, Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hw_nn j],
      by linarith [hu.2]⟩, hw_nn, by linarith [hu.1]⟩
  have hint_cone : IntegrableOn (fun p : ℝ × (Fin m → ℝ) ↦ f p.1) cone (volume.prod volume) := by
    rw [IntegrableOn]
    refine ⟨(hf.measurable.comp measurable_fst).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator hmeas_cone,
      lintegral_prod (fun p : ℝ × (Fin m → ℝ) ↦ cone.indicator (fun p ↦ ‖f p.1‖ₑ) p)
        ((hf.measurable.comp measurable_fst).eNorm.indicator hmeas_cone).aemeasurable]
    have hslice_int :
        (fun r : ℝ ↦
          ∫⁻ w : Fin m → ℝ, cone.indicator (fun p : ℝ × (Fin m → ℝ) ↦ ‖f p.1‖ₑ) (r, w)) =
          (Set.Icc (0 : ℝ) R).indicator (fun r ↦ ‖f r‖ₑ * volume (stdSimplex m r)) := by
      ext r
      rw [cone_slice_indicator (fun x ↦ ‖f x‖ₑ) r]
      split_ifs with hr
      · rw [lintegral_indicator_const (stdSimplex_props m hr.1).1, Set.indicator_of_mem hr]
      · rw [Set.indicator_of_notMem hr]; exact lintegral_zero
    rw [hslice_int, lintegral_indicator measurableSet_Icc]
    have hdom : ∀ r ∈ Set.Icc (0 : ℝ) R,
        ‖f r‖ₑ * volume (stdSimplex m r) ≤ ‖f r‖ₑ * ENNReal.ofReal (1 / (m.factorial : ℝ)) := by
      intro r hr
      obtain ⟨_, htoReal, hneTop⟩ := stdSimplex_props m hr.1
      gcongr
      rw [← ENNReal.ofReal_toReal hneTop, htoReal]
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (pow_le_one₀ hr.1 (hr.2.trans hR1)) (Nat.cast_nonneg _))
    calc ∫⁻ r in Set.Icc (0 : ℝ) R, ‖f r‖ₑ * volume (stdSimplex m r)
        ≤ ∫⁻ r in Set.Icc (0 : ℝ) R, ‖f r‖ₑ * ENNReal.ofReal (1 / (m.factorial : ℝ)) :=
          setLIntegral_mono' measurableSet_Icc hdom
      _ = (∫⁻ r in Set.Icc (0 : ℝ) R, ‖f r‖ₑ) * ENNReal.ofReal (1 / (m.factorial : ℝ)) :=
          lintegral_mul_const _ hf.measurable.eNorm
      _ < ⊤ := ENNReal.mul_lt_top
          ((hf.integrableOn.mono_set (Set.Icc_subset_Icc_right hR1)).2) ENNReal.ofReal_lt_top
  have hmono : (∫ q in Set.Icc (0 : ℝ) t ×ˢ smallCube m t, f (q.1 + ∑ j : Fin m, q.2 j)
      ∂(volume.prod volume)) ≤ ∫ p in cone, f p.1 ∂(volume.prod volume) := by
    have hcongr_ψ : Set.EqOn (fun q : ℝ × (Fin m → ℝ) ↦ f (ψ q).1)
        (fun q : ℝ × (Fin m → ℝ) ↦ f (q.1 + ∑ j : Fin m, q.2 j)) (ψ ⁻¹' cone) :=
      fun ⟨_, _⟩ _ ↦ rfl
    rw [← hmp_ψ.setIntegral_preimage_emb ψ.measurableEmbedding
        (fun p : ℝ × (Fin m → ℝ) ↦ f p.1) cone,
      setIntegral_congr_fun (ψ.measurableSet_preimage.mpr hmeas_cone) hcongr_ψ]
    refine setIntegral_mono_set (hmp_ψ.integrableOn_comp_preimage ψ.measurableEmbedding |>.mpr
      hint_cone |>.congr_fun (fun q hq ↦ hcongr_ψ hq) (ψ.measurableSet_preimage.mpr hmeas_cone))
      (ae_restrict_of_forall_mem (ψ.measurableSet_preimage.mpr hmeas_cone) fun ⟨u, w⟩ hq ↦ ?_)
      (Eventually.of_forall fun q hq ↦ hsub_pre hq)
    simp only [ψ, cone, simplexCone, stdSimplex, Set.mem_preimage, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, Set.mem_ofPred_eq, Set.mem_Icc] at hq
    exact hf.nonneg ⟨by linarith [hq.1.1, Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hq.2.1 j],
      by linarith [hq.1.2, hR1]⟩
  have hcone_eval : (∫ p in cone, f p.1 ∂(volume.prod volume)) =
      (1 / (m.factorial : ℝ)) * ∫ r in Set.Icc (0 : ℝ) R, r ^ m * f r := by
    rw [← integral_indicator hmeas_cone,
      integral_prod _ ((integrable_indicator_iff hmeas_cone).mpr hint_cone)]
    have hinner : ∀ r : ℝ,
        (∫ w : Fin m → ℝ, cone.indicator (fun p : ℝ × (Fin m → ℝ) ↦ f p.1) (r, w)) =
          (Set.Icc (0 : ℝ) R).indicator (fun r ↦ (1 / (m.factorial : ℝ)) * (r ^ m * f r)) r := by
      intro r
      rw [cone_slice_indicator f r]
      split_ifs with hr
      · obtain ⟨hmeas_s, htoReal, _⟩ := stdSimplex_props m hr.1
        rw [integral_indicator_const _ hmeas_s, smul_eq_mul, measureReal_def, htoReal,
          Set.indicator_of_mem hr]; ring
      · simp [hr]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Icc, integral_const_mul]
  exact hmono.trans_eq hcone_eval

/-- **Proposition, paper's explicit upper bound**: for `d ≥ 2` and
`0 ≤ t ≤ 1 / d`,
`C_f(t, ..., t) ≤ (d ^ (d - 1) / (d - 1)!) * t ^ (d - 1) * ∫_{r ∈ [0, d * t]} f(r) dr`. -/
theorem copulaOfDensity_diag_le_paper {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {t : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ 1 / (d : ℝ)) :
    copulaOfDensity d hd f hf (fun _ ↦ Set.projIcc 0 1 zero_le_one t) ≤
      (d : ℝ) ^ (d - 1) / (d - 1).factorial * t ^ (d - 1) *
        ∫ r in Set.Icc (0 : ℝ) ((d : ℝ) * t), f r := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have hdt1 : (d : ℝ) * t ≤ 1 := (le_div_iff₀' hd0).mp htd
  have hint_f : IntegrableOn f (Set.Icc (0 : ℝ) ((d : ℝ) * t)) :=
    hf.integrableOn.mono_set (Set.Icc_subset_Icc_right hdt1)
  have hint_rf : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * f r)
      (Set.Icc (0 : ℝ) ((d : ℝ) * t)) := by
    refine hint_f.bdd_mul (c := 1) (measurable_id.pow_const (d - 1)).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg hr.1 _)]; exact pow_le_one₀ hr.1 (hr.2.trans hdt1)
  have hmono : (∫ r in Set.Icc (0 : ℝ) ((d : ℝ) * t), r ^ (d - 1) * f r) ≤
      ∫ r in Set.Icc (0 : ℝ) ((d : ℝ) * t), ((d : ℝ) * t) ^ (d - 1) * f r := by
    refine setIntegral_mono_on hint_rf (hint_f.const_mul _) measurableSet_Icc fun r hr ↦ ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1 hr.2 _)
      (hf.nonneg ⟨hr.1, hr.2.trans hdt1⟩)
  rw [integral_const_mul, mul_pow] at hmono
  calc copulaOfDensity d hd f hf (fun _ ↦ Set.projIcc 0 1 zero_le_one t)
      ≤ (1 / ((d - 1).factorial : ℝ)) *
          ∫ r in Set.Icc (0 : ℝ) ((d : ℝ) * t), r ^ (d - 1) * f r :=
        copulaOfDensity_diag_le_simplex hd hf ht0 htd
    _ ≤ (1 / ((d - 1).factorial : ℝ)) *
          ((d : ℝ) ^ (d - 1) * t ^ (d - 1) * ∫ r in Set.Icc (0 : ℝ) ((d : ℝ) * t), f r) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (d : ℝ) ^ (d - 1) / (d - 1).factorial * t ^ (d - 1) *
          ∫ r in Set.Icc (0 : ℝ) ((d : ℝ) * t), f r := by ring

/-- **Proposition, sharp hypercube upper bound**: for `d ≥ 2` and
`0 ≤ t ≤ 1 / d`,
`C_f(t, ..., t) ≤ t ^ (d - 1) * ∫_{r ∈ [0, d * t]} f(r) dr`. -/
theorem copulaOfDensity_diag_le {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {t : ℝ} (ht0 : 0 ≤ t) (htd : t ≤ 1 / (d : ℝ)) :
    copulaOfDensity d hd f hf (fun _ ↦ Set.projIcc 0 1 zero_le_one t) ≤
      t ^ (d - 1) * ∫ r in Set.Icc (0 : ℝ) ((d : ℝ) * t), f r := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have hdt1 : (d : ℝ) * t ≤ 1 := (le_div_iff₀' hd0).mp htd
  rw [copulaOfDensity_diag_eq_integral_sum hd hf ht0 htd]
  have hint_cube := integrableOn_smallCube_sum hd hf htd
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m, rfl⟩
  rw [integral_smallCube_succ]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (0 : Fin (m + 1))
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have hpre : e.symm ⁻¹' smallCube (m + 1) t = Set.Icc (0 : ℝ) t ×ˢ smallCube m t := by
    ext ⟨x, w⟩
    simp only [e, Set.mem_preimage, piFinSuccAbove_zero_symm_apply, smallCube, Set.mem_univ_pi,
      Set.mem_prod, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin m → ℝ) ↦ f (p.1 + ∑ j : Fin m, p.2 j))
      (Set.Icc (0 : ℝ) t ×ˢ smallCube m t) (volume.prod volume) := by
    have h1 := (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hint_cube
    rw [hpre] at h1
    refine h1.congr_fun (fun ⟨x, w⟩ _ ↦ ?_) (measurableSet_Icc.prod (measurableSet_smallCube m t))
    simp [e, Fin.sum_univ_succ]
  rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
  rw [← Measure.prod_restrict, integral_prod_symm _ hint_prod]
  have hinner_le : ∀ w ∈ smallCube m t,
      (∫ x in Set.Icc (0 : ℝ) t, f (x + ∑ j : Fin m, w j)) ≤
        ∫ r in Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * t), f r := by
    intro w hw
    rw [smallCube, Set.mem_univ_pi] at hw
    set s : ℝ := ∑ j : Fin m, w j
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ (hw j).1
    have hst : s + t ≤ ((m + 1 : ℕ) : ℝ) * t := by
      have hw_le : s ≤ (m : ℝ) * t := by
        calc ∑ j : Fin m, w j ≤ ∑ _ : Fin m, t := Finset.sum_le_sum fun j _ ↦ (hw j).2
          _ = (m : ℝ) * t := by simp
      have hR_eq : ((m + 1 : ℕ) : ℝ) * t = t + (m : ℝ) * t := by push_cast; ring
      linarith
    have hpre_add : (· + s) ⁻¹' Set.Icc s (s + t) = Set.Icc (0 : ℝ) t := by
      ext x; simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [← hpre_add, (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (Homeomorph.addRight s).measurableEmbedding f (Set.Icc s (s + t))]
    refine setIntegral_mono_set
      (hf.integrableOn.mono_set (Set.Icc_subset_Icc_right hdt1))
      (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
        hf.nonneg ⟨hr.1, hr.2.trans hdt1⟩)
      (Eventually.of_forall fun r hr ↦ ⟨hs0.trans hr.1, hr.2.trans hst⟩)
  calc (∫ w in smallCube m t, ∫ x in Set.Icc (0 : ℝ) t, f (x + ∑ j : Fin m, w j))
      ≤ ∫ _ in smallCube m t, ∫ r in Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * t), f r :=
        setIntegral_mono_on hint_prod.integral_prod_right (integrableOn_const (by
          rw [smallCube, volume_pi_pi]; exact ENNReal.prod_ne_top fun _ _ ↦ by simp))
          (measurableSet_smallCube m t) hinner_le
    _ = t ^ m * ∫ r in Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * t), f r := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_smallCube ht0]

private lemma tendsto_setIntegral_Icc_zero_mul_nhdsGT {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) :
    Tendsto (fun t : ℝ ↦ ∫ r in Set.Icc (0 : ℝ) ((d : ℝ) * t), f r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have h1d0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hlim0 : Tendsto (fun t : ℝ ↦ ∫ r in Set.Icc (0 : ℝ) 1,
      (Set.Icc (0 : ℝ) ((d : ℝ) * t)).indicator f r)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ in Set.Icc (0 : ℝ) 1, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ))
      (F := fun t r ↦ (Set.Icc (0 : ℝ) ((d : ℝ) * t)).indicator f r) f ?_ ?_ hf.integrableOn ?_
    · exact Eventually.of_forall fun t ↦
        (hf.measurable.indicator measurableSet_Icc).aestronglyMeasurable
    · exact Eventually.of_forall fun t ↦
        ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ by
          by_cases hmem : r ∈ Set.Icc (0 : ℝ) ((d : ℝ) * t)
          · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (hf.nonneg hr)]
          · rw [Set.indicator_of_notMem hmem, norm_zero]
            exact hf.nonneg hr
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)] with r hr_oo hr_mem
      have hr0 : 0 < r := (hr_oo.mpr hr_mem).1
      have hmul_tendsto : Tendsto (fun t : ℝ ↦ (d : ℝ) * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Tendsto (fun t : ℝ ↦ (d : ℝ) * t) (𝓝[>] (0 : ℝ)) (𝓝 ((d : ℝ) * 0)) :=
          (continuous_const.mul continuous_id).continuousWithinAt
        simpa only [mul_zero] using hc
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          (Set.Icc (0 : ℝ) ((d : ℝ) * t)).indicator f r = 0 := by
        filter_upwards [hmul_tendsto.eventually (Iio_mem_nhds hr0)] with t ht
        exact Set.indicator_of_notMem
          (fun (h : r ∈ Set.Icc (0 : ℝ) ((d : ℝ) * t)) ↦ not_lt_of_ge h.2 ht) f
      exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun _ h ↦ h.symm)
  have hlim : Tendsto (fun t : ℝ ↦ ∫ r in Set.Icc (0 : ℝ) 1,
      (Set.Icc (0 : ℝ) ((d : ℝ) * t)).indicator f r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hlim0
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h1d0] with t ht
  have hdt1 : (d : ℝ) * t ≤ 1 := (le_div_iff₀' hd0).mp ht.2.le
  rw [setIntegral_indicator measurableSet_Icc]
  congr 2; ext r; simp only [Set.mem_inter_iff, Set.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.trans hdt1⟩, h⟩⟩

/-- **Proposition**: for every univariate unit density `f` on `[0, 1]` and
dimension `d ≥ 2`, the diagonal of `C_f` decays faster than `t ^ (d - 1)` as `t ↓ 0`:
`C_f(t, ..., t) = o(t ^ (d - 1))`. -/
theorem isLittleO_copulaOfDensity_diag {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (fun t : ℝ ↦ copulaOfDensity d hd f hf (fun _ ↦ Set.projIcc 0 1 zero_le_one t))
      =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (d - 1)) := by
  have : NeZero d := ⟨by omega⟩
  have h1d0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Ioo_mem_nhdsGT h1d0,
    (tendsto_setIntegral_Icc_zero_mul_nhdsGT hd hf).eventually (Iio_mem_nhds hc)] with t ht hint_lt
  have hnonneg : 0 ≤ copulaOfDensity d hd f hf (fun _ ↦ Set.projIcc 0 1 zero_le_one t) := by
    rw [copulaOfDensity_apply]
    exact ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
  calc copulaOfDensity d hd f hf (fun _ ↦ Set.projIcc 0 1 zero_le_one t)
      ≤ t ^ (d - 1) * ∫ r in Set.Icc (0 : ℝ) ((d : ℝ) * t), f r :=
        copulaOfDensity_diag_le hd hf ht.1.le ht.2.le
    _ = (∫ r in Set.Icc (0 : ℝ) ((d : ℝ) * t), f r) * t ^ (d - 1) := mul_comm _ _
    _ ≤ c * t ^ (d - 1) :=
        mul_le_mul_of_nonneg_right hint_lt.le (pow_nonneg ht.1.le _)

/-! ### 3. Upper-Tail Survival Analog -/

/-- If `f` is a univariate unit density on `[0, 1]`, then so is its reflection
`x ↦ f (1 - x)`. -/
theorem isUnitDensity_one_sub {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    IsUnitDensity (fun x ↦ f (1 - x)) := by
  rw [isUnitDensity_iff]
  refine ⟨hf.measurable.comp (measurable_const.sub measurable_id),
    fun x hx ↦ hf.nonneg ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩, ?_⟩
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hmp : MeasurePreserving (fun x : ℝ ↦ 1 - x) volume volume :=
    Measure.measurePreserving_sub_left volume (1 : ℝ)
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ 1 - x) :=
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
  have hstep := hmp.setIntegral_preimage_emb hemb f (Set.Icc (0 : ℝ) 1)
  rw [hpre] at hstep
  rw [hstep, hf.integral_eq_one]

private lemma copulaMeasure_real_apply {d : ℕ} {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) :
    (copulaMeasure d f).real s = ∫ x in s ∩ unitCube d, copulaDensityReal f x := by
  have hint : Integrable ((unitCube d).indicator (copulaDensityReal f)) volume :=
    (integrable_indicator_iff (measurableSet_unitCube d)).mpr (integrableOn_copulaDensityReal hf d)
  have hnn : 0 ≤ᵐ[volume.restrict s] (unitCube d).indicator (copulaDensityReal f) :=
    Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun y _ ↦ copulaDensityReal_nonneg hf y) x
  rw [measureReal_def, copulaMeasure_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn hnn,
    setIntegral_indicator (measurableSet_unitCube d),
    ENNReal.toReal_ofReal (setIntegral_nonneg (hs.inter (measurableSet_unitCube d))
      fun x _ ↦ copulaDensityReal_nonneg hf x)]

private lemma volume_fract_sum_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    volume {y : Fin d → ℝ | Int.fract (∑ i : Fin d, y i) = 0} = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m, rfl⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (0 : Fin (m + 1))
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  let S : Set (Fin (m + 1) → ℝ) := {y | Int.fract (∑ i : Fin (m + 1), y i) = 0}
  have hS : MeasurableSet S :=
    (measurableSet_singleton (0 : ℝ)).preimage
      (Measurable.fract (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i))
  have hpre_meas : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
  rw [show volume {y : Fin (m + 1) → ℝ | Int.fract (∑ i : Fin (m + 1), y i) = 0} = volume S
      from rfl,
    ← hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hpre_meas]
  have hslice : ∀ w : Fin m → ℝ, volume ((fun x : ℝ ↦ (x, w)) ⁻¹' (e.symm ⁻¹' S)) = 0 := by
    intro w
    let c : ℝ := ∑ j : Fin m, w j
    have hsub : (fun x : ℝ ↦ (x, w)) ⁻¹' (e.symm ⁻¹' S) ⊆
        Set.range (fun n : ℤ ↦ (n : ℝ) - c) := by
      intro x hx
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, e, piFinSuccAbove_zero_symm_apply,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hx
      obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.mp hx
      exact ⟨n, by dsimp only [c]; linarith⟩
    exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
  simp_rw [hslice]
  exact lintegral_zero

/-- The survival copula of `C_f` (`copulaOfDensity d hd f hf`) equals `C_{x ↦ f (1 - x)}`, the
copula generated by the reflected unit density `x ↦ f (1 - x)`. -/
theorem survival_copulaOfDensity {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (copulaOfDensity d hd f hf).survival =
      copulaOfDensity d hd (fun x ↦ f (1 - x)) (isUnitDensity_one_sub hf) := by
  have : NeZero d := ⟨by omega⟩
  have : IsProbabilityMeasure (copulaMeasure d f) :=
    isProbabilityMeasure_copulaMeasure (by omega) hf
  ext u
  rw [MultivariateCopula.survival_apply]
  have hC_fun : (copulaOfDensity d hd f hf : (Fin d → unitInterval) → ℝ) =
      fun v ↦ (copulaMeasure d f).real {x : Fin d → ℝ | ∀ i : Fin d, x i ≤ (v i : ℝ)} := by
    ext v
    rw [copulaOfDensity_apply]
    congr 1
    ext x
    simp [Pi.le_def]
  rw [hC_fun, hyperrectVol_measureReal_sublevel (copulaMeasure d f)
    (fun i (x : Fin d → ℝ) ↦ x i) (fun i ↦ measurable_pi_apply i)
    (fun i ↦ unitInterval.le_one _)]
  let S : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d ↦ Set.Ioc (1 - (u i : ℝ)) 1
  have hS_eq : {x : Fin d → ℝ | ∀ i : Fin d,
      ((unitInterval.symm (u i) : unitInterval) : ℝ) < x i ∧
        x i ≤ ((1 : Fin d → unitInterval) i : ℝ)} = S := by
    ext x
    simp [S, unitInterval.coe_symm_eq]
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hS_inter : S ∩ unitCube d = S := by
    refine Set.inter_eq_left.mpr fun x hx ↦ mem_unitCube.mpr fun i ↦ ?_
    have hi := hx i (Set.mem_univ i)
    exact ⟨by linarith [hi.1, unitInterval.le_one (u i)], hi.2⟩
  rw [hS_eq, copulaMeasure_real_apply hf hS_meas, hS_inter]
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    { toFun := fun x i ↦ 1 - x i
      invFun := fun x i ↦ 1 - x i
      left_inv := fun x ↦ by ext i; ring
      right_inv := fun x ↦ by ext i; ring
      measurable_toFun :=
        measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
      measurable_invFun :=
        measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i) }
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_pi fun (_ : Fin d) ↦ Measure.measurePreserving_sub_left volume (1 : ℝ)
  let T : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d ↦ Set.Ico (0 : ℝ) (u i : ℝ)
  have hpre : e ⁻¹' S = T := by
    ext y
    simp only [e, S, T, Set.mem_preimage, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      Set.mem_univ_pi, Set.mem_Ioc, Set.mem_Ico]
    exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding (copulaDensityReal f) S, hpre]
  let T' : Set (Fin d → ℝ) := Set.univ.pi fun i : Fin d ↦ Set.Icc (0 : ℝ) (u i : ℝ)
  have hT_ae : T =ᵐ[volume] T' := Measure.pi_Ico_ae_eq_pi_Icc
  rw [setIntegral_congr_set hT_ae]
  have hae_ne : ∀ᵐ (y : Fin d → ℝ) ∂volume, Int.fract (∑ i : Fin d, y i) ≠ 0 := by
    rw [ae_iff]
    simpa [not_not] using volume_fract_sum_eq_zero (by omega : 1 ≤ d)
  have hae_eq : ∀ᵐ (y : Fin d → ℝ) ∂volume, y ∈ T' →
      copulaDensityReal f (e y) = copulaDensityReal (fun x ↦ f (1 - x)) y := by
    filter_upwards [hae_ne] with y hy _
    simp only [copulaDensityReal_apply, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    congr 1
    have hsum : (∑ i : Fin d, (1 - y i)) = -(∑ i : Fin d, y i) + ((d : ℤ) : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [hsum, Int.fract_add_intCast, Int.fract_neg hy]
  have hT'_meas : MeasurableSet T' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [setIntegral_congr_ae hT'_meas hae_eq,
    ← copulaOfDensity_eq_setIntegral d hd (fun x ↦ f (1 - x)) (isUnitDensity_one_sub hf) u]

/-- **Proposition, upper-tail survival analog**: for every univariate unit
density `f` on `[0, 1]` and dimension `d ≥ 2`, the survival copula diagonal decays faster than
`t ^ (d - 1)` as `t ↓ 0`: `Ĉ_f(t, ..., t) = o(t ^ (d - 1))`. -/
theorem isLittleO_copulaOfDensity_survival_diag {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) :
    (fun t : ℝ ↦ (copulaOfDensity d hd f hf).survival (fun _ ↦ Set.projIcc 0 1 zero_le_one t))
      =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (d - 1)) := by
  simp_rw [survival_copulaOfDensity hd hf]
  exact isLittleO_copulaOfDensity_diag hd (isUnitDensity_one_sub hf)

end Papers.arxiv_2204_04336
