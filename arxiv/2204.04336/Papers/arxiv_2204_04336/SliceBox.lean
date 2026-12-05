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

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Slice Box Integrals and Reduction Identities for Cyclic Copulas

This module defines slice box integrals `∫_{v ∈ [0, u_J]} c_f(mergeSlice J v w) dv` and proves
their compact-box integrability, `[0, 1]` bounds, Fubini one-coordinate splitting identity, and
complementary-coordinate shift invariance used in Lemma 1,
Proposition 2, and Remark 2 of Lalancette and Zimmerman (`arXiv:2204.04336`).

## Main declarations

* `Papers.arxiv_2204_04336.mergeSlice`: assemble a point in `ℝ^d` from slice and complementary
  coordinates.
* `Papers.arxiv_2204_04336.sliceBoxIntegral`,
  `Papers.arxiv_2204_04336.sliceBoxIntegral_eq_sum_add_fract`: slice box integral and its
  fractional-sum splitting identity.
* `Papers.arxiv_2204_04336.integrableOn_fract_add_Icc`,
  `Papers.arxiv_2204_04336.integrableOn_fract_sum_box`,
  `Papers.arxiv_2204_04336.integrableOn_mergeSlice_box`: integrability on arbitrary compact
  boxes in `ℝ^d` and slice subspaces ( proof).
* `Papers.arxiv_2204_04336.sliceBoxIntegral_mem_Icc`,
  `Papers.arxiv_2204_04336.sliceBoxIntegral_split_one`,
  `Papers.arxiv_2204_04336.sliceBoxIntegral_shift_outside`: `[0, 1]` bounds, Fubini single-layer
  splitting, and complementary coordinate shift invariance ( proof).

## Source correspondence

Corresponds to `copula_density.tex`, Section 2.2, first half of
 (lines 221–248) and Fubini/shift steps in  (lines
255–284).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2204_04336

/-! ### 1. Merging Slices and Slice Box Integrals -/

/-- Assemble a vector in `Fin d → ℝ` from a slice `v : J → ℝ` on `J : Finset (Fin d)` and the
complementary coordinates `w : {i : Fin d // i ∉ J} → ℝ`. -/
def mergeSlice {d : ℕ} (J : Finset (Fin d)) (v : J → ℝ)
    (w : {i : Fin d // i ∉ J} → ℝ) : Fin d → ℝ :=
  fun i ↦ if h : i ∈ J then v ⟨i, h⟩ else w ⟨i, h⟩

/-- Definitional unfolding of `mergeSlice`. -/
theorem mergeSlice_def {d : ℕ} (J : Finset (Fin d)) (v : J → ℝ)
    (w : {i : Fin d // i ∉ J} → ℝ) (i : Fin d) :
    mergeSlice J v w i = if h : i ∈ J then v ⟨i, h⟩ else w ⟨i, h⟩ :=
  (rfl)

/-- Evaluation of `mergeSlice` on `i ∈ J`. -/
@[simp]
theorem mergeSlice_of_mem {d : ℕ} (J : Finset (Fin d)) (v : J → ℝ)
    (w : {i : Fin d // i ∉ J} → ℝ) {i : Fin d} (hi : i ∈ J) :
    mergeSlice J v w i = v ⟨i, hi⟩ :=
  dite_eq_left hi

/-- Evaluation of `mergeSlice` on `i ∉ J`. -/
@[simp]
theorem mergeSlice_of_notMem {d : ℕ} (J : Finset (Fin d)) (v : J → ℝ)
    (w : {i : Fin d // i ∉ J} → ℝ) {i : Fin d} (hi : i ∉ J) :
    mergeSlice J v w i = w ⟨i, hi⟩ :=
  dite_eq_right hi

/-- Coordinate sum of `mergeSlice J v w` splits over `J` and its complement. -/
theorem sum_mergeSlice {d : ℕ} (J : Finset (Fin d)) (v : J → ℝ)
    (w : {i : Fin d // i ∉ J} → ℝ) :
    (∑ i : Fin d, mergeSlice J v w i) =
      (∑ j : J, v j) + ∑ k : {i : Fin d // i ∉ J}, w k := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i ∈ J)]
  congr 1
  · refine Finset.sum_bij (fun (i : Fin d) (hi : i ∈ Finset.univ.filter (· ∈ J)) ↦
        (⟨i, (Finset.mem_filter.mp hi).2⟩ : J)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Subtype.mk.inj h
    · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro i hi; exact mergeSlice_of_mem J v w (Finset.mem_filter.mp hi).2
  · refine Finset.sum_bij (fun (i : Fin d) (hi : i ∈ Finset.univ.filter (fun x ↦ ¬ x ∈ J)) ↦
        (⟨i, (Finset.mem_filter.mp hi).2⟩ : {i : Fin d // i ∉ J})) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Subtype.mk.inj h
    · intro k _; exact ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
    · intro i hi; exact mergeSlice_of_notMem J v w (Finset.mem_filter.mp hi).2

/-- The slice box integral `∫_{v ∈ [0, u_J]} c_f(mergeSlice J v w) dv` appearing in
. -/
def sliceBoxIntegral {d : ℕ} (J : Finset (Fin d)) (f : ℝ → ℝ) (u : J → ℝ)
    (w : {i : Fin d // i ∉ J} → ℝ) : ℝ :=
  ∫ v in Set.univ.pi fun j : J ↦ Set.Icc (0 : ℝ) (u j),
    copulaDensityReal f (mergeSlice J v w)

/-- Definitional unfolding of `sliceBoxIntegral`. -/
theorem sliceBoxIntegral_def {d : ℕ} (J : Finset (Fin d)) (f : ℝ → ℝ) (u : J → ℝ)
    (w : {i : Fin d // i ∉ J} → ℝ) :
    sliceBoxIntegral J f u w =
      ∫ v in Set.univ.pi fun j : J ↦ Set.Icc (0 : ℝ) (u j),
        copulaDensityReal f (mergeSlice J v w) :=
  (rfl)

/-- Splitting identity from :
`∫_{[0, u_J]} f(∑ v_i mod 1) dv_J = ∫_{[0, u_J]} f(∑_{i ∈ J} v_i + ∑_{i ∉ J} v_i mod 1) dv_J`. -/
theorem sliceBoxIntegral_eq_sum_add_fract {d : ℕ} (J : Finset (Fin d)) (f : ℝ → ℝ)
    (u : J → ℝ) (w : {i : Fin d // i ∉ J} → ℝ) :
    sliceBoxIntegral J f u w =
      ∫ v in Set.univ.pi fun j : J ↦ Set.Icc (0 : ℝ) (u j),
        f (Int.fract ((∑ j : J, v j) +
          Int.fract (∑ k : {i : Fin d // i ∉ J}, w k))) := by
  rw [sliceBoxIntegral_def]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun v _ ↦ ?_
  rw [copulaDensityReal_apply, sum_mergeSlice]
  congr 1
  set A := ∑ j : J, v j
  set B := ∑ k : {i : Fin d // i ∉ J}, w k
  have hB : A + B = (A + Int.fract B) + (⌊B⌋ : ℝ) := by rw [Int.fract]; ring
  rw [hB, Int.fract_add_intCast]

/-! ### 2. Integrability on Arbitrary Compact Boxes -/

/-- Shifted periodic extension `t ↦ f (fract (t + c))` is integrable on every compact interval
`[a, b]`. -/
theorem integrableOn_fract_add_Icc {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (a b c : ℝ) :
    IntegrableOn (fun t ↦ f (Int.fract (t + c))) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · let z₁ : ℤ := ⌊a⌋
    let z₂ : ℤ := ⌊b⌋
    have hsub : Set.Icc a b ⊆ ⋃ z ∈ Finset.Icc z₁ z₂, Set.Icc (z : ℝ) ((z : ℝ) + 1) := by
      intro t ht
      refine Set.mem_iUnion₂.mpr
        ⟨⌊t⌋, Finset.mem_Icc.mpr ⟨Int.floor_mono ht.1, Int.floor_mono ht.2⟩,
          Int.floor_le t, (Int.lt_floor_add_one t).le⟩
    refine (integrableOn_finset_iUnion.mpr fun z _ ↦ ?_).mono_set hsub
    let φ : ℝ → ℝ := fun u ↦ u + (z : ℝ)
    have hmp : MeasurePreserving φ volume volume := measurePreserving_add_right volume (z : ℝ)
    have hemb : MeasurableEmbedding φ := (Homeomorph.addRight (z : ℝ)).measurableEmbedding
    have hpre : φ ⁻¹' Set.Icc (z : ℝ) ((z : ℝ) + 1) = Set.Icc (0 : ℝ) 1 := by
      ext u
      simp only [φ, Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    have hint0 := integrableOn_Icc_fract_add_const hf.integrableOn ((z : ℝ) + c)
    have hcomp_eq : (fun t ↦ f (Int.fract (t + c))) ∘ φ =
        fun u ↦ f (Int.fract (u + ((z : ℝ) + c))) := by
      ext u; dsimp only [Function.comp_apply, φ]; congr 2; ring
    rw [← hpre] at hint0
    rw [← hcomp_eq] at hint0
    exact (hmp.integrableOn_comp_preimage hemb).mp hint0
  · rw [Set.Icc_eq_empty hab]
    exact integrableOn_empty

private lemma integral_fract_add_Icc_unit_shift {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (a c : ℝ) :
    (∫ t in Set.Icc a (a + 1), f (Int.fract (t + c))) = 1 := by
  let φ : ℝ → ℝ := fun t ↦ t + a
  have hmp : MeasurePreserving φ volume volume := measurePreserving_add_right volume a
  have hemb : MeasurableEmbedding φ := (Homeomorph.addRight a).measurableEmbedding
  have hpre : φ ⁻¹' Set.Icc a (a + 1) = Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [φ, Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  have hstep :=
    hmp.setIntegral_preimage_emb hemb (fun t ↦ f (Int.fract (t + c))) (Set.Icc a (a + 1))
  rw [hpre] at hstep
  have hcongr : EqOn (fun t ↦ f (Int.fract (φ t + c))) (fun t ↦ f (Int.fract (t + (a + c))))
      (Set.Icc (0 : ℝ) 1) := by
    intro t _; dsimp only [φ]; congr 2; ring
  rw [← hstep, setIntegral_congr_fun measurableSet_Icc hcongr,
    integral_Icc_fract_add_const hf.integrableOn _, hf.integral_eq_one]

/-- Integral of `t ↦ f (fract (t + c))` over `[a, b]` is bounded uniformly in `c` by
`⌈b - a⌉₊ + 1`. -/
theorem integral_fract_add_Icc_le_ceil {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (a b c : ℝ) :
    (∫ t in Set.Icc a b, f (Int.fract (t + c))) ≤ (⌈b - a⌉₊ : ℝ) + 1 := by
  let N : ℕ := ⌈b - a⌉₊ + 1
  have hsub_N : Set.Icc a b ⊆
      ⋃ r ∈ Finset.range N, Set.Icc (a + (r : ℝ)) (a + (r : ℝ) + 1) := by
    intro t ht
    have ht0 : 0 ≤ t - a := sub_nonneg.mpr ht.1
    let r : ℕ := ⌊t - a⌋₊
    have hr_lt : r < N := by
      have h1 : (r : ℝ) ≤ t - a := Nat.floor_le ht0
      have h2 : t - a ≤ (⌈b - a⌉₊ : ℝ) := by linarith [ht.2, Nat.le_ceil (b - a)]
      have h3 : r ≤ ⌈b - a⌉₊ := by exact_mod_cast (h1.trans h2)
      omega
    refine Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_, ?_⟩
    · linarith [Nat.floor_le ht0]
    · linarith [Nat.lt_floor_add_one (t - a)]
  have hint_N : IntegrableOn (fun t ↦ f (Int.fract (t + c)))
      (⋃ r ∈ Finset.range N, Set.Icc (a + (r : ℝ)) (a + (r : ℝ) + 1)) :=
    integrableOn_finset_iUnion.mpr fun r _ ↦ integrableOn_fract_add_Icc hf _ _ c
  have hsum_step : ∀ k : ℕ,
      (∫ t in ⋃ r ∈ Finset.range k, Set.Icc (a + (r : ℝ)) (a + (r : ℝ) + 1),
        f (Int.fract (t + c))) ≤ (k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert]
      let s₁ := Set.Icc (a + (m : ℝ)) (a + (m : ℝ) + 1)
      let s₂ := ⋃ r ∈ Finset.range m, Set.Icc (a + (r : ℝ)) (a + (r : ℝ) + 1)
      have h1 := setIntegral_mono_set
        (f := fun t ↦ f (Int.fract (t + c))) (s := s₁ ∪ s₂) (t := s₁ ∪ (s₂ \ s₁))
        (by
          rw [Set.union_sdiff_self]
          exact (integrableOn_fract_add_Icc hf _ _ c).union
            (integrableOn_finset_iUnion.mpr fun r _ ↦ integrableOn_fract_add_Icc hf _ _ c))
        (Eventually.of_forall fun t ↦ hf.nonneg ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
        (Eventually.of_forall fun t ht ↦ by
          by_cases hm : t ∈ s₁
          · exact Or.inl hm
          · exact Or.inr ⟨ht.resolve_left hm, hm⟩)
      have h2 := setIntegral_union (s := s₁) (t := s₂ \ s₁) disjoint_sdiff_self_right
        ((Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc).diff measurableSet_Icc)
        (integrableOn_fract_add_Icc hf _ _ c)
        ((integrableOn_finset_iUnion.mpr fun r _ ↦
          integrableOn_fract_add_Icc hf _ _ c).mono_set Set.sdiff_subset)
      have h3 := setIntegral_mono_set
        (f := fun t ↦ f (Int.fract (t + c))) (s := s₂ \ s₁) (t := s₂)
        (integrableOn_finset_iUnion.mpr fun r _ ↦ integrableOn_fract_add_Icc hf _ _ c)
        (Eventually.of_forall fun t ↦ hf.nonneg ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
        (Eventually.of_forall fun _ ht ↦ ht.1)
      have hunit : (∫ t in s₁, f (Int.fract (t + c))) = 1 :=
        integral_fract_add_Icc_unit_shift hf (a + (m : ℝ)) c
      push_cast
      linarith
  have hmono : (∫ t in Set.Icc a b, f (Int.fract (t + c))) ≤
      ∫ t in ⋃ r ∈ Finset.range N, Set.Icc (a + (r : ℝ)) (a + (r : ℝ) + 1),
        f (Int.fract (t + c)) :=
    setIntegral_mono_set hint_N
      (Eventually.of_forall fun t ↦ hf.nonneg ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
      (Eventually.of_forall fun t ht ↦ hsub_N ht)
  have hfin := hmono.trans (hsum_step N)
  dsimp only [N] at hfin
  push_cast at hfin
  exact hfin

/-- `v ↦ f (fract (∑ v_j + c))` is integrable on every compact box `∏ j, [a j, b j]` in
`Fin k → ℝ`. -/
theorem integrableOn_fract_sum_box :
    ∀ (k : ℕ) {f : ℝ → ℝ}, IsUnitDensity f → ∀ (c : ℝ) (a b : Fin k → ℝ),
      IntegrableOn (fun v : Fin k → ℝ ↦ f (Int.fract ((∑ j : Fin k, v j) + c)))
        (Set.univ.pi fun j : Fin k ↦ Set.Icc (a j) (b j))
  | 0, f, _, c, a, b => by
    have hfin : volume (Set.univ.pi fun j : Fin 0 ↦ Set.Icc (a j) (b j)) < ⊤ := by simp
    have hconst : (fun _ : Fin 0 → ℝ ↦ f (Int.fract ((∑ j : Fin 0, (0 : ℝ)) + c))) =
        fun v : Fin 0 → ℝ ↦ f (Int.fract ((∑ j : Fin 0, v j) + c)) := by
      ext v; simp
    rw [← hconst]
    exact integrableOn_const hfin.ne
  | m + 1, f, hf, c, a, b => by
    let i₀ : Fin (m + 1) := 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀).symm
    have hpre : e.symm ⁻¹' (Set.univ.pi fun j : Fin (m + 1) ↦ Set.Icc (a j) (b j)) =
        Set.Icc (a i₀) (b i₀) ×ˢ
          (Set.univ.pi fun j : Fin m ↦ Set.Icc (a (i₀.succAbove j)) (b (i₀.succAbove j))) := by
      ext ⟨t, w⟩
      simp only [e, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Set.mem_univ_pi, Set.mem_prod, i₀.forall_iff_succAbove,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    by_cases hab0 : a i₀ ≤ b i₀
    · rw [← hmp.integrableOn_comp_preimage e.symm.measurableEmbedding]
      dsimp only [e]
      rw [hpre]
      change Integrable
        (fun p : ℝ × (Fin m → ℝ) ↦ f (Int.fract ((∑ j : Fin (m + 1), e.symm p j) + c)))
        ((volume.prod volume).restrict
          (Set.Icc (a i₀) (b i₀) ×ˢ
            (Set.univ.pi fun j : Fin m ↦ Set.Icc (a (i₀.succAbove j)) (b (i₀.succAbove j)))))
      rw [← Measure.prod_restrict]
      have : IsFiniteMeasure (volume.restrict (Set.Icc (a i₀) (b i₀))) := ⟨by simp⟩
      have : IsFiniteMeasure
          (volume.restrict (Set.univ.pi fun j : Fin m ↦
            Set.Icc (a (i₀.succAbove j)) (b (i₀.succAbove j)))) :=
        ⟨by
          rw [Measure.restrict_apply_univ, volume_pi_pi]
          exact ENNReal.prod_lt_top fun _ _ ↦ by simp⟩
      have haesm : AEStronglyMeasurable
          (fun p : ℝ × (Fin m → ℝ) ↦ f (Int.fract ((∑ j : Fin (m + 1), e.symm p j) + c)))
          ((volume.restrict (Set.Icc (a i₀) (b i₀))).prod
            (volume.restrict (Set.univ.pi fun j : Fin m ↦
              Set.Icc (a (i₀.succAbove j)) (b (i₀.succAbove j))))) :=
        ((hf.measurable.comp (Measurable.fract
          ((Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j).add
            measurable_const))).comp e.symm.measurable).aestronglyMeasurable
      rw [integrable_prod_iff' haesm]
      refine ⟨Eventually.of_forall fun w ↦ ?_, ?_⟩
      · have hsimp : (fun t : ℝ ↦ f (Int.fract ((∑ j : Fin (m + 1), e.symm (t, w) j) + c))) =
            fun t : ℝ ↦ f (Int.fract (t + ((∑ j : Fin m, w j) + c))) := by
          ext t
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.sum_univ_succAbove _ i₀, Fin.insertNth_apply_same,
            Fin.insertNth_apply_succAbove, add_assoc]
        rw [hsimp]
        exact integrableOn_fract_add_Icc hf _ _ _
      · have hsm : StronglyMeasurable
            (Function.uncurry fun (w : Fin m → ℝ) (t : ℝ) ↦
              ‖f (Int.fract ((∑ j : Fin (m + 1), e.symm (t, w) j) + c))‖) := by
          have hm : Measurable (fun p : (Fin m → ℝ) × ℝ ↦
              ‖f (Int.fract ((∑ j : Fin (m + 1), e.symm (p.2, p.1) j) + c))‖) :=
            (((hf.measurable.comp (Measurable.fract
              ((Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j).add
                measurable_const))).comp e.symm.measurable).comp measurable_swap).norm
          exact hm.stronglyMeasurable
        refine Integrable.mono'
          (g := fun _ : Fin m → ℝ ↦ (⌈b i₀ - a i₀⌉₊ : ℝ) + 1)
          (integrableOn_const (by
            rw [volume_pi_pi]; exact ENNReal.prod_ne_top fun _ _ ↦ by simp)) ?_ ?_
        · refine (hsm.integral_prod_right
              (ν := volume.restrict (Set.Icc (a i₀) (b i₀)))).aestronglyMeasurable
        · refine Eventually.of_forall fun w ↦ ?_
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have hsimp : (fun t : ℝ ↦ ‖f (Int.fract ((∑ j : Fin (m + 1), e.symm (t, w) j) + c))‖) =
              fun t : ℝ ↦ f (Int.fract (t + ((∑ j : Fin m, w j) + c))) := by
            ext t
            have hnn : 0 ≤ f (Int.fract ((∑ j : Fin (m + 1), e.symm (t, w) j) + c)) :=
              hf.nonneg ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
            rw [Real.norm_of_nonneg hnn]
            simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
              Fin.sum_univ_succAbove _ i₀, Fin.insertNth_apply_same,
              Fin.insertNth_apply_succAbove, add_assoc]
          rw [hsimp]
          exact integral_fract_add_Icc_le_ceil hf (a i₀) (b i₀) _
    · have hemp : Set.Icc (a i₀) (b i₀) = ∅ := Set.Icc_eq_empty hab0
      have hbox_emp : (Set.univ.pi fun j : Fin (m + 1) ↦ Set.Icc (a j) (b j)) = ∅ := by
        ext v
        simp only [Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, by rw [hemp]; exact Set.notMem_empty _⟩
      rw [hbox_emp]
      exact integrableOn_empty

private lemma preimage_piCongrLeft_Icc_box {d : ℕ} (J : Finset (Fin d)) (a b : J → ℝ) :
    let eJ : Fin J.card ≃ J := (Finset.equivFin J).symm
    let ψ : (Fin J.card → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) eJ
    ψ ⁻¹' (Set.univ.pi fun j : J ↦ Set.Icc (a j) (b j)) =
      Set.univ.pi fun r : Fin J.card ↦ Set.Icc (a (eJ r)) (b (eJ r)) := by
  intro eJ ψ
  ext x
  simp only [ψ, Set.mem_preimage, MeasurableEquiv.coe_piCongrLeft, Set.mem_univ_pi]
  refine ⟨fun h r ↦ ?_, fun h j ↦ ?_⟩
  · simpa [Equiv.piCongrLeft_apply_apply] using h (eJ r)
  · obtain ⟨r, rfl⟩ := eJ.surjective j
    simpa [Equiv.piCongrLeft_apply_apply] using h r

private lemma sum_piCongrLeft_eq {d : ℕ} (J : Finset (Fin d)) (x : Fin J.card → ℝ) :
    let eJ : Fin J.card ≃ J := (Finset.equivFin J).symm
    let ψ : (Fin J.card → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) eJ
    (∑ j : J, ψ x j) = ∑ r : Fin J.card, x r := by
  intro eJ ψ
  rw [← eJ.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change Equiv.piCongrLeft (fun _ : J ↦ ℝ) eJ x (eJ r) = x r
  exact Equiv.piCongrLeft_apply_apply (fun _ : J ↦ ℝ) eJ x r

/-- Compact-box integrability of `v ↦ c_f (mergeSlice J v w)` for arbitrary slice boxes. -/
theorem integrableOn_mergeSlice_box {d : ℕ} (J : Finset (Fin d)) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (w : {i : Fin d // i ∉ J} → ℝ) (a b : J → ℝ) :
    IntegrableOn (fun v : J → ℝ ↦ copulaDensityReal f (mergeSlice J v w))
      (Set.univ.pi fun j : J ↦ Set.Icc (a j) (b j)) := by
  let eJ : Fin J.card ≃ J := (Finset.equivFin J).symm
  let ψ : (Fin J.card → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) eJ
  have hmp : MeasurePreserving ψ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : J ↦ ℝ) eJ
  rw [← hmp.integrableOn_comp_preimage ψ.measurableEmbedding, preimage_piCongrLeft_Icc_box J a b]
  have hcongr : ∀ x : Fin J.card → ℝ,
      copulaDensityReal f (mergeSlice J (ψ x) w) =
        f (Int.fract ((∑ r : Fin J.card, x r) + ∑ k : {i : Fin d // i ∉ J}, w k)) := by
    intro x
    rw [copulaDensityReal_apply, sum_mergeSlice, sum_piCongrLeft_eq J x]
  have hcongr_comp : (fun v : J → ℝ ↦ copulaDensityReal f (mergeSlice J v w)) ∘ ψ =
      fun x : Fin J.card → ℝ ↦
        f (Int.fract ((∑ r : Fin J.card, x r) + ∑ k : {i : Fin d // i ∉ J}, w k)) :=
    funext hcongr
  rw [hcongr_comp]
  exact integrableOn_fract_sum_box J.card hf _ _ _

/-! ### 3. Coordinate Indexing, `[0, 1]` Bounds, Fubini Splitting, and Shift Invariance -/

/-- Reindexing a slice box integral onto `Fin J.card → ℝ`. -/
theorem sliceBoxIntegral_eq_fin_box {d : ℕ} (J : Finset (Fin d)) (f : ℝ → ℝ)
    (u : J → ℝ) (w : {i : Fin d // i ∉ J} → ℝ) :
    let eJ : Fin J.card ≃ J := (Finset.equivFin J).symm
    sliceBoxIntegral J f u w =
      ∫ v in Set.univ.pi fun r : Fin J.card ↦ Set.Icc (0 : ℝ) (u (eJ r)),
        f (Int.fract ((∑ r : Fin J.card, v r) + ∑ k : {i : Fin d // i ∉ J}, w k)) := by
  intro eJ
  rw [sliceBoxIntegral_def]
  let ψ : (Fin J.card → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) eJ
  have hmp : MeasurePreserving ψ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : J ↦ ℝ) eJ
  rw [← hmp.setIntegral_preimage_emb ψ.measurableEmbedding
    (fun v : J → ℝ ↦ copulaDensityReal f (mergeSlice J v w)) _,
    preimage_piCongrLeft_Icc_box J (fun _ ↦ (0 : ℝ)) u]
  congr 1 with x
  rw [copulaDensityReal_apply, sum_mergeSlice, sum_piCongrLeft_eq J x]

/-- For every nonempty `J ⊆ Fin d`, `a` with `a r ∈ [0, 1]` for `r ∈ J`, and arbitrary
complementary coordinates `w`, `sliceBoxIntegral J f a w ∈ [0, 1]`. -/
theorem sliceBoxIntegral_mem_Icc {d : ℕ} {J : Finset (Fin d)} (hJ : J.Nonempty)
    {f : ℝ → ℝ} (hf : IsUnitDensity f) (a w : Fin d → ℝ)
    (ha : ∀ r ∈ J, a r ∈ Set.Icc (0 : ℝ) 1) :
    sliceBoxIntegral J f (fun r ↦ a r.1) (fun k ↦ w k.1) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sliceBoxIntegral_def]
  refine ⟨setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun v _ ↦
    copulaDensityReal_nonneg hf _, ?_⟩
  let eJ : Fin J.card ≃ J := (Finset.equivFin J).symm
  let ψ : (Fin J.card → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) eJ
  have hmp : MeasurePreserving ψ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : J ↦ ℝ) eJ
  rw [← hmp.setIntegral_preimage_emb ψ.measurableEmbedding
    (fun v : J → ℝ ↦ copulaDensityReal f (mergeSlice J v fun k ↦ w k.1)) _,
    preimage_piCongrLeft_Icc_box J (fun _ ↦ (0 : ℝ)) (fun r ↦ a r.1)]
  let c₀ : ℝ := ∑ k : {i : Fin d // i ∉ J}, w k.1
  let g : ℝ → ℝ := fun x ↦ f (Int.fract (x + c₀))
  have hg : IsUnitDensity g := by
    rw [isUnitDensity_iff]
    refine ⟨hf.measurable.comp (Measurable.fract (measurable_id.add measurable_const)),
      fun x _ ↦ hf.nonneg ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [integral_Icc_fract_add_const hf.integrableOn _, hf.integral_eq_one]
  have hcongr : ∀ x : Fin J.card → ℝ,
      copulaDensityReal f (mergeSlice J (ψ x) fun k ↦ w k.1) = copulaDensityReal g x := by
    intro x
    rw [copulaDensityReal_apply, sum_mergeSlice, copulaDensityReal_apply, sum_piCongrLeft_eq J x]
    dsimp only [g, c₀]
    have hfr : Int.fract ((∑ r : Fin J.card, x r) + ∑ k : {i : Fin d // i ∉ J}, w k.1) =
        Int.fract (Int.fract (∑ r : Fin J.card, x r) +
          ∑ k : {i : Fin d // i ∉ J}, w k.1) := by
      have hy : (∑ r : Fin J.card, x r) + ∑ k : {i : Fin d // i ∉ J}, w k.1 =
          (Int.fract (∑ r : Fin J.card, x r) + ∑ k : {i : Fin d // i ∉ J}, w k.1) +
            (⌊∑ r : Fin J.card, x r⌋ : ℝ) := by
        rw [Int.fract]; ring
      rw [hy, Int.fract_add_intCast]
    rw [hfr]
  have hcongr_fn : (fun x : Fin J.card → ℝ ↦
      copulaDensityReal f (mergeSlice J (ψ x) fun k ↦ w k.1)) = copulaDensityReal g :=
    funext hcongr
  rw [hcongr_fn]
  have hsub : (Set.univ.pi fun r : Fin J.card ↦ Set.Icc (0 : ℝ) (a (eJ r).1)) ⊆
      unitCube J.card := by
    intro x hx
    rw [mem_unitCube]; rw [Set.mem_univ_pi] at hx
    intro r
    exact ⟨(hx r).1, (hx r).2.trans (ha (eJ r).1 (eJ r).2).2⟩
  have hmono := setIntegral_mono_set (integrableOn_copulaDensityReal hg J.card)
    (Eventually.of_forall fun x ↦ copulaDensityReal_nonneg hg x) (Eventually.of_forall hsub)
  have : NeZero J.card := ⟨Finset.card_ne_zero.mpr hJ⟩
  rwa [integral_copulaDensityReal_unitCube hg J.card] at hmono

/-- Fubini single-layer splitting for `sliceBoxIntegral`: integrating out coordinate `k₀ ∈ J₀`
when `0 ≤ u k₀` reduces `sliceBoxIntegral J₀` to an interval integral of
`sliceBoxIntegral (J₀.erase k₀)`. -/
theorem sliceBoxIntegral_split_one {d : ℕ} (J₀ : Finset (Fin d)) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) (k₀ : Fin d) (hk₀ : k₀ ∈ J₀) (u : Fin d → ℝ)
    (hu : 0 ≤ u k₀) :
    sliceBoxIntegral J₀ f (fun r ↦ u r.1) (fun m ↦ u m.1) =
      ∫ s in (0 : ℝ)..(u k₀),
        sliceBoxIntegral (J₀.erase k₀) f (fun r ↦ Function.update u k₀ s r.1)
          (fun m ↦ Function.update u k₀ s m.1) := by
  classical
  let J₁ : Finset (Fin d) := J₀.erase k₀
  let eJ₀ : Fin J₀.card ≃ J₀ := (Finset.equivFin J₀).symm
  let eJ₁ : Fin J₁.card ≃ J₁ := (Finset.equivFin J₁).symm
  have hcard : J₀.card = J₁.card + 1 := by
    dsimp only [J₁]; rw [Finset.card_erase_of_mem hk₀]; have := Finset.card_pos.mpr ⟨k₀, hk₀⟩; omega
  let k₀J : J₀ := ⟨k₀, hk₀⟩
  let r₀ : Fin J₀.card := eJ₀.symm k₀J
  have hr₀_eq : eJ₀ r₀ = k₀J := eJ₀.apply_symm_apply k₀J
  let σ : Fin (J₁.card + 1) ≃ Fin J₀.card := finCongr hcard.symm
  let r₀' : Fin (J₁.card + 1) := σ.symm r₀
  have hσr₀ : σ r₀' = r₀ := σ.apply_symm_apply r₀
  let eCast : (Fin (J₁.card + 1) → ℝ) ≃ᵐ (Fin J₀.card → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin J₀.card ↦ ℝ) σ
  have hmp_cast : MeasurePreserving eCast volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin J₀.card ↦ ℝ) σ
  let eSucc := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (J₁.card + 1) ↦ ℝ) r₀'
  let e_perm : (ℝ × (Fin J₁.card → ℝ)) ≃ᵐ (Fin J₀.card → ℝ) := eSucc.symm.trans eCast
  have hmp_perm : MeasurePreserving e_perm (volume.prod volume) volume :=
    hmp_cast.comp (volume_preserving_piFinSuccAbove (fun _ : Fin (J₁.card + 1) ↦ ℝ) r₀').symm
  let f_succ : Fin J₁.card → J₁ := fun p ↦ ⟨(eJ₀ (σ (r₀'.succAbove p))).1, by
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, (eJ₀ (σ (r₀'.succAbove p))).2⟩
    have heq1 : eJ₀ (σ (r₀'.succAbove p)) = k₀J := Subtype.ext h
    have heq2 : σ (r₀'.succAbove p) = r₀ := eJ₀.injective (heq1.trans hr₀_eq.symm)
    have heq3 : r₀'.succAbove p = r₀' := σ.injective (heq2.trans hσr₀.symm)
    exact Fin.succAbove_ne r₀' p heq3⟩
  have hf_succ_inj : Function.Injective f_succ := by
    intro p₁ p₂ h
    have h1 : eJ₀ (σ (r₀'.succAbove p₁)) = eJ₀ (σ (r₀'.succAbove p₂)) :=
      Subtype.ext (congrArg (fun z : J₁ ↦ z.1) h)
    exact Fin.succAbove_right_injective (σ.injective (eJ₀.injective h1))
  have hf_succ_bij : Function.Bijective f_succ :=
    (Fintype.bijective_iff_injective_and_card f_succ).mpr ⟨hf_succ_inj, by simp⟩
  let e_succ_J₁ : Fin J₁.card ≃ J₁ := Equiv.ofBijective f_succ hf_succ_bij
  have he_succ_val : ∀ p : Fin J₁.card, (e_succ_J₁ p).1 = (eJ₀ (σ (r₀'.succAbove p))).1 :=
    fun _ ↦ rfl
  let g_fin : (Fin J₁.card → ℝ) := fun p ↦ u (e_succ_J₁ p).1
  let B : Set (Fin J₁.card → ℝ) := Set.univ.pi fun p : Fin J₁.card ↦ Set.Icc (0 : ℝ) (g_fin p)
  have he_perm_apply : ∀ (s : ℝ) (y : Fin J₁.card → ℝ) (i : Fin (J₁.card + 1)),
      e_perm (s, y) (σ i) = Fin.insertNth (α := fun _ ↦ ℝ) r₀' s y i := fun s y i ↦ by
    dsimp only [e_perm, eCast, eSucc]
    rw [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin J₀.card ↦ ℝ) σ
      (Fin.insertNth (α := fun _ ↦ ℝ) r₀' s y) i
  have hpre : e_perm ⁻¹' (Set.univ.pi fun r : Fin J₀.card ↦ Set.Icc (0 : ℝ) (u (eJ₀ r).1)) =
      Set.Icc (0 : ℝ) (u k₀) ×ˢ B := by
    ext ⟨s, y⟩
    simp only [B, g_fin, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h ↦ ⟨?_, fun p ↦ ?_⟩, fun ⟨hs, hy⟩ r ↦ ?_⟩
    · have hr := h r₀
      have hcast : e_perm (s, y) r₀ = s := by
        rw [← hσr₀, he_perm_apply, Fin.insertNth_apply_same]
      rw [hcast, hr₀_eq] at hr
      exact hr
    · have hr := h (σ (r₀'.succAbove p))
      have hcast : e_perm (s, y) (σ (r₀'.succAbove p)) = y p := by
        rw [he_perm_apply, Fin.insertNth_apply_succAbove]
      rw [hcast] at hr
      simpa [he_succ_val] using hr
    · obtain ⟨i, rfl⟩ := σ.surjective r
      rw [he_perm_apply]
      by_cases hi : i = r₀'
      · subst hi
        have heq : (eJ₀ (σ r₀')).1 = k₀ := by rw [hσr₀, hr₀_eq]
        simpa [heq] using hs
      · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa [he_succ_val] using hy p
  have hsum_perm : ∀ (s : ℝ) (y : Fin J₁.card → ℝ),
      (∑ r : Fin J₀.card, e_perm (s, y) r) = s + ∑ p : Fin J₁.card, y p := by
    intro s y
    rw [← σ.sum_comp]
    simp_rw [he_perm_apply]
    rw [Fin.sum_univ_succAbove (fun i ↦ Fin.insertNth (α := fun _ ↦ ℝ) r₀' s y i) r₀']
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hint_prod : Integrable
      (fun p : ℝ × (Fin J₁.card → ℝ) ↦
        f (Int.fract ((∑ r : Fin J₀.card, e_perm p r) + ∑ m : {m : Fin d // m ∉ J₀}, u m.1)))
      ((volume.restrict (Set.Icc (0 : ℝ) (u k₀))).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict, ← hpre]
    exact (hmp_perm.integrableOn_comp_preimage e_perm.measurableEmbedding).mpr
      (integrableOn_fract_sum_box J₀.card hf _ _ _)
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) (u k₀))) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by simp⟩
  rw [sliceBoxIntegral_eq_fin_box J₀ f _ _, ← hmp_perm.setIntegral_preimage_emb
    e_perm.measurableEmbedding
    (fun v : Fin J₀.card → ℝ ↦
      f (Int.fract ((∑ r : Fin J₀.card, v r) + ∑ m : {m : Fin d // m ∉ J₀}, u m.1))) _,
    hpre, ← Measure.prod_restrict, integral_prod _ hint_prod,
    intervalIntegral.integral_of_le hu, setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  let u_s : Fin d → ℝ := Function.update u k₀ s
  have hrhs_fin := sliceBoxIntegral_eq_fin_box J₁ f (fun r ↦ u_s r.1) (fun m ↦ u_s m.1)
  dsimp only [J₁]
  rw [hrhs_fin]
  let τ : Fin J₁.card ≃ Fin J₁.card := e_succ_J₁.trans eJ₁.symm
  let ψτ : (Fin J₁.card → ℝ) ≃ᵐ (Fin J₁.card → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin J₁.card ↦ ℝ) τ
  have hmpτ : MeasurePreserving ψτ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin J₁.card ↦ ℝ) τ
  have hpreτ : ψτ ⁻¹' (Set.univ.pi fun q : Fin J₁.card ↦ Set.Icc (0 : ℝ) (u_s (eJ₁ q).1)) = B := by
    ext x
    simp only [ψτ, B, g_fin, Set.mem_preimage, MeasurableEquiv.coe_piCongrLeft, Set.mem_univ_pi]
    refine ⟨fun h p ↦ ?_, fun h q ↦ ?_⟩
    · have hp := h (τ p)
      have hτp : Equiv.piCongrLeft (fun _ : Fin J₁.card ↦ ℝ) τ x (τ p) = x p :=
        Equiv.piCongrLeft_apply_apply (fun _ : Fin J₁.card ↦ ℝ) τ x p
      have heq_coord : (eJ₁ (τ p)).1 = (e_succ_J₁ p).1 := by
        dsimp only [τ, Equiv.trans_apply]; rw [Equiv.apply_symm_apply]
      have hne : (e_succ_J₁ p).1 ≠ k₀ := (Finset.mem_erase.mp (e_succ_J₁ p).2).1
      rw [hτp, heq_coord] at hp
      simpa [u_s, Function.update_of_ne hne] using hp
    · obtain ⟨p, rfl⟩ := τ.surjective q
      have hτp : Equiv.piCongrLeft (fun _ : Fin J₁.card ↦ ℝ) τ x (τ p) = x p :=
        Equiv.piCongrLeft_apply_apply (fun _ : Fin J₁.card ↦ ℝ) τ x p
      have heq_coord : (eJ₁ (τ p)).1 = (e_succ_J₁ p).1 := by
        dsimp only [τ, Equiv.trans_apply]; rw [Equiv.apply_symm_apply]
      have hne : (e_succ_J₁ p).1 ≠ k₀ := (Finset.mem_erase.mp (e_succ_J₁ p).2).1
      rw [hτp, heq_coord]
      simpa [u_s, Function.update_of_ne hne] using h p
  rw [← hmpτ.setIntegral_preimage_emb ψτ.measurableEmbedding
    (fun y : Fin J₁.card → ℝ ↦
      f (Int.fract ((∑ q : Fin J₁.card, y q) + ∑ m : {m : Fin d // m ∉ J₁}, u_s m.1))) _,
    hpreτ]
  congr 1 with x
  have hsum_x : (∑ q : Fin J₁.card, ψτ x q) = ∑ p : Fin J₁.card, x p := by
    rw [← τ.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change Equiv.piCongrLeft (fun _ : Fin J₁.card ↦ ℝ) τ x (τ p) = x p
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin J₁.card ↦ ℝ) τ x p
  have hsum_compl : (∑ m : {m : Fin d // m ∉ J₁}, u_s m.1) =
      s + ∑ m : {m : Fin d // m ∉ J₀}, u m.1 := by
    have hk₀_not : k₀ ∉ J₁ := Finset.notMem_erase k₀ _
    let k₀' : {m : Fin d // m ∉ J₁} := ⟨k₀, hk₀_not⟩
    rw [← Finset.add_sum_erase Finset.univ (fun m : {m : Fin d // m ∉ J₁} ↦ u_s m.1)
      (Finset.mem_univ k₀')]
    have hself : u_s k₀'.1 = s := by simp [u_s, k₀']
    rw [hself]
    congr 1
    refine Finset.sum_bij
      (fun (m : {m : Fin d // m ∉ J₁}) (hm : m ∈ Finset.univ.erase k₀') ↦
        (⟨m.1, fun h ↦ by
          have hne : m.1 ≠ k₀ := fun h1 ↦ (Finset.mem_erase.mp hm).1 (Subtype.ext h1)
          exact m.2 (Finset.mem_erase.mpr ⟨hne, h⟩)⟩ : {m : Fin d // m ∉ J₀}))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {m : Fin d // m ∉ J₀} ↦ z.1) h))
      (fun m _ ↦ by
        have hne : m.1 ≠ k₀ := fun h1 ↦ m.2 (h1 ▸ hk₀)
        refine ⟨⟨m.1, fun h ↦ m.2 (Finset.mem_of_mem_erase h)⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun m hm ↦ by
        have hne : m.1 ≠ k₀ := fun h1 ↦ (Finset.mem_erase.mp hm).1 (Subtype.ext h1)
        simp [u_s, Function.update_of_ne hne])
  rw [hsum_perm, hsum_x, hsum_compl]
  congr 2; ring

/-- Shifting any coordinate outside `J` by `δ` produces the same `sliceBoxIntegral`. -/
theorem sliceBoxIntegral_shift_outside {d : ℕ} (J : Finset (Fin d))
    (f : ℝ → ℝ) (k₀ j : Fin d) (hk₀_not : k₀ ∉ J) (hj_not : j ∉ J)
    (u : Fin d → ℝ) (δ : ℝ) :
    sliceBoxIntegral J f (fun r ↦ Function.update u j (u j + δ) r.1)
        (fun m ↦ Function.update u j (u j + δ) m.1) =
      sliceBoxIntegral J f (fun r ↦ Function.update u k₀ (u k₀ + δ) r.1)
        (fun m ↦ Function.update u k₀ (u k₀ + δ) m.1) := by
  rw [sliceBoxIntegral_eq_sum_add_fract, sliceBoxIntegral_eq_sum_add_fract]
  have hbox_eq : (Set.univ.pi fun r : J ↦ Set.Icc (0 : ℝ) (Function.update u j (u j + δ) r.1)) =
      Set.univ.pi fun r : J ↦ Set.Icc (0 : ℝ) (Function.update u k₀ (u k₀ + δ) r.1) := by
    congr 1 with r
    have hrj : r.1 ≠ j := fun h ↦ hj_not (h ▸ r.2)
    have hrk : r.1 ≠ k₀ := fun h ↦ hk₀_not (h ▸ r.2)
    simp [Function.update_of_ne hrj, Function.update_of_ne hrk]
  have hsum_eq : (∑ m : {i : Fin d // i ∉ J}, Function.update u j (u j + δ) m.1) =
      ∑ m : {i : Fin d // i ∉ J}, Function.update u k₀ (u k₀ + δ) m.1 := by
    have h1 : ∀ (a : Fin d) (ha : a ∉ J),
        (∑ m : {i : Fin d // i ∉ J}, Function.update u a (u a + δ) m.1) =
          (∑ m : {i : Fin d // i ∉ J}, u m.1) + δ := by
      intro a ha
      let a' : {i : Fin d // i ∉ J} := ⟨a, ha⟩
      rw [← Finset.add_sum_erase Finset.univ (fun m : {i : Fin d // i ∉ J} ↦
            Function.update u a (u a + δ) m.1) (Finset.mem_univ a'),
        ← Finset.add_sum_erase Finset.univ (fun m : {i : Fin d // i ∉ J} ↦ u m.1)
          (Finset.mem_univ a')]
      have hself : Function.update u a (u a + δ) a'.1 = u a'.1 + δ := by simp [a']
      have herase : (∑ m ∈ Finset.univ.erase a', Function.update u a (u a + δ) m.1) =
          ∑ m ∈ Finset.univ.erase a', u m.1 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hne : m.1 ≠ a := fun h ↦ (Finset.mem_erase.mp hm).1 (Subtype.ext h)
        simp [Function.update_of_ne hne]
      rw [hself, herase]; ring
    rw [h1 j hj_not, h1 k₀ hk₀_not]
  rw [hbox_eq, hsum_eq]

end Papers.arxiv_2204_04336
