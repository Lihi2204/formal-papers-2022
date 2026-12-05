module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Karner, Vladimir Kazeev, Philipp
   Christian Petersen, "Limitations of neural network training due to numerical instability of
   backpropagation", arXiv:2210.00805 (v4), https://arxiv.org/abs/2210.00805. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.AffinePieces
public import Papers.arxiv_2210_00805.GradientDescent
public import Papers.arxiv_2210_00805.GradientDescentMeasurability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import all Papers.arxiv_2210_00805.GradientDescent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Neuron Breakpoint Probability and Expectation Bounds

Formalization of Section 3.1 (`\label{sec:oneneuron}`, `theory.tex:11–65`) and Appendices A.2–A.3
(`appendix.tex:154–306`) of Karner, Kazeev, and Petersen (`arXiv:2210.00805v4`).
In Lemma 3.1 (`\label{lem:1}`, `theory.tex:24`), `[0, 1]` is repaired to `[0, c]`.
-/

public section

namespace Papers.arxiv_2210_00805

open NeuralNetwork MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Papers.arxiv_2210_00805

/-! ### 1. Repaired Lemma 3.1 -/

section LemmaOne

private lemma affineMap_real_apply (A : ℝ →ᵃ[ℝ] ℝ) (t : ℝ) : A t = A 0 + t * A.linear 1 := by
  have h : A.linear t = A t - A 0 := by
    simpa [vsub_eq_sub, sub_zero] using AffineMap.linear_apply_vsub A t 0
  have hlin : A.linear t = t * A.linear 1 := by
    conv_lhs => rw [show t = t • (1 : ℝ) by simp]
    rw [map_smul, smul_eq_mul]
  linarith

private lemma continuous_affineMap_real (A : ℝ →ᵃ[ℝ] ℝ) : Continuous A := by
  rw [show (A : ℝ → ℝ) = fun t ↦ A 0 + t * A.linear 1 from funext (affineMap_real_apply A)]
  fun_prop

private lemma affineMap_real_eq_of_ne {A B : ℝ →ᵃ[ℝ] ℝ} {x y : ℝ} (hxy : x ≠ y)
    (hx : A x = B x) (hy : A y = B y) : A = B := by
  have hAx := affineMap_real_apply A x; have hAy := affineMap_real_apply A y
  have hBx := affineMap_real_apply B x; have hBy := affineMap_real_apply B y
  have hs : A.linear 1 = B.linear 1 := mul_left_cancel₀ (sub_ne_zero.mpr hxy.symm) (by linarith)
  rw [hs] at hAx; have h0 : A 0 = B 0 := by linarith
  ext t; rw [affineMap_real_apply A t, affineMap_real_apply B t, hs, h0]

private lemma eqOn_Icc_of_Ioo_real {f g : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hf : ContinuousOn f (Set.Icc u v)) (hg : ContinuousOn g (Set.Icc u v))
    (heq : Set.EqOn f g (Set.Ioo u v)) : Set.EqOn f g (Set.Icc u v) := by
  have hclosed : IsClosed {t ∈ Set.Icc u v | f t = g t} := by
    rw [show {t ∈ Set.Icc u v | f t = g t} = Set.Icc u v ∩ (fun t ↦ f t - g t) ⁻¹' {0} by
      ext t; simp [sub_eq_zero]]
    exact (hf.sub hg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcl := hclosed.closure_subset_iff.mpr (fun t ht ↦ ⟨Set.Ioo_subset_Icc_self ht, heq ht⟩)
  rw [closure_Ioo huv.ne] at hcl; exact fun t ht ↦ (hcl ht).2

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ENNReal) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma encard_iUnion_fin_le :
    ∀ {n : ℕ} (C : Fin n → Set ℝ), (⋃ i, C i).encard ≤ ∑ i, (C i).encard
  | 0, _ => by simp
  | n + 1, C => by
    rw [show (⋃ i : Fin (n + 1), C i) = C 0 ∪ ⋃ i : Fin n, C i.succ by
      ext x; simp [Fin.exists_fin_succ], Fin.sum_univ_succ]
    exact (Set.encard_union_le _ _).trans (add_le_add_right (encard_iUnion_fin_le _) _)

private lemma measurableSet_and_volume_image_affine (A : ℝ →ᵃ[ℝ] ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    MeasurableSet (A '' S) ∧ volume (A '' S) = ENNReal.ofReal |A.linear 1| * volume S := by
  set s := A.linear 1; set b := A 0
  by_cases hs : s = 0
  · have hs' : A.linear 1 = 0 := hs
    rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · simp only [Set.image_empty, measure_empty, mul_zero, MeasurableSet.empty, and_self]
    · have himg : A '' S = {b} := Set.Subset.antisymm
        (by rintro y ⟨t, _, rfl⟩; simp [affineMap_real_apply A t, b, hs'])
        (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact ⟨t₀, ht₀, by
          simp [affineMap_real_apply A t₀, b, hs']⟩)
      rw [himg]; dsimp [s]; rw [hs', abs_zero, ENNReal.ofReal_zero, zero_mul]
      exact ⟨measurableSet_singleton b, measure_singleton b⟩
  · have hs' : A.linear 1 ≠ 0 := hs
    let f₁ : ℝ → ℝ := fun y ↦ y + -s⁻¹ * b
    let f₂ : ℝ → ℝ := fun y ↦ s⁻¹ * y
    have hf₁ : Measurable f₁ := measurable_id.add_const _
    have hf₂ : Measurable f₂ := measurable_const_mul _
    have himg : A '' S = (f₁ ∘ f₂) ⁻¹' S := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, Function.comp_apply, f₁, f₂]; constructor
      · rintro ⟨t, ht, rfl⟩
        rwa [show s⁻¹ * A t + -s⁻¹ * b = t by
          rw [affineMap_real_apply]; dsimp [s, b]; field_simp; ring]
      · intro hy; refine ⟨s⁻¹ * y + -s⁻¹ * b, hy, ?_⟩
        rw [affineMap_real_apply]; dsimp [s, b]; field_simp; ring
    rw [himg]; refine ⟨hS.preimage (hf₁.comp hf₂), ?_⟩
    rw [← Measure.map_apply (hf₁.comp hf₂) hS, ← Measure.map_map hf₁ hf₂,
      Real.map_volume_mul_left (inv_ne_zero hs'), Measure.map_smul _ hf₁.aemeasurable]
    dsimp only [f₁]; rw [map_add_right_eq_self]; simp [s, inv_inv]

/-- Repaired Lemma 3.1 on a measurable pairwise-disjoint affine decomposition:
both `λ(A) t ≤ ‖h'‖₁` and `‖h'‖₁ ≤ c M` hold on `[0, c]`. -/
theorem lem_one_affine_pieces {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ} {P : ℕ}
    (I : Fin P → Set ℝ) (f : Fin P → ℝ →ᵃ[ℝ] ℝ)
    (hmeas : ∀ p, MeasurableSet (I p)) (hdisj : Pairwise fun p q ↦ Disjoint (I p) (I q))
    (hcov : Set.Icc 0 c ⊆ ⋃ p, I p) (heq : ∀ p, Set.EqOn h (f p) (Set.Icc 0 c ∩ I p))
    {M : ℝ} (_hM : 0 ≤ M) (hslope : ∀ p, |(f p).linear 1| ≤ M)
    {t : ℕ} {A : Set ℝ} (_hA : MeasurableSet A)
    (ht : ∀ y ∈ A, (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = y}.encard) :
    volume A * (t : ℝ≥0∞) ≤
      ∑ p : Fin P, ENNReal.ofReal |(f p).linear 1| * volume (Set.Icc 0 c ∩ I p) ∧
    ∑ p : Fin P, ENNReal.ofReal |(f p).linear 1| * volume (Set.Icc 0 c ∩ I p) ≤
      ENNReal.ofReal (c * M) := by
  classical
  let S : Fin P → Set ℝ := fun p ↦ Set.Icc 0 c ∩ I p
  have hSmeas : ∀ p, MeasurableSet (S p) := fun p ↦ measurableSet_Icc.inter (hmeas p)
  have hSdisj : Pairwise fun p q ↦ Disjoint (S p) (S q) :=
    fun p q hpq ↦ (hdisj hpq).mono Set.inter_subset_right Set.inter_subset_right
  have hSunion : (⋃ p, S p) = Set.Icc 0 c := by
    ext x; simp only [S, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
      let ⟨p, hp⟩ := Set.mem_iUnion.mp (hcov hx); ⟨p, hx, hp⟩⟩
  refine ⟨?_, ?_⟩
  · let C : Set ℝ := ⋃ (p : Fin P) (_ : (f p).linear 1 = 0), {(f p) 0}
    have hCfin : C.Finite :=
      Set.finite_iUnion fun p ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _
    have himg_spec : ∀ p, MeasurableSet (h '' S p) ∧
        volume (h '' S p) = ENNReal.ofReal |(f p).linear 1| * volume (S p) := fun p ↦ by
      rw [(heq p).image_eq]; exact measurableSet_and_volume_image_affine (f p) (hSmeas p)
    let g : ℝ → ℝ≥0∞ :=
      fun y ↦ ∑ p : Fin P, if (f p).linear 1 ≠ 0 then (h '' S p).indicator 1 y else 0
    have hg_meas : Measurable g := Finset.measurable_sum Finset.univ fun p _ ↦ by
      split_ifs
      · exact measurable_const.indicator (himg_spec p).1
      · exact measurable_const
    have hy_le : ∀ y ∈ A \ C, (t : ℝ≥0∞) ≤ g y := by
      rintro y ⟨hyA, hyC⟩
      have hfib : {x ∈ Set.Icc 0 c | h x = y} = ⋃ p : Fin P, {x ∈ S p | h x = y} := by
        ext x; rw [← hSunion]; simp [Set.mem_iUnion, and_comm]
      have hsum_cast : ∀ s : Finset (Fin P),
          (∑ p ∈ s, {x ∈ S p | h x = y}.encard).toENNReal =
            ∑ p ∈ s, ({x ∈ S p | h x = y}.encard).toENNReal := fun s ↦
        Finset.induction_on s (by simp)
          (fun a s ha ih ↦ by simp [Finset.sum_insert ha, ENat.toENNReal_add, ih])
      have ht_le := ENat.toENNReal_le.mpr ((ht y hyA).trans (hfib ▸ encard_iUnion_fin_le _))
      rw [ENat.toENNReal_coe, hsum_cast Finset.univ] at ht_le
      refine ht_le.trans (Finset.sum_le_sum fun p _ ↦ ?_)
      by_cases hp : (f p).linear 1 = 0
      · have hempty : {x ∈ S p | h x = y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun x ⟨hxS, hxy⟩ ↦ hyC (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, by
            rw [Set.mem_singleton_iff, ← hxy, heq p hxS, affineMap_real_apply (f p) x, hp]; ring⟩⟩)
        simp [hp, hempty]
      · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hyimg : y ∈ h '' S p
        · rw [Set.indicator_of_mem hyimg, Pi.one_apply]
          have hsub : {x ∈ S p | h x = y}.Subsingleton := fun x₁ ⟨hx₁, h1⟩ x₂ ⟨hx₂, h2⟩ ↦ by
            have hf12 : f p x₁ = f p x₂ := by rw [← heq p hx₁, ← heq p hx₂, h1, h2]
            rw [affineMap_real_apply (f p) x₁, affineMap_real_apply (f p) x₂] at hf12
            exact mul_left_cancel₀ hp (by linarith)
          simpa using ENat.toENNReal_le.mpr (Set.encard_le_one_iff_subsingleton.mpr hsub)
        · have hempty : {x ∈ S p | h x = y} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hxy⟩ ↦ hyimg ⟨x, hxS, hxy⟩
          simp [hempty]
    calc volume A * (t : ℝ≥0∞)
        = (t : ℝ≥0∞) * volume (A \ C) := by
            rw [mul_comm, measure_sdiff_null (hCfin.measure_zero volume)]
      _ = ∫⁻ _ in A \ C, (t : ℝ≥0∞) ∂volume := (setLIntegral_const (A \ C) (t : ℝ≥0∞)).symm
      _ ≤ ∫⁻ y in A \ C, g y ∂volume :=
          setLIntegral_mono_ae hg_meas.aemeasurable (Filter.Eventually.of_forall hy_le)
      _ ≤ ∫⁻ y, g y ∂volume := setLIntegral_le_lintegral (A \ C) g
      _ = ∑ p : Fin P, ∫⁻ y,
            (if (f p).linear 1 ≠ 0 then (h '' S p).indicator 1 y else 0) ∂volume := by
          refine lintegral_finset_sum_meas volume Finset.univ _ fun p _ ↦ ?_
          split_ifs
          · exact measurable_const.indicator (himg_spec p).1
          · exact measurable_const
      _ ≤ ∑ p : Fin P, ENNReal.ofReal |(f p).linear 1| * volume (S p) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          split_ifs
          · rw [lintegral_indicator_one (himg_spec p).1, (himg_spec p).2]
          · simp
  · have htsum : (∑' p, volume (S p)) = ∑ p, volume (S p) :=
      tsum_eq_sum fun p hp ↦ absurd (Finset.mem_univ p) hp
    calc ∑ p : Fin P, ENNReal.ofReal |(f p).linear 1| * volume (S p)
        ≤ ∑ p : Fin P, ENNReal.ofReal M * volume (S p) :=
            Finset.sum_le_sum fun p _ ↦ by gcongr; exact hslope p
      _ = ENNReal.ofReal M * ∑ p : Fin P, volume (S p) := (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal M * volume (Set.Icc 0 c) := by
            rw [← htsum, ← measure_iUnion hSdisj hSmeas, hSunion]
      _ = ENNReal.ofReal (c * M) := by
            rw [Real.volume_Icc, sub_zero, mul_comm, ← ENNReal.ofReal_mul hc.le]

/-- Repaired Lemma 3.1 for an arbitrary interval affine partition. -/
theorem lem_one_interval_partition {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ} {P : ℕ}
    (hpart : IsIntervalAffinePartition h (Set.Icc 0 c) P) {M : ℝ} (hM : 0 ≤ M)
    (hLip : ∀ x ∈ Set.Icc 0 c, ∀ y ∈ Set.Icc 0 c, |h x - h y| ≤ M * |x - y|)
    {t : ℕ} {A : Set ℝ} (hA : MeasurableSet A)
    (ht : ∀ y ∈ A, (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = y}.encard) :
    volume A * (t : ℝ≥0∞) ≤ ENNReal.ofReal (c * M) := by
  classical
  rw [isIntervalAffinePartition_iff] at hpart; rcases hpart with ⟨I, hord, hcov, haff⟩
  let I' : Fin P → Set ℝ := fun p ↦ I p \ ⋃ (q : Fin P) (_ : q < p), I q
  have hmeas' : ∀ p, MeasurableSet (I' p) := fun p ↦ (hord p).measurableSet.diff
    (MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ (hord q).measurableSet)
  have hdisj' : Pairwise fun p q ↦ Disjoint (I' p) (I' q) := fun p q hpq ↦ by
    dsimp only; rw [Set.disjoint_left]; intro x hxp hxq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact hxq.2 (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hlt, hxp.1⟩⟩)
    · exact hxp.2 (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hgt, hxq.1⟩⟩)
  have hcov' : Set.Icc 0 c ⊆ ⋃ p, I' p := fun x hx ↦ by
    have hex : ∃ n : ℕ, ∃ hn : n < P, x ∈ I ⟨n, hn⟩ :=
      let ⟨p, hp⟩ := Set.mem_iUnion.mp (hcov hx); ⟨p.1, p.2, hp⟩
    obtain ⟨hn₀, hx₀⟩ := Nat.find_spec hex
    refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, hn₀⟩, hx₀, ?_⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro q hq hxq; exact Nat.find_min hex (show q.1 < Nat.find hex from hq) ⟨q.2, hxq⟩
  have hex_f : ∀ p : Fin P, ∃ fp : ℝ →ᵃ[ℝ] ℝ,
      Set.EqOn h fp (Set.Icc 0 c ∩ I' p) ∧ |fp.linear 1| ≤ M := fun p ↦ by
    by_cases hnt : (Set.Icc 0 c ∩ I' p).Nontrivial
    · obtain ⟨fp, hfp⟩ := isAffineOn_iff.mp
        ((haff p).mono (Set.inter_subset_inter_right _ Set.sdiff_subset))
      obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := hnt
      have hbound : |fp.linear 1| * |x₁ - x₂| ≤ M * |x₁ - x₂| := by
        calc |fp.linear 1| * |x₁ - x₂| = |fp.linear 1 * (x₁ - x₂)| := (abs_mul _ _).symm
          _ = |fp x₁ - fp x₂| := by
              congr 1; rw [affineMap_real_apply fp x₁, affineMap_real_apply fp x₂]; ring
          _ = |h x₁ - h x₂| := by rw [hfp hx₁, hfp hx₂]
          _ ≤ M * |x₁ - x₂| := hLip x₁ hx₁.1 x₂ hx₂.1
      exact ⟨fp, hfp, le_of_mul_le_mul_right hbound (abs_pos.mpr (sub_ne_zero.mpr hxne))⟩
    · rw [Set.not_nontrivial_iff] at hnt
      rcases (Set.Icc 0 c ∩ I' p).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · exact ⟨0, fun _ hx ↦ False.elim (by rw [hemp] at hx; exact hx), by simpa using hM⟩
      · exact ⟨AffineMap.const ℝ ℝ (h x₀), fun x hx ↦ by rw [hnt hx hx₀]; rfl, by simpa using hM⟩
  choose f hf_eq hf_slope using hex_f
  exact (lem_one_affine_pieces hc I' f hmeas' hdisj' hcov' hf_eq hM hf_slope hA ht).1.trans
    (lem_one_affine_pieces hc I' f hmeas' hdisj' hcov' hf_eq hM hf_slope hA ht).2

/-- Every continuous piecewise-affine function on `[a, b]` has finitely many non-affine
breakpoints. -/
theorem finite_nonAffineSet_of_isPiecewiseAffineOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hpwa : IsPiecewiseAffineOn f (Set.Icc a b)) :
    (nonAffineSet f (Set.Icc a b)).Finite := by
  classical
  rw [isPiecewiseAffineOn_iff] at hpwa; obtain ⟨P, hcovP⟩ := hpwa
  rw [isAffineCover_iff] at hcovP; rcases hcovP with ⟨V, _, hVcov, hVaff⟩
  choose A hA using fun i ↦ isAffineOn_iff.mp (hVaff i)
  let F : Fin P → Set ℝ := fun i ↦ {x ∈ Set.Icc a b | f x = A i x}
  have hF_closed : ∀ i, IsClosed (F i) := fun i ↦ by
    rw [show F i = Set.Icc a b ∩ (fun t ↦ f t - A i t) ⁻¹' {0} by ext t; simp [F, sub_eq_zero]]
    exact (hf.sub (continuous_affineMap_real (A i)).continuousOn).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hF_cov : Set.Icc a b ⊆ ⋃ i, F i := fun x hx ↦ by
    rcases Set.mem_iUnion.mp (hVcov hx) with ⟨i, hi⟩
    have hsub : Set.Icc a b ∩ V i ⊆ F i := fun y hy ↦ ⟨hy.1, hA i hy⟩
    exact Set.mem_iUnion.mpr ⟨i, (hF_closed i).closure_subset_iff.mpr hsub hi⟩
  let B : Set ℝ := ⋃ (i : Fin P) (j : Fin P) (_ : A i ≠ A j), {x : ℝ | A i x = A j x}
  have hB_fin : B.Finite := Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦
    Set.finite_iUnion fun hij ↦ Set.Subsingleton.finite fun x hx y hy ↦
      by_contra fun hxy ↦ hij (affineMap_real_eq_of_ne hxy hx hy)
  refine hB_fin.subset fun x hx ↦ ?_; rw [mem_nonAffineSet_iff, notLocallyAffineOn_iff] at hx
  by_contra hxB
  rcases Set.mem_iUnion.mp (hF_cov hx.1) with ⟨i₀, _, hi₀⟩
  let K : Set ℝ := ⋃ (j : Fin P) (_ : A j ≠ A i₀), F j
  have hK_closed : IsClosed K :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ hF_closed j
  have hxK : x ∉ K := by
    simp only [K, Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro j hij ⟨_, hj⟩
    exact hxB (Set.mem_iUnion.mpr
      ⟨i₀, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij.symm, hi₀.symm.trans hj⟩⟩⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl x hxK
  apply hx.2; refine ⟨δ, hδ, isAffineOn_iff.mpr ⟨A i₀, fun y hy ↦ ?_⟩⟩
  rcases Set.mem_iUnion.mp (hF_cov hy.1) with ⟨j, _, hj⟩
  have hyK : y ∉ K := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩)
  have hij : A j = A i₀ :=
    by_contra fun hne ↦ hyK (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, ⟨hy.1, hj⟩⟩⟩)
  rw [hj, hij]

private noncomputable def bpGrid (c : ℝ) (T : Finset ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if h : i - 1 < T.card then (T.orderEmbOfFin rfl) ⟨i - 1, h⟩ else c

private lemma bpGrid_lt {c : ℝ} (hc : 0 < c) {T : Finset ℝ}
    (hT : ∀ x ∈ T, 0 < x ∧ x < c) {i : ℕ} (hi : i ≤ T.card) :
    bpGrid c T i < bpGrid c T (i + 1) := by
  cases i with
  | zero =>
    rcases Nat.eq_zero_or_pos T.card with hk0 | hkpos
    · simp [bpGrid, hk0, hc]
    · simp only [bpGrid, ↓reduceIte, Nat.sub_self, hkpos, ↓reduceDIte]
      exact (hT _ (Finset.orderEmbOfFin_mem T rfl ⟨0, hkpos⟩)).1
  | succ m =>
    by_cases hm : m + 1 < T.card
    · simp only [bpGrid, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, show m < T.card by omega, hm, ↓reduceDIte]
      exact (T.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
    · have hmk : m < T.card := by omega
      simp only [bpGrid, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hmk, hm, ↓reduceDIte]
      exact (hT _ (Finset.orderEmbOfFin_mem T rfl ⟨m, hmk⟩)).2

private lemma bpGrid_mono {c : ℝ} (hc : 0 < c) {T : Finset ℝ}
    (hT : ∀ x ∈ T, 0 < x ∧ x < c) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T.card + 1) :
    bpGrid c T i ≤ bpGrid c T j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (ih (by omega)).trans (le_of_lt (bpGrid_lt hc hT (by omega)))

/-- Any continuous function on `[0, c]` (`c > 0`) with finitely many non-affine points admits
a finite interval affine partition on `[0, c]`. -/
theorem isIntervalAffinePartition_of_finite_nonAffineSet {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 c)) (hfin : (nonAffineSet h (Set.Icc 0 c)).Finite) :
    ∃ P, IsIntervalAffinePartition h (Set.Icc 0 c) P := by
  classical
  set T : Finset ℝ := hfin.toFinset.filter (fun x ↦ 0 < x ∧ x < c)
  have hT : ∀ x ∈ T, 0 < x ∧ x < c := fun _ hx ↦ (Finset.mem_filter.mp hx).2
  refine ⟨T.card + 1, ?_⟩; rw [isIntervalAffinePartition_iff]
  refine ⟨fun r ↦ Set.Icc (bpGrid c T r.1) (bpGrid c T (r.1 + 1)),
    fun _ ↦ Set.ordConnected_Icc, fun x hx ↦ ?_, fun r ↦ ?_⟩
  · have hex : ∀ m ≤ T.card, x ≤ bpGrid c T (m + 1) →
        ∃ r : Fin (T.card + 1), x ∈ Set.Icc (bpGrid c T r.1) (bpGrid c T (r.1 + 1)) := by
      intro m; induction m with
      | zero => intro _ h1; exact ⟨0, ⟨hx.1, h1⟩⟩
      | succ m ih =>
        intro hm h2; rcases le_or_gt x (bpGrid c T (m + 1)) with hle | hgt
        · exact ih (by omega) hle
        · exact ⟨⟨m + 1, by omega⟩, ⟨hgt.le, h2⟩⟩
    obtain ⟨r, hr⟩ := hex T.card le_rfl (by simpa [bpGrid] using hx.2)
    exact Set.mem_iUnion.mpr ⟨r, hr⟩
  · have h0_le : 0 ≤ bpGrid c T r.1 :=
      (rfl : (0 : ℝ) = bpGrid c T 0) ▸ bpGrid_mono hc hT (Nat.zero_le _) (by omega)
    have hc_ge : bpGrid c T (r.1 + 1) ≤ c :=
      (bpGrid_mono hc hT (by omega) le_rfl).trans (by simp [bpGrid])
    have hdisj : Disjoint (nonAffineSet h (Set.Icc 0 c))
        (Set.Ioo (bpGrid c T r.1) (bpGrid c T (r.1 + 1))) := by
      rw [Set.disjoint_left]; intro x hx hxIoo
      have hxT : x ∈ T := Finset.mem_filter.mpr
        ⟨hfin.mem_toFinset.mpr hx, ⟨h0_le.trans_lt hxIoo.1, hxIoo.2.trans_le hc_ge⟩⟩
      obtain ⟨idx, hidx⟩ := (T.orderIsoOfFin rfl).surjective ⟨x, hxT⟩
      have hx_eq : bpGrid c T (idx.1 + 1) = x := by
        simp only [bpGrid, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, idx.2, ↓reduceDIte]
        exact congrArg Subtype.val hidx
      rcases le_or_gt (idx.1 + 1) r.1 with hle | hgt
      · linarith [bpGrid_mono hc hT hle (by omega), hxIoo.1]
      · linarith [bpGrid_mono hc hT (show r.1 + 1 ≤ idx.1 + 1 by omega) (by omega), hxIoo.2]
    obtain ⟨A, hA⟩ := isAffineOn_iff.mp
      (isAffineOn_Ioo_of_disjoint_nonAffineSet h0_le hc_ge hdisj)
    rw [isAffineOn_iff]
    exact ⟨A, (eqOn_Icc_of_Ioo_real (bpGrid_lt hc hT (Nat.lt_succ_iff.mp r.isLt))
      (hcont.mono (Set.Icc_subset_Icc h0_le hc_ge))
      (continuous_affineMap_real A).continuousOn hA).mono Set.inter_subset_right⟩

private lemma lem_one_of_finite_nonAffineSet {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 c)) (hfin : (nonAffineSet h (Set.Icc 0 c)).Finite)
    {L : ℝ≥0} (hLip : LipschitzOnWith L h (Set.Icc 0 c)) {t : ℕ} {A : Set ℝ}
    (hA : MeasurableSet A) (ht : ∀ y ∈ A, (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = y}.encard) :
    volume A * (t : ℝ≥0∞) ≤ ENNReal.ofReal (c * (L : ℝ)) := by
  obtain ⟨P, hpart⟩ := isIntervalAffinePartition_of_finite_nonAffineSet hc hcont hfin
  exact lem_one_interval_partition hc hpart L.coe_nonneg
    (fun x hx y hy ↦ by simpa only [Real.dist_eq] using hLip.dist_le_mul x hx y hy) hA ht

/-- Repaired Lemma 3.1 (`\label{lem:1}`, `theory.tex:21–27`): for a continuous piecewise-affine
`L`-Lipschitz function `h` on `[0, c]` (`c > 0`), if every `y ∈ A` has at least `t` preimages in
`[0, c]`, then `volume A * t ≤ ENNReal.ofReal (c * L)`. -/
theorem lem_one_repaired {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 c)) (hpwa : IsPiecewiseAffineOn h (Set.Icc 0 c))
    {L : ℝ≥0} (hLip : LipschitzOnWith L h (Set.Icc 0 c)) {t : ℕ} {A : Set ℝ}
    (hA : MeasurableSet A) (ht : ∀ y ∈ A, (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = y}.encard) :
    volume A * (t : ℝ≥0∞) ≤ ENNReal.ofReal (c * (L : ℝ)) :=
  lem_one_of_finite_nonAffineSet hc hcont
    (finite_nonAffineSet_of_isPiecewiseAffineOn hcont hpwa) hLip hA ht

end LemmaOne

/-! ### 2. Remark 3.2 -/

section RemarkProbEstimate

private lemma encard_ge_iff_exists_ratPairs {c : ℝ} (hc : 0 < c) {q : ℕ}
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 c)) (y : ℝ) :
    (q : ℕ∞) ≤ {t ∈ Set.Icc 0 c | f t = y}.encard ↔
      ∃ pu : Fin q → ℚ × ℚ,
        (∀ i, max (0 : ℝ) (pu i).1 < min c (pu i).2) ∧
        (∀ i j : Fin q, i < j → ((pu i).2 : ℝ) < (pu j).1) ∧
        ∀ i : Fin q, ∀ n : ℕ,
          (∃ s : ℚ, max (0 : ℝ) (pu i).1 ≤ s ∧ (s : ℝ) ≤ min c (pu i).2 ∧
            f s < y + 1 / (n + 1 : ℝ)) ∧
          (∃ s : ℚ, max (0 : ℝ) (pu i).1 ≤ s ∧ (s : ℝ) ≤ min c (pu i).2 ∧
            y - 1 / (n + 1 : ℝ) < f s) := by
  classical
  constructor
  · intro hcard
    obtain ⟨S, hSsub, hScard⟩ :
        ∃ S : Finset ℝ, (S : Set ℝ) ⊆ {t ∈ Set.Icc 0 c | f t = y} ∧ S.card = q := by
      by_cases hfin : {t ∈ Set.Icc 0 c | f t = y}.Finite
      · have hle : q ≤ hfin.toFinset.card := Nat.cast_le.mp
          (by rwa [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset])
        obtain ⟨S, hSub, hCard⟩ := Finset.exists_subset_card_eq hle
        exact ⟨S, fun z hz ↦ hfin.mem_toFinset.mp (hSub hz), hCard⟩
      · exact (Set.not_finite.mp hfin).exists_subset_card_eq q
    let x : Fin q ↪o ℝ := S.orderEmbOfFin hScard
    have hx_mem : ∀ i : Fin q, x i ∈ Set.Icc 0 c ∧ f (x i) = y :=
      fun i ↦ hSsub (Finset.orderEmbOfFin_mem S hScard i)
    let diffs : Finset ℝ := Finset.univ.image
      fun i : Fin (q - 1) ↦ x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩
    let d : ℝ := if h2 : 2 ≤ q then
      diffs.min' ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩ else 1
    have hd_pos : 0 < d := by
      by_cases h2 : 2 ≤ q
      · have hne : diffs.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩
        have hmin : 0 < diffs.min' hne := (Finset.lt_min'_iff diffs hne).mpr fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
          exact sub_pos.mpr (x.strictMono (Fin.mk_lt_mk.mpr (by omega)))
        dsimp only [d]; split_ifs; exact hmin
      · simp [d, h2]
    have hd_le : ∀ i j : Fin q, i < j → d ≤ x j - x i := fun i j hij ↦ by
      have h2 : 2 ≤ q := by omega
      simp only [d, h2, ↓reduceDIte]
      have hmin := Finset.min'_le diffs _
        (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i.1, by omega⟩))
      have hmono : x ⟨i.1 + 1, by omega⟩ ≤ x j := x.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    choose p hp1 hp2 using fun i : Fin q ↦ exists_rat_btwn (by linarith : x i - d / 3 < x i)
    choose u hu1 hu2 using fun i : Fin q ↦ exists_rat_btwn (by linarith : x i < x i + d / 3)
    have hlt_ab : ∀ i : Fin q, max (0 : ℝ) (p i) < min c (u i) := fun i ↦
      max_lt (lt_min hc (lt_of_le_of_lt (hx_mem i).1.1 (hu1 i)))
        (lt_min (lt_of_lt_of_le (hp2 i) (hx_mem i).1.2) (lt_trans (hp2 i) (hu1 i)))
    refine ⟨fun i ↦ (p i, u i), hlt_ab, fun i j hij ↦ by
      have := hu2 i; have := hp1 j; have := hd_le i j hij; linarith, fun i n ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hf (x i) (hx_mem i).1) (1 / (n + 1 : ℝ)) (by positivity)
    have hx_a : max (0 : ℝ) (p i) ≤ x i := max_le (hx_mem i).1.1 (hp2 i).le
    have hx_b : x i ≤ min c (u i) := le_min (hx_mem i).1.2 (hu1 i).le
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn
      (max_lt (lt_min (hlt_ab i) (by linarith)) (lt_min (by linarith) (by linarith)) :
        max (max (0 : ℝ) (p i)) (x i - δ) < min (min c (u i)) (x i + δ))
    have hs_lo : max (0 : ℝ) (p i) ≤ s := le_trans (le_max_left _ _) hs1.le
    have hs_hi : (s : ℝ) ≤ min c (u i) := le_trans hs2.le (min_le_left _ _)
    have hfy := hball ⟨le_trans (le_max_left _ _) hs_lo, le_trans hs_hi (min_le_left _ _)⟩
      (by rw [Real.dist_eq, abs_lt]; exact
        ⟨by linarith [le_max_right (max (0 : ℝ) (p i)) (x i - δ), hs1],
         by linarith [min_le_right (min c (u i)) (x i + δ), hs2]⟩)
    rw [(hx_mem i).2, Real.dist_eq, abs_lt] at hfy
    exact ⟨⟨s, hs_lo, hs_hi, by linarith [hfy.2]⟩, ⟨s, hs_lo, hs_hi, by linarith [hfy.1]⟩⟩
  · rintro ⟨pu, hbounds, hsep, hosc⟩
    have ht_ex : ∀ i : Fin q,
        ∃ t ∈ Set.Icc (max (0 : ℝ) (pu i).1) (min c (pu i).2), f t = y := by
      intro i
      have hcont_uv := hf.mono
        (Set.Icc_subset_Icc (le_max_left 0 ((pu i).1 : ℝ)) (min_le_left c ((pu i).2 : ℝ)))
      obtain ⟨tMin, htMin, hMin⟩ :=
        isCompact_Icc.exists_isMinOn ⟨_, le_rfl, (hbounds i).le⟩ hcont_uv
      obtain ⟨tMax, htMax, hMax⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨_, le_rfl, (hbounds i).le⟩ hcont_uv
      have hyMin : f tMin ≤ y := by
        by_contra hlt; push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        obtain ⟨s, hs1, hs2, hfs⟩ := (hosc i n).1
        have hle : f tMin ≤ f s := hMin ⟨hs1, hs2⟩; linarith
      have hyMax : y ≤ f tMax := by
        by_contra hlt; push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        obtain ⟨s, hs1, hs2, hfs⟩ := (hosc i n).2
        have hle : f s ≤ f tMax := hMax ⟨hs1, hs2⟩; linarith
      rcases le_total tMin tMax with hle | hle
      · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hle
          (hcont_uv.mono (Set.Icc_subset_Icc htMin.1 htMax.2)) ⟨hyMin, hyMax⟩
        exact ⟨t, Set.Icc_subset_Icc htMin.1 htMax.2 ht, hft⟩
      · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hle
          (hcont_uv.mono (Set.Icc_subset_Icc htMax.1 htMin.2)) ⟨hyMin, hyMax⟩
        exact ⟨t, Set.Icc_subset_Icc htMax.1 htMin.2 ht, hft⟩
    choose t htIcc hty using ht_ex
    have ht_inj : Function.Injective t := fun i j hij ↦ by_contra fun hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (htIcc i).2.trans (min_le_right _ _)
        have := (le_max_right _ _).trans (htIcc j).1; have := hsep i j hlt; linarith
      · have := (htIcc j).2.trans (min_le_right _ _)
        have := (le_max_right _ _).trans (htIcc i).1; have := hsep j i hgt; linarith
    let S : Finset ℝ := Finset.univ.image t
    have hSsub : (S : Set ℝ) ⊆ {z ∈ Set.Icc 0 c | f z = y} := by
      rintro z hz; rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨i, _, rfl⟩
      exact ⟨⟨(le_max_left _ _).trans (htIcc i).1, (htIcc i).2.trans (min_le_left _ _)⟩, hty i⟩
    calc (q : ℕ∞) = (S.card : ℕ∞) := by
          rw [Finset.card_image_of_injective Finset.univ ht_inj, Finset.card_fin]
      _ = (S : Set ℝ).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
      _ ≤ {z ∈ Set.Icc 0 c | f z = y}.encard := Set.encard_mono hSsub

private lemma measurableSet_encard_ge_of_continuousOn {α : Type*} [MeasurableSpace α]
    {c : ℝ} (hc : 0 < c) {F : α → ℝ → ℝ}
    (hF_cont : ∀ a, ContinuousOn (F a) (Set.Icc 0 c))
    (hF_meas : ∀ t ∈ Set.Icc 0 c, Measurable (fun a ↦ F a t)) (q : ℕ) :
    MeasurableSet {p : α × ℝ | (q : ℕ∞) ≤ {t ∈ Set.Icc 0 c | F p.1 t = p.2}.encard} := by
  have heq : {p : α × ℝ | (q : ℕ∞) ≤ {t ∈ Set.Icc 0 c | F p.1 t = p.2}.encard} =
      ⋃ pu : Fin q → ℚ × ℚ,
        {p : α × ℝ | (∀ i, max (0 : ℝ) (pu i).1 < min c (pu i).2) ∧
          (∀ i j : Fin q, i < j → ((pu i).2 : ℝ) < (pu j).1)} ∩
        ⋂ (i : Fin q) (n : ℕ),
          (⋃ s : ℚ, {p : α × ℝ | max (0 : ℝ) (pu i).1 ≤ s ∧ (s : ℝ) ≤ min c (pu i).2 ∧
            F p.1 s < p.2 + 1 / (n + 1 : ℝ)}) ∩
          (⋃ s : ℚ, {p : α × ℝ | max (0 : ℝ) (pu i).1 ≤ s ∧ (s : ℝ) ≤ min c (pu i).2 ∧
            p.2 - 1 / (n + 1 : ℝ) < F p.1 s}) := by
    ext ⟨a, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
    exact encard_ge_iff_exists_ratPairs hc (hF_cont a) y
  rw [heq]
  refine MeasurableSet.iUnion fun pu ↦ MeasurableSet.inter (MeasurableSet.const _)
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun n ↦ ?_)
  have hmeas_u : ∀ P : ℚ → α × ℝ → Prop,
      (∀ s : ℚ, (s : ℝ) ∈ Set.Icc 0 c → MeasurableSet {p | P s p}) →
      MeasurableSet (⋃ s : ℚ, {p : α × ℝ | max (0 : ℝ) (pu i).1 ≤ s ∧
        (s : ℝ) ≤ min c (pu i).2 ∧ P s p}) := fun P hP ↦
    MeasurableSet.iUnion fun s ↦ by
      by_cases hs : max (0 : ℝ) (pu i).1 ≤ s ∧ (s : ℝ) ≤ min c (pu i).2
      · rw [show {p : α × ℝ | max (0 : ℝ) (pu i).1 ≤ s ∧ (s : ℝ) ≤ min c (pu i).2 ∧ P s p} =
            {p | P s p} by ext ⟨a, y⟩; simp [hs]]
        exact hP s ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
      · have hemp : {p : α × ℝ | max (0 : ℝ) (pu i).1 ≤ s ∧
            (s : ℝ) ≤ min c (pu i).2 ∧ P s p} = ∅ := by
          ext ⟨a, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ hs ⟨h.1, h.2.1⟩
        rw [hemp]; exact MeasurableSet.empty
  exact MeasurableSet.inter
    (hmeas_u _ fun s hs ↦ measurableSet_lt ((hF_meas s hs).comp measurable_fst)
      (measurable_snd.add measurable_const))
    (hmeas_u _ fun s hs ↦ measurableSet_lt (measurable_snd.sub measurable_const)
      ((hF_meas s hs).comp measurable_fst))

private lemma measurableSet_encard_ge_real {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 c)) (t : ℕ) :
    MeasurableSet {u : ℝ | (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = u}.encard} :=
  (measurableSet_encard_ge_of_continuousOn (α := Unit) hc
    (fun _ ↦ hcont) (fun _ _ ↦ measurable_const) t).preimage (measurable_prodMk_left (x := ()))

/-- Remark 3.2 (`\label{rem:ProbEstimateOnNumberOfPieces}`, `theory.tex:29–35`):
for a continuous `1`-Lipschitz function `h` on `[0, c]` (`c > 0`) with finitely many non-affine
points and `U ~ Uniform(a, b)` (`a < b`), `ℙ(#{x ∈ [0, c] : h x = U} ≥ t) ≤ c / ((b - a) * t)`. -/
theorem rem_prob_estimate {c a b : ℝ} (hc : 0 < c) (hab : a < b)
    {t : ℕ} (ht : 1 ≤ t) {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc 0 c))
    (hfin : (nonAffineSet h (Set.Icc 0 c)).Finite)
    (hLip : LipschitzOnWith 1 h (Set.Icc 0 c)) :
    uniformMeasure a b {u : ℝ | (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = u}.encard} ≤
      ENNReal.ofReal (c / ((b - a) * (t : ℝ))) := by
  let E : Set ℝ := {u : ℝ | (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = u}.encard}
  have hE : MeasurableSet E := measurableSet_encard_ge_real hc hcont t
  have hvol := lem_one_of_finite_nonAffineSet hc hcont hfin hLip (hE.inter measurableSet_Ioc)
    (show ∀ y ∈ E ∩ Set.Ioc a b, (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = y}.encard from
      fun _ hy ↦ hy.1)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hba_pos : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hvol_le : volume (E ∩ Set.Ioc a b) ≤ ENNReal.ofReal c * ENNReal.ofReal (t : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos ht_pos]
    calc volume (E ∩ Set.Ioc a b)
        = (volume (E ∩ Set.Ioc a b) * (t : ℝ≥0∞)) * (t : ℝ≥0∞)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
              (ENNReal.natCast_ne_top t), mul_one]
      _ ≤ ENNReal.ofReal (c * ((1 : ℝ≥0) : ℝ)) * (t : ℝ≥0∞)⁻¹ := by gcongr
      _ = ENNReal.ofReal c * (ENNReal.ofReal (t : ℝ))⁻¹ := by simp [ENNReal.ofReal_natCast]
  change uniformMeasure a b E ≤ _
  rw [uniformMeasure_apply, ← ENNReal.ofReal_inv_of_pos hba_pos]
  calc ENNReal.ofReal (b - a)⁻¹ * volume (E ∩ Set.Ioc a b)
      ≤ ENNReal.ofReal (b - a)⁻¹ * (ENNReal.ofReal c * ENNReal.ofReal (t : ℝ)⁻¹) := by gcongr
    _ = ENNReal.ofReal (c / ((b - a) * (t : ℝ))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hba_pos.le),
          ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hba_pos.le) hc.le)]
        congr 1; field_simp

/-- Real-valued probability corollary of Remark 3.2 (`\label{rem:ProbEstimateOnNumberOfPieces}`,
`theory.tex:29–35`). -/
theorem rem_prob_estimate_toReal {c a b : ℝ} (hc : 0 < c) (hab : a < b)
    {t : ℕ} (ht : 1 ≤ t) {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc 0 c))
    (hfin : (nonAffineSet h (Set.Icc 0 c)).Finite)
    (hLip : LipschitzOnWith 1 h (Set.Icc 0 c)) :
    (uniformMeasure a b {u : ℝ | (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = u}.encard}).toReal ≤
      c / ((b - a) * (t : ℝ)) := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (rem_prob_estimate hc hab ht hcont hfin hLip)
  rwa [ENNReal.toReal_ofReal (by have : 0 < b - a := sub_pos.mpr hab; positivity)] at h1

/-- `HasLaw` wrapper for Remark 3.2 (`\label{rem:ProbEstimateOnNumberOfPieces}`,
`theory.tex:29–35`) on an arbitrary probability space. -/
theorem rem_prob_estimate_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} {c a b : ℝ} (hc : 0 < c) (hab : a < b)
    (hU : HasLaw U (uniformMeasure a b) μ) {t : ℕ} (ht : 1 ≤ t) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 c)) (hfin : (nonAffineSet h (Set.Icc 0 c)).Finite)
    (hLip : LipschitzOnWith 1 h (Set.Icc 0 c)) :
    (μ {ω | (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = U ω}.encard}).toReal ≤
      c / ((b - a) * (t : ℝ)) := by
  have hE := measurableSet_encard_ge_real hc hcont t
  have hmap : μ {ω | (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = U ω}.encard} =
      uniformMeasure a b {u : ℝ | (t : ℕ∞) ≤ {x ∈ Set.Icc 0 c | h x = u}.encard} := by
    rw [← hU.map_eq, Measure.map_apply_of_aemeasurable hU.aemeasurable hE]; rfl
  rw [hmap]; exact rem_prob_estimate_toReal hc hab ht hcont hfin hLip

end RemarkProbEstimate

/-! ### 3. Breakpoint Definitions and Proposition 3.3 -/

section PropositionGD

/-- Preactivation of neuron `(j, k)` in the perturbed gradient descent update `Φ̂^ε` along
line segment `γ` (`\label{prop:gd}`, `theory.tex:43`). -/
noncomputable def updatedPreactLine (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))) (t : ℝ) : ℝ :=
  preact (gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) (j + 1)
    (by omega) (by rw [length_gdUpdateStep]; omega)
    (castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω))
      (γ.eval t).ofLp)
    (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
      (j + 1)).symm)

lemma updatedPreactLine_def (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))) (t : ℝ) :
    updatedPreactLine Φ ell X Y lam eps γ ω j k t =
      preact (gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) (j + 1)
        (by omega) (by rw [length_gdUpdateStep]; omega)
        (castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω))
          (γ.eval t).ofLp)
        (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
          (j + 1)).symm) := by
  unfold updatedPreactLine; rfl

/-- Non-affine breakpoint set `\hat{\omega}_{j,k}` of neuron `(j, k)` after ReLU along `γ`
(`theory.tex:44`). -/
noncomputable def neuronNonAffineSet (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))) : Set ℝ :=
  nonAffineSet (fun t ↦ relu (updatedPreactLine Φ ell X Y lam eps γ ω j k t))
    (Set.Icc 0 γ.len)

lemma neuronNonAffineSet_def (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))) :
    neuronNonAffineSet Φ ell X Y lam eps γ ω j k =
      nonAffineSet (fun t ↦ relu (updatedPreactLine Φ ell X Y lam eps γ ω j k t))
        (Set.Icc 0 γ.len) := by
  unfold neuronNonAffineSet; rfl

/-- Union `\omega_{j,k} = \bigcup_{r} \hat{\omega}_{j-1,r}` of previous-layer neuron
breakpoint sets along `γ` (`∅` when `j = 0`, matching `appendix.tex:318`). -/
noncomputable def prevLayerNonAffineSet (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) : Set ℝ :=
  match j with
  | ⟨0, _⟩ => ∅
  | ⟨m + 1, hj⟩ => ⋃ r : Fin (Φ.dimAt (m + 1)),
      neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m, by omega⟩ r

lemma prevLayerNonAffineSet_def (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) :
    prevLayerNonAffineSet Φ ell X Y lam eps γ ω j =
      match j with
      | ⟨0, _⟩ => ∅
      | ⟨m + 1, hj⟩ => ⋃ r : Fin (Φ.dimAt (m + 1)),
          neuronNonAffineSet Φ ell X Y lam eps γ ω ⟨m, by omega⟩ r := by
  unfold prevLayerNonAffineSet; rfl

section GDHelpers

variable {Φ : ANN} {ell : ℝ → ℝ → ℝ} {M : ℕ} {X : Fin M → Fin Φ.inDim → ℝ}
  {Y : Fin M → ℝ} {lam : ℝ} {eps : Fin Φ.length → ℝ} {γ : LineSegment Φ.inDim}

private lemma updatedPreactLine_zero (ω : StepSampleSpace Φ)
    (hj : 0 < Φ.length - 1) (k : Fin (Φ.dimAt 1)) (t : ℝ) :
    updatedPreactLine Φ ell X Y lam eps γ ω ⟨0, hj⟩ k t =
      (∑ m : Fin (Φ.dimAt 0),
        (gdUpdateLayer Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
          0 (by omega)).weight k m * (γ.eval t).ofLp (m.cast Φ.dimAt_zero)) +
      (gdUpdateLayer Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
        0 (by omega)).bias k := by
  rw [updatedPreactLine_def, preact_one]
  let Ψ := gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
  have hx_eq : ((Ψ.layerAt 0).eval (castVec (inDim_gdUpdateStep Φ ell X Y lam eps
      (stepBiasNoise ω) (stepWeightNoise ω)) (γ.eval t).ofLp))
      (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω) 1).symm) =
      ((Ψ.layerAt 0).eval (castVec ((dimAt_gdUpdateStep Φ ell X Y lam eps
        (stepBiasNoise ω) (stepWeightNoise ω) 0).trans Φ.dimAt_zero.symm) (γ.eval t).ofLp))
      (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps
        (stepBiasNoise ω) (stepWeightNoise ω) 1).symm) := by congr 1
  change ((Ψ.layerAt 0).eval (castVec (inDim_gdUpdateStep Φ ell X Y lam eps
      (stepBiasNoise ω) (stepWeightNoise ω)) (γ.eval t).ofLp))
      (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps
        (stepBiasNoise ω) (stepWeightNoise ω) 1).symm) = _
  rw [hx_eq, AffineLayer.eval_apply,
    layerAt_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω) 0 (by omega)]
  simp only [AffineLayer.bias_cast, Fin.cast_cast, Fin.cast_refl, id_eq, Matrix.mulVec, dotProduct]
  congr 1
  refine Fintype.sum_equiv
    (finCongr (dimAt_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω) 0))
    _ _ fun r ↦ ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · simp [finCongr_apply]
  · simp [finCongr_apply]; rfl

private lemma updatedPreactLine_succ (ω : StepSampleSpace Φ)
    {m : ℕ} (hm : m + 1 < Φ.length - 1) (k : Fin (Φ.dimAt (m + 2))) (t : ℝ) :
    updatedPreactLine Φ ell X Y lam eps γ ω ⟨m + 1, hm⟩ k t =
      (∑ r : Fin (Φ.dimAt (m + 1)),
        (gdUpdateLayer Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
          (m + 1) (by omega)).weight k r *
        relu (updatedPreactLine Φ ell X Y lam eps γ ω ⟨m, by omega⟩ r t)) +
      (gdUpdateLayer Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
        (m + 1) (by omega)).bias k := by
  set Ψ := gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
  set x := castVec (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω))
    (γ.eval t).ofLp
  rw [updatedPreactLine_def]
  change preact Ψ (m + 2) (by omega) (by rw [length_gdUpdateStep]; omega) x
    (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
      (m + 2)).symm) = _
  rw [preact_succ Ψ (j := m + 1) (by omega) (by rw [length_gdUpdateStep]; omega) x,
    AffineLayer.eval_apply,
    layerAt_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω) (m + 1) (by omega)]
  simp only [AffineLayer.bias_cast, Fin.cast_cast, Fin.cast_refl, id_eq, Matrix.mulVec, dotProduct]
  congr 1
  refine Fintype.sum_equiv
    (finCongr (dimAt_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω) (m + 1)))
    _ _ fun r ↦ ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · simp [finCongr_apply]
  · congr 1

end GDHelpers

/-- Every non-affine breakpoint of the updated preactivation `updatedPreactLine ... j k` on
`[0, γ.len]` already lies in `prevLayerNonAffineSet ... j`. -/
theorem nonAffineSet_updatedPreactLine_subset_prevLayer (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))) :
    nonAffineSet (updatedPreactLine Φ ell X Y lam eps γ ω j k) (Set.Icc 0 γ.len) ⊆
      prevLayerNonAffineSet Φ ell X Y lam eps γ ω j := by
  rcases j with ⟨_ | m, hj⟩
  · simp only [prevLayerNonAffineSet, Set.subset_empty_iff]
    let L : ℝ →ᵃ[ℝ] ℝ :=
      { toFun := updatedPreactLine Φ ell X Y lam eps γ ω ⟨0, hj⟩ k
        linear :=
          { toFun := fun t ↦ ∑ r : Fin (Φ.dimAt 0),
              (gdUpdateLayer Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
                0 (by omega)).weight k r * (t * γ.dir.ofLp (r.cast Φ.dimAt_zero))
            map_add' := fun a b ↦ by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
            map_smul' := fun c a ↦ by
              simp only [smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
              exact Finset.sum_congr rfl fun r _ ↦ by ring }
        map_vadd' := fun v t ↦ by
          simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
          rw [updatedPreactLine_zero ω hj k _, updatedPreactLine_zero ω hj k _]
          simp only [LineSegment.eval_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [← add_assoc, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring }
    exact nonAffineSet_affine_eq_empty L (Set.Icc 0 γ.len)
  · rw [show updatedPreactLine Φ ell X Y lam eps γ ω ⟨m + 1, hj⟩ k = fun t ↦
        (∑ r : Fin (Φ.dimAt (m + 1)),
          (gdUpdateLayer Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
            (m + 1) (by omega)).weight k r *
          relu (updatedPreactLine Φ ell X Y lam eps γ ω ⟨m, by omega⟩ r t)) +
        (gdUpdateLayer Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
          (m + 1) (by omega)).bias k from
        funext (updatedPreactLine_succ ω hj k)]
    refine (nonAffineSet_sum_subset _ _ _).trans ?_
    have hconst : nonAffineSet (fun _ : ℝ ↦ (gdUpdateLayer Φ ell X Y lam eps (stepBiasNoise ω)
        (stepWeightNoise ω) (m + 1) (by omega)).bias k) (Set.Icc 0 γ.len) = ∅ :=
      nonAffineSet_affine_eq_empty (AffineMap.const ℝ ℝ _) (Set.Icc 0 γ.len)
    rw [hconst, Set.union_empty]
    refine (nonAffineSet_finset_sum_subset Finset.univ _ (Set.Icc 0 γ.len)).trans ?_
    simp only [prevLayerNonAffineSet, Finset.mem_univ, Set.iUnion_true]
    exact Set.iUnion_mono fun r ↦ nonAffineSet_smul_subset _ _ _

private lemma measurable_updatedPreactLine (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim) (t : ℝ) :
    ∀ (jVal : ℕ) (hj : jVal < Φ.length - 1) (k : Fin (Φ.dimAt (jVal + 1))),
      Measurable (fun ω : StepSampleSpace Φ ↦
        updatedPreactLine Φ ell X Y lam eps γ ω ⟨jVal, hj⟩ k t)
  | 0, hj, k => by
    simp_rw [updatedPreactLine_zero _ hj k t, gdUpdateLayer_def, Matrix.of_apply,
      stepWeightNoise_def, stepBiasNoise_def]
    have h1 : ∀ m : Fin (Φ.dimAt 0),
        Measurable (fun ω : StepSampleSpace Φ ↦ ω ⟨⟨0, by omega⟩, (true, k)⟩) :=
      fun _ ↦ measurable_pi_apply _
    have h2 : Measurable (fun ω : StepSampleSpace Φ ↦ ω ⟨⟨0, by omega⟩, (false, k)⟩) :=
      measurable_pi_apply _
    fun_prop
  | m + 1, hj, k => by
    simp_rw [updatedPreactLine_succ _ hj k t, gdUpdateLayer_def, Matrix.of_apply,
      stepWeightNoise_def, stepBiasNoise_def]
    have h1 : ∀ r : Fin (Φ.dimAt (m + 1)),
        Measurable (fun ω : StepSampleSpace Φ ↦ ω ⟨⟨m + 1, by omega⟩, (true, k)⟩) :=
      fun _ ↦ measurable_pi_apply _
    have h2 : Measurable (fun ω : StepSampleSpace Φ ↦ ω ⟨⟨m + 1, by omega⟩, (false, k)⟩) :=
      measurable_pi_apply _
    have hr : ∀ r : Fin (Φ.dimAt (m + 1)), Measurable (fun ω : StepSampleSpace Φ ↦
        relu (updatedPreactLine Φ ell X Y lam eps γ ω ⟨m, by omega⟩ r t)) :=
      fun r ↦ measurable_relu.comp (measurable_updatedPreactLine Φ ell X Y lam eps γ t m
        (by omega) r)
    fun_prop

section GDHelpers2

variable {Φ : ANN} {ell : ℝ → ℝ → ℝ} {M : ℕ} {X : Fin M → Fin Φ.inDim → ℝ}
  {Y : Fin M → ℝ} {lam : ℝ} {eps : Fin Φ.length → ℝ} {γ : LineSegment Φ.inDim}

private def lineCoordAffine (Ψ : ANN) (hin : Ψ.inDim = Φ.inDim)
    (γ : LineSegment Φ.inDim) : ℝ →ᵃ[ℝ] (Fin Ψ.inDim → ℝ) where
  toFun t := castVec hin (γ.eval t).ofLp
  linear :=
    { toFun := fun t ↦ castVec hin (t • γ.dir).ofLp
      map_add' := fun a b ↦ by ext i; simp [add_smul]
      map_smul' := fun c a ↦ by ext i; simp [mul_smul] }
  map_vadd' v t := by ext i; simp [LineSegment.eval_def, add_smul, add_left_comm]

private lemma continuous_lineCoordAffine (Ψ : ANN) (hin : Ψ.inDim = Φ.inDim)
    (γ : LineSegment Φ.inDim) : Continuous (lineCoordAffine Ψ hin γ) :=
  (continuous_castVec hin).comp ((PiLp.continuous_ofLp 2 _).comp γ.lipschitzWith_eval.continuous)

private lemma continuous_updatedPreactLine (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))) :
    Continuous (updatedPreactLine Φ ell X Y lam eps γ ω j k) := by
  set Ψ := gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
  exact (continuous_apply _).comp ((continuous_preact Ψ (j + 1) _ _).comp
    (continuous_lineCoordAffine Ψ
      (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) γ))

private lemma finite_nonAffineSet_updatedPreactLine (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))) :
    (nonAffineSet (updatedPreactLine Φ ell X Y lam eps γ ω j k) (Set.Icc 0 γ.len)).Finite := by
  set Ψ := gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
  let Γ := lineCoordAffine Ψ
    (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) γ
  have hj1 : 1 ≤ j.1 + 1 := by omega
  have hj2 : j.1 + 1 ≤ Ψ.length := by rw [length_gdUpdateStep]; omega
  refine (ANN.finite_nonAffineSet_prefix_realize Ψ Γ 0 γ.len hj1 hj2).subset fun t ht ↦ ?_
  have hbi := nonAffineSet_pi_eq_biUnion (fun (r : Fin (Ψ.dimAt (j.1 + 1))) s ↦
    (Ψ.prefix (j.1 + 1)).realizeAt relu
      (ANN.inDim_prefix Ψ (j.1 + 1)) (ANN.outDim_prefix Ψ hj1 hj2) (Γ s) r) (Set.Icc 0 γ.len)
  change t ∈ nonAffineSet (fun s (r : Fin (Ψ.dimAt (j.1 + 1))) ↦
    (Ψ.prefix (j.1 + 1)).realizeAt relu
      (ANN.inDim_prefix Ψ (j.1 + 1)) (ANN.outDim_prefix Ψ hj1 hj2) (Γ s) r) (Set.Icc 0 γ.len)
  rw [hbi]
  exact Set.mem_iUnion.mpr ⟨k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω)
    (stepWeightNoise ω) (j + 1)).symm, ht⟩

private lemma finite_neuronNonAffineSet (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))) :
    (neuronNonAffineSet Φ ell X Y lam eps γ ω j k).Finite := by
  have hfin := finite_nonAffineSet_updatedPreactLine (Φ := Φ) (ell := ell) (X := X) (Y := Y)
    (lam := lam) (eps := eps) (γ := γ) ω j k
  have hdiff := (ncard_nonAffineSet_relu_comp_diff_le (θ := 0)
    (continuous_updatedPreactLine ω j k).continuousOn hfin Set.Subset.rfl).1
  simpa only [neuronNonAffineSet, add_zero] using
    (hdiff.union hfin).subset (Set.subset_sdiff_union _ _)

end GDHelpers2

/-- Borel measurability of `#(\hat{\omega}_{j,k} \setminus \omega_{j,k})` as a real-valued
random variable on `StepSampleSpace Φ`. -/
theorem measurable_ncard_neuronNonAffineSet_diff_prevLayer (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin Φ.length → ℝ) (γ : LineSegment Φ.inDim)
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))) :
    Measurable (fun ω : StepSampleSpace Φ ↦
      ((neuronNonAffineSet Φ ell X Y lam eps γ ω j k \
        prevLayerNonAffineSet Φ ell X Y lam eps γ ω j).ncard : ℝ)) := by
  rcases j with ⟨_ | m, hj⟩
  · have hm := measurable_ncard_nonAffineSet_relu_diff (α := StepSampleSpace Φ) γ.len_pos
      (h := fun ω t ↦ updatedPreactLine Φ ell X Y lam eps γ ω ⟨0, hj⟩ k t) (θ := fun _ ↦ (0 : ℝ))
      (ι := Empty) (g := fun r _ _ ↦ r.elim)
      (fun t ↦ measurable_updatedPreactLine Φ ell X Y lam eps γ t 0 hj k)
      measurable_const (fun r ↦ r.elim)
      (fun ω ↦ (continuous_updatedPreactLine ω ⟨0, hj⟩ k).continuousOn)
      (fun r ↦ r.elim) (fun r ↦ r.elim) (fun ω ↦ by
        simpa [prevLayerNonAffineSet] using
          nonAffineSet_updatedPreactLine_subset_prevLayer Φ ell X Y lam eps γ ω ⟨0, hj⟩ k)
    simpa [neuronNonAffineSet, prevLayerNonAffineSet] using hm
  · let ι := Fin (Φ.dimAt (m + 1))
    let g : ι → StepSampleSpace Φ → ℝ → ℝ :=
      fun r ω t ↦ relu (updatedPreactLine Φ ell X Y lam eps γ ω ⟨m, by omega⟩ r t)
    have hm := measurable_ncard_nonAffineSet_relu_diff (α := StepSampleSpace Φ) γ.len_pos
      (h := fun ω t ↦ updatedPreactLine Φ ell X Y lam eps γ ω ⟨m + 1, hj⟩ k t)
      (θ := fun _ ↦ (0 : ℝ)) (ι := ι) (g := g)
      (fun t ↦ measurable_updatedPreactLine Φ ell X Y lam eps γ t (m + 1) hj k) measurable_const
      (fun r t ↦ measurable_relu.comp (measurable_updatedPreactLine Φ ell X Y lam eps γ t m
        (by omega) r))
      (fun ω ↦ (continuous_updatedPreactLine ω ⟨m + 1, hj⟩ k).continuousOn)
      (fun r ω ↦ continuous_relu.continuousOn.comp
        (continuous_updatedPreactLine ω ⟨m, by omega⟩ r).continuousOn (Set.mapsTo_univ _ _))
      (fun r ω ↦ finite_neuronNonAffineSet ω ⟨m, by omega⟩ r)
      (fun ω ↦ nonAffineSet_updatedPreactLine_subset_prevLayer Φ ell X Y lam eps γ ω ⟨m + 1, hj⟩ k)
    simpa [neuronNonAffineSet, prevLayerNonAffineSet, g] using hm

section GDHelpers3

variable {Φ : ANN} {ell : ℝ → ℝ → ℝ} {M : ℕ} {X : Fin M → Fin Φ.inDim → ℝ}
  {Y : Fin M → ℝ} {lam : ℝ} {eps : Fin Φ.length → ℝ} {γ : LineSegment Φ.inDim}

private lemma updatedPreactLine_eq_of_lt (ω : StepSampleSpace Φ)
    (l₀ : Fin Φ.length) (k₀ : Fin (Φ.dimAt (l₀ + 1))) (t : ℝ) :
    ∀ (jVal : ℕ) (hj : jVal < Φ.length - 1), jVal < l₀.1 →
      ∀ (k : Fin (Φ.dimAt (jVal + 1))),
        updatedPreactLine Φ ell X Y lam eps γ ω ⟨jVal, hj⟩ k t =
        updatedPreactLine Φ ell X Y lam eps γ
          (Function.update ω ⟨l₀, (false, k₀)⟩ 0) ⟨jVal, hj⟩ k t
  | 0, hj, hlt, k => by
    have hne : (⟨0, by omega⟩ : Fin Φ.length) ≠ l₀ :=
      fun h ↦ by have : (0 : ℕ) = l₀.1 := congrArg Fin.val h; omega
    rw [updatedPreactLine_zero ω hj k t,
      updatedPreactLine_zero (Function.update ω ⟨l₀, (false, k₀)⟩ 0) hj k t]
    simp only [gdUpdateLayer_def, Matrix.of_apply, stepWeightNoise_def, stepBiasNoise_def]
    rw [Function.update_of_ne (fun h ↦ hne (congrArg Sigma.fst h)),
      Function.update_of_ne (fun h ↦ hne (congrArg Sigma.fst h))]
  | m + 1, hj, hlt, k => by
    have hne : (⟨m + 1, by omega⟩ : Fin Φ.length) ≠ l₀ :=
      fun h ↦ by have : m + 1 = l₀.1 := congrArg Fin.val h; omega
    rw [updatedPreactLine_succ ω hj k t,
      updatedPreactLine_succ (Function.update ω ⟨l₀, (false, k₀)⟩ 0) hj k t]
    simp only [gdUpdateLayer_def, Matrix.of_apply, stepWeightNoise_def, stepBiasNoise_def]
    rw [Function.update_of_ne (fun h ↦ hne (congrArg Sigma.fst h)),
      Function.update_of_ne (fun h ↦ hne (congrArg Sigma.fst h))]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [updatedPreactLine_eq_of_lt ω l₀ k₀ t m (by omega) (by omega) r]

private lemma updatedPreactLine_eq_update_zero (ω : StepSampleSpace Φ)
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))) (t : ℝ) :
    updatedPreactLine Φ ell X Y lam eps γ ω j k t =
      updatedPreactLine Φ ell X Y lam eps γ
        (Function.update ω ⟨⟨j.1, by omega⟩, (false, k)⟩ 0) j k t -
      lam * eps ⟨j.1, by omega⟩ * exactBiasUpdate Φ ell X Y (j + 1) k *
        ω ⟨⟨j.1, by omega⟩, (false, k)⟩ := by
  let l₀ : Fin Φ.length := ⟨j.1, by omega⟩
  let idx₀ : StepNoiseIdx Φ := ⟨l₀, (false, k)⟩
  have hne_wb : ∀ r : Fin (Φ.dimAt (l₀ + 1)), (⟨l₀, (true, r)⟩ : StepNoiseIdx Φ) ≠ idx₀ :=
    fun r h ↦ Bool.noConfusion (congrArg (fun z : StepNoiseIdx Φ ↦ z.2.1) h)
  rcases j with ⟨_ | m, hj⟩
  · rw [updatedPreactLine_zero ω hj k t, updatedPreactLine_zero (Function.update ω idx₀ 0) hj k t]
    simp only [gdUpdateLayer_def, Matrix.of_apply, stepWeightNoise_def, stepBiasNoise_def]
    rw [Function.update_of_ne (hne_wb k), Function.update_self]; ring
  · rw [updatedPreactLine_succ ω hj k t, updatedPreactLine_succ (Function.update ω idx₀ 0) hj k t]
    have hsum : ∀ r : Fin (Φ.dimAt (m + 1)),
        updatedPreactLine Φ ell X Y lam eps γ ω ⟨m, by omega⟩ r t =
        updatedPreactLine Φ ell X Y lam eps γ (Function.update ω idx₀ 0) ⟨m, by omega⟩ r t :=
      fun r ↦ updatedPreactLine_eq_of_lt ω l₀ k t m (by omega) (by dsimp [l₀]; omega) r
    simp_rw [hsum, gdUpdateLayer_def, Matrix.of_apply, stepWeightNoise_def, stepBiasNoise_def]
    rw [Function.update_of_ne (hne_wb k), Function.update_self]; ring

end GDHelpers3

private lemma uniformMeasure_neg_half_half_map_mul_le {a : ℝ} (ha : a ≠ 0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    uniformMeasure (-1 / 2) (1 / 2) ((fun θ ↦ a * θ) ⁻¹' s) ≤
      uniformMeasure (-|a| / 2) (|a| / 2) s := by
  have habs_pos : 0 < |a| := abs_pos.mpr ha
  have hsub : ((fun θ ↦ a * θ) ⁻¹' s) ∩ Set.Ioc (-1 / 2) (1 / 2) ⊆
      (fun θ ↦ a * θ) ⁻¹' (s ∩ Set.Icc (-|a| / 2) (|a| / 2)) := by
    rintro θ ⟨hθs, h1, h2⟩
    have habs : |a * θ| ≤ |a| / 2 := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,
        h2⟩) (abs_nonneg a)]
    exact ⟨hθs, by rw [neg_div, neg_le]; exact (neg_le_abs _).trans habs,
      (le_abs_self _).trans habs⟩
  have hvol_Icc : volume (s ∩ Set.Icc (-|a| / 2) (|a| / 2)) =
      volume (s ∩ Set.Ioc (-|a| / 2) (|a| / 2)) := by
    have hdiff : (s ∩ Set.Icc (-|a| / 2) (|a| / 2)) \ (s ∩ Set.Ioc (-|a| / 2) (|a| / 2)) ⊆
        ({-|a| / 2} : Set ℝ) := by
      rintro x ⟨⟨hxs, hx1, hx2⟩, hnot⟩; rw [Set.mem_singleton_iff]
      by_contra hne; exact hnot ⟨hxs, hx1.lt_of_ne (Ne.symm hne), hx2⟩
    rw [← measure_inter_add_sdiff (s ∩ Set.Icc (-|a| / 2) (|a| / 2)) (hs.inter measurableSet_Ioc),
      Set.inter_eq_right.mpr (Set.inter_subset_inter_right s Set.Ioc_subset_Icc_self),
      measure_mono_null hdiff (measure_singleton (-|a| / 2)), add_zero]
  rw [uniformMeasure_apply, uniformMeasure_apply,
    show (1 / 2 : ℝ) - (-1 / 2) = 1 by ring, show |a| / 2 - (-|a| / 2) = |a| by ring,
    ENNReal.ofReal_one, inv_one, one_mul]
  calc volume (((fun θ ↦ a * θ) ⁻¹' s) ∩ Set.Ioc (-1 / 2) (1 / 2))
      ≤ volume ((fun θ ↦ a * θ) ⁻¹' (s ∩ Set.Icc (-|a| / 2) (|a| / 2))) := measure_mono hsub
    _ = (volume.map (fun θ ↦ a * θ)) (s ∩ Set.Icc (-|a| / 2) (|a| / 2)) :=
        (Measure.map_apply (measurable_const_mul a) (hs.inter measurableSet_Icc)).symm
    _ = (ENNReal.ofReal |a|)⁻¹ * volume (s ∩ Set.Ioc (-|a| / 2) (|a| / 2)) := by
        rw [Real.map_volume_mul_left ha, _root_.smul_apply, smul_eq_mul, abs_inv,
          ENNReal.ofReal_inv_of_pos habs_pos, hvol_Icc]

/-- Proposition 3.3, probability bound (`\label{prop:gd}`,
`theory.tex:43–54`). -/
theorem prop_gd_prob {Φ : ANN} {ell : ℝ → ℝ → ℝ} {M : ℕ}
    {X : Fin M → Fin Φ.inDim → ℝ} {Y : Fin M → ℝ} {lam : ℝ}
    {eps : Fin Φ.length → ℝ} {Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim))}
    {γ : LineSegment Φ.inDim}
    (hL : 2 ≤ Φ.length) (_hpos : Φ.HasPosDims) (_hout : Φ.outDim = 1)
    (hlam : 0 < lam) (heps : ∀ l : Fin Φ.length, 0 < eps l) (hγ : γ.set ⊆ Dom)
    (hB : ∀ᵐ ω ∂(stepMeasure Φ),
      AssumptionB Φ ell X Y lam eps Dom (stepBiasNoise ω) (stepWeightNoise ω))
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1)))
    (hu : exactBiasUpdate Φ ell X Y (j + 1) k ≠ 0)
    (ωSet : StepSampleSpace Φ → Set ℝ)
    (hω : ∀ ω, nonAffineSet (updatedPreactLine Φ ell X Y lam eps γ ω j k)
      (Set.Icc 0 γ.len) ⊆ ωSet ω)
    {q : ℕ} (hq : 1 ≤ q) :
    stepMeasure Φ
      {ω | q ≤ (neuronNonAffineSet Φ ell X Y lam eps γ ω j k \ ωSet ω).ncard} ≤
      ENNReal.ofReal (2 * γ.len *
        (lam * eps ⟨j.1, by omega⟩ * (q : ℝ) * |exactBiasUpdate Φ ell X Y (j + 1) k|)⁻¹) := by
  classical
  let l₀ : Fin Φ.length := ⟨j.1, by omega⟩
  let idx₀ : StepNoiseIdx Φ := ⟨l₀, (false, k)⟩
  let p : StepNoiseIdx Φ → Prop := fun idx ↦ idx ≠ idx₀
  let ΩRest := (i : Subtype p) → ℝ
  let ΩOne := (i : {i // ¬ p i}) → ℝ
  let μRest : Measure ΩRest := Measure.pi fun _ ↦ uniformMeasure (-1 / 2) (1 / 2)
  let μOne : Measure ΩOne := Measure.pi fun _ ↦ uniformMeasure (-1 / 2) (1 / 2)
  have hprobU : IsProbabilityMeasure (uniformMeasure (-1 / 2) (1 / 2)) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have hprobRest : IsProbabilityMeasure μRest := inferInstance
  have hprobOne : IsProbabilityMeasure μOne := inferInstance
  let instU : Unique {i // ¬ p i} :=
    { default := ⟨idx₀, not_not.mpr rfl⟩, uniq := fun ⟨i, hi⟩ ↦ Subtype.ext (not_not.mp hi) }
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : StepNoiseIdx Φ ↦ ℝ) p
  let eOne := MeasurableEquiv.piUnique (fun _ : {i // ¬ p i} ↦ ℝ)
  let E : StepSampleSpace Φ ≃ᵐ ΩRest × ℝ :=
    eSplit.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ΩRest) eOne)
  have hmpOne : MeasurePreserving eOne μOne (uniformMeasure (-1 / 2) (1 / 2)) :=
    ⟨eOne.measurable, by
      dsimp [μOne]; rw [show (eOne : ΩOne →
        ℝ) = Function.eval default from rfl, Measure.pi_map_eval]
      simp⟩
  have hmpE : MeasurePreserving E (stepMeasure Φ)
      (μRest.prod (uniformMeasure (-1 / 2) (1 / 2))) :=
    ((MeasurePreserving.id μRest).prod hmpOne).comp
      (measurePreserving_piEquivPiSubtypeProd
        (fun _ : StepNoiseIdx Φ ↦ uniformMeasure (-1 / 2) (1 / 2)) p)
  let assemble : ΩRest → ℝ → StepSampleSpace Φ := fun ωRest θ ↦ E.symm (ωRest, θ)
  have hassemble_idx₀ : ∀ ωRest θ, assemble ωRest θ idx₀ = θ := fun ωRest θ ↦ by
    have h1 := congrArg Prod.snd (E.apply_symm_apply (ωRest, θ))
    dsimp [E, eOne, eSplit] at h1; exact h1
  have hassemble_update : ∀ ωRest θ,
      Function.update (assemble ωRest θ) idx₀ 0 = assemble ωRest 0 := fun ωRest θ ↦ by
    have hE : E (Function.update (assemble ωRest θ) idx₀ 0) = (ωRest, 0) := by
      apply Prod.ext
      · ext idx
        have h1 := congrFun (congrArg Prod.fst (E.apply_symm_apply (ωRest, θ))) idx
        change Function.update (assemble ωRest θ) idx₀ 0 idx.1 = _
        rw [Function.update_of_ne idx.2]; exact h1
      · change Function.update (assemble ωRest θ) idx₀ 0 idx₀ = 0
        exact Function.update_self idx₀ 0 (assemble ωRest θ)
    exact (E.symm_apply_apply _).symm.trans (congrArg E.symm hE)
  let hRest : ΩRest → ℝ → ℝ := fun ωRest t ↦
    updatedPreactLine Φ ell X Y lam eps γ (assemble ωRest 0) j k t
  let δSigned : ℝ := lam * eps l₀ * exactBiasUpdate Φ ell X Y (j + 1) k
  have hδSigned_ne : δSigned ≠ 0 := mul_ne_zero (mul_ne_zero hlam.ne' (heps l₀).ne') hu
  have hdecomp : ∀ ωRest θ t,
      updatedPreactLine Φ ell X Y lam eps γ (assemble ωRest θ) j k t =
        hRest ωRest t - δSigned * θ := fun ωRest θ t ↦ by
    have h := updatedPreactLine_eq_update_zero (ell := ell) (X := X) (Y := Y)
      (lam := lam) (eps := eps) (γ := γ) (assemble ωRest θ) j k t
    have hupd := hassemble_update ωRest θ; have hidx := hassemble_idx₀ ωRest θ
    dsimp only [idx₀, l₀] at hupd hidx
    rw [hupd, hidx] at h; exact h
  let T : Set (ΩRest × ℝ) :=
    {z : ΩRest × ℝ | (q : ℕ∞) ≤ {t ∈ Set.Icc 0 γ.len | hRest z.1 t = δSigned * z.2}.encard}
  have hT_meas : MeasurableSet T := by
    have hcont : ∀ ωRest, ContinuousOn (hRest ωRest) (Set.Icc 0 γ.len) :=
      fun ωRest ↦ (continuous_updatedPreactLine (assemble ωRest 0) j k).continuousOn
    have hmeas : ∀ t ∈ Set.Icc 0 γ.len, Measurable (fun ωRest ↦ hRest ωRest t) := fun t _ ↦
      (measurable_updatedPreactLine Φ ell X Y lam eps γ t j.1 j.2 k).comp
        (E.symm.measurable.comp (measurable_prodMk_right (y := (0 : ℝ))))
    exact (measurableSet_encard_ge_of_continuousOn γ.len_pos hcont hmeas q).preimage
      (measurable_fst.prodMk (measurable_const.mul measurable_snd))
  have hsub_pre : {ω : StepSampleSpace Φ |
      q ≤ (neuronNonAffineSet Φ ell X Y lam eps γ ω j k \ ωSet ω).ncard} ⊆ E ⁻¹' T := by
    intro ω hq_le
    change (q : ℕ∞) ≤ {t ∈ Set.Icc 0 γ.len | hRest (E ω).1 t = δSigned * (E ω).2}.encard
    let Z := neuronNonAffineSet Φ ell X Y lam eps γ ω j k \ ωSet ω
    have hZfin : Z.Finite := (finite_neuronNonAffineSet ω j k).subset Set.sdiff_subset
    have hZsub : Z ⊆ {t ∈ Set.Icc 0 γ.len | hRest (E ω).1 t = δSigned * (E ω).2} := fun t ht ↦ by
      have hω_eq : assemble (E ω).1 (E ω).2 = ω := E.symm_apply_apply ω
      have hspec := nonAffineSet_relu_comp_subset (θ := 0)
        (continuous_updatedPreactLine ω j k).continuousOn
        (hω ω) (by simpa [Z, neuronNonAffineSet] using ht)
      have hzero : updatedPreactLine Φ ell X Y lam eps γ (assemble (E ω).1 (E ω).2) j k t = 0 := by
        simpa [hω_eq] using hspec.1
      rw [hdecomp] at hzero
      have ht1 := ht.1; rw [neuronNonAffineSet_def, mem_nonAffineSet_iff] at ht1
      exact ⟨ht1.1, sub_eq_zero.mp hzero⟩
    calc (q : ℕ∞) ≤ (Z.ncard : ℕ∞) := Nat.cast_le.mpr hq_le
      _ = Z.encard := hZfin.cast_ncard_eq
      _ ≤ {t ∈ Set.Icc 0 γ.len | hRest (E ω).1 t = δSigned * (E ω).2}.encard :=
          Set.encard_mono hZsub
  have hB_ae : ∀ᵐ ωRest ∂μRest, ∀ᵐ θ ∂(uniformMeasure (-1 / 2) (1 / 2)),
      AssumptionB Φ ell X Y lam eps Dom
        (stepBiasNoise (assemble ωRest θ)) (stepWeightNoise (assemble ωRest θ)) :=
    Measure.ae_ae_of_ae_prod ((hmpE.symm E).quasiMeasurePreserving.ae hB)
  let C_bound : ℝ := 2 * γ.len *
    (lam * eps ⟨j.1, by omega⟩ * (q : ℝ) * |exactBiasUpdate Φ ell X Y (j + 1) k|)⁻¹
  have hinner_ae : ∀ᵐ ωRest ∂μRest,
      uniformMeasure (-1 / 2) (1 / 2) {θ : ℝ | (ωRest, θ) ∈ T} ≤ ENNReal.ofReal C_bound := by
    filter_upwards [hB_ae] with ωRest hB_ω
    obtain ⟨θ₀, hB₀⟩ := Filter.Eventually.exists hB_ω
    have hLip₀ := hB₀.lipschitzOnWith_line hγ j k
    have hLip_ω : LipschitzOnWith 1 (hRest ωRest) (Set.Icc 0 γ.len) := by
      rw [lipschitzOnWith_iff_dist_le_mul]; intro s hs t ht
      rw [show hRest ωRest s =
          updatedPreactLine Φ ell X Y lam eps γ (assemble ωRest θ₀) j k s + δSigned * θ₀ from
          by linarith [hdecomp ωRest θ₀ s],
        show hRest ωRest t =
          updatedPreactLine Φ ell X Y lam eps γ (assemble ωRest θ₀) j k t + δSigned * θ₀ from
          by linarith [hdecomp ωRest θ₀ t], dist_add_right]
      exact hLip₀.dist_le_mul s hs t ht
    have hcont_ω : ContinuousOn (hRest ωRest) (Set.Icc 0 γ.len) :=
      (continuous_updatedPreactLine (assemble ωRest 0) j k).continuousOn
    have hfin_ω : (nonAffineSet (hRest ωRest) (Set.Icc 0 γ.len)).Finite :=
      finite_nonAffineSet_updatedPreactLine (assemble ωRest 0) j k
    let Su : Set ℝ := {u : ℝ | (q : ℕ∞) ≤ {t ∈ Set.Icc 0 γ.len | hRest ωRest t = u}.encard}
    have hSu_meas : MeasurableSet Su := measurableSet_encard_ge_real γ.len_pos hcont_ω q
    change uniformMeasure (-1 / 2) (1 / 2) ((fun θ ↦ δSigned * θ) ⁻¹' Su) ≤ ENNReal.ofReal C_bound
    have hδ_pos : 0 < |δSigned| := abs_pos.mpr hδSigned_ne
    have hbound_le : γ.len / ((|δSigned| / 2 - (-|δSigned| / 2)) * (q : ℝ)) ≤ C_bound := by
      have habs : |δSigned| =
        lam * eps ⟨j.1, by omega⟩ * |exactBiasUpdate Φ ell X Y (j + 1) k| := by
        dsimp [δSigned, l₀]; rw [abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos (heps _)]
      rw [show |δSigned| / 2 - (-|δSigned| / 2) = |δSigned| by ring, habs,
        show γ.len / (lam * eps ⟨j.1, by omega⟩ *
          |exactBiasUpdate Φ ell X Y (j + 1) k| * (q : ℝ)) =
          γ.len * (lam * eps ⟨j.1, by omega⟩ * (q : ℝ) *
            |exactBiasUpdate Φ ell X Y (j + 1) k|)⁻¹ by ring]
      have hnonneg : 0 ≤ γ.len * (lam * eps ⟨j.1, by omega⟩ * (q : ℝ) *
          |exactBiasUpdate Φ ell X Y (j + 1) k|)⁻¹ := by
        have := γ.len_pos.le; have := (heps ⟨j.1, by omega⟩).le; positivity
      dsimp [C_bound]; linarith
    exact (uniformMeasure_neg_half_half_map_mul_le hδSigned_ne hSu_meas).trans
      ((rem_prob_estimate γ.len_pos (by linarith : -|δSigned| / 2 < |δSigned| / 2)
        hq hcont_ω hfin_ω hLip_ω).trans (ENNReal.ofReal_le_ofReal hbound_le))
  calc stepMeasure Φ
        {ω | q ≤ (neuronNonAffineSet Φ ell X Y lam eps γ ω j k \ ωSet ω).ncard}
      ≤ stepMeasure Φ (E ⁻¹' T) := measure_mono hsub_pre
    _ = (μRest.prod (uniformMeasure (-1 / 2) (1 / 2))) T :=
        hmpE.measure_preimage hT_meas.nullMeasurableSet
    _ = ∫⁻ z, T.indicator 1 z ∂(μRest.prod (uniformMeasure (-1 / 2) (1 / 2))) :=
        (lintegral_indicator_one hT_meas).symm
    _ = ∫⁻ ωRest, ∫⁻ θ, T.indicator 1 (ωRest, θ)
          ∂(uniformMeasure (-1 / 2) (1 / 2)) ∂μRest :=
        lintegral_prod _ (measurable_const.indicator hT_meas).aemeasurable
    _ = ∫⁻ ωRest, uniformMeasure (-1 / 2) (1 / 2) {θ : ℝ | (ωRest, θ) ∈ T} ∂μRest := by
        refine lintegral_congr fun ωRest ↦ ?_
        change ∫⁻ θ, (Prod.mk ωRest ⁻¹' T).indicator 1 θ ∂(uniformMeasure (-1 / 2) (1 / 2)) =
          uniformMeasure (-1 / 2) (1 / 2) (Prod.mk ωRest ⁻¹' T)
        rw [lintegral_indicator_one (hT_meas.preimage measurable_prodMk_left)]
    _ ≤ ∫⁻ _ : ΩRest, ENNReal.ofReal C_bound ∂μRest := lintegral_mono_ae hinner_ae
    _ = ENNReal.ofReal C_bound := by simp

/-- Real-valued probability corollary of Proposition 3.3 (`\label{eq:probabilityEstimate}`,
`theory.tex:43–54`). -/
theorem prop_gd_prob_toReal {Φ : ANN} {ell : ℝ → ℝ → ℝ} {M : ℕ}
    {X : Fin M → Fin Φ.inDim → ℝ} {Y : Fin M → ℝ} {lam : ℝ}
    {eps : Fin Φ.length → ℝ} {Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim))}
    {γ : LineSegment Φ.inDim}
    (hL : 2 ≤ Φ.length) (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1)
    (hlam : 0 < lam) (heps : ∀ l : Fin Φ.length, 0 < eps l) (hγ : γ.set ⊆ Dom)
    (hB : ∀ᵐ ω ∂(stepMeasure Φ),
      AssumptionB Φ ell X Y lam eps Dom (stepBiasNoise ω) (stepWeightNoise ω))
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1)))
    (hu : exactBiasUpdate Φ ell X Y (j + 1) k ≠ 0)
    (ωSet : StepSampleSpace Φ → Set ℝ)
    (hω : ∀ ω, nonAffineSet (updatedPreactLine Φ ell X Y lam eps γ ω j k)
      (Set.Icc 0 γ.len) ⊆ ωSet ω)
    {q : ℕ} (hq : 1 ≤ q) :
    (stepMeasure Φ
      {ω | q ≤ (neuronNonAffineSet Φ ell X Y lam eps γ ω j k \ ωSet ω).ncard}).toReal ≤
      2 * γ.len *
        (lam * eps ⟨j.1, by omega⟩ * (q : ℝ) * |exactBiasUpdate Φ ell X Y (j + 1) k|)⁻¹ := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (prop_gd_prob hL hpos hout hlam heps hγ hB j k hu ωSet hω hq)
  have hnonneg : 0 ≤ 2 * γ.len *
      (lam * eps ⟨j.1, by omega⟩ * (q : ℝ) * |exactBiasUpdate Φ ell X Y (j + 1) k|)⁻¹ := by
    have := γ.len_pos.le; have := (heps ⟨j.1, by omega⟩).le; positivity
  rwa [ENNReal.toReal_ofReal hnonneg] at h1

private lemma integral_finset_sum_integrable {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧ ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    obtain ⟨hint_s, hsum_s⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha_int := hf a (Finset.mem_insert_self a s)
    exact ⟨ha_int.add hint_s, (integral_add ha_int hint_s).trans (congrArg _ hsum_s)⟩

private lemma integral_nat_eq_sum_measure_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ) (M : ℕ)
    (hX_le : ∀ ω, X ω ≤ M) (hmeas : AEStronglyMeasurable (fun ω ↦ (X ω : ℝ)) μ) :
    ∫ ω, (X ω : ℝ) ∂μ = ∑ q ∈ Finset.Icc 1 M, (μ {ω | q ≤ X ω}).toReal := by
  let g : Ω → ℝ := hmeas.aemeasurable.mk (fun ω ↦ (X ω : ℝ))
  have hfg : (fun ω ↦ (X ω : ℝ)) =ᵐ[μ] g := hmeas.aemeasurable.ae_eq_mk
  let B : ℕ → Set Ω := fun q ↦ {ω | (q : ℝ) ≤ g ω}
  have hBq : ∀ q, MeasurableSet (B q) := fun q ↦ hmeas.aemeasurable.measurable_mk measurableSet_Ici
  have hAe : ∀ q, {ω | q ≤ X ω} =ᵐ[μ] B q := fun q ↦ by
    filter_upwards [hfg] with ω hω
    change q ≤ X ω ↔ (q : ℝ) ≤ g ω; rw [← hω, Nat.cast_le]
  have hcongr : ∀ q, {ω' | q ≤ X ω'}.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] (B q).indicator 1 :=
    fun q ↦ by
      filter_upwards [hAe q] with ω hω
      by_cases h1 : q ≤ X ω
      · have h2 : ω ∈ B q := hω.mp h1; simp [h1, h2]
      · have h2 : ω ∉ B q := fun h ↦ h1 (hω.mpr h); simp [h1, h2]
  have hpt : ∀ ω, (X ω : ℝ) =
      ∑ q ∈ Finset.Icc 1 M, {ω' | q ≤ X ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    simp only [Set.indicator, Set.mem_ofPred_eq, Finset.sum_boole]
    have hfilt : (Finset.Icc 1 M).filter (fun q ↦ q ≤ X ω) = Finset.Icc 1 (X ω) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Icc]; have := hX_le ω; omega
    rw [hfilt, Nat.card_Icc]; simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    (integral_finset_sum_integrable μ (Finset.Icc 1 M) _ fun q _ ↦
      ((integrable_const (1 : ℝ)).indicator (hBq q)).congr (hcongr q).symm).2]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_congr_ae (hcongr q), integral_indicator_one (hBq q), Measure.real_def,
    measure_congr (hAe q)]

private lemma harmonic_sum_le_one_add_log :
    ∀ {M : ℕ}, 1 ≤ M → ∑ q ∈ Finset.Icc 1 M, (q : ℝ)⁻¹ ≤ 1 + Real.log M
  | 0, hM => by omega
  | 1, _ => by simp
  | M + 2, _ => by
    have ih := harmonic_sum_le_one_add_log (M := M + 1) (by omega)
    have hIcc : Finset.Icc 1 (M + 2) = insert (M + 2) (Finset.Icc 1 (M + 1)) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hM1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    have hM2 : (0 : ℝ) < (M + 2 : ℕ) := by positivity
    have hexp : ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) ≤
        Real.exp (-(((M + 2 : ℕ) : ℝ)⁻¹)) := by
      have h1 := Real.add_one_le_exp (-(((M + 2 : ℕ) : ℝ)⁻¹))
      rwa [show -(((M + 2 : ℕ) : ℝ)⁻¹) + 1 = ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) by
        push_cast; field_simp; ring] at h1
    have hlog := Real.log_le_log (by positivity) hexp
    rw [Real.log_exp, Real.log_div hM1.ne' hM2.ne'] at hlog
    push_cast at ih hlog ⊢; linarith

private lemma one_add_log_pow_le_log_pow_succ {N : ℕ} (hN : 3 ≤ N) (m : ℕ) :
    1 + Real.log ((N : ℝ) ^ m) ≤ Real.log ((N : ℝ) ^ (m + 1)) := by
  have hexp16 : Real.exp (1 / 6 : ℝ) < 6 / 5 := by
    have h1 : (5 / 6 : ℝ) < (Real.exp (1 / 6 : ℝ))⁻¹ := by
      have h0 := Real.add_one_lt_exp (by norm_num : (-(1 / 6 : ℝ)) ≠ 0)
      rw [Real.exp_neg] at h0; linarith
    have h2 := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 5 / 6) h1
    rw [one_div, inv_inv] at h2; norm_num at h2; exact h2
  have hexp1 : Real.exp 1 < 3 := by
    have hpow := pow_lt_pow_left₀ hexp16 (Real.exp_pos _).le (by norm_num : 6 ≠ 0)
    have heq : (Real.exp (1 / 6 : ℝ)) ^ 6 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (6 / 5 : ℝ) ^ 6 < 3 by norm_num]
  have h1_le_log : 1 ≤ Real.log (N : ℝ) := by
    simpa [Real.log_exp] using
      (Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp1 (by exact_mod_cast hN))).le
  rw [Real.log_pow, Real.log_pow]; push_cast; linarith

/-- Proposition 3.3, expectation bound (`\label{prop:gd}`,
`theory.tex:56–65`). -/
theorem prop_gd_expectation {Φ : ANN} {ell : ℝ → ℝ → ℝ} {M : ℕ}
    {X : Fin M → Fin Φ.inDim → ℝ} {Y : Fin M → ℝ} {lam : ℝ}
    {eps : Fin Φ.length → ℝ} {Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim))}
    {γ : LineSegment Φ.inDim}
    (hL : 2 ≤ Φ.length) (hpos : Φ.HasPosDims) (_hout : Φ.outDim = 1)
    (hlam : 0 < lam) (heps : ∀ l : Fin Φ.length, 0 < eps l) (hγ : γ.set ⊆ Dom)
    (hB : ∀ᵐ ω ∂(stepMeasure Φ),
      AssumptionB Φ ell X Y lam eps Dom (stepBiasNoise ω) (stepWeightNoise ω))
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1)))
    (hu : exactBiasUpdate Φ ell X Y (j + 1) k ≠ 0)
    (ωSet : StepSampleSpace Φ → Set ℝ)
    (hω : ∀ ω, nonAffineSet (updatedPreactLine Φ ell X Y lam eps γ ω j k)
      (Set.Icc 0 γ.len) ⊆ ωSet ω)
    (hmeas : AEStronglyMeasurable (fun ω ↦
      ((neuronNonAffineSet Φ ell X Y lam eps γ ω j k \ ωSet ω).ncard : ℝ))
      (stepMeasure Φ)) :
    ∫ ω, ((neuronNonAffineSet Φ ell X Y lam eps γ ω j k \ ωSet ω).ncard : ℝ)
      ∂(stepMeasure Φ) ≤
      (2 * γ.len / (lam * eps ⟨j.1, by omega⟩)) *
        |exactBiasUpdate Φ ell X Y (j + 1) k|⁻¹ *
        Real.log ((Φ.dims.sum : ℝ) ^ (j.1 + 2)) := by
  let N := Φ.dims.sum; let K := N ^ (j.1 + 1)
  have hN3 : 3 ≤ N := ANN.three_le_sum_dims Φ hL hpos
  have hK1 : 1 ≤ K := Nat.one_le_pow (j.1 + 1) N (by omega)
  let Z : StepSampleSpace Φ → ℕ :=
    fun ω ↦ (neuronNonAffineSet Φ ell X Y lam eps γ ω j k \ ωSet ω).ncard
  have hZ_le : ∀ ω, Z ω ≤ K := fun ω ↦ by
    set Ψ := gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)
    let Γ := lineCoordAffine Ψ
      (inDim_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω) (stepWeightNoise ω)) γ
    have hj1 : 1 ≤ j.1 + 1 := by omega
    have hj2 : j.1 + 1 ≤ Ψ.length := by rw [length_gdUpdateStep]; omega
    have hpref := ANN.ncard_nonAffineSet_relu_prefix_le_sum_dims_pow Ψ
      ((hasPosDims_gdUpdateStep _ _ _ _ _ _ _ _).mpr hpos) Γ 0 γ.len hj1 hj2
    rw [dims_gdUpdateStep] at hpref
    let F : Fin (Ψ.dimAt (j.1 + 1)) → ℝ → ℝ := fun r s ↦
      (Ψ.prefix (j.1 + 1)).realizeAt relu
        (ANN.inDim_prefix Ψ (j.1 + 1)) (ANN.outDim_prefix Ψ hj1 hj2) (Γ s) r
    have hbi := nonAffineSet_pi_eq_biUnion (fun r s ↦ relu (F r s)) (Set.Icc 0 γ.len)
    have hsub : neuronNonAffineSet Φ ell X Y lam eps γ ω j k ⊆
        nonAffineSet (fun s r ↦ relu (F r s)) (Set.Icc 0 γ.len) := by
      rw [hbi]
      exact Set.subset_iUnion (fun r ↦ nonAffineSet (fun s ↦ relu (F r s)) (Set.Icc 0 γ.len))
        (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps (stepBiasNoise ω)
          (stepWeightNoise ω) (j + 1)).symm)
    have hfin_pref : (nonAffineSet (fun s r ↦ relu (F r s)) (Set.Icc 0 γ.len)).Finite := by
      rw [hbi]; refine Set.finite_iUnion fun r ↦ ?_
      have hcont_r : ContinuousOn (F r) (Set.Icc 0 γ.len) :=
        (continuous_apply r).continuousOn.comp
          ((ANN.continuous_realizeAt (Ψ.prefix (j.1 + 1)) continuous_relu _
            (ANN.outDim_prefix Ψ hj1 hj2)).continuousOn.comp
            (continuous_lineCoordAffine Ψ _ γ).continuousOn (Set.mapsTo_univ _ _))
          (Set.mapsTo_univ _ _)
      have hfin_r : (nonAffineSet (F r) (Set.Icc 0 γ.len)).Finite := by
        refine (ANN.finite_nonAffineSet_prefix_realize Ψ Γ 0 γ.len hj1 hj2).subset fun s hs ↦ ?_
        rw [nonAffineSet_pi_eq_biUnion F (Set.Icc 0 γ.len)]
        exact Set.mem_iUnion.mpr ⟨r, hs⟩
      have hdiff := (ncard_nonAffineSet_relu_comp_diff_le (θ := 0) hcont_r hfin_r Set.Subset.rfl).1
      simpa only [add_zero] using (hdiff.union hfin_r).subset (Set.subset_sdiff_union _ _)
    exact (Set.ncard_le_ncard Set.sdiff_subset (finite_neuronNonAffineSet ω j k)).trans
      ((Set.ncard_le_ncard hsub hfin_pref).trans hpref)
  let C₀ : ℝ := (2 * γ.len / (lam * eps ⟨j.1, by omega⟩)) *
    |exactBiasUpdate Φ ell X Y (j + 1) k|⁻¹
  have hC₀_nonneg : 0 ≤ C₀ := by
    have := γ.len_pos.le; have := (heps ⟨j.1, by omega⟩).le; positivity
  have hterm : ∀ q ∈ Finset.Icc 1 K,
      (stepMeasure Φ {ω | q ≤ Z ω}).toReal ≤ C₀ * (q : ℝ)⁻¹ := fun q hq ↦ by
    have hp := prop_gd_prob_toReal hL hpos _hout hlam heps hγ hB j k hu ωSet hω
      (Finset.mem_Icc.mp hq).1
    rwa [show 2 * γ.len *
        (lam * eps ⟨j.1, by omega⟩ * (q : ℝ) * |exactBiasUpdate Φ ell X Y (j + 1) k|)⁻¹ =
        C₀ * (q : ℝ)⁻¹ by dsimp [C₀]; ring] at hp
  calc ∫ ω, (Z ω : ℝ) ∂(stepMeasure Φ)
      = ∑ q ∈ Finset.Icc 1 K, (stepMeasure Φ {ω | q ≤ Z ω}).toReal :=
          integral_nat_eq_sum_measure_ge (stepMeasure Φ) Z K hZ_le hmeas
    _ ≤ ∑ q ∈ Finset.Icc 1 K, C₀ * (q : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = C₀ * ∑ q ∈ Finset.Icc 1 K, (q : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ C₀ * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hK1) hC₀_nonneg
    _ = C₀ * (1 + Real.log ((N : ℝ) ^ (j.1 + 1))) := by push_cast [K]; rfl
    _ ≤ C₀ * Real.log ((N : ℝ) ^ ((j.1 + 1) + 1)) :=
          mul_le_mul_of_nonneg_left (one_add_log_pow_le_log_pow_succ hN3 (j.1 + 1)) hC₀_nonneg
    _ = (2 * γ.len / (lam * eps ⟨j.1, by omega⟩)) *
          |exactBiasUpdate Φ ell X Y (j + 1) k|⁻¹ *
          Real.log ((Φ.dims.sum : ℝ) ^ (j.1 + 2)) := by
        rw [show (j.1 + 1) + 1 = j.1 + 2 by omega]

/-- Specialization of `prop_gd_prob` to `ωSet ω = prevLayerNonAffineSet ... ω j`. -/
theorem prop_gd_prob_prevLayer {Φ : ANN} {ell : ℝ → ℝ → ℝ} {M : ℕ}
    {X : Fin M → Fin Φ.inDim → ℝ} {Y : Fin M → ℝ} {lam : ℝ}
    {eps : Fin Φ.length → ℝ} {Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim))}
    {γ : LineSegment Φ.inDim}
    (hL : 2 ≤ Φ.length) (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1)
    (hlam : 0 < lam) (heps : ∀ l : Fin Φ.length, 0 < eps l) (hγ : γ.set ⊆ Dom)
    (hB : ∀ᵐ ω ∂(stepMeasure Φ),
      AssumptionB Φ ell X Y lam eps Dom (stepBiasNoise ω) (stepWeightNoise ω))
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1)))
    (hu : exactBiasUpdate Φ ell X Y (j + 1) k ≠ 0)
    {q : ℕ} (hq : 1 ≤ q) :
    stepMeasure Φ
      {ω | q ≤ (neuronNonAffineSet Φ ell X Y lam eps γ ω j k \
        prevLayerNonAffineSet Φ ell X Y lam eps γ ω j).ncard} ≤
      ENNReal.ofReal (2 * γ.len *
        (lam * eps ⟨j.1, by omega⟩ * (q : ℝ) * |exactBiasUpdate Φ ell X Y (j + 1) k|)⁻¹) :=
  prop_gd_prob hL hpos hout hlam heps hγ hB j k hu
    (fun ω ↦ prevLayerNonAffineSet Φ ell X Y lam eps γ ω j)
    (fun ω ↦ nonAffineSet_updatedPreactLine_subset_prevLayer Φ ell X Y lam eps γ ω j k) hq

/-- Specialization of `prop_gd_expectation` to `ωSet ω = prevLayerNonAffineSet ... ω j`. -/
theorem prop_gd_expectation_prevLayer {Φ : ANN} {ell : ℝ → ℝ → ℝ} {M : ℕ}
    {X : Fin M → Fin Φ.inDim → ℝ} {Y : Fin M → ℝ} {lam : ℝ}
    {eps : Fin Φ.length → ℝ} {Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim))}
    {γ : LineSegment Φ.inDim}
    (hL : 2 ≤ Φ.length) (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1)
    (hlam : 0 < lam) (heps : ∀ l : Fin Φ.length, 0 < eps l) (hγ : γ.set ⊆ Dom)
    (hB : ∀ᵐ ω ∂(stepMeasure Φ),
      AssumptionB Φ ell X Y lam eps Dom (stepBiasNoise ω) (stepWeightNoise ω))
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1)))
    (hu : exactBiasUpdate Φ ell X Y (j + 1) k ≠ 0) :
    ∫ ω, ((neuronNonAffineSet Φ ell X Y lam eps γ ω j k \
        prevLayerNonAffineSet Φ ell X Y lam eps γ ω j).ncard : ℝ)
      ∂(stepMeasure Φ) ≤
      (2 * γ.len / (lam * eps ⟨j.1, by omega⟩)) *
        |exactBiasUpdate Φ ell X Y (j + 1) k|⁻¹ *
        Real.log ((Φ.dims.sum : ℝ) ^ (j.1 + 2)) :=
  prop_gd_expectation hL hpos hout hlam heps hγ hB j k hu
    (fun ω ↦ prevLayerNonAffineSet Φ ell X Y lam eps γ ω j)
    (fun ω ↦ nonAffineSet_updatedPreactLine_subset_prevLayer Φ ell X Y lam eps γ ω j k)
    (measurable_ncard_neuronNonAffineSet_diff_prevLayer
      Φ ell X Y lam eps γ j k).aestronglyMeasurable

end PropositionGD

end Papers.arxiv_2210_00805
