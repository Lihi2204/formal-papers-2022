module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang,
   "Approximation Theory of Wavelet Frame Based Image Restoration", arXiv:2208.10416,
   https://arxiv.org/abs/2208.10416, DOI: https://doi.org/10.1016/j.acha.2024.101712. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10416.Defs
public import Papers.arxiv_2208_10416.WaveletTransform
public import Papers.arxiv_2208_10416.ProbabilityBounds
public import Papers.arxiv_2208_10416.SensingOperators
public import Papers.arxiv_2208_10416.BSplineFrame
public import Papers.arxiv_2208_10416.TVQuantizationAndCovering
public import Papers.arxiv_2208_10416.BSplineApproximation
public import Papers.arxiv_2208_10416.DiscreteRestoration
public import Papers.arxiv_2208_10416.AsymptoticApproximation

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Strong $L_2([0, 1)^2)$ Convergence of the Cardinal B-Spline Quasi-Interpolant

Strong $L_2([0, 1)^2)$ approximate-identity convergence $\|f_M - f\|_{L_2([0, 1)^2)}^2 \to 0$
of the periodized cardinal B-spline quasi-interpolant $f_M = \sum_{\mathbf{k}} \langle f,
\phi_{M,\mathbf{k}}^{\mathrm{per}} \rangle \phi_{M,\mathbf{k}}^{\mathrm{per}}$ for all
$f \in L_2([0, 1)^2)$, proved via periodic mollification and density of continuous compactly
supported functions for Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang, *Approximation Theory of
Wavelet Frame Based Image Restoration* (`arXiv:2208.10416`), under standard Lean axioms.

## Main declarations

* `tendsto_interpFunction_sampledImage_L2`: strong $L_2([0, 1)^2)$ convergence
  $\|f_M - f\|_{L_2([0, 1)^2)}^2 \to 0$ as $M \to \infty$ for all $f \in L_2([0, 1)^2)$.
-/

public section

open Finset MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2208_10416

/-! ### 1. Approximate Identity Convergence in $L_2([0, 1)^2)$ -/

private lemma measurableSet_unitSquare : MeasurableSet unitSquare := by
  rw [unitSquare_def]; exact measurableSet_Ico.prod measurableSet_Ico

private lemma volume_real_unitSquare_eq_one : volume.real unitSquare = 1 := by
  rw [Measure.real_def, unitSquare_def,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.toReal_one]

private lemma integrable_mul_of_memLp {f g : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict unitSquare))
    (hg : MemLp g 2 (volume.restrict unitSquare)) :
    Integrable (fun x ↦ f x * g x) (volume.restrict unitSquare) :=
  by simpa only [Pi.mul_def] using hf.integrable_mul hg

private lemma unitSquareL2NormSq_three_add_le {f g h : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict unitSquare))
    (hg : MemLp g 2 (volume.restrict unitSquare))
    (hh : MemLp h 2 (volume.restrict unitSquare)) :
    unitSquareL2NormSq (fun x ↦ f x + g x + h x) ≤
      3 * unitSquareL2NormSq f + 3 * unitSquareL2NormSq g + 3 * unitSquareL2NormSq h := by
  have h1 : Integrable (fun x ↦ (f x + g x + h x) ^ 2) (volume.restrict unitSquare) :=
    ((hf.add hg).add hh).integrable_sq
  have h2 : Integrable (fun x ↦ 3 * f x ^ 2 + 3 * g x ^ 2 + 3 * h x ^ 2)
      (volume.restrict unitSquare) :=
    ((hf.integrable_sq.const_mul 3).add (hg.integrable_sq.const_mul 3)).add
      (hh.integrable_sq.const_mul 3)
  have hmono := integral_mono h1 h2 fun x ↦ by
    nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x - h x), sq_nonneg (g x - h x)]
  have h2eq : (∫ x in unitSquare, 3 * f x ^ 2 + 3 * g x ^ 2 + 3 * h x ^ 2) =
      3 * unitSquareL2NormSq f + 3 * unitSquareL2NormSq g + 3 * unitSquareL2NormSq h := by
    have ha1 : (∫ x in unitSquare, (3 * f x ^ 2 + 3 * g x ^ 2) + 3 * h x ^ 2) =
        (∫ x in unitSquare, 3 * f x ^ 2 + 3 * g x ^ 2) + ∫ x in unitSquare, 3 * h x ^ 2 :=
      integral_add (f := fun x ↦ 3 * f x ^ 2 + 3 * g x ^ 2) (g := fun x ↦ 3 * h x ^ 2)
        ((hf.integrable_sq.const_mul 3).add (hg.integrable_sq.const_mul 3))
        (hh.integrable_sq.const_mul 3)
    have ha2 : (∫ x in unitSquare, 3 * f x ^ 2 + 3 * g x ^ 2) =
        (∫ x in unitSquare, 3 * f x ^ 2) + ∫ x in unitSquare, 3 * g x ^ 2 :=
      integral_add (f := fun x ↦ 3 * f x ^ 2) (g := fun x ↦ 3 * g x ^ 2)
        (hf.integrable_sq.const_mul 3) (hg.integrable_sq.const_mul 3)
    rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul,
      ← unitSquareL2NormSq_def, ← unitSquareL2NormSq_def, ← unitSquareL2NormSq_def]
  rw [unitSquareL2NormSq_def]
  exact hmono.trans_eq h2eq

private lemma memLp_interpFunction {n J : ℕ} (hn : 1 ≤ n) (u : Grid (2 ^ J) → ℝ) :
    MemLp (interpFunction n J u) 2 (volume.restrict unitSquare) := by
  let _ := isFiniteMeasure_restrict_unitSquare
  rw [show interpFunction n J u = fun x ↦ ∑ k : Grid (2 ^ J),
      u k * periodizeUnit (fun y ↦ cardinalBSpline2D n
        ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x from
    funext (interpFunction_def n J u)]
  have hmeas : Measurable fun x ↦ ∑ k : Grid (2 ^ J),
      u k * periodizeUnit (fun y ↦ cardinalBSpline2D n
        ((2 : ℝ) ^ J * y.1 - (k.1.val : ℝ), (2 : ℝ) ^ J * y.2 - (k.2.val : ℝ))) x :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (measurable_periodizeUnit_cardinalBSpline2D hn k)
  refine MemLp.of_bound hmeas.aestronglyMeasurable
    (∑ k : Grid (2 ^ J), |u k|) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (periodizeUnit_cardinalBSpline2D_nonneg hn k x)]
  exact mul_le_of_le_one_right (abs_nonneg _) (periodizeUnit_cardinalBSpline2D_le_one hn k x)

private lemma unitSquareL2NormSq_interp_sampledImage_diff_le {n M : ℕ} (hn : 1 ≤ n)
    {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict unitSquare))
    (hg : MemLp g 2 (volume.restrict unitSquare)) :
    unitSquareL2NormSq (fun x ↦
        interpFunction n M (sampledImage n M f) x - interpFunction n M (sampledImage n M g) x) ≤
      unitSquareL2NormSq (fun x ↦ f x - g x) := by
  let _ := isFiniteMeasure_restrict_unitSquare
  let d : Grid (2 ^ M) → ℝ := fun k ↦ sampledImage n M (fun x ↦ f x - g x) k
  have hdiff_eq : (fun x ↦
      interpFunction n M (sampledImage n M f) x - interpFunction n M (sampledImage n M g) x) =
      fun x ↦ interpFunction n M d x := by
    ext x
    simp only [interpFunction_def, ← Finset.sum_sub_distrib, ← sub_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    dsimp [d]
    simp only [sampledImage_def, ← mul_sub, unitSquareL2Inner_def]
    congr 1
    have hf_int := integrable_mul_periodizeUnit_cardinalBSpline2D hn (hf.integrable one_le_two) k
    have hg_int := integrable_mul_periodizeUnit_cardinalBSpline2D hn (hg.integrable one_le_two) k
    have h1 : Integrable (fun y ↦ f y * scalingPer n M k y) (volume.restrict unitSquare) := by
      have hconst := hf_int.const_mul ((2 : ℝ) ^ M)
      refine hconst.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp; rw [scalingPer_eq_pow_mul_periodizeUnit hn k y]; ring
    have h2 : Integrable (fun y ↦ g y * scalingPer n M k y) (volume.restrict unitSquare) := by
      have hconst := hg_int.const_mul ((2 : ℝ) ^ M)
      refine hconst.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp; rw [scalingPer_eq_pow_mul_periodizeUnit hn k y]; ring
    rw [show (fun y ↦ (f y - g y) * scalingPer n M k y) =
        fun y ↦ f y * scalingPer n M k y - g y * scalingPer n M k y from by ext y; ring,
      integral_sub h1 h2]
  rw [hdiff_eq]
  have hadj := adjoint_bessel_sharp (n := n) (J := M) hn d
  have hbes := bessel_sharp (n := n) (J := M) hn (hf.sub hg)
  have hd_eq : gridL2NormSq d =
      (2 : ℝ) ^ (4 * M) * ∑ k : Grid (2 ^ M), unitSquareL2Inner (fun y ↦ f y - g y)
        (fun y ↦ periodizeUnit (fun z ↦ cardinalBSpline2D n
          ((2 : ℝ) ^ M * z.1 - (k.1.val : ℝ), (2 : ℝ) ^ M * z.2 - (k.2.val : ℝ))) y) ^ 2 := by
    rw [gridL2NormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [d]
    rw [sampledImage_def, unitSquareL2Inner_def, unitSquareL2Inner_def]
    simp_rw [scalingPer_eq_pow_mul_periodizeUnit hn k, ← mul_assoc,
      mul_comm ((f _ - g _)) ((2 : ℝ) ^ M), mul_assoc, integral_const_mul]
    rw [show (2 : ℝ) ^ (4 * M) = ((2 : ℝ) ^ M) ^ 4 by rw [← pow_mul]; ring_nf]
    ring
  calc unitSquareL2NormSq (interpFunction n M d)
      ≤ (1 / (2 : ℝ) ^ (2 * M)) * gridL2NormSq d := by
        simpa only [show (fun x ↦ interpFunction n M d x) = _ from
          funext (interpFunction_def n M d)] using hadj
    _ = (2 : ℝ) ^ (2 * M) * ∑ k : Grid (2 ^ M), unitSquareL2Inner (fun y ↦ f y - g y)
          (fun y ↦ periodizeUnit (fun z ↦ cardinalBSpline2D n
            ((2 : ℝ) ^ M * z.1 - (k.1.val : ℝ), (2 : ℝ) ^ M * z.2 - (k.2.val : ℝ))) y) ^ 2 := by
        rw [hd_eq, ← mul_assoc]
        have hpow_mul : (1 / (2 : ℝ) ^ (2 * M)) * (2 : ℝ) ^ (4 * M) = (2 : ℝ) ^ (2 * M) := by
          rw [show 4 * M = 2 * M + 2 * M by ring, pow_add]
          field_simp [pow_ne_zero (2 * M) (two_ne_zero : (2 : ℝ) ≠ 0)]
        rw [hpow_mul]
    _ ≤ (2 : ℝ) ^ (2 * M) * ((1 / (2 : ℝ) ^ (2 * M)) * unitSquareL2NormSq (fun x ↦ f x - g x)) :=
        mul_le_mul_of_nonneg_left hbes (by positivity)
    _ = unitSquareL2NormSq (fun x ↦ f x - g x) := by
        field_simp [pow_ne_zero (2 * M) (two_ne_zero : (2 : ℝ) ≠ 0)]

private lemma memLp_sub_normSq_le_of_eLpNorm_le {f g : ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : MemLp f 2 (volume.restrict unitSquare))
    (hg : MemLp g 2 (volume.restrict unitSquare))
    (hle : eLpNorm (fun x ↦ f x - g x) 2 (volume.restrict unitSquare) ≤ ENNReal.ofReal δ) :
    unitSquareL2NormSq (fun x ↦ f x - g x) ≤ δ ^ 2 := by
  have hmem : MemLp (fun x ↦ f x - g x) 2 (volume.restrict unitSquare) := hf.sub hg
  have he : eLpNorm (fun x ↦ f x - g x) 2 (volume.restrict unitSquare) =
      ENNReal.ofReal ((∫ x in unitSquare, ‖f x - g x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
    have h := hmem.eLpNorm_eq_integral_rpow_norm (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.coe_ne_top
    have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [hto, ← one_div] at h
    exact h
  rw [he] at hle
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hδ] at h1
  have hrpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2)
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at hrpow
  simp_rw [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] at hrpow
  rwa [unitSquareL2NormSq_def]

private lemma exists_smooth_compact_approx_unitSquare {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict unitSquare)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (g : ℝ × ℝ → ℝ), 1 ≤ m ∧ Continuous g ∧
      Function.support g ⊆
        Set.Ioo (1 / ((m : ℝ) + 3)) (1 - 1 / ((m : ℝ) + 3)) ×ˢ
          Set.Ioo (1 / ((m : ℝ) + 3)) (1 - 1 / ((m : ℝ) + 3)) ∧
      unitSquareL2NormSq (fun x ↦ f x - g x) ≤ δ ^ 2 := by
  let μ : Measure (ℝ × ℝ) := volume.restrict unitSquare
  let _ := isFiniteMeasure_restrict_unitSquare
  let U : ℕ → Set (ℝ × ℝ) := fun k ↦
    Set.Ioo (1 / ((k : ℝ) + 3)) (1 - 1 / ((k : ℝ) + 3)) ×ˢ
      Set.Ioo (1 / ((k : ℝ) + 3)) (1 - 1 / ((k : ℝ) + 3))
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦ isOpen_Ioo.prod isOpen_Ioo
  have hU_mono : Monotone U := fun k₁ k₂ hk x hx ↦ by
    have hinv : 1 / ((k₂ : ℝ) + 3) ≤ 1 / ((k₁ : ℝ) + 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith [Nat.cast_le (α := ℝ).mpr hk]
    exact ⟨⟨lt_of_le_of_lt hinv hx.1.1, lt_of_lt_of_le hx.1.2 (by linarith)⟩,
      ⟨lt_of_le_of_lt hinv hx.2.1, lt_of_lt_of_le hx.2.2 (by linarith)⟩⟩
  have hU_iUnion : (⋃ k : ℕ, U k) = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    ext ⟨x₁, x₂⟩
    simp only [Set.mem_iUnion, U, Set.mem_prod, Set.mem_Ioo]
    constructor
    · rintro ⟨k, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
      exact ⟨⟨lt_trans hk h1a, by linarith⟩, ⟨lt_trans hk h2a, by linarith⟩⟩
    · rintro ⟨⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩⟩
      set m : ℝ := min (min x₁ (1 - x₁)) (min x₂ (1 - x₂))
      have hm_pos : 0 < m := lt_min (lt_min hx1a (by linarith)) (lt_min hx2a (by linarith))
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hm_pos
      refine ⟨k, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have h1 : 1 / ((k : ℝ) + 3) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hk (min_le_of_left_le (min_le_left _ _)))
      · have h1 : 1 / ((k : ℝ) + 3) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hlt := lt_of_le_of_lt h1 (lt_of_lt_of_le hk (min_le_of_left_le (min_le_right _ _)))
        linarith
      · have h1 : 1 / ((k : ℝ) + 3) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hk (min_le_of_right_le (min_le_left _ _)))
      · have h1 : 1 / ((k : ℝ) + 3) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hlt := lt_of_le_of_lt h1 (lt_of_lt_of_le hk (min_le_of_right_le (min_le_right _ _)))
        linarith
  let P : (ℝ × ℝ → ℝ) → Prop := fun g ↦
    ∃ k : ℕ, 1 ≤ k ∧ Continuous g ∧ Function.support g ⊆ U k ∧ MemLp g 2 μ
  have hP_add : ∀ g₁ g₂, P g₁ → P g₂ → P (g₁ + g₂) := by
    rintro g₁ g₂ ⟨k₁, hk₁, hc₁, hs₁, hm₁⟩ ⟨k₂, hk₂, hc₂, hs₂, hm₂⟩
    refine ⟨max k₁ k₂, le_max_of_le_left hk₁, hc₁.add hc₂,
      (Function.support_add g₁ g₂).trans
        (Set.union_subset (hs₁.trans (hU_mono (le_max_left _ _)))
          (hs₂.trans (hU_mono (le_max_right _ _)))),
      hm₁.add hm₂⟩
  have hP_ind : ∀ (c : ℝ) ⦃t : Set (ℝ × ℝ)⦄, MeasurableSet t → μ t < ∞ →
      ∀ {ε : ℝ≥0∞}, ε ≠ 0 → ∃ g : ℝ × ℝ → ℝ,
        eLpNorm (g - t.indicator (fun _ ↦ c)) 2 μ ≤ ε ∧ P g := by
    intro c t ht htμ ε hε
    rcases exists_Lp_half ℝ μ 2 hε with ⟨ε₀, hε₀_pos, hε₀⟩
    obtain ⟨η, hη_pos, hη⟩ := exists_eLpNorm_indicator_le (p := (2 : ℝ≥0∞)) (μ := μ)
      ENNReal.coe_ne_top c hε₀_pos.ne'
    have hη' : (0 : ℝ≥0∞) < (η : ℝ≥0∞) := ENNReal.coe_pos.mpr hη_pos
    let t' : Set (ℝ × ℝ) := t ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    have ht'_meas : MeasurableSet t' := ht.inter (measurableSet_Ioo.prod measurableSet_Ioo)
    have ht'_μ : μ t' < ∞ := (measure_mono Set.inter_subset_left).trans_lt htμ
    have ht_diff_null : μ (t \ t') = 0 := by
      have hbd : μ (unitSquare \ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) = 0 := by
        have hsub : unitSquare \ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ⊆
            (({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ)) := by
          intro x ⟨hx1, hx2⟩
          rw [unitSquare_def, Set.mem_prod, Set.mem_Ico, Set.mem_Ico] at hx1
          rw [Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo, not_and_or, not_and_or, not_and_or] at hx2
          rcases hx2 with (h | h) | (h | h)
          · exact Or.inl ⟨le_antisymm (not_lt.mp h) hx1.1.1, trivial⟩
          · exact absurd hx1.1.2 h
          · exact Or.inr ⟨trivial, le_antisymm (not_lt.mp h) hx1.2.1⟩
          · exact absurd hx1.2.2 h
        have hzero : volume ((({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ) ∪
            (Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ))) = 0 := by
          rw [measure_union_null_iff]
          constructor
          · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
              Measure.prod_prod, Real.volume_singleton, zero_mul]
          · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
              Measure.prod_prod, Real.volume_singleton, mul_zero]
        have hres0 :
            μ (({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ ∪ Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ)) = 0 := by
          refine le_antisymm ?_ (by positivity)
          calc μ (({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ ∪ Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ))
              ≤ volume (({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ ∪ Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ)) :=
                  Measure.restrict_apply_le _ _
            _ = 0 := hzero
        exact measure_mono_null hsub hres0
      have hm_sub : μ (t \ t') ≤ μ (unitSquare \ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) := by
        dsimp [μ]
        rw [Measure.restrict_apply (ht.diff ht'_meas),
          Measure.restrict_apply (measurableSet_unitSquare.diff
            (measurableSet_Ioo.prod measurableSet_Ioo))]
        exact measure_mono fun x ⟨⟨hxt, hxnt⟩, hxsq⟩ ↦ ⟨⟨hxsq, fun hmem ↦ hxnt ⟨hxt, hmem⟩⟩, hxsq⟩
      exact le_antisymm (hm_sub.trans_eq hbd) (by positivity)
    have ht_ind_eq : eLpNorm ((t'.indicator fun _ ↦ c) - t.indicator fun _ ↦ c) 2 μ = 0 := by
      have hae : (t'.indicator (fun _ ↦ c) - t.indicator (fun _ ↦ c)) =ᵐ[μ] (0 : ℝ × ℝ → ℝ) := by
        have hnotmem : ∀ᵐ x ∂μ, x ∉ t \ t' := by
          rw [ae_iff]
          convert ht_diff_null using 2
          ext x; simp
        filter_upwards [hnotmem] with x hx
        by_cases hxt : x ∈ t
        · have hxt' : x ∈ t' := by
            by_contra hnt'
            exact hx ⟨hxt, hnt'⟩
          simp [hxt, hxt']
        · have hxnt' : x ∉ t' := fun hm ↦ hxt hm.1
          simp [hxt, hxnt']
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    obtain ⟨s, hst', hs_cmp, hs_cl, hs_lt⟩ :=
      ht'_meas.exists_isCompact_isClosed_sdiff_lt ht'_μ.ne hη'.ne'
    have hs_sub_iUnion : s ⊆ ⋃ k : ℕ, U k := by
      rw [hU_iUnion]
      exact hst'.trans Set.inter_subset_right
    obtain ⟨F_idx, hF_cov⟩ := hs_cmp.elim_finite_subcover U hU_open hs_sub_iUnion
    let k₀ : ℕ := max 1 (F_idx.sup id)
    have hk₀ : 1 ≤ k₀ := le_max_left 1 _
    have hs_sub_Uk : s ⊆ U k₀ := fun x hx ↦ by
      obtain ⟨k, hkF, hxk⟩ := Set.mem_iUnion₂.mp (hF_cov hx)
      exact hU_mono (le_trans (Finset.le_sup (f := id) hkF) (le_max_right 1 _)) hxk
    have hs_μ : μ s ≠ ∞ := ((measure_mono hst').trans_lt ht'_μ).ne
    have hI1 : eLpNorm ((s.indicator fun _ ↦ c) - t'.indicator fun _ ↦ c) 2 μ ≤ ε₀ := by
      rw [← eLpNorm_neg, neg_sub, ← Set.indicator_sdiff hst']
      exact hη _ hs_lt.le (ht'_meas.diff hs_cl.measurableSet).nullMeasurableSet
    have hI1' : eLpNorm ((s.indicator fun _ ↦ c) - t.indicator fun _ ↦ c) 2 μ ≤ ε₀ := by
      have htri : eLpNorm ((s.indicator fun _ ↦ c) - t.indicator fun _ ↦ c) 2 μ ≤
          eLpNorm ((s.indicator fun _ ↦ c) - t'.indicator fun _ ↦ c) 2 μ +
          eLpNorm ((t'.indicator fun _ ↦ c) - t.indicator fun _ ↦ c) 2 μ := by
        have hsum : eLpNorm (((s.indicator fun _ ↦ c) - t'.indicator fun _ ↦ c) +
            ((t'.indicator fun _ ↦ c) - t.indicator fun _ ↦ c)) 2 μ ≤
            eLpNorm ((s.indicator fun _ ↦ c) - t'.indicator fun _ ↦ c) 2 μ +
            eLpNorm ((t'.indicator fun _ ↦ c) - t.indicator fun _ ↦ c) 2 μ :=
          eLpNorm_add_le one_le_two
        simpa [sub_add_sub_cancel] using hsum
      calc eLpNorm ((s.indicator fun _ ↦ c) - t.indicator fun _ ↦ c) 2 μ
          ≤ eLpNorm ((s.indicator fun _ ↦ c) - t'.indicator fun _ ↦ c) 2 μ +
              eLpNorm ((t'.indicator fun _ ↦ c) - t.indicator fun _ ↦ c) 2 μ := htri
        _ = eLpNorm ((s.indicator fun _ ↦ c) - t'.indicator fun _ ↦ c) 2 μ := by
              rw [ht_ind_eq, add_zero]
        _ ≤ ε₀ := hI1
    obtain ⟨g, hg_cont, hg_eLp, _, hg_supp, hg_mem⟩ :=
      exists_continuous_eLpNorm_sub_le_of_closed (p := (2 : ℝ≥0∞)) (μ := μ)
        ENNReal.coe_ne_top hs_cl (hU_open k₀) hs_sub_Uk hs_μ c hε₀_pos.ne'
    have hI3 : eLpNorm (g - t.indicator fun _ ↦ c) 2 μ ≤ ε := by
      convert (hε₀ _ _ hg_eLp hI1').le using 2
      ext x; simp
    exact ⟨g, hI3, k₀, hk₀, hg_cont, hg_supp, hg_mem⟩
  have hδ_pos : (ENNReal.ofReal δ) ≠ 0 := by simp [hδ]
  obtain ⟨g, hg_le, m, hm1, hg_cont, hg_supp, hg_mem⟩ :=
    hf.induction_dense (p := (2 : ℝ≥0∞)) (μ := μ) ENNReal.coe_ne_top P hP_ind hP_add hδ_pos
  have hnormSq : unitSquareL2NormSq (fun x ↦ f x - g x) ≤ δ ^ 2 :=
    memLp_sub_normSq_le_of_eLpNorm_le hδ.le hf hg_mem hg_le
  exact ⟨m, g, hm1, hg_cont, hg_supp, hnormSq⟩

private lemma wrap_shift_cases {M n : ℕ} (h2M_pos : 0 < (2 : ℝ) ^ M) (hlt : (n : ℝ) < (2 : ℝ) ^ M)
    {z : ℝ} {qz : ℤ} {kz : Fin (2 ^ M)} (hz : z ∈ Set.Ico (0 : ℝ) 1)
    (hq : |(2 : ℝ) ^ M * (z + (qz : ℝ)) - (kz.val : ℝ)| ≤ (n : ℝ)) :
    qz = 0 ∨ qz = 1 ∨ qz = -1 := by
  have h1 := abs_le.mp hq
  have hkz0 : (0 : ℝ) ≤ (kz.val : ℝ) := Nat.cast_nonneg _
  have hkzlt : (kz.val : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast kz.isLt
  have hzq_lo' : -1 < z + (qz : ℝ) := by
    have hmul : (2 : ℝ) ^ M * (-1 : ℝ) < (2 : ℝ) ^ M * (z + (qz : ℝ)) := by linarith
    exact lt_of_mul_lt_mul_left hmul h2M_pos.le
  have hzq_hi' : z + (qz : ℝ) < 2 := by
    have hmul : (2 : ℝ) ^ M * (z + (qz : ℝ)) < (2 : ℝ) ^ M * 2 := by linarith
    exact lt_of_mul_lt_mul_left hmul h2M_pos.le
  have hq_gt : (-2 : ℤ) < qz := by
    by_contra hle
    have hqle : (qz : ℝ) ≤ -2 := by exact_mod_cast (not_lt.mp hle)
    linarith [hz.2, hzq_lo']
  have hq_lt : qz < 2 := by
    by_contra hle
    have hqge : (2 : ℝ) ≤ (qz : ℝ) := by exact_mod_cast (not_lt.mp hle)
    linarith [hz.1, hzq_hi']
  omega

private lemma wrap_coord_close_or_bdry {M n m : ℕ} (h2M_pos : 0 < (2 : ℝ) ^ M)
    (hlt : (n : ℝ) < (2 : ℝ) ^ M) (h2n_div_lt : 2 * (n : ℝ) / (2 : ℝ) ^ M < 1 / ((m : ℝ) + 3))
    (hn_div_lt : (n : ℝ) / (2 : ℝ) ^ M < 1 / ((m : ℝ) + 3))
    {z w : ℝ} {qz qw : ℤ} {kz : Fin (2 ^ M)}
    (hz : z ∈ Set.Ico (0 : ℝ) 1) (hw : w ∈ Set.Ico (0 : ℝ) 1)
    (hqz : |(2 : ℝ) ^ M * (z + (qz : ℝ)) - (kz.val : ℝ)| ≤ (n : ℝ))
    (hqw : |(2 : ℝ) ^ M * (w + (qw : ℝ)) - (kz.val : ℝ)| ≤ (n : ℝ)) :
    (qz = 0 ∧ qw = 0) ∨
    ((z < 1 / ((m : ℝ) + 3) ∨ 1 - 1 / ((m : ℝ) + 3) < z) ∧
     (w < 1 / ((m : ℝ) + 3) ∨ 1 - 1 / ((m : ℝ) + 3) < w)) := by
  by_cases h0 : qz = 0 ∧ qw = 0
  · exact Or.inl h0
  · right
    have hk_edge : (kz.val : ℝ) ≤ (n : ℝ) ∨ (2 : ℝ) ^ M - (n : ℝ) ≤ (kz.val : ℝ) := by
      have h_one : ∀ {u : ℝ} {qu : ℤ}, u ∈ Set.Ico (0 : ℝ) 1 →
          |(2 : ℝ) ^ M * (u + (qu : ℝ)) - (kz.val : ℝ)| ≤ (n : ℝ) → qu ≠ 0 →
          (kz.val : ℝ) ≤ (n : ℝ) ∨ (2 : ℝ) ^ M - (n : ℝ) ≤ (kz.val : ℝ) := by
        intro u qu hu hqu hqu0
        rcases wrap_shift_cases h2M_pos hlt hu hqu with rfl | rfl | rfl
        · exact absurd rfl hqu0
        · right
          have h2 : (2 : ℝ) ^ M * (u + ((1 : ℤ) : ℝ)) - (kz.val : ℝ) ≤ (n : ℝ) :=
            (abs_le.mp hqu).2
          rw [Int.cast_one] at h2
          have hmul : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ M * (u + 1) := by
            nlinarith [hu.1, h2M_pos]
          linarith
        · left
          have h1 : -(n : ℝ) ≤ (2 : ℝ) ^ M * (u + ((-1 : ℤ) : ℝ)) - (kz.val : ℝ) :=
            (abs_le.mp hqu).1
          rw [Int.cast_neg, Int.cast_one] at h1
          have hmul : (2 : ℝ) ^ M * (u + -1) < 0 := by
            nlinarith [hu.2, h2M_pos]
          linarith
      rcases not_and_or.mp h0 with hqz0 | hqw0
      · exact h_one hz hqz hqz0
      · exact h_one hw hqw hqw0
    have hnear_edge : ∀ {u : ℝ} {qu : ℤ}, u ∈ Set.Ico (0 : ℝ) 1 →
        |(2 : ℝ) ^ M * (u + (qu : ℝ)) - (kz.val : ℝ)| ≤ (n : ℝ) →
        u < 1 / ((m : ℝ) + 3) ∨ 1 - 1 / ((m : ℝ) + 3) < u := by
      intro u qu hu hqu
      have h1 := abs_le.mp hqu
      rcases wrap_shift_cases h2M_pos hlt hu hqu with rfl | rfl | rfl
      · rcases hk_edge with hkl | hkr
        · left
          have h12 : (2 : ℝ) ^ M * (u + ((0 : ℤ) : ℝ)) - (kz.val : ℝ) ≤ (n : ℝ) := h1.2
          simp only [Int.cast_zero, add_zero] at h12
          have h2M_u : u * (2 : ℝ) ^ M ≤ 2 * (n : ℝ) := by linarith [mul_comm u ((2 : ℝ) ^ M)]
          exact ((le_div_iff₀ h2M_pos).mpr h2M_u).trans_lt h2n_div_lt
        · right
          have h11 : -(n : ℝ) ≤ (2 : ℝ) ^ M * (u + ((0 : ℤ) : ℝ)) - (kz.val : ℝ) := h1.1
          simp only [Int.cast_zero, add_zero] at h11
          have hkzlt : (kz.val : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast kz.isLt
          have h2M_u : (1 - u) * (2 : ℝ) ^ M ≤ 2 * (n : ℝ) := by
            rw [sub_mul, one_mul, mul_comm u]; linarith
          have hu_le : 1 - u ≤ 2 * (n : ℝ) / (2 : ℝ) ^ M := (le_div_iff₀ h2M_pos).mpr h2M_u
          linarith
      · left
        have h12 : (2 : ℝ) ^ M * (u + ((1 : ℤ) : ℝ)) - (kz.val : ℝ) ≤ (n : ℝ) := h1.2
        push_cast at h12
        have hkzlt : (kz.val : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast kz.isLt
        have h2M_u : u * (2 : ℝ) ^ M < (n : ℝ) := by
          have heq : (2 : ℝ) ^ M * (u + 1) = u * (2 : ℝ) ^ M + (2 : ℝ) ^ M := by ring
          rw [heq] at h12; linarith
        exact ((lt_div_iff₀ h2M_pos).mpr h2M_u).trans hn_div_lt
      · right
        have h11 : -(n : ℝ) ≤ (2 : ℝ) ^ M * (u + ((-1 : ℤ) : ℝ)) - (kz.val : ℝ) := h1.1
        push_cast at h11
        have hkz0 : (0 : ℝ) ≤ (kz.val : ℝ) := Nat.cast_nonneg _
        have h2M_u : (1 - u) * (2 : ℝ) ^ M ≤ (n : ℝ) := by
          have heq : (2 : ℝ) ^ M * (u + (-1 : ℝ)) = -((1 - u) * (2 : ℝ) ^ M) := by ring
          rw [heq] at h11; linarith
        have hu_le : 1 - u ≤ (n : ℝ) / (2 : ℝ) ^ M := (le_div_iff₀ h2M_pos).mpr h2M_u
        linarith
    exact ⟨hnear_edge hz hqz, hnear_edge hw hqw⟩

private lemma interpFunction_sampledImage_continuous_approx_tendsto {n : ℕ} (hn : 1 ≤ n)
    {m : ℕ} {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : Function.support g ⊆
      Set.Ioo (1 / ((m : ℝ) + 3)) (1 - 1 / ((m : ℝ) + 3)) ×ˢ
        Set.Ioo (1 / ((m : ℝ) + 3)) (1 - 1 / ((m : ℝ) + 3)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      unitSquareL2NormSq (fun x ↦ interpFunction n M (sampledImage n M g) x - g x) ≤ δ ^ 2 := by
  let _ := isFiniteMeasure_restrict_unitSquare
  have hK_cmp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hK_cmp.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη_close⟩ := huc δ hδ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let ε₀ : ℝ := min (1 / ((m : ℝ) + 3)) (min (η / (2 * (n : ℝ))) (1 / 4))
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hε₀_pos (by norm_num : (1 / 2 : ℝ) < 1)
  let M₁ : ℕ := max M₀ (Nat.clog 2 (n * (m + 3)) + 3)
  refine ⟨M₁, fun M hM ↦ ?_⟩
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hM0_le : M₀ ≤ M := le_trans (le_max_left _ _) hM
  have hM_clog : Nat.clog 2 (n * (m + 3)) + 3 ≤ M := le_trans (le_max_right _ _) hM
  have hpow_le : (1 / 2 : ℝ) ^ M < ε₀ := by
    have hpow_mono : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ M₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hM0_le
    exact lt_of_le_of_lt hpow_mono hM₀
  have hinv_2M : (1 : ℝ) / (2 : ℝ) ^ M < ε₀ := by
    rwa [one_div, ← inv_pow, ← one_div]
  have h2M_ge_mul : 2 * (n * (m + 3)) < 2 ^ M := by
    have h1 : n * (m + 3) ≤ 2 ^ Nat.clog 2 (n * (m + 3)) := Nat.le_pow_clog (by decide) _
    have h2 : 2 ^ (Nat.clog 2 (n * (m + 3)) + 2) ≤ 2 ^ M :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (Nat.clog 2 (n * (m + 3)) + 2) = 4 * 2 ^ Nat.clog 2 (n * (m + 3)) := by ring
    have hpos_clog : 0 < 2 ^ Nat.clog 2 (n * (m + 3)) := by positivity
    omega
  have h2n_div_lt : 2 * (n : ℝ) / (2 : ℝ) ^ M < 1 / ((m : ℝ) + 3) := by
    rw [div_lt_div_iff₀ h2M_pos (by positivity), one_mul]
    have hcast : ((2 * (n * (m + 3)) : ℕ) : ℝ) < ((2 ^ M : ℕ) : ℝ) :=
      Nat.cast_lt.mpr h2M_ge_mul
    push_cast at hcast
    linarith
  have hn_div_lt : (n : ℝ) / (2 : ℝ) ^ M < 1 / ((m : ℝ) + 3) := by
    have hpos : (0 : ℝ) < (n : ℝ) / (2 : ℝ) ^ M := by positivity
    have h2 : 2 * ((n : ℝ) / (2 : ℝ) ^ M) = 2 * (n : ℝ) / (2 : ℝ) ^ M := by ring
    linarith
  have hn_div_eta : (n : ℝ) / (2 : ℝ) ^ M < η / 2 := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ M < η / (2 * (n : ℝ)) :=
      lt_of_lt_of_le hinv_2M (le_trans (min_le_right _ _) (min_le_left _ _))
    calc (n : ℝ) / (2 : ℝ) ^ M = (n : ℝ) * (1 / (2 : ℝ) ^ M) := by ring
      _ < (n : ℝ) * (η / (2 * (n : ℝ))) := mul_lt_mul_of_pos_left h1 hn_pos
      _ = η / 2 := by field_simp [hn_pos.ne']
  have hg_zero_bdry : ∀ y : ℝ × ℝ,
      (y.1 < 1 / ((m : ℝ) + 3) ∨ 1 - 1 / ((m : ℝ) + 3) < y.1 ∨
       y.2 < 1 / ((m : ℝ) + 3) ∨ 1 - 1 / ((m : ℝ) + 3) < y.2) → g y = 0 := by
    intro y hy
    by_contra hne
    have hmem := hg_supp (Function.mem_support.mpr hne)
    rcases hy with h | h | h | h <;> linarith [hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2]
  have hg_mem : MemLp g 2 (volume.restrict unitSquare) := by
    obtain ⟨B, hB⟩ := hK_cmp.exists_bound_of_continuousOn hg_cont.continuousOn
    refine MemLp.of_bound hg_cont.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
    rw [unitSquare_def, Set.mem_prod, Set.mem_Ico, Set.mem_Ico] at hx
    exact hB x ⟨⟨hx.1.1, hx.1.2.le⟩, ⟨hx.2.1, hx.2.2.le⟩⟩
  have hlt1 : (n : ℝ) < (2 : ℝ) ^ M := by
    have hnat : n < 2 ^ M := by
      have h1m : 1 ≤ m + 3 := by omega
      calc n = 1 * (n * 1) := by ring
        _ ≤ 2 * (n * (m + 3)) := by nlinarith
        _ < 2 ^ M := h2M_ge_mul
    exact_mod_cast hnat
  have hpt : ∀ x ∈ unitSquare,
      |interpFunction n M (sampledImage n M g) x - g x| ≤ δ := fun x hx ↦ by
    rw [unitSquare_def, Set.mem_prod] at hx
    let Φ : Grid (2 ^ M) → ℝ × ℝ → ℝ := fun k z ↦ periodizeUnit (fun w ↦ cardinalBSpline2D n
      ((2 : ℝ) ^ M * w.1 - (k.1.val : ℝ), (2 : ℝ) ^ M * w.2 - (k.2.val : ℝ))) z
    have hsum1 : ∑ k : Grid (2 ^ M), Φ k x = 1 :=
      sum_periodizeUnit_cardinalBSpline2D_eq_one hn x
    have hg_split : g x = ∑ k : Grid (2 ^ M), Φ k x * g x := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    have hinterp_eq : interpFunction n M (sampledImage n M g) x =
        ∑ k : Grid (2 ^ M), Φ k x * ((2 : ℝ) ^ (2 * M) * ∫ y in unitSquare, g y * Φ k y) := by
      rw [interpFunction_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sampledImage_def, unitSquareL2Inner_def]
      simp_rw [scalingPer_eq_pow_mul_periodizeUnit hn k, ← mul_assoc,
        mul_comm (g _) ((2 : ℝ) ^ M), mul_assoc, integral_const_mul]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, two_mul, mul_comm (Φ k x)]
    have hconst_int : ∀ k : Grid (2 ^ M),
        (2 : ℝ) ^ (2 * M) * (∫ y in unitSquare, g x * Φ k y) = g x := fun k ↦ by
      rw [integral_const_mul, integral_unitSquare_periodizeUnit_cardinalBSpline2D hn k]
      field_simp [pow_ne_zero (2 * M) (two_ne_zero : (2 : ℝ) ≠ 0)]
    have hdiff_k : ∀ k : Grid (2 ^ M), Φ k x ≠ 0 →
        |(2 : ℝ) ^ (2 * M) * (∫ y in unitSquare, g y * Φ k y) - g x| ≤ δ := fun k hkΦ ↦ by
      have hk_x : Φ k x ≠ 0 := hkΦ
      have hmul_sub : (2 : ℝ) ^ (2 * M) * (∫ y in unitSquare, g y * Φ k y) - g x =
          (2 : ℝ) ^ (2 * M) * ∫ y in unitSquare, (g y - g x) * Φ k y := by
        calc (2 : ℝ) ^ (2 * M) * (∫ y in unitSquare, g y * Φ k y) - g x
            = (2 : ℝ) ^ (2 * M) * (∫ y in unitSquare, g y * Φ k y) -
                (2 : ℝ) ^ (2 * M) * (∫ y in unitSquare, g x * Φ k y) := by
                rw [hconst_int k]
          _ = (2 : ℝ) ^ (2 * M) *
                ((∫ y in unitSquare, g y * Φ k y) - ∫ y in unitSquare, g x * Φ k y) := by
                rw [mul_sub]
          _ = (2 : ℝ) ^ (2 * M) * ∫ y in unitSquare, (g y * Φ k y - g x * Φ k y) := by
                congr 1
                exact (integral_sub (f := fun y ↦ g y * Φ k y) (g := fun y ↦ g x * Φ k y)
                  (integrable_mul_periodizeUnit_cardinalBSpline2D hn
                    (hg_mem.integrable one_le_two) k)
                  ((integrable_periodizeUnit_cardinalBSpline2D hn k).const_mul (g x))).symm
          _ = (2 : ℝ) ^ (2 * M) * ∫ y in unitSquare, (g y - g x) * Φ k y := by
                congr 2; ext y; ring
      rw [hmul_sub]
      have hterm_le : ∫ y in unitSquare, |g y - g x| * Φ k y ≤
          ∫ y in unitSquare, δ * Φ k y := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_unitSquare fun y hy ↦ ?_
        · exact ((hg_mem.integrable one_le_two).sub (integrable_const (g x))).norm.mono'
            ((Continuous.abs (hg_cont.sub continuous_const)).measurable.mul
              (measurable_periodizeUnit_cardinalBSpline2D hn k)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _),
                abs_of_nonneg (periodizeUnit_cardinalBSpline2D_nonneg hn k z)]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (periodizeUnit_cardinalBSpline2D_le_one hn k z))
        · exact (integrable_periodizeUnit_cardinalBSpline2D hn k).const_mul δ
        · by_cases hΦy : Φ k y = 0
          · simp [hΦy]
          · rw [unitSquare_def, Set.mem_prod] at hy
            refine mul_le_mul_of_nonneg_right ?_ (periodizeUnit_cardinalBSpline2D_nonneg hn k y)
            have hwrap_bound : ∀ z ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, Φ k z ≠ 0 →
                ∃ qz : ℤ × ℤ, |(2 : ℝ) ^ M * (z.1 + (qz.1 : ℝ)) - (k.1.val : ℝ)| ≤ n ∧
                  |(2 : ℝ) ^ M * (z.2 + (qz.2 : ℝ)) - (k.2.val : ℝ)| ≤ n := by
              intro z _ hΦz
              have hts : (∑' q : ℤ × ℤ, cardinalBSpline2D n
                  ((2 : ℝ) ^ M * (z.1 + q.1) - k.1.val,
                   (2 : ℝ) ^ M * (z.2 + q.2) - k.2.val)) ≠ 0 := by
                simpa only [Φ, periodizeUnit_def] using hΦz
              obtain ⟨qz, hqz⟩ : ∃ qz : ℤ × ℤ, cardinalBSpline2D n
                  ((2 : ℝ) ^ M * (z.1 + qz.1) - k.1.val,
                   (2 : ℝ) ^ M * (z.2 + qz.2) - k.2.val) ≠ 0 := by
                by_contra hnone
                push Not at hnone
                exact hts ((tsum_congr hnone).trans tsum_zero)
              have hI := mem_Ico_of_cardinalBSpline2D_ne_zero hn hqz
              have hs0 : (0 : ℝ) ≤ (((n / 2 : ℕ) : ℤ) : ℝ) := by positivity
              have hsn : (((n / 2 : ℕ) : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 2
              exact ⟨qz, abs_le.mpr ⟨by linarith [hI.1.1], by linarith [hI.1.2]⟩,
                abs_le.mpr ⟨by linarith [hI.2.1], by linarith [hI.2.2]⟩⟩
            obtain ⟨qx, hqx1, hqx2⟩ := hwrap_bound x hx hk_x
            obtain ⟨qy, hqy1, hqy2⟩ := hwrap_bound y hy hΦy
            have hgy_x_le : ∀ z₁ z₂ : ℝ, ∀ qz qw : ℤ, ∀ kz : Fin (2 ^ M),
                qz = 0 → qw = 0 →
                |(2 : ℝ) ^ M * (z₁ + (qz : ℝ)) - (kz.val : ℝ)| ≤ (n : ℝ) →
                |(2 : ℝ) ^ M * (z₂ + (qw : ℝ)) - (kz.val : ℝ)| ≤ (n : ℝ) →
                |z₂ - z₁| < η := by
              intro z₁ z₂ qz qw kz hqz0 hqw0 h1 h2
              rw [hqz0, Int.cast_zero, add_zero] at h1
              rw [hqw0, Int.cast_zero, add_zero] at h2
              have hdiff : (2 : ℝ) ^ M * |z₂ - z₁| ≤ 2 * (n : ℝ) := by
                rw [← abs_of_pos h2M_pos, ← abs_mul, mul_sub]
                have ha1 := abs_sub_le ((2 : ℝ) ^ M * z₂) (kz.val : ℝ) ((2 : ℝ) ^ M * z₁)
                rw [abs_sub_comm (kz.val : ℝ) ((2 : ℝ) ^ M * z₁)] at ha1
                linarith
              have hdiv : |z₂ - z₁| ≤ 2 * ((n : ℝ) / (2 : ℝ) ^ M) := by
                rw [mul_div_assoc', le_div_iff₀ h2M_pos]; linarith
              linarith
            rcases wrap_coord_close_or_bdry h2M_pos hlt1 h2n_div_lt hn_div_lt hx.1 hy.1 hqx1 hqy1
              with ⟨hqx10, hqy10⟩ | ⟨hx1b, hy1b⟩
            · rcases wrap_coord_close_or_bdry h2M_pos hlt1 h2n_div_lt hn_div_lt hx.2 hy.2 hqx2 hqy2
                with ⟨hqx20, hqy20⟩ | ⟨hx2b, hy2b⟩
              · have hd1 : |y.1 - x.1| < η :=
                    hgy_x_le x.1 y.1 qx.1 qy.1 k.1 hqx10 hqy10 hqx1 hqy1
                have hd2 : |y.2 - x.2| < η :=
                    hgy_x_le x.2 y.2 qx.2 qy.2 k.2 hqx20 hqy20 hqx2 hqy2
                have hdist : dist y x < η := by
                  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
                  exact max_lt hd1 hd2
                have hyK : y ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
                  ⟨⟨hy.1.1, hy.1.2.le⟩, ⟨hy.2.1, hy.2.2.le⟩⟩
                have hxK : x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
                  ⟨⟨hx.1.1, hx.1.2.le⟩, ⟨hx.2.1, hx.2.2.le⟩⟩
                exact (hη_close y hyK x hxK hdist).le
              · have hgx0 : g x = 0 := hg_zero_bdry x (Or.inr (Or.inr hx2b))
                have hgy0 : g y = 0 := hg_zero_bdry y (Or.inr (Or.inr hy2b))
                rw [hgy0, hgx0, sub_zero, abs_zero]; exact hδ.le
            · have hgx0 : g x = 0 :=
                hg_zero_bdry x (hx1b.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
              have hgy0 : g y = 0 :=
                hg_zero_bdry y (hy1b.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
              rw [hgy0, hgx0, sub_zero, abs_zero]; exact hδ.le
      have hsub_abs : |(2 : ℝ) ^ (2 * M) * ∫ y in unitSquare, (g y - g x) * Φ k y| ≤
          (2 : ℝ) ^ (2 * M) * ∫ y in unitSquare, δ * Φ k y := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |∫ y in unitSquare, (g y - g x) * Φ k y|
            = ‖∫ y in unitSquare, (g y - g x) * Φ k y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ y in unitSquare, ‖(g y - g x) * Φ k y‖ := norm_integral_le_integral_norm _
          _ = ∫ y in unitSquare, |g y - g x| * Φ k y := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
              dsimp only
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (periodizeUnit_cardinalBSpline2D_nonneg hn k y)]
          _ ≤ ∫ y in unitSquare, δ * Φ k y := hterm_le
      have hint_rhs : (2 : ℝ) ^ (2 * M) * ∫ y in unitSquare, δ * Φ k y = δ := by
        rw [integral_const_mul, integral_unitSquare_periodizeUnit_cardinalBSpline2D hn k]
        field_simp [pow_ne_zero (2 * M) (two_ne_zero : (2 : ℝ) ≠ 0)]
      linarith [hsub_abs, hint_rhs]
    rw [hinterp_eq, hg_split, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Grid (2 ^ M),
          |Φ k x * ((2 : ℝ) ^ (2 * M) * ∫ y in unitSquare, g y * Φ k y) - Φ k x * g x|
        = ∑ k : Grid (2 ^ M), Φ k x *
            |(2 : ℝ) ^ (2 * M) * (∫ y in unitSquare, g y * Φ k y) - g x| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (periodizeUnit_cardinalBSpline2D_nonneg hn k x)]
      _ ≤ ∑ k : Grid (2 ^ M), Φ k x * δ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hk : Φ k x = 0
          · simp [hk]
          · exact mul_le_mul_of_nonneg_left (hdiff_k k hk)
              (periodizeUnit_cardinalBSpline2D_nonneg hn k x)
      _ = δ := by rw [← Finset.sum_mul, hsum1, one_mul]
  conv_lhs => rw [unitSquareL2NormSq_def]
  have hint_sq : Integrable (fun x ↦ (interpFunction n M (sampledImage n M g) x - g x) ^ 2)
      (volume.restrict unitSquare) :=
    ((memLp_interpFunction hn (sampledImage n M g)).sub hg_mem).integrable_sq
  have hint_const : Integrable (fun _ : ℝ × ℝ ↦ δ ^ 2) (volume.restrict unitSquare) :=
    integrable_const (δ ^ 2)
  calc (∫ x in unitSquare, (interpFunction n M (sampledImage n M g) x - g x) ^ 2)
      ≤ ∫ x in unitSquare, δ ^ 2 := by
        refine setIntegral_mono_on hint_sq hint_const measurableSet_unitSquare fun x hx ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 2
    _ = δ ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, volume_real_unitSquare_eq_one, one_mul]

private lemma continuous_memLp_unitSquare {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict unitSquare) := by
  let _ := isFiniteMeasure_restrict_unitSquare
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
  rw [unitSquare_def, Set.mem_prod, Set.mem_Ico, Set.mem_Ico] at hx
  exact hB x ⟨⟨hx.1.1, hx.1.2.le⟩, ⟨hx.2.1, hx.2.2.le⟩⟩

/-- Strong $L_2([0, 1)^2)$ approximate-identity convergence: for any order $n \ge 1$ and any
$f \in L_2([0, 1)^2)$, $\|f_M - f\|_{L_2([0, 1)^2)}^2 \to 0$ as $M \to \infty$, where
$f_M = \sum_{\mathbf{k} \in \mathrm{Grid}(2^M)} 2^M \langle f, \phi_{M, \mathbf{k}}^{\mathrm{per}}
\rangle_{L_2([0,1)^2)} \phi(2^M \cdot - \mathbf{k})^{\mathrm{per}}$. -/
theorem tendsto_interpFunction_sampledImage_L2 {n : ℕ} (hn : 1 ≤ n) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict unitSquare)) :
    Filter.Tendsto
      (fun M : ℕ ↦ unitSquareL2NormSq (fun x ↦ interpFunction n M (sampledImage n M f) x - f x))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, g, _, hg_cont, hg_supp, hfg_le⟩ :=
    exists_smooth_compact_approx_unitSquare hf (Real.sqrt_pos.mpr (by linarith : 0 < ε / 12))
  obtain ⟨M₀, hM₀⟩ := interpFunction_sampledImage_continuous_approx_tendsto hn hg_cont hg_supp
    (Real.sqrt_pos.mpr (by linarith : 0 < ε / 12))
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (unitSquareL2NormSq_nonneg _)]
  have hg_mem : MemLp g 2 (volume.restrict unitSquare) := continuous_memLp_unitSquare hg_cont
  have h1 := memLp_interpFunction hn (sampledImage n M f)
  have h2 := memLp_interpFunction hn (sampledImage n M g)
  have htri := unitSquareL2NormSq_three_add_le (h1.sub h2) (h2.sub hg_mem) (hg_mem.sub hf)
  have hswap_fg : unitSquareL2NormSq (fun x ↦ g x - f x) =
      unitSquareL2NormSq (fun x ↦ f x - g x) := by
    simp only [unitSquareL2NormSq_def]
    exact setIntegral_congr_fun measurableSet_unitSquare fun x _ ↦ by ring
  have hinterp_diff := unitSquareL2NormSq_interp_sampledImage_diff_le (M := M) hn hf hg_mem
  have hgM := hM₀ M hM
  rw [Real.sq_sqrt (by positivity)] at hfg_le hgM
  calc unitSquareL2NormSq (fun x ↦ interpFunction n M (sampledImage n M f) x - f x)
      = unitSquareL2NormSq (fun x ↦
          (interpFunction n M (sampledImage n M f) x -
            interpFunction n M (sampledImage n M g) x) +
          (interpFunction n M (sampledImage n M g) x - g x) + (g x - f x)) := by
          refine congrArg unitSquareL2NormSq (funext fun x ↦ by ring)
    _ ≤ 3 * unitSquareL2NormSq (fun x ↦
          interpFunction n M (sampledImage n M f) x - interpFunction n M (sampledImage n M g) x) +
        3 * unitSquareL2NormSq (fun x ↦ interpFunction n M (sampledImage n M g) x - g x) +
        3 * unitSquareL2NormSq (fun x ↦ g x - f x) := htri
    _ ≤ 3 * unitSquareL2NormSq (fun x ↦ f x - g x) + 3 * (ε / 12) + 3 * (ε / 12) := by
          rw [hswap_fg]; linarith
    _ ≤ 3 * (ε / 12) + 3 * (ε / 12) + 3 * (ε / 12) := by linarith
    _ < ε := by linarith

end Papers.arxiv_2208_10416
