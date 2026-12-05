module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Eduardo Osorio Acevedo, Henry Mauricio
   Sánchez Sanabria, "Pointed Gromov-Hausdorff Topological Stability for non-compact metric
   spaces", arXiv:2204.06649, https://arxiv.org/abs/2204.06649. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06649.TopologicalStability
public import Mathlib.Dynamics.Flow

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Fukaya Neck-Stretching Pointed Gromov–Hausdorff Limits and Sphere Dynamics

This module formalizes the Fukaya neck-stretching pointed Gromov–Hausdorff convergence
trichotomy together with the associated limit translation dynamics on `ℝ` and north–south
source–sink dynamics on the unit two-sphere `S²` from Section 4 (Example 2) of `arXiv:2204.06649v1`
(*Pointed Gromov-Hausdorff Topological Stability for non-compact metric spaces* by Henry Mauricio
Sánchez Sanabria and Luis Eduardo Osorio Acevedo) on canonical `Mathlib` carriers under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2204.06649».StretchedNeck`,
  `Papers.«arxiv-2204.06649».tendstoPointedGHApprox_stretchedNeckInteriorPt`,
  `Papers.«arxiv-2204.06649».tendstoPointedGHApprox_stretchedNeckMidPt`,
  `Papers.«arxiv-2204.06649».tendstoPointedGHApprox_stretchedNeckLeftPt`,
  `Papers.«arxiv-2204.06649».tendstoPointedGHApprox_stretchedNeckRightPt`: concrete stretched
  cylinder metric spaces `[-n - 1, n + 1] × S¹(ε / (n + 1))` and their pointed Gromov–Hausdorff
  convergence trichotomy to `(ℝ, p)`, `(Ici 0, 0)`, and `(Iic 0, 0)`.
- `Papers.«arxiv-2204.06649».lineShiftHomeomorph`,
  `Papers.«arxiv-2204.06649».not_isTwoSidedExpansive_lineShiftHomeomorph`,
  `Papers.«arxiv-2204.06649».isCExpansive_lineShiftHomeomorph`,
  `Papers.«arxiv-2204.06649».sphereNorthSouthFlow`,
  `Papers.«arxiv-2204.06649».sphereNorthSouthHomeo`,
  `Papers.«arxiv-2204.06649».fixedPoints_sphereNorthSouthHomeo`,
  `Papers.«arxiv-2204.06649».tendsto_zpow_sphereNorthSouthHomeo_southPole`,
  `Papers.«arxiv-2204.06649».tendsto_zpow_neg_sphereNorthSouthHomeo_northPole`,
  `Papers.«arxiv-2204.06649».not_isCExpansive_and_not_isTwoSidedExpansive_sphereNorthSouthHomeo`:
  fixed-point-free translation dynamics on `ℝ` and north–south source–sink dynamics on `S²`.

## Source correspondence

- `pGHstable1.tex` (`arXiv:2204.06649v1`), Section 4:
  Example 2 neck-stretching and limit dynamics (L1333–1364).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_06649

open Set Filter Function Metric
open scoped Topology ENNReal

/-! ### Fukaya neck-stretching pointed Gromov–Hausdorff convergence trichotomy -/

/-- Stretched circular cylinder `[-n - 1, n + 1] × S¹(ε / (n + 1))` modeling the neck of length
`2(n + 1)` and cross-sectional radius `ε / (n + 1)`. -/
abbrev StretchedNeck (ε : ℝ) (n : ℕ) : Type :=
  Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (ε / ((n : ℝ) + 1))

/-- Canonical cross-section point `(ε / (n + 1), 0)` on the shrinking circle fiber. -/
def stretchedNeckFiberPt {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (ε / ((n : ℝ) + 1)) :=
  ⟨WithLp.toLp 2 ![ε / ((n : ℝ) + 1), 0], by
    have hr : 0 ≤ ε / ((n : ℝ) + 1) := div_nonneg hε (by positivity)
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq hr⟩

private lemma dist_fiber_le {ε : ℝ} {n : ℕ}
    (u₁ u₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (ε / ((n : ℝ) + 1))) :
    dist u₁ u₂ ≤ 2 * ε / ((n : ℝ) + 1) := by
  have hu₁ : dist (u₁ : EuclideanSpace ℝ (Fin 2)) 0 = ε / ((n : ℝ) + 1) := u₁.2
  have hu₂ : dist (u₂ : EuclideanSpace ℝ (Fin 2)) 0 = ε / ((n : ℝ) + 1) := u₂.2
  calc
    dist u₁ u₂ = dist (u₁ : EuclideanSpace ℝ (Fin 2)) (u₂ : EuclideanSpace ℝ (Fin 2)) := rfl
    _ ≤ dist (u₁ : EuclideanSpace ℝ (Fin 2)) 0 + dist 0 (u₂ : EuclideanSpace ℝ (Fin 2)) :=
      dist_triangle _ _ _
    _ = 2 * ε / ((n : ℝ) + 1) := by rw [dist_comm 0, hu₁, hu₂]; ring

private lemma abs_dist_stretchedNeck_sub_le {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ}
    (q₁ q₂ : StretchedNeck ε n) :
    |dist (q₁.1 : ℝ) (q₂.1 : ℝ) - dist q₁ q₂| ≤ 2 * ε / ((n : ℝ) + 1) := by
  have hrad_nonneg : 0 ≤ 2 * ε / ((n : ℝ) + 1) :=
    div_nonneg (mul_nonneg (by norm_num) hε) (by positivity)
  have hle₁ : dist (q₁.1 : ℝ) (q₂.1 : ℝ) ≤ dist q₁ q₂ := le_max_left _ _
  have hle₂ : dist q₁ q₂ ≤ dist (q₁.1 : ℝ) (q₂.1 : ℝ) + 2 * ε / ((n : ℝ) + 1) := by
    rw [Prod.dist_eq, Subtype.dist_eq]
    exact max_le (by linarith)
      (by linarith [dist_nonneg (x := (q₁.1 : ℝ)) (y := (q₂.1 : ℝ)), dist_fiber_le q₁.2 q₂.2])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Clamping map from `ℝ` onto `Icc (-(n + 1)) (n + 1)`. -/
def clampToNeckInterval (n : ℕ) (t : ℝ) : Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
  ⟨max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) t), by
    have hn : -((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by linarith
    exact ⟨le_max_left _ _, max_le hn (min_le_left _ _)⟩⟩

theorem coe_clampToNeckInterval_of_mem {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) :
    (clampToNeckInterval n t : ℝ) = t := by
  change max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) t) = t
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Interior basepoint `(clamp p, s_n)` on `StretchedNeck ε n` tracking `p : ℝ`. -/
def stretchedNeckInteriorPt {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ) (n : ℕ) : StretchedNeck ε n :=
  (clampToNeckInterval n p, stretchedNeckFiberPt hε n)

/-- Midpoint basepoint `(0, s_n)` on `StretchedNeck ε n`. -/
def stretchedNeckMidPt {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : StretchedNeck ε n :=
  stretchedNeckInteriorPt hε 0 n

/-- Left-endpoint basepoint `(-(n + 1), s_n)` on `StretchedNeck ε n`. -/
def stretchedNeckLeftPt {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : StretchedNeck ε n :=
  (⟨-((n : ℝ) + 1), ⟨le_rfl, by linarith⟩⟩, stretchedNeckFiberPt hε n)

/-- Right-endpoint basepoint `(n + 1, s_n)` on `StretchedNeck ε n`. -/
def stretchedNeckRightPt {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : StretchedNeck ε n :=
  (⟨(n : ℝ) + 1, ⟨by linarith, le_rfl⟩⟩, stretchedNeckFiberPt hε n)

private lemma tendsto_pointedGH_of_eventually_approx {Xk : ℕ → Type*} {X : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [PseudoMetricSpace X] (xSeq : ∀ k, Xk k) (x : X)
    (h : ∀ η > 0, ∀ᶠ k in atTop, ∃ (i : Xk k → X) (j : X → Xk k),
      IsPointedGHApprox η (xSeq k) x i ∧ IsPointedGHApprox η x (xSeq k) j) :
    TendstoPointedGHApprox xSeq x := by
  rw [tendstoPointedGHApprox_iff, Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [h (δ / 2) (half_pos hδ)] with k ⟨i, j, hi, hj⟩
  have hnn : 0 ≤ pointedGHApproxDist (xSeq k) x := by
    rw [pointedGHApproxDist_def]; exact Real.sInf_nonneg fun r hr ↦ hr.1.le
  have hle : pointedGHApproxDist (xSeq k) x ≤ δ / 2 := by
    rw [pointedGHApproxDist_def]
    exact csInf_le ⟨0, fun r hr ↦ hr.1.le⟩ ⟨(isPointedGHApprox_iff.mp hi).1, ⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hle.trans_lt (half_lt_self hδ)

/-- Pointed Gromov–Hausdorff convergence `(StretchedNeck ε n, (p, s_n)) → (ℝ, p)` for every
fixed coordinate `p : ℝ`. -/
theorem tendstoPointedGHApprox_stretchedNeckInteriorPt {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ) :
    TendstoPointedGHApprox (stretchedNeckInteriorPt hε p) p := by
  refine tendsto_pointedGH_of_eventually_approx _ _ fun η hη ↦ ?_
  have h1 : ∀ᶠ n : ℕ in atTop, |p| + 1 / η < (n : ℝ) + 1 :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_gt_atTop _
  have h2 : ∀ᶠ n : ℕ in atTop, 2 * ε / ((n : ℝ) + 1) < η / 2 :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually
      (gt_mem_nhds (half_pos hη))
  filter_upwards [h1, h2] with n hn_len hn_rad
  have hp_mem : p ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
    ⟨by linarith [one_div_pos.mpr hη, neg_abs_le p],
      by linarith [one_div_pos.mpr hη, le_abs_self p]⟩
  refine ⟨fun q ↦ (q.1 : ℝ), fun t ↦ (clampToNeckInterval n t, stretchedNeckFiberPt hε n),
    ?_, ?_⟩
  · rw [isPointedGHApprox_iff]
    refine ⟨hη, coe_clampToNeckInterval_of_mem hp_mem, ?_, ?_⟩
    · refine (edistortionOn_le_of_forall fun q₁ _ q₂ _ ↦
          (abs_dist_stretchedNeck_sub_le hε q₁ q₂).trans hn_rad.le).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hη |>.mpr (half_lt_self hη))
    · intro t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht_mem : t ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
        ⟨by linarith [abs_lt.mp ht, neg_abs_le p], by linarith [abs_lt.mp ht, le_abs_self p]⟩
      let q : StretchedNeck ε n := (⟨t, ht_mem⟩, stretchedNeckFiberPt hε n)
      have hq_ball : q ∈ Metric.ball (stretchedNeckInteriorPt hε p n) (1 / η) := by
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ?_ (by
          change dist (stretchedNeckFiberPt hε n) (stretchedNeckFiberPt hε n) < 1 / η
          rw [dist_self]; exact one_div_pos.mpr hη)
        change dist t (clampToNeckInterval n p : ℝ) < 1 / η
        rw [coe_clampToNeckInterval_of_mem hp_mem, Real.dist_eq]; linarith
      rw [epsTube_eq_biUnion_ball]
      exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨⟨q, hq_ball, rfl⟩, Metric.mem_ball_self hη⟩⟩
  · rw [isPointedGHApprox_iff]
    refine ⟨hη, rfl, ?_, ?_⟩
    · refine (edistortionOn_le_of_forall fun t₁ ht₁ t₂ ht₂ ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hη |>.mpr hη)
      rw [Metric.mem_ball, Real.dist_eq] at ht₁ ht₂
      have hm₁ : t₁ ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
        ⟨by linarith [abs_lt.mp ht₁, neg_abs_le p], by linarith [abs_lt.mp ht₁, le_abs_self p]⟩
      have hm₂ : t₂ ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
        ⟨by linarith [abs_lt.mp ht₂, neg_abs_le p], by linarith [abs_lt.mp ht₂, le_abs_self p]⟩
      have hd : dist (clampToNeckInterval n t₁, stretchedNeckFiberPt hε n)
          (clampToNeckInterval n t₂, stretchedNeckFiberPt hε n) = dist t₁ t₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq,
          coe_clampToNeckInterval_of_mem hm₁, coe_clampToNeckInterval_of_mem hm₂]
      rw [hd, sub_self, abs_zero]
    · intro q hq
      rw [Metric.mem_ball] at hq
      have ht_ball : (q.1 : ℝ) ∈ Metric.ball p (1 / η) := by
        rw [Metric.mem_ball]
        have hle : dist (q.1 : ℝ) (clampToNeckInterval n p : ℝ) ≤
            dist q (stretchedNeckInteriorPt hε p n) := le_max_left _ _
        rw [coe_clampToNeckInterval_of_mem hp_mem] at hle; linarith
      rw [epsTube_eq_biUnion_ball]
      refine mem_iUnion.mpr ⟨(clampToNeckInterval n (q.1 : ℝ), stretchedNeckFiberPt hε n),
        mem_iUnion.mpr ⟨⟨(q.1 : ℝ), ht_ball, rfl⟩, ?_⟩⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      have hfst : dist q.1 (clampToNeckInterval n (q.1 : ℝ)) = 0 := by
        rw [Subtype.dist_eq, coe_clampToNeckInterval_of_mem q.1.2, dist_self]
      rw [hfst, max_eq_right dist_nonneg]
      exact (dist_fiber_le q.2 _).trans_lt (hn_rad.trans (half_lt_self hη))

/-- Midpoint pointed Gromov–Hausdorff convergence `(StretchedNeck ε n, (0, s_n)) → (ℝ, 0)`. -/
theorem tendstoPointedGHApprox_stretchedNeckMidPt {ε : ℝ} (hε : 0 ≤ ε) :
    TendstoPointedGHApprox (stretchedNeckMidPt hε) (0 : ℝ) :=
  tendstoPointedGHApprox_stretchedNeckInteriorPt hε 0

/-- Left-endpoint pointed Gromov–Hausdorff convergence
`(StretchedNeck ε n, (-(n + 1), s_n)) → (Ici 0, 0)`. -/
theorem tendstoPointedGHApprox_stretchedNeckLeftPt {ε : ℝ} (hε : 0 ≤ ε) :
    TendstoPointedGHApprox (stretchedNeckLeftPt hε) (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) := by
  refine tendsto_pointedGH_of_eventually_approx _ _ fun η hη ↦ ?_
  have h1 : ∀ᶠ n : ℕ in atTop, 1 / η < 2 * ((n : ℝ) + 1) :=
    (Filter.Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually_gt_atTop _
  have h2 : ∀ᶠ n : ℕ in atTop, 2 * ε / ((n : ℝ) + 1) < η / 2 :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually
      (gt_mem_nhds (half_pos hη))
  filter_upwards [h1, h2] with n hn_len hn_rad
  let iMap : StretchedNeck ε n → Set.Ici (0 : ℝ) := fun q ↦
    ⟨(q.1 : ℝ) + ((n : ℝ) + 1), Set.mem_Ici.mpr (by linarith [(Set.mem_Icc.mp q.1.2).1])⟩
  let jMap : Set.Ici (0 : ℝ) → StretchedNeck ε n := fun t ↦
    (clampToNeckInterval n ((t : ℝ) - ((n : ℝ) + 1)), stretchedNeckFiberPt hε n)
  refine ⟨iMap, jMap, ?_, ?_⟩
  · rw [isPointedGHApprox_iff]
    refine ⟨hη, Subtype.ext (by simp [iMap, stretchedNeckLeftPt]), ?_, ?_⟩
    · refine (edistortionOn_le_of_forall fun q₁ _ q₂ _ ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hη |>.mpr (half_lt_self hη))
      have hd : dist (iMap q₁) (iMap q₂) = dist (q₁.1 : ℝ) (q₂.1 : ℝ) := by
        change dist ((q₁.1 : ℝ) + ((n : ℝ) + 1)) ((q₂.1 : ℝ) + ((n : ℝ) + 1)) = _
        simp [Real.dist_eq]
      rw [hd]; exact (abs_dist_stretchedNeck_sub_le hε q₁ q₂).trans hn_rad.le
    · intro t ht
      have ht0 : 0 ≤ (t : ℝ) := Set.mem_Ici.mp t.2
      have ht_lt : (t : ℝ) < 1 / η - η := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg ht0] using ht
      have ht_mem : (t : ℝ) - ((n : ℝ) + 1) ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
        ⟨by linarith, by linarith⟩
      let q : StretchedNeck ε n := (⟨(t : ℝ) - ((n : ℝ) + 1), ht_mem⟩, stretchedNeckFiberPt hε n)
      have hq_ball : q ∈ Metric.ball (stretchedNeckLeftPt hε n) (1 / η) := by
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ?_ (by
          change dist (stretchedNeckFiberPt hε n) (stretchedNeckFiberPt hε n) < 1 / η
          rw [dist_self]; exact one_div_pos.mpr hη)
        change dist ((t : ℝ) - ((n : ℝ) + 1)) (-((n : ℝ) + 1)) < 1 / η
        rw [Real.dist_eq, sub_neg_eq_add, sub_add_cancel, abs_of_nonneg ht0]; linarith
      rw [epsTube_eq_biUnion_ball]
      exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨⟨q, hq_ball, Subtype.ext (by simp [iMap, q])⟩,
        Metric.mem_ball_self hη⟩⟩
  · rw [isPointedGHApprox_iff]
    refine ⟨hη, ?_, ?_, ?_⟩
    · apply Prod.ext
      · apply Subtype.ext
        change (clampToNeckInterval n ((0 : ℝ) - ((n : ℝ) + 1)) : ℝ) = -((n : ℝ) + 1)
        rw [zero_sub]; exact coe_clampToNeckInterval_of_mem ⟨le_rfl, by linarith⟩
      · rfl
    · refine (edistortionOn_le_of_forall fun t₁ ht₁ t₂ ht₂ ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hη |>.mpr hη)
      have ht₁0 : 0 ≤ (t₁ : ℝ) := Set.mem_Ici.mp t₁.2
      have ht₂0 : 0 ≤ (t₂ : ℝ) := Set.mem_Ici.mp t₂.2
      have ht₁_lt : (t₁ : ℝ) < 1 / η := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg ht₁0] using ht₁
      have ht₂_lt : (t₂ : ℝ) < 1 / η := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg ht₂0] using ht₂
      have hm₁ : (t₁ : ℝ) - ((n : ℝ) + 1) ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
        ⟨by linarith, by linarith⟩
      have hm₂ : (t₂ : ℝ) - ((n : ℝ) + 1) ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
        ⟨by linarith, by linarith⟩
      have hd : dist (jMap t₁) (jMap t₂) = dist t₁ t₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq,
          coe_clampToNeckInterval_of_mem hm₁, coe_clampToNeckInterval_of_mem hm₂]
        simp [Subtype.dist_eq, Real.dist_eq]
      rw [hd, sub_self, abs_zero]
    · intro q hq
      rw [Metric.mem_ball] at hq
      have ht_ball : iMap q ∈ Metric.ball (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) (1 / η) := by
        rw [Metric.mem_ball]
        have hle : dist (q.1 : ℝ) (-((n : ℝ) + 1)) ≤ dist q (stretchedNeckLeftPt hε n) :=
          le_max_left _ _
        have heq : dist (iMap q) (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) =
            dist (q.1 : ℝ) (-((n : ℝ) + 1)) := by
          change dist ((q.1 : ℝ) + ((n : ℝ) + 1)) 0 = dist (q.1 : ℝ) (-((n : ℝ) + 1))
          rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_neg_eq_add]
        linarith
      rw [epsTube_eq_biUnion_ball]
      refine mem_iUnion.mpr ⟨jMap (iMap q), mem_iUnion.mpr ⟨⟨iMap q, ht_ball, rfl⟩, ?_⟩⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      have hfst : dist q.1 (jMap (iMap q)).1 = 0 := by
        change dist (q.1 : ℝ)
          (clampToNeckInterval n ((q.1 : ℝ) + ((n : ℝ) + 1) - ((n : ℝ) + 1)) : ℝ) = 0
        rw [add_sub_cancel_right, coe_clampToNeckInterval_of_mem q.1.2, dist_self]
      rw [hfst, max_eq_right dist_nonneg]
      exact (dist_fiber_le q.2 _).trans_lt (hn_rad.trans (half_lt_self hη))

private lemma isPointedGHApprox_of_isometryEquiv {X₁ X₂ Y₁ Y₂ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂]
    (e₁ : X₁ ≃ᵢ X₂) (e₂ : Y₁ ≃ᵢ Y₂) {η : ℝ} {x : X₁} {y : Y₁} {i : X₁ → Y₁}
    (hi : IsPointedGHApprox η x y i) :
    IsPointedGHApprox η (e₁ x) (e₂ y) (e₂ ∘ i ∘ e₁.symm) := by
  rcases isPointedGHApprox_iff.mp hi with ⟨hη, hix, hdis, hcov⟩
  rw [isPointedGHApprox_iff]
  refine ⟨hη, by simp [hix], ?_, ?_⟩
  · refine (iSup₂_le fun q₁ hq₁ ↦ iSup₂_le fun q₂ hq₂ ↦ ?_).trans_lt hdis
    have hq₁' : e₁.symm q₁ ∈ Metric.ball x (1 / η) := by
      rw [Metric.mem_ball, ← e₁.dist_eq, e₁.apply_symm_apply]; exact Metric.mem_ball.mp hq₁
    have hq₂' : e₁.symm q₂ ∈ Metric.ball x (1 / η) := by
      rw [Metric.mem_ball, ← e₁.dist_eq, e₁.apply_symm_apply]; exact Metric.mem_ball.mp hq₂
    have heq : |dist ((e₂ ∘ i ∘ e₁.symm) q₁) ((e₂ ∘ i ∘ e₁.symm) q₂) - dist q₁ q₂| =
        |dist (i (e₁.symm q₁)) (i (e₁.symm q₂)) - dist (e₁.symm q₁) (e₁.symm q₂)| := by
      simp only [Function.comp_apply, e₂.dist_eq, e₁.symm.dist_eq]
    rw [heq, edistortionOn_def]
    exact (le_biSup (fun w ↦ ENNReal.ofReal |dist (i (e₁.symm q₁)) (i w) - dist (e₁.symm q₁) w|)
      hq₂').trans (le_biSup (fun u ↦ ⨆ w ∈ Metric.ball x (1 / η),
        ENNReal.ofReal |dist (i u) (i w) - dist u w|) hq₁')
  · intro z hz
    have hz' : e₂.symm z ∈ Metric.ball y (1 / η - η) := by
      rw [Metric.mem_ball, ← e₂.dist_eq, e₂.apply_symm_apply]; exact Metric.mem_ball.mp hz
    have hmem := hcov hz'
    rw [epsTube_eq_biUnion_ball] at hmem ⊢
    rcases mem_iUnion.mp hmem with ⟨_, hq⟩
    rcases mem_iUnion.mp hq with ⟨⟨q, hq_ball, rfl⟩, hdist⟩
    have hq_ball' : e₁ q ∈ Metric.ball (e₁ x) (1 / η) := by
      rw [Metric.mem_ball, e₁.dist_eq]; exact Metric.mem_ball.mp hq_ball
    refine mem_iUnion.mpr ⟨e₂ (i q), mem_iUnion.mpr ⟨⟨e₁ q, hq_ball', by simp⟩, ?_⟩⟩
    rw [Metric.mem_ball, ← e₂.symm.dist_eq, e₂.symm_apply_apply]
    exact Metric.mem_ball.mp hdist

private lemma pointedGHApproxDist_isometryEquiv {X₁ X₂ Y₁ Y₂ : Type*}
    [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂]
    (e₁ : X₁ ≃ᵢ X₂) (e₂ : Y₁ ≃ᵢ Y₂) (x : X₁) (y : Y₁) :
    pointedGHApproxDist (e₁ x) (e₂ y) = pointedGHApproxDist x y := by
  rw [pointedGHApproxDist_def, pointedGHApproxDist_def]
  congr 1; ext η; constructor
  · rintro ⟨hη, ⟨i, hi⟩, ⟨j, hj⟩⟩
    have hi' := isPointedGHApprox_of_isometryEquiv e₁.symm e₂.symm hi
    have hj' := isPointedGHApprox_of_isometryEquiv e₂.symm e₁.symm hj
    rw [e₁.symm_apply_apply, e₂.symm_apply_apply] at hi' hj'
    exact ⟨hη, ⟨_, hi'⟩, ⟨_, hj'⟩⟩
  · rintro ⟨hη, ⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨hη, ⟨_, isPointedGHApprox_of_isometryEquiv e₁ e₂ hi⟩,
      ⟨_, isPointedGHApprox_of_isometryEquiv e₂ e₁ hj⟩⟩

private def stretchedNeckReflectIso (ε : ℝ) (n : ℕ) : StretchedNeck ε n ≃ᵢ StretchedNeck ε n where
  toFun q := (⟨-(q.1 : ℝ), ⟨by linarith [(Set.mem_Icc.mp q.1.2).2],
    by linarith [(Set.mem_Icc.mp q.1.2).1]⟩⟩, q.2)
  invFun q := (⟨-(q.1 : ℝ), ⟨by linarith [(Set.mem_Icc.mp q.1.2).2],
    by linarith [(Set.mem_Icc.mp q.1.2).1]⟩⟩, q.2)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    simp only [Prod.dist_eq]; congr 1
    exact dist_neg_neg (q₁.1 : ℝ) (q₂.1 : ℝ)

private def iciReflectIso : Set.Ici (0 : ℝ) ≃ᵢ Set.Iic (0 : ℝ) where
  toFun t := ⟨-(t : ℝ), neg_nonpos.mpr (Set.mem_Ici.mp t.2)⟩
  invFun t := ⟨-(t : ℝ), neg_nonneg.mpr (Set.mem_Iic.mp t.2)⟩
  left_inv t := by ext; simp
  right_inv t := by ext; simp
  isometry_toFun := Isometry.of_dist_eq fun t₁ t₂ ↦ dist_neg_neg (t₁ : ℝ) (t₂ : ℝ)

/-- Right-endpoint pointed Gromov–Hausdorff convergence
`(StretchedNeck ε n, (n + 1, s_n)) → (Iic 0, 0)`. -/
theorem tendstoPointedGHApprox_stretchedNeckRightPt {ε : ℝ} (hε : 0 ≤ ε) :
    TendstoPointedGHApprox (stretchedNeckRightPt hε) (⟨0, le_rfl⟩ : Set.Iic (0 : ℝ)) := by
  have hleft := tendstoPointedGHApprox_stretchedNeckLeftPt hε
  rw [tendstoPointedGHApprox_iff] at hleft ⊢
  refine hleft.congr fun n ↦ ?_
  have he₁ : stretchedNeckReflectIso ε n (stretchedNeckLeftPt hε n) =
      stretchedNeckRightPt hε n := by
    ext <;> simp [stretchedNeckReflectIso, stretchedNeckLeftPt, stretchedNeckRightPt]
  have he₂ : iciReflectIso (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) = (⟨0, le_rfl⟩ : Set.Iic (0 : ℝ)) := by
    ext; simp [iciReflectIso]
  rw [← he₁, ← he₂, pointedGHApproxDist_isometryEquiv]

/-! ### Limit translation dynamics on `ℝ` and north–south dynamics on `S²` -/

/-- Unit right-translation homeomorphism `x ↦ x + 1` on `ℝ` modeling the limit map on the
stretched neck. -/
@[expose] def lineShiftHomeomorph : ℝ ≃ₜ ℝ :=
  Homeomorph.addRight (1 : ℝ)

@[simp, grind =]
theorem lineShiftHomeomorph_apply (p : ℝ) : lineShiftHomeomorph p = p + 1 := rfl

@[simp, grind =]
theorem lineShiftHomeomorph_zpow_apply (n : ℤ) (p : ℝ) :
    (lineShiftHomeomorph ^ n) p = p + (n : ℝ) := by
  cases n with
  | ofNat k =>
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : Int.ofNat (k + 1) = (1 : ℤ) + Int.ofNat k := by
        simp [Int.ofNat_eq_natCast, add_comm]
      rw [hk, zpow_add, zpow_one, Homeomorph.mul_apply, ih, lineShiftHomeomorph_apply]
      push_cast; ring
  | negSucc k =>
    induction k with
    | zero => change p - 1 = p + ((-1 : ℤ) : ℝ); push_cast; ring
    | succ k ih =>
      have heq : Int.negSucc (k + 1) = -1 + Int.negSucc k := by omega
      rw [heq, zpow_add, zpow_neg_one, Homeomorph.mul_apply, ih]
      change (p + (Int.negSucc k : ℝ)) - 1 = _; push_cast; ring

/-- `lineShiftHomeomorph` has no fixed points on `ℝ`. -/
theorem fixedPoints_lineShiftHomeomorph :
    Function.fixedPoints (⇑lineShiftHomeomorph) = ∅ := by
  ext p; simp [Function.IsFixedPt]

/-- Forward iterates of `lineShiftHomeomorph` diverge to `+∞` for every `p : ℝ`. -/
theorem tendsto_zpow_lineShiftHomeomorph_atTop (p : ℝ) :
    Tendsto (fun k : ℕ ↦ (lineShiftHomeomorph ^ (k : ℤ)) p) atTop atTop := by
  simp only [lineShiftHomeomorph_zpow_apply, Int.cast_natCast]
  exact tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop

/-- Backward iterates of `lineShiftHomeomorph` diverge to `-∞` for every `p : ℝ`. -/
theorem tendsto_zpow_neg_lineShiftHomeomorph_atBot (p : ℝ) :
    Tendsto (fun k : ℕ ↦ (lineShiftHomeomorph ^ (-(k : ℤ))) p) atTop atBot := by
  have h : (fun k : ℕ ↦ (lineShiftHomeomorph ^ (-(k : ℤ))) p) = fun k : ℕ ↦ p + -(k : ℝ) := by
    ext k; rw [lineShiftHomeomorph_zpow_apply, Int.cast_neg, Int.cast_natCast]
  rw [h]
  exact tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

/-- Unit two-sphere `S² ⊆ ℝ³`. -/
abbrev UnitSphere2 : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma mem_unitSphere2_of_sq_sum {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    WithLp.toLp 2 ![x, y, z] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hsum : ‖![x, y, z] 0‖ ^ 2 + ‖![x, y, z] 1‖ ^ 2 + ‖![x, y, z] 2‖ ^ 2 = 1 := by
    have h0 : ‖![x, y, z] 0‖ ^ 2 = x ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    have h1 : ‖![x, y, z] 1‖ ^ 2 = y ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    have h2 : ‖![x, y, z] 2‖ ^ 2 = z ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    linarith
  change Real.sqrt (‖![x, y, z] 0‖ ^ 2 + ‖![x, y, z] 1‖ ^ 2 + ‖![x, y, z] 2‖ ^ 2) = 1
  rw [hsum, Real.sqrt_one]

/-- North pole `(0, 0, 1) ∈ S²` acting as the source `q_u` of the sphere limit dynamics. -/
def sphereNorthPole : UnitSphere2 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], mem_unitSphere2_of_sq_sum (by norm_num)⟩

/-- South pole `(0, 0, -1) ∈ S²` acting as the sink `q_s` of the sphere limit dynamics. -/
def sphereSouthPole : UnitSphere2 :=
  ⟨WithLp.toLp 2 ![0, 0, -1], mem_unitSphere2_of_sq_sum (by norm_num)⟩

/-- The north and south poles on `UnitSphere2` are distinct. -/
theorem sphereNorthPole_ne_sphereSouthPole : sphereNorthPole ≠ sphereSouthPole := by
  intro h; have h2 := congr_arg (fun p : UnitSphere2 ↦ p.1.ofLp 2) h
  norm_num [sphereNorthPole, sphereSouthPole] at h2

private lemma sq_sum_eq_one_of_mem_unitSphere2 (p : UnitSphere2) :
    (p.1.ofLp 0) ^ 2 + (p.1.ofLp 1) ^ 2 + (p.1.ofLp 2) ^ 2 = 1 := by
  have hp : ‖p.1‖ = 1 := by have h := p.2; rwa [Metric.mem_sphere, dist_zero_right] at h
  have hsq : ‖p.1‖ ^ 2 = 1 := by rw [hp, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
  simpa [Real.norm_eq_abs, sq_abs, add_assoc] using hsq
private lemma abs_coord_two_le_one (p : UnitSphere2) : |p.1.ofLp 2| ≤ 1 := by
  have h2 : (p.1.ofLp 2) ^ 2 ≤ 1 ^ 2 := by
    nlinarith [sq_sum_eq_one_of_mem_unitSphere2 p, sq_nonneg (p.1.ofLp 0), sq_nonneg (p.1.ofLp 1)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' h2 zero_le_one)
private lemma boost_denom_pos (t : ℝ) (p : UnitSphere2) :
    0 < Real.cosh t - p.1.ofLp 2 * Real.sinh t := by
  have hz := abs_coord_two_le_one p; have hcs := Real.cosh_sq_sub_sinh_sq t
  have hpos : 0 < Real.cosh t := Real.cosh_pos t
  have hlt : |p.1.ofLp 2 * Real.sinh t| < Real.cosh t := by
    rw [abs_mul]
    have hle := mul_le_mul_of_nonneg_right hz (abs_nonneg (Real.sinh t))
    have hsq : |Real.sinh t| ^ 2 < Real.cosh t ^ 2 := by rw [sq_abs]; linarith
    have hst : |Real.sinh t| < Real.cosh t := by nlinarith [abs_nonneg (Real.sinh t)]
    linarith
  linarith [le_abs_self (p.1.ofLp 2 * Real.sinh t)]

/-- Time-`t` north-to-south hyperbolic boost action on `UnitSphere2`. -/
def sphereBoostMap (t : ℝ) (p : UnitSphere2) : UnitSphere2 :=
  let d := Real.cosh t - p.1.ofLp 2 * Real.sinh t
  ⟨WithLp.toLp 2 ![p.1.ofLp 0 / d, p.1.ofLp 1 / d,
      (p.1.ofLp 2 * Real.cosh t - Real.sinh t) / d], mem_unitSphere2_of_sq_sum (by
    have hd : d ≠ 0 := (boost_denom_pos t p).ne'
    have hsum := sq_sum_eq_one_of_mem_unitSphere2 p; have hcs := Real.cosh_sq_sub_sinh_sq t
    field_simp [hd]; dsimp [d]; nlinarith)⟩

/-- Smooth north-to-south hyperbolic boost flow on `UnitSphere2`. -/
@[expose] def sphereNorthSouthFlow : Flow ℝ UnitSphere2 where
  toFun := sphereBoostMap
  cont' := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    rw [continuous_pi_iff]; intro i
    have hc (j : Fin 3) : Continuous (fun q : ℝ × UnitSphere2 ↦ q.2.1.ofLp j) :=
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp continuous_snd))
    have hd_cont : Continuous (fun q : ℝ × UnitSphere2 ↦
        Real.cosh q.1 - q.2.1.ofLp 2 * Real.sinh q.1) :=
      (Real.continuous_cosh.comp continuous_fst).sub
        ((hc 2).mul (Real.continuous_sinh.comp continuous_fst))
    have hd_ne (q : ℝ × UnitSphere2) := (boost_denom_pos q.1 q.2).ne'
    fin_cases i
    · exact (hc 0).div hd_cont hd_ne
    · exact (hc 1).div hd_cont hd_ne
    · exact (((hc 2).mul (Real.continuous_cosh.comp continuous_fst)).sub
        (Real.continuous_sinh.comp continuous_fst)).div hd_cont hd_ne
  map_add' t₁ t₂ p := by
    apply Subtype.ext; ext i
    have hd₂ := (boost_denom_pos t₂ p).ne'
    have hd₁ := (boost_denom_pos t₁ (sphereBoostMap t₂ p)).ne'
    have hd₁₂ := (boost_denom_pos (t₁ + t₂) p).ne'
    have hc2 : (sphereBoostMap t₂ p).1.ofLp 2 = (p.1.ofLp 2 * Real.cosh t₂ - Real.sinh t₂) /
        (Real.cosh t₂ - p.1.ofLp 2 * Real.sinh t₂) := rfl
    fin_cases i
    · change p.1.ofLp 0 / (Real.cosh (t₁ + t₂) - p.1.ofLp 2 * Real.sinh (t₁ + t₂)) =
        (p.1.ofLp 0 / (Real.cosh t₂ - p.1.ofLp 2 * Real.sinh t₂)) /
          (Real.cosh t₁ - (sphereBoostMap t₂ p).1.ofLp 2 * Real.sinh t₁)
      rw [div_eq_div_iff hd₁₂ hd₁, hc2]; field_simp [hd₂]; rw [Real.cosh_add, Real.sinh_add]; ring
    · change p.1.ofLp 1 / (Real.cosh (t₁ + t₂) - p.1.ofLp 2 * Real.sinh (t₁ + t₂)) =
        (p.1.ofLp 1 / (Real.cosh t₂ - p.1.ofLp 2 * Real.sinh t₂)) /
          (Real.cosh t₁ - (sphereBoostMap t₂ p).1.ofLp 2 * Real.sinh t₁)
      rw [div_eq_div_iff hd₁₂ hd₁, hc2]; field_simp [hd₂]; rw [Real.cosh_add, Real.sinh_add]; ring
    · change (p.1.ofLp 2 * Real.cosh (t₁ + t₂) - Real.sinh (t₁ + t₂)) /
          (Real.cosh (t₁ + t₂) - p.1.ofLp 2 * Real.sinh (t₁ + t₂)) =
        ((sphereBoostMap t₂ p).1.ofLp 2 * Real.cosh t₁ - Real.sinh t₁) /
          (Real.cosh t₁ - (sphereBoostMap t₂ p).1.ofLp 2 * Real.sinh t₁)
      rw [div_eq_div_iff hd₁₂ hd₁, hc2]; field_simp [hd₂]; rw [Real.cosh_add, Real.sinh_add]; ring
  map_zero' p := by apply Subtype.ext; ext i; fin_cases i <;> simp [sphereBoostMap]

@[simp, grind =]
theorem sphereNorthSouthFlow_apply (t : ℝ) (p : UnitSphere2) :
    sphereNorthSouthFlow t p = sphereBoostMap t p := rfl

/-- Time-one north–south homeomorphism on `UnitSphere2` induced by `sphereNorthSouthFlow`. -/
@[expose] def sphereNorthSouthHomeo : UnitSphere2 ≃ₜ UnitSphere2 :=
  sphereNorthSouthFlow.toHomeomorph 1

@[simp, grind =]
theorem sphereNorthSouthHomeo_apply (p : UnitSphere2) :
    sphereNorthSouthHomeo p = sphereBoostMap 1 p := rfl

@[simp, grind =]
theorem sphereNorthSouthHomeo_zpow_apply (n : ℤ) (p : UnitSphere2) :
    (sphereNorthSouthHomeo ^ n) p = sphereNorthSouthFlow (n : ℝ) p := by
  cases n with
  | ofNat k =>
    induction k with
    | zero =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, Homeomorph.one_apply,
        Int.cast_zero]; exact (sphereNorthSouthFlow.map_zero' p).symm
    | succ k ih =>
      rw [show Int.ofNat (k + 1) = (1 : ℤ) + Int.ofNat k by simp [Int.ofNat_eq_natCast, add_comm],
        zpow_add, zpow_one, Homeomorph.mul_apply, ih]
      change sphereNorthSouthFlow 1 (sphereNorthSouthFlow (Int.ofNat k : ℝ) p) = _
      rw [← sphereNorthSouthFlow.map_add]; push_cast; rfl
  | negSucc k =>
    induction k with
    | zero =>
      change (sphereNorthSouthFlow.toHomeomorph 1).symm p = sphereNorthSouthFlow ((-1 : ℤ) : ℝ) p
      simp [Flow.toHomeomorph]
    | succ k ih =>
      rw [show Int.negSucc (k + 1) = -1 + Int.negSucc k by omega,
        zpow_add, zpow_neg_one, Homeomorph.mul_apply, ih]
      change sphereNorthSouthFlow (-1) (sphereNorthSouthFlow (Int.negSucc k : ℝ) p) = _
      rw [← sphereNorthSouthFlow.map_add]; push_cast; rfl

private lemma eq_northPole_iff (p : UnitSphere2) : p = sphereNorthPole ↔ p.1.ofLp 2 = 1 := by
  refine ⟨fun h ↦ by subst h; rfl, fun hz ↦ ?_⟩
  have hsum := sq_sum_eq_one_of_mem_unitSphere2 p; rw [hz] at hsum
  have hx : p.1.ofLp 0 = 0 := by nlinarith [sq_nonneg (p.1.ofLp 0), sq_nonneg (p.1.ofLp 1)]
  have hy : p.1.ofLp 1 = 0 := by nlinarith [sq_nonneg (p.1.ofLp 0), sq_nonneg (p.1.ofLp 1)]
  apply Subtype.ext; ext i; fin_cases i <;> simp [sphereNorthPole, hx, hy, hz]
private lemma eq_southPole_iff (p : UnitSphere2) : p = sphereSouthPole ↔ p.1.ofLp 2 = -1 := by
  refine ⟨fun h ↦ by subst h; rfl, fun hz ↦ ?_⟩
  have hsum := sq_sum_eq_one_of_mem_unitSphere2 p; rw [hz] at hsum
  have hx : p.1.ofLp 0 = 0 := by nlinarith [sq_nonneg (p.1.ofLp 0), sq_nonneg (p.1.ofLp 1)]
  have hy : p.1.ofLp 1 = 0 := by nlinarith [sq_nonneg (p.1.ofLp 0), sq_nonneg (p.1.ofLp 1)]
  apply Subtype.ext; ext i; fin_cases i <;> simp [sphereSouthPole, hx, hy, hz]
private lemma sinh_one_pos : 0 < Real.sinh 1 := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  rw [Real.sinh_eq, Real.exp_neg]; linarith [inv_lt_one_of_one_lt₀ he]

/-- The fixed-point set of `sphereNorthSouthHomeo` consists precisely of `sphereNorthPole` and
`sphereSouthPole`. -/
theorem fixedPoints_sphereNorthSouthHomeo :
    Function.fixedPoints (⇑sphereNorthSouthHomeo) = {sphereNorthPole, sphereSouthPole} := by
  ext p; simp only [Function.mem_fixedPoints, Function.IsFixedPt, mem_insert_iff,
    mem_singleton_iff, eq_northPole_iff, eq_southPole_iff]
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · have h2 := congr_arg (fun q : UnitSphere2 ↦ q.1.ofLp 2) hfix
    change (p.1.ofLp 2 * Real.cosh 1 - Real.sinh 1) /
        (Real.cosh 1 - p.1.ofLp 2 * Real.sinh 1) = p.1.ofLp 2 at h2
    rw [div_eq_iff (boost_denom_pos 1 p).ne'] at h2
    exact sq_eq_one_iff.mp (by nlinarith [sinh_one_pos])
  · rintro (hz | hz)
    · rw [show p = sphereNorthPole from (eq_northPole_iff p).mpr hz]
      have hd : Real.cosh 1 - (1 : ℝ) * Real.sinh 1 ≠ 0 := by simp
      apply Subtype.ext; ext i; fin_cases i
      · simp [sphereBoostMap, sphereNorthPole]
      · simp [sphereBoostMap, sphereNorthPole]
      · change ((1 : ℝ) * Real.cosh 1 - Real.sinh 1) / (Real.cosh 1 - (1 : ℝ) * Real.sinh 1) = 1
        rw [div_eq_iff hd]; ring
    · rw [show p = sphereSouthPole from (eq_southPole_iff p).mpr hz]
      have hd : Real.cosh 1 - (-1 : ℝ) * Real.sinh 1 ≠ 0 := by simp
      apply Subtype.ext; ext i; fin_cases i
      · simp [sphereBoostMap, sphereSouthPole]
      · simp [sphereBoostMap, sphereSouthPole]
      · change ((-1 : ℝ) * Real.cosh 1 - Real.sinh 1) /
            (Real.cosh 1 - (-1 : ℝ) * Real.sinh 1) = -1
        rw [div_eq_iff hd]; ring

/-- Every point `p ≠ sphereNorthPole` on `S²` converges to `sphereSouthPole` under forward
iteration of `sphereNorthSouthHomeo`. -/
theorem tendsto_zpow_sphereNorthSouthHomeo_southPole {p : UnitSphere2}
    (hp : p ≠ sphereNorthPole) :
    Tendsto (fun k : ℕ ↦ (sphereNorthSouthHomeo ^ (k : ℤ)) p) atTop (𝓝 sphereSouthPole) := by
  have hz_lt : p.1.ofLp 2 < 1 :=
    lt_of_le_of_ne (abs_le.mp (abs_coord_two_le_one p)).2 (mt (eq_northPole_iff p).mpr hp)
  have h1z : 0 < 1 - p.1.ofLp 2 := by linarith
  simp only [sphereNorthSouthHomeo_zpow_apply, Int.cast_natCast, sphereNorthSouthFlow_apply]
  rw [tendsto_subtype_rng]
  refine ((PiLp.continuous_toLp 2 _).tendsto ![0, 0, -1]).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
  have hexp_neg : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hexp_atTop : Tendsto (fun k : ℕ ↦ Real.exp (k : ℝ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have hden_lim : Tendsto (fun k : ℕ ↦ (1 - p.1.ofLp 2) / 2 +
      (1 + p.1.ofLp 2) / 2 * Real.exp (-(k : ℝ)) ^ 2) atTop (𝓝 ((1 - p.1.ofLp 2) / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (hexp_neg.pow 2))
  have hden_atTop : Tendsto (fun k : ℕ ↦ Real.cosh (k : ℝ) - p.1.ofLp 2 * Real.sinh (k : ℝ))
      atTop atTop := by
    have heq : (fun k : ℕ ↦ Real.cosh (k : ℝ) - p.1.ofLp 2 * Real.sinh (k : ℝ)) =
        fun k : ℕ ↦ Real.exp (k : ℝ) * ((1 - p.1.ofLp 2) / 2 +
          (1 + p.1.ofLp 2) / 2 * Real.exp (-(k : ℝ)) ^ 2) := by
      ext k; rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
      field_simp [Real.exp_ne_zero (k : ℝ)]; ring
    rw [heq]; exact hexp_atTop.atTop_mul_pos (half_pos h1z) hden_lim
  fin_cases i
  · exact tendsto_const_nhds.div_atTop hden_atTop
  · exact tendsto_const_nhds.div_atTop hden_atTop
  · change Tendsto (fun k : ℕ ↦ (p.1.ofLp 2 * Real.cosh (k : ℝ) - Real.sinh (k : ℝ)) /
        (Real.cosh (k : ℝ) - p.1.ofLp 2 * Real.sinh (k : ℝ))) atTop (𝓝 (-1))
    have heq : (fun k : ℕ ↦ (p.1.ofLp 2 * Real.cosh (k : ℝ) - Real.sinh (k : ℝ)) /
          (Real.cosh (k : ℝ) - p.1.ofLp 2 * Real.sinh (k : ℝ))) =
        fun k : ℕ ↦ (-(1 - p.1.ofLp 2) / 2 + (1 + p.1.ofLp 2) / 2 * Real.exp (-(k : ℝ)) ^ 2) /
          ((1 - p.1.ofLp 2) / 2 + (1 + p.1.ofLp 2) / 2 * Real.exp (-(k : ℝ)) ^ 2) := by
      ext k; have hexp_ne : Real.exp (k : ℝ) ≠ 0 := Real.exp_ne_zero _
      rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
      have hnum : p.1.ofLp 2 * ((Real.exp (k : ℝ) + (Real.exp (k : ℝ))⁻¹) / 2) -
          (Real.exp (k : ℝ) - (Real.exp (k : ℝ))⁻¹) / 2 = Real.exp (k : ℝ) *
            (-(1 - p.1.ofLp 2) / 2 + (1 + p.1.ofLp 2) / 2 * ((Real.exp (k : ℝ))⁻¹) ^ 2) := by
        field_simp [hexp_ne]; ring
      have hden : (Real.exp (k : ℝ) + (Real.exp (k : ℝ))⁻¹) / 2 -
          p.1.ofLp 2 * ((Real.exp (k : ℝ) - (Real.exp (k : ℝ))⁻¹) / 2) = Real.exp (k : ℝ) *
            ((1 - p.1.ofLp 2) / 2 + (1 + p.1.ofLp 2) / 2 * ((Real.exp (k : ℝ))⁻¹) ^ 2) := by
        field_simp [hexp_ne]; ring
      rw [hnum, hden, mul_div_mul_left _ _ hexp_ne]
    have hnum_lim : Tendsto (fun k : ℕ ↦ -(1 - p.1.ofLp 2) / 2 +
        (1 + p.1.ofLp 2) / 2 * Real.exp (-(k : ℝ)) ^ 2) atTop (𝓝 (-(1 - p.1.ofLp 2) / 2)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (hexp_neg.pow 2))
    rw [heq, ← show (-(1 - p.1.ofLp 2) / 2) / ((1 - p.1.ofLp 2) / 2) = -1 by field_simp [h1z.ne']]
    exact hnum_lim.div hden_lim (half_pos h1z).ne'

private def sphereZFlipFun (q : UnitSphere2) : UnitSphere2 :=
  ⟨WithLp.toLp 2 ![q.1.ofLp 0, q.1.ofLp 1, -q.1.ofLp 2],
    mem_unitSphere2_of_sq_sum (by nlinarith [sq_sum_eq_one_of_mem_unitSphere2 q])⟩
private lemma continuous_sphereZFlipFun : Continuous sphereZFlipFun := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
  rw [continuous_pi_iff]; intro i
  have hc (j : Fin 3) : Continuous (fun q : UnitSphere2 ↦ q.1.ofLp j) :=
    (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  fin_cases i <;> [exact hc 0; exact hc 1; exact (hc 2).neg]
private def sphereZFlip : UnitSphere2 ≃ₜ UnitSphere2 where
  toFun := sphereZFlipFun
  invFun := sphereZFlipFun
  left_inv q := by apply Subtype.ext; ext i; fin_cases i <;> simp [sphereZFlipFun]
  right_inv q := by apply Subtype.ext; ext i; fin_cases i <;> simp [sphereZFlipFun]
  continuous_toFun := continuous_sphereZFlipFun
  continuous_invFun := continuous_sphereZFlipFun

/-- Every point `p ≠ sphereSouthPole` on `S²` converges to `sphereNorthPole` under backward
iteration of `sphereNorthSouthHomeo`. -/
theorem tendsto_zpow_neg_sphereNorthSouthHomeo_northPole {p : UnitSphere2}
    (hp : p ≠ sphereSouthPole) :
    Tendsto (fun k : ℕ ↦ (sphereNorthSouthHomeo ^ (-(k : ℤ))) p) atTop (𝓝 sphereNorthPole) := by
  have hflip_ne : sphereZFlip p ≠ sphereNorthPole := by
    intro h; apply hp; rw [eq_southPole_iff]
    have h2 := congr_arg (fun q : UnitSphere2 ↦ q.1.ofLp 2) h
    simp [sphereZFlip, sphereZFlipFun, sphereNorthPole] at h2; linarith
  have hconv := (sphereZFlip.continuous.tendsto sphereSouthPole).comp
    (tendsto_zpow_sphereNorthSouthHomeo_southPole hflip_ne)
  have hflip_south : sphereZFlip sphereSouthPole = sphereNorthPole := by
    apply Subtype.ext; ext i
    fin_cases i <;> simp [sphereZFlip, sphereZFlipFun, sphereSouthPole, sphereNorthPole]
  rw [hflip_south] at hconv; refine hconv.congr fun k ↦ ?_
  simp only [Function.comp_apply, sphereNorthSouthHomeo_zpow_apply, Int.cast_neg,
    Int.cast_natCast, sphereNorthSouthFlow_apply]
  apply Subtype.ext; ext i
  fin_cases i
  · change p.1.ofLp 0 / (Real.cosh (k : ℝ) - (-p.1.ofLp 2) * Real.sinh (k : ℝ)) =
      p.1.ofLp 0 / (Real.cosh (-(k : ℝ)) - p.1.ofLp 2 * Real.sinh (-(k : ℝ)))
    rw [Real.cosh_neg, Real.sinh_neg]; ring
  · change p.1.ofLp 1 / (Real.cosh (k : ℝ) - (-p.1.ofLp 2) * Real.sinh (k : ℝ)) =
      p.1.ofLp 1 / (Real.cosh (-(k : ℝ)) - p.1.ofLp 2 * Real.sinh (-(k : ℝ)))
    rw [Real.cosh_neg, Real.sinh_neg]; ring
  · change -(((-p.1.ofLp 2) * Real.cosh (k : ℝ) - Real.sinh (k : ℝ)) /
        (Real.cosh (k : ℝ) - (-p.1.ofLp 2) * Real.sinh (k : ℝ))) =
      (p.1.ofLp 2 * Real.cosh (-(k : ℝ)) - Real.sinh (-(k : ℝ))) /
        (Real.cosh (-(k : ℝ)) - p.1.ofLp 2 * Real.sinh (-(k : ℝ)))
    rw [Real.cosh_neg, Real.sinh_neg]; ring

/-- `lineShiftHomeomorph` (`x ↦ x + 1` on `ℝ`) is not uniformly two-sided expansive. -/
theorem not_isTwoSidedExpansive_lineShiftHomeomorph :
    ¬ Dynamics.IsTwoSidedExpansive lineShiftHomeomorph := by
  rw [Dynamics.isTwoSidedExpansive_iff]
  rintro ⟨c, hc⟩
  rw [Dynamics.isTwoSidedExpansiveWith_iff] at hc
  have hzero : (0 : ℝ) = c / 2 := hc.2 fun n ↦ by
    rw [lineShiftHomeomorph_zpow_apply, lineShiftHomeomorph_zpow_apply, Real.dist_eq,
      show (0 + (n : ℝ)) - (c / 2 + (n : ℝ)) = -(c / 2) by ring, abs_neg,
      abs_of_pos (half_pos hc.1)]
    linarith [hc.1]
  linarith [hc.1]

/-- `lineShiftHomeomorph` (`x ↦ x + 1` on `ℝ`) is `𝒞(ℝ)`-expansive via the decaying positive
continuous scale function `e(t) = 1 / (1 + t ^ 2)`. -/
theorem isCExpansive_lineShiftHomeomorph : IsCExpansive lineShiftHomeomorph := by
  let e : Dynamics.PositiveContinuousMap ℝ :=
    ⟨⟨fun t ↦ 1 / (1 + t ^ 2),
      continuous_const.div (continuous_const.add (continuous_pow 2))
        fun t ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)).ne'⟩,
     fun t ↦ one_div_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t))⟩
  refine isCExpansive_iff.mpr ⟨e, fun x y hxy ↦ ?_⟩
  by_contra hne
  set d : ℝ := |x - y|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (|x| + 1 / d + 1)
  have hxN_ge : 1 ≤ x + (N : ℝ) := by linarith [neg_le_abs x, one_div_pos.mpr hd_pos]
  have hgt_inv : 1 / d < 1 + (x + (N : ℝ)) ^ 2 := by
    have hsq : x + (N : ℝ) ≤ (x + (N : ℝ)) ^ 2 := by nlinarith
    linarith [neg_le_abs x]
  have hn := hxy (N : ℤ)
  rw [lineShiftHomeomorph_zpow_apply, lineShiftHomeomorph_zpow_apply, Real.dist_eq,
    show (x + ((N : ℤ) : ℝ)) - (y + ((N : ℤ) : ℝ)) = x - y by ring] at hn
  change d < 1 / (1 + (x + (N : ℝ)) ^ 2) at hn
  have hden_pos : 0 < 1 + (x + (N : ℝ)) ^ 2 := by positivity
  have hlt1 : 1 < (1 + (x + (N : ℝ)) ^ 2) * d := (div_lt_iff₀ hd_pos).mp hgt_inv
  have hlt2 : d * (1 + (x + (N : ℝ)) ^ 2) < 1 := (lt_div_iff₀ hden_pos).mp hn
  linarith

/-- `sphereNorthSouthHomeo` on `UnitSphere2` is neither `𝒞(S²)`-expansive nor uniformly
two-sided expansive, because equatorial pairs `(1, 0, 0)` and `(1 / √(1 + δ²), δ / √(1 + δ²), 0)`
remain within distance `< δ` under all `ℤ`-iterates. -/
theorem not_isCExpansive_and_not_isTwoSidedExpansive_sphereNorthSouthHomeo :
    ¬ IsCExpansive sphereNorthSouthHomeo ∧
      ¬ Dynamics.IsTwoSidedExpansive sphereNorthSouthHomeo := by
  have hnotC : ¬ IsCExpansive sphereNorthSouthHomeo := by
    rintro ⟨e, he⟩
    let p₀ : UnitSphere2 :=
      ⟨WithLp.toLp 2 ![1, 0, 0], mem_unitSphere2_of_sq_sum (by norm_num)⟩
    obtain ⟨q₀, -, hq₀⟩ := isCompact_univ.exists_isMinOn ⟨p₀, mem_univ p₀⟩
      e.continuous.continuousOn
    set δ : ℝ := min (e q₀) 1 / 2
    have hδ_pos : 0 < δ := div_pos (lt_min (e.pos q₀) zero_lt_one) (by norm_num)
    have hδ_lt : δ < e q₀ := (div_lt_self (lt_min (e.pos q₀) zero_lt_one) one_lt_two).trans_le
      (min_le_left _ _)
    set r : ℝ := Real.sqrt (1 + δ ^ 2)
    have hr_sq : r ^ 2 = 1 + δ ^ 2 := Real.sq_sqrt (by positivity)
    have hr_gt : 1 < r := by nlinarith [Real.sqrt_nonneg (1 + δ ^ 2), sq_pos_of_pos hδ_pos]
    have hr_ne : r ≠ 0 := (zero_lt_one.trans hr_gt).ne'
    let p₁ : UnitSphere2 :=
      ⟨WithLp.toLp 2 ![1 / r, δ / r, 0], mem_unitSphere2_of_sq_sum (by
        field_simp [hr_ne]
        linarith)⟩
    have hp_ne : p₀ ≠ p₁ := by
      intro h
      have h1 := congr_arg (fun q : UnitSphere2 ↦ q.1.ofLp 1) h
      change (0 : ℝ) = δ / r at h1
      have : 0 < δ / r := div_pos hδ_pos (zero_lt_one.trans hr_gt)
      linarith
    refine hp_ne (he fun n ↦ ?_)
    rw [sphereNorthSouthHomeo_zpow_apply, sphereNorthSouthHomeo_zpow_apply,
      sphereNorthSouthFlow_apply, sphereNorthSouthFlow_apply]
    set t : ℝ := (n : ℝ)
    have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hc_sq : 1 ≤ Real.cosh t ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq t, sq_nonneg (Real.sinh t)]
    have hdist_sq : dist (sphereBoostMap t p₀) (sphereBoostMap t p₁) ^ 2 ≤
        (2 - 2 / r) / Real.cosh t ^ 2 := by
      rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp only [sphereBoostMap, p₀, p₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_mul, sub_zero, zero_sub]
      have hd0 : dist ((1 : ℝ) / Real.cosh t) ((1 / r) / Real.cosh t) ^ 2 =
          (1 - 1 / r) ^ 2 / Real.cosh t ^ 2 := by
        rw [Real.dist_eq, sq_abs]; ring
      have hd1 : dist ((0 : ℝ) / Real.cosh t) ((δ / r) / Real.cosh t) ^ 2 =
          (δ / r) ^ 2 / Real.cosh t ^ 2 := by
        rw [Real.dist_eq, sq_abs]; ring
      have hd2 : dist ((-Real.sinh t) / Real.cosh t) ((-Real.sinh t) / Real.cosh t) ^ 2 = 0 := by
        rw [dist_self]; ring
      change dist ((1 : ℝ) / Real.cosh t) ((1 / r) / Real.cosh t) ^ 2 +
          dist ((0 : ℝ) / Real.cosh t) ((δ / r) / Real.cosh t) ^ 2 +
          dist ((-Real.sinh t) / Real.cosh t) ((-Real.sinh t) / Real.cosh t) ^ 2 ≤ _
      rw [hd0, hd1, hd2, add_zero]
      have hid : (1 - 1 / r) ^ 2 + (δ / r) ^ 2 = 2 - 2 / r := by
        field_simp [hr_ne]
        nlinarith [hr_sq]
      rw [← add_div, hid]
    have hnum_lt : 2 - 2 / r < δ ^ 2 := by
      have hmul : 2 * (r - 1) * (r + 1) < r * (r + 1) * δ ^ 2 := by
        have h2 : 2 * (r - 1) * (r + 1) = 2 * δ ^ 2 := by linarith [hr_sq]
        have hgt2 : 2 < r * (r + 1) := by nlinarith
        nlinarith [sq_pos_of_pos hδ_pos]
      have hrp : 0 < r + 1 := by linarith
      have hmul' : 2 * (r - 1) < r * δ ^ 2 := by nlinarith
      rw [← mul_lt_mul_iff_left₀ (zero_lt_one.trans hr_gt)]
      have hL : (2 - 2 / r) * r = 2 * (r - 1) := by field_simp [hr_ne]
      rw [hL]; linarith
    have hnum_pos : 0 < 2 - 2 / r :=
      sub_pos.mpr (by rw [div_lt_iff₀ (zero_lt_one.trans hr_gt)]; linarith)
    have hsq_lt : dist (sphereBoostMap t p₀) (sphereBoostMap t p₁) ^ 2 < δ ^ 2 :=
      hdist_sq.trans_lt ((div_le_self hnum_pos.le hc_sq).trans_lt hnum_lt)
    have hdist_lt : dist (sphereBoostMap t p₀) (sphereBoostMap t p₁) < δ := by
      nlinarith [dist_nonneg (x := sphereBoostMap t p₀) (y := sphereBoostMap t p₁)]
    exact hdist_lt.trans (hδ_lt.trans_le (hq₀ (mem_univ _)))
  exact ⟨hnotC, fun htwo ↦ hnotC (isCExpansive_of_isTwoSidedExpansive htwo)⟩

end Papers.arxiv_2204_06649
