module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Geometric Approach For
   Majorizing Measures", arXiv:2208.03398, https://arxiv.org/abs/2208.03398. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03398.Defs
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Volume Ratio Bounds Between a Set and Its Convex Hull

This module formalizes Section 2 of Shih-Yu Chang, *Geometric Approach For Majorizing Measures*
(`arXiv:2208.03398`, `GeometricApproach_GC_v2.tex`), using only standard Lean axioms.

## Main declarations

- `volRatio_ge_one`, `volRatio_eq_one_of_convex`, `lemma1_vol_ratio_polyhedra`: volume ratio bounds
  for compact sets with non-empty interior and compact connected polyhedra, with non-vacuity
  witness `nonconvex_polyhedron_witness`.
- `disproof_thm_rev_BM_inequality`, `disproof_thm_rev_BM_inequality_forall_maps`, and
  `disproof_thm_rev_BM_inequality_m_one`: general scaling disproofs of the literal
  arbitrary-exponent reverse Brunn–Minkowski statement whenever `1 ≤ n`, `1 ≤ m`, and `m ≠ n`
  (including across all volume-preserving linear maps on `B₀`).
- `thm_rev_BM_inequality_repaired_dim` and `thm_rev_BM_inequality_repaired_convex_comb`: sharp
  repairs for the dimensional exponent `m = n` and for convex combinations at `m = 1`
  (`s + t = 1`).
- `volume_le_volume_minkowskiAvg`, `exists_uniform_betaRatio_bound`, `lemma2_vol_minkowskiAvg_le`,
  `lemma3_vol_ratio_general`, and `nonconvex_minkowskiAvg_witness`: Brunn–Minkowski volume
  monotonicity, uniform circumscribed-ratio boundedness, iterative Minkowski-average bounds,
  general volume-ratio bound, and non-convex witness achieving its convex hull in two steps.

## Source correspondence

- `\label{lma:vol ratio polyhedra}` (`GeometricApproach_GC_v2.tex:185-204`):
  `lemma1_vol_ratio_polyhedra` (strictly generalized by `volRatio_ge_one` and
  `volRatio_eq_one_of_convex` without connectedness).
- `\label{thm:rev-BM Inequality}` (`GeometricApproach_GC_v2.tex:226-253`): disproved literally by
  `disproof_thm_rev_BM_inequality`, `disproof_thm_rev_BM_inequality_forall_maps`, and
  `disproof_thm_rev_BM_inequality_m_one`, and sharply repaired by
  `thm_rev_BM_inequality_repaired_dim` and `thm_rev_BM_inequality_repaired_convex_comb`.
- `\label{lma:vol A k relation}` (`GeometricApproach_GC_v2.tex:264-300`):
  `lemma2_vol_minkowskiAvg_le`.
- `\label{lma:vol ratio general}` (`GeometricApproach_GC_v2.tex:304-319`):
  `lemma3_vol_ratio_general`.

## Mathematical notes

Theorem 1 (`\label{thm:rev-BM Inequality}`, `GeometricApproach_GC_v2.tex:226-236`) and Eq. (7)
(`GeometricApproach_GC_v2.tex:213`) write an arbitrary exponent `1 / m` in place of `1 / n`,
which fails by scaling whenever `m ≠ n` (including `m = 1`, `n ≥ 2` as invoked in Lemma 2). Both
the dimensional `m = n` form and the `m = 1`, `s + t = 1` convex-combination form needed by
Lemmas 2 and 3 are proved here. See `README.md#formalization-notes`.
-/

open scoped Pointwise NNReal ENNReal
open MeasureTheory Metric Set

namespace Papers.arxiv_2208_03398

private lemma volume_real_closedBall_eq {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r) =
      r ^ n * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h1 : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [Measure.addHaar_closedBall volume 0 zero_le_one]
    simp
  rw [Measure.real, Measure.real, h1, Measure.addHaar_closedBall volume c hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr n)]

private lemma smul_closedBall_add_smul_closedBall_subset {n : ℕ}
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) {s t r₁ r₂ : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s • closedBall c₁ r₁ + t • closedBall c₂ r₂ ⊆
      closedBall (s • c₁ + t • c₂) (s * r₁ + t * r₂) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  rw [mem_closedBall, dist_eq_norm] at hx hy ⊢
  have hsub : (s • x + t • y) - (s • c₁ + t • c₂) = s • (x - c₁) + t • (y - c₂) := by
    rw [smul_sub, smul_sub]
    abel
  rw [hsub]
  calc
    ‖s • (x - c₁) + t • (y - c₂)‖
      ≤ ‖s • (x - c₁)‖ + ‖t • (y - c₂)‖ := norm_add_le _ _
    _ = s * ‖x - c₁‖ + t * ‖y - c₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    _ ≤ s * r₁ + t * r₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)

private lemma smul_closedBall_zero_add_eq {n : ℕ} {s : ℝ} (hs : 0 < s) :
    s • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 +
        s • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * s) := by
  apply Subset.antisymm
  · have h := smul_closedBall_add_smul_closedBall_subset
      (0 : EuclideanSpace ℝ (Fin n)) 0 (r₁ := 1) (r₂ := 1) hs.le hs.le
    simpa [two_mul] using h
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    let y : EuclideanSpace ℝ (Fin n) := (2 * s)⁻¹ • x
    have hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        (2 * s)⁻¹ * ‖x‖ ≤ (2 * s)⁻¹ * (2 * s) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    refine ⟨s • y, smul_mem_smul_set hy, s • y, smul_mem_smul_set hy, ?_⟩
    change s • ((2 * s)⁻¹ • x) + s • ((2 * s)⁻¹ • x) = x
    rw [smul_smul, ← add_smul]
    have hcoeff : s * (2 * s)⁻¹ + s * (2 * s)⁻¹ = 1 := by
      field_simp [hs.ne']
      ring
    rw [hcoeff, one_smul]

private lemma isCompact_linearEquiv_image {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) :
    IsCompact (ρ '' A) :=
  hA.image ρ.toContinuousLinearEquiv.continuous

private lemma interior_nonempty_linearEquiv_image {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : (interior A).Nonempty) :
    (interior (ρ '' A)).Nonempty := by
  rcases hA with ⟨x, hx⟩
  have heq : interior (ρ '' A) = ρ.toContinuousLinearEquiv.toHomeomorph '' interior A := by
    simpa using (ρ.toContinuousLinearEquiv.toHomeomorph.image_interior A).symm
  rw [heq]
  exact ⟨ρ x, x, hx, rfl⟩

private def rect2D (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a ≤ x 0 ∧ x 0 ≤ b ∧ c ≤ x 1 ∧ x 1 ≤ d}

private lemma isConvexPolyhedron_rect2D (a b c d : ℝ) :
    TauCeti.IsConvexPolyhedron (rect2D a b c d) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).toContinuousAffineMap
  let p1 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).toContinuousAffineMap
  let g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) :=
    ![ContinuousAffineMap.const ℝ _ a - p0,
      p0 - ContinuousAffineMap.const ℝ _ b,
      ContinuousAffineMap.const ℝ _ c - p1,
      p1 - ContinuousAffineMap.const ℝ _ d]
  have hEq : rect2D a b c d = {x | ∀ i : Fin 4, g i x ≤ 0} := by
    ext x
    constructor
    · rintro ⟨h0l, h0u, h1l, h1u⟩ i
      fin_cases i <;> simp [g, p0, p1] <;> linarith
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      simp [g, p0, p1] at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma isCompact_rect2D (a b c d : ℝ) :
    IsCompact (rect2D a b c d) := by
  let R : ℝ := max |a| |b| + max |c| |d|
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).of_isClosed_subset
    (isConvexPolyhedron_rect2D a b c d).isClosed ?_
  intro x hx
  rcases hx with ⟨h0l, h0u, h1l, h1u⟩
  rw [mem_closedBall_zero_iff]
  have hx0 : |x 0| ≤ max |a| |b| := by
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left |a| |b|)) (le_trans (neg_abs_le a) h0l)
    · exact le_trans h0u (le_trans (le_abs_self b) (le_max_right |a| |b|))
  have hx1 : |x 1| ≤ max |c| |d| := by
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left |c| |d|)) (le_trans (neg_abs_le c) h1l)
    · exact le_trans h1u (le_trans (le_abs_self d) (le_max_right |c| |d|))
  have hnorm : ‖x‖ ≤ |x 0| + |x 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  linarith

private lemma rpow_pow_inv_nat {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ n) ^ ((1 : ℝ) / (n : ℝ)) = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hn0, Real.rpow_one]

public section

/-- For any compact subset `T` of `ℝ^n` with non-empty interior, its volume ratio is at least `1`
and `Vol_n(conv T) = R(T) · Vol_n(T)`. -/
theorem volRatio_ge_one {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_comp : IsCompact T) (hT_int : (interior T).Nonempty) :
    1 ≤ volRatio T ∧ volume.real (convexHull ℝ T) = volRatio T * volume.real T := by
  have hpos : 0 < volume.real T := volume_real_pos_of_interior_nonempty hT_comp hT_int
  have hfin : volume (convexHull ℝ T) ≠ ⊤ :=
    (isCompact_convexHull_euclidean hT_comp).measure_lt_top.ne
  have hle : volume.real T ≤ volume.real (convexHull ℝ T) := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono hfin (measure_mono (subset_convexHull ℝ T))
  rw [volRatio_def]
  exact ⟨(one_le_div hpos).mpr hle, (div_mul_cancel₀ _ hpos.ne').symm⟩

/-- For any compact convex subset `T` of `ℝ^n` with non-empty interior, its volume ratio equals
`1`. -/
theorem volRatio_eq_one_of_convex {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_comp : IsCompact T) (hT_int : (interior T).Nonempty) (hT_conv : Convex ℝ T) :
    volRatio T = 1 := by
  have hpos : 0 < volume.real T := volume_real_pos_of_interior_nonempty hT_comp hT_int
  rw [volRatio_def, hT_conv.convexHull_eq, div_self hpos.ne']

/-- Volume ratio formula and basic properties for a compact, connected polyhedron with non-empty
interior in `ℝ^n`. -/
theorem lemma1_vol_ratio_polyhedra {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_poly : IsCompactPolyhedron T) (_hT_conn : IsConnected T)
    (hT_int : (interior T).Nonempty) :
    volRatio T = volume.real (convexHull ℝ T) / volume.real T ∧
      1 ≤ volRatio T ∧
      (Convex ℝ T → volRatio T = 1) := by
  have hcomp : IsCompact T := hT_poly.isCompact
  exact ⟨volRatio_def T, (volRatio_ge_one hcomp hT_int).1,
    fun hconv ↦ volRatio_eq_one_of_convex hcomp hT_int hconv⟩

/-- Explicit non-convex L-shaped compact connected polyhedron in `ℝ^2` with non-empty interior
and strictly greater than `1` volume ratio (joint non-vacuity witness). -/
theorem nonconvex_polyhedron_witness :
    ∃ T : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompactPolyhedron T ∧ IsConnected T ∧ (interior T).Nonempty ∧
        ¬ Convex ℝ T ∧ 1 < volRatio T := by
  let P₁ : Set (EuclideanSpace ℝ (Fin 2)) := rect2D 0 2 0 1
  let P₂ : Set (EuclideanSpace ℝ (Fin 2)) := rect2D 0 1 0 2
  let T : Set (EuclideanSpace ℝ (Fin 2)) := P₁ ∪ P₂
  have hT_int : (interior T).Nonempty := by
    let c : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)]
    refine ⟨c, mem_interior.mpr ⟨ball c (1 / 4), ?_, isOpen_ball, mem_ball_self (by norm_num)⟩⟩
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have h0 : |x 0 - 1 / 2| < 1 / 4 :=
      lt_of_le_of_lt (by simpa [c] using PiLp.norm_apply_le (x - c) (0 : Fin 2)) hx
    have h1 : |x 1 - 1 / 2| < 1 / 4 :=
      lt_of_le_of_lt (by simpa [c] using PiLp.norm_apply_le (x - c) (1 : Fin 2)) hx
    rw [abs_lt] at h0 h1
    left
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨T, ?_, ?_, hT_int, ?_, ?_⟩
  · rw [isCompactPolyhedron_iff]
    refine ⟨2, ![P₁, P₂], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨isConvexPolyhedron_rect2D 0 2 0 1, isCompact_rect2D 0 2 0 1⟩
      · exact ⟨isConvexPolyhedron_rect2D 0 1 0 2, isCompact_rect2D 0 1 0 2⟩
    · ext x
      simp [T, Fin.exists_fin_two]
  · have h0P1 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P₁ := by
      simp [P₁, rect2D]
    have h0P2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P₂ := by
      simp [P₂, rect2D]
    have hc1 : IsConnected P₁ := (isConvexPolyhedron_rect2D 0 2 0 1).convex.isConnected ⟨0, h0P1⟩
    have hc2 : IsConnected P₂ := (isConvexPolyhedron_rect2D 0 1 0 2).convex.isConnected ⟨0, h0P2⟩
    exact IsConnected.union ⟨0, h0P1, h0P2⟩ hc1 hc2
  · intro hconv
    let u : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), (1 : ℝ)]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), (2 : ℝ)]
    have hu : u ∈ T := Or.inl ⟨by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u]⟩
    have hv : v ∈ T := Or.inr ⟨by norm_num [v], by norm_num [v], by norm_num [v], by norm_num [v]⟩
    have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ T :=
      hconv hu hv (by norm_num) (by norm_num) (by norm_num)
    rcases hmid with h1 | h2
    · have := h1.2.2.2
      simp [u, v] at this
      linarith
    · have := h2.2.1
      simp [u, v] at this
      linarith
  · have hT_comp : IsCompact T := (isCompact_rect2D 0 2 0 1).union (isCompact_rect2D 0 1 0 2)
    let q : EuclideanSpace ℝ (Fin 2) := !₂[(5 / 4 : ℝ), (5 / 4 : ℝ)]
    let B : Set (EuclideanSpace ℝ (Fin 2)) := ball q (1 / 8)
    have hB_disj : Disjoint T B := by
      rw [Set.disjoint_left]
      intro x hxT hxB
      rw [mem_ball, dist_eq_norm] at hxB
      have h0 : |x 0 - 5 / 4| < 1 / 8 :=
        lt_of_le_of_lt (by simpa [q] using PiLp.norm_apply_le (x - q) (0 : Fin 2)) hxB
      have h1 : |x 1 - 5 / 4| < 1 / 8 :=
        lt_of_le_of_lt (by simpa [q] using PiLp.norm_apply_le (x - q) (1 : Fin 2)) hxB
      rw [abs_lt] at h0 h1
      rcases hxT with hP1 | hP2
      · linarith [hP1.2.2.2]
      · linarith [hP2.2.1]
    have hB_sub : B ⊆ convexHull ℝ T := by
      intro x hxB
      rw [mem_ball, dist_eq_norm] at hxB
      have h0 : |x 0 - 5 / 4| < 1 / 8 :=
        lt_of_le_of_lt (by simpa [q] using PiLp.norm_apply_le (x - q) (0 : Fin 2)) hxB
      have h1 : |x 1 - 5 / 4| < 1 / 8 :=
        lt_of_le_of_lt (by simpa [q] using PiLp.norm_apply_le (x - q) (1 : Fin 2)) hxB
      rw [abs_lt] at h0 h1
      let u : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), (1 : ℝ)]
      let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), (2 : ℝ)]
      let w : EuclideanSpace ℝ (Fin 2) := 0
      have hu : u ∈ convexHull ℝ T := subset_convexHull ℝ T
        (Or.inl ⟨by norm_num [u], by norm_num [u], by norm_num [u], by norm_num [u]⟩)
      have hv : v ∈ convexHull ℝ T := subset_convexHull ℝ T
        (Or.inr ⟨by norm_num [v], by norm_num [v], by norm_num [v], by norm_num [v]⟩)
      have hw : w ∈ convexHull ℝ T := subset_convexHull ℝ T (Or.inl (by simp [w, P₁, rect2D]))
      let a : ℝ := (2 * x 0 - x 1) / 3
      let b : ℝ := (2 * x 1 - x 0) / 3
      let c₀ : ℝ := 1 - (x 0 + x 1) / 3
      have ha : 0 ≤ a := by dsimp [a]; linarith
      have hb : 0 ≤ b := by dsimp [b]; linarith
      have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; linarith
      have habc : a + b + c₀ = 1 := by dsimp [a, b, c₀]; ring
      have hcm : (Finset.univ : Finset (Fin 3)).centerMass ![a, b, c₀] ![u, v, w] ∈
          convexHull ℝ T := by
        refine Convex.centerMass_mem (convex_convexHull ℝ T) ?_ ?_ ?_
        · intro i _
          fin_cases i <;> assumption
        · simp [Fin.sum_univ_three, habc]
        · intro i _
          fin_cases i <;> assumption
      have hx_eq : (Finset.univ : Finset (Fin 3)).centerMass ![a, b, c₀] ![u, v, w] = x := by
        have hsum : ∑ i : Fin 3, (![a, b, c₀] : Fin 3 → ℝ) i = 1 := by
          simp [Fin.sum_univ_three, habc]
        rw [Finset.centerMass, hsum, inv_one, one_smul, Fin.sum_univ_three]
        ext i
        fin_cases i <;> simp [a, b, c₀, u, v, w] <;> ring
      rwa [hx_eq] at hcm
    have hpos_T : 0 < volume.real T := volume_real_pos_of_interior_nonempty hT_comp hT_int
    have hpos_B : 0 < volume.real B := by
      have hB_pos : 0 < volume B := isOpen_ball.measure_pos volume ⟨q, mem_ball_self (by norm_num)⟩
      have hB_fin : volume B ≠ ⊤ :=
        ne_top_of_le_ne_top (isCompact_closedBall q (1 / 8)).measure_lt_top.ne
          (measure_mono ball_subset_closedBall)
      exact ENNReal.toReal_pos hB_pos.ne' hB_fin
    have hfin_hull : volume (convexHull ℝ T) ≠ ⊤ :=
      (isCompact_convexHull_euclidean hT_comp).measure_lt_top.ne
    have hlt : volume.real T < volume.real (convexHull ℝ T) := by
      have hadd : volume.real T + volume.real B ≤ volume.real (convexHull ℝ T) := by
        have hfinT : volume T ≠ ⊤ := hT_comp.measure_lt_top.ne
        have hfinB : volume B ≠ ⊤ :=
          ne_top_of_le_ne_top (isCompact_closedBall q (1 / 8)).measure_lt_top.ne
            (measure_mono ball_subset_closedBall)
        rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_add hfinT hfinB,
          ← measure_union hB_disj isOpen_ball.measurableSet]
        exact ENNReal.toReal_mono hfin_hull
          (measure_mono (union_subset (subset_convexHull ℝ T) hB_sub))
      linarith
    rw [volRatio_def, one_lt_div hpos_T]
    exact hlt

/-- Disproof of the literal arbitrary-exponent reverse Brunn–Minkowski statement whenever
`1 ≤ n`, `1 ≤ m`, and `m ≠ n`: for any constant `C₁`, unit balls with `s = t > 0` violate the
claimed inequality by scaling. -/
theorem disproof_thm_rev_BM_inequality {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≠ n)
    (C₁ : ℝ) :
    ∃ (A B : Set (EuclideanSpace ℝ (Fin n)))
      (ρ ϱ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (s t : ℝ),
      IsCompact A ∧ (interior A).Nonempty ∧ IsCompact B ∧ (interior B).Nonempty ∧
      IsVolumePreservingLinear ρ ∧ IsVolumePreservingLinear ϱ ∧
      0 < s ∧ 0 < t ∧
      (volume.real (s • (ρ '' A) + t • (ϱ '' B))) ^ ((1 : ℝ) / (m : ℝ)) >
        C₁ * (s * (betaRatio (ρ '' A) * volume.real (ρ '' A)) ^ ((1 : ℝ) / (m : ℝ)) +
          t * (betaRatio (ϱ '' B) * volume.real (ϱ '' B)) ^ ((1 : ℝ) / (m : ℝ))) := by
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 1
  let idE : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hα : (n : ℝ) / (m : ℝ) - 1 ≠ 0 := by
    intro h
    have h1 : (n : ℝ) / (m : ℝ) = 1 := sub_eq_zero.mp h
    have h2 : (n : ℝ) = (m : ℝ) := (div_eq_one_iff_eq hm_pos.ne').mp h1
    exact hmn (Nat.cast_injective h2).symm
  let M : ℝ := max C₁ 0 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hCM : C₁ < M := by
    dsimp [M]
    linarith [le_max_left C₁ 0]
  let u : ℝ := M ^ (((n : ℝ) / (m : ℝ) - 1)⁻¹)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hM_pos _
  let s : ℝ := u / 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hB₀_comp : IsCompact B₀ := isCompact_closedBall 0 1
  have hB₀_int : (interior B₀).Nonempty :=
    ⟨0, mem_interior.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, mem_ball_self zero_lt_one⟩⟩
  refine ⟨B₀, B₀, idE, idE, s, s, hB₀_comp, hB₀_int, hB₀_comp, hB₀_int,
    isVolumePreservingLinear_refl n, isVolumePreservingLinear_refl n, hs_pos, hs_pos, ?_⟩
  have hid : idE '' B₀ = B₀ := by
    ext x
    simp [idE]
  rw [hid, betaRatio_closedBall hn 0 zero_lt_one, one_mul]
  have hsum : s • B₀ + s • B₀ = closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * s) :=
    smul_closedBall_zero_add_eq hs_pos
  rw [hsum, volume_real_closedBall_eq 0 (by positivity)]
  set ω : ℝ := volume.real B₀
  have hω_pos : 0 < ω := volume_real_pos_of_interior_nonempty hB₀_comp hB₀_int
  have hωp_pos : 0 < ω ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hω_pos _
  have h2s : 2 * s = u := by dsimp [s]; ring
  rw [h2s]
  have hlhs : (u ^ n * ω) ^ ((1 : ℝ) / (m : ℝ)) =
      u ^ ((n : ℝ) / (m : ℝ)) * ω ^ ((1 : ℝ) / (m : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hω_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le,
      mul_one_div]
  rw [hlhs]
  have hrhs : C₁ * (s * ω ^ ((1 : ℝ) / (m : ℝ)) + s * ω ^ ((1 : ℝ) / (m : ℝ))) =
      (C₁ * u) * ω ^ ((1 : ℝ) / (m : ℝ)) := by
    dsimp [s]
    ring
  rw [hrhs, gt_iff_lt]
  refine mul_lt_mul_of_pos_right ?_ hωp_pos
  have hu_pow : u ^ ((n : ℝ) / (m : ℝ)) = M * u := by
    have hexp : (n : ℝ) / (m : ℝ) = ((n : ℝ) / (m : ℝ) - 1) + 1 := by ring
    rw [hexp, Real.rpow_add hu_pos, Real.rpow_one]
    have hpow : u ^ ((n : ℝ) / (m : ℝ) - 1) = M := by
      dsimp [u]
      rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hα, Real.rpow_one]
    rw [hpow]
  rw [hu_pow]
  exact mul_lt_mul_of_pos_right hCM hu_pos

/-- Stronger scaling disproof of the literal `1/m` reverse Brunn–Minkowski inequality for
`1 ≤ m` and `m ≠ n`: taking `A = B = closedBall 0 1`, the inequality fails for *every* pair of
volume-preserving linear maps `ρ, ϱ` for suitably chosen `s = t > 0`. -/
theorem disproof_thm_rev_BM_inequality_forall_maps {n m : ℕ} (hm : 1 ≤ m)
    (hmn : m ≠ n) (C₁ : ℝ) :
    ∃ (A B : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact A ∧ (interior A).Nonempty ∧ IsCompact B ∧ (interior B).Nonempty ∧
      ∀ (ρ ϱ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
        IsVolumePreservingLinear ρ → IsVolumePreservingLinear ϱ →
        ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
          (volume.real (s • (ρ '' A) + t • (ϱ '' B))) ^ ((1 : ℝ) / (m : ℝ)) >
            C₁ * (s * (betaRatio (ρ '' A) * volume.real (ρ '' A)) ^ ((1 : ℝ) / (m : ℝ)) +
              t * (betaRatio (ϱ '' B) * volume.real (ϱ '' B)) ^ ((1 : ℝ) / (m : ℝ))) := by
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 1
  have hB₀_comp : IsCompact B₀ := isCompact_closedBall 0 1
  have hB₀_int : (interior B₀).Nonempty :=
    ⟨0, mem_interior.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, mem_ball_self zero_lt_one⟩⟩
  refine ⟨B₀, B₀, hB₀_comp, hB₀_int, hB₀_comp, hB₀_int, fun ρ ϱ hρ hϱ ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hα : (n : ℝ) / (m : ℝ) - 1 ≠ 0 := by
    intro h
    have h1 : (n : ℝ) / (m : ℝ) = 1 := sub_eq_zero.mp h
    have h2 : (n : ℝ) = (m : ℝ) := (div_eq_one_iff_eq hm_pos.ne').mp h1
    exact hmn (Nat.cast_injective h2).symm
  set ω : ℝ := volume.real B₀
  have hω_pos : 0 < ω := volume_real_pos_of_interior_nonempty hB₀_comp hB₀_int
  have hωp_pos : 0 < ω ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hω_pos _
  let K : ℝ := C₁ * ((betaRatio (ρ '' B₀) * volume.real (ρ '' B₀)) ^ ((1 : ℝ) / (m : ℝ)) +
    (betaRatio (ϱ '' B₀) * volume.real (ϱ '' B₀)) ^ ((1 : ℝ) / (m : ℝ)))
  let M : ℝ := (max K 0 + 1) / ω ^ ((1 : ℝ) / (m : ℝ))
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let s : ℝ := M ^ (((n : ℝ) / (m : ℝ) - 1)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hM_pos _
  refine ⟨s, s, hs_pos, hs_pos, ?_⟩
  have hρ_comp : IsCompact (ρ '' B₀) := isCompact_linearEquiv_image ρ hB₀_comp
  have hϱ_comp : IsCompact (ϱ '' B₀) := isCompact_linearEquiv_image ϱ hB₀_comp
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ s • (ϱ '' B₀) := by
    refine ⟨0, ⟨0, mem_closedBall_self zero_le_one, map_zero ϱ⟩, smul_zero s⟩
  have hsub : s • (ρ '' B₀) ⊆ s • (ρ '' B₀) + s • (ϱ '' B₀) := fun x hx ↦
    ⟨x, hx, 0, h0_mem, add_zero x⟩
  have hsum_fin : volume (s • (ρ '' B₀) + s • (ϱ '' B₀)) ≠ ⊤ :=
    ((hρ_comp.smul s).add (hϱ_comp.smul s)).measure_lt_top.ne
  have hvol_smul : volume (s • (ρ '' B₀)) = ENNReal.ofReal (s ^ n) * volume B₀ := by
    rw [Measure.addHaar_smul_of_nonneg volume hs_pos.le, finrank_euclideanSpace_fin,
      isVolumePreservingLinear_iff.mp hρ B₀]
  have hvol_real_smul : volume.real (s • (ρ '' B₀)) = s ^ n * ω := by
    have hfin : volume B₀ ≠ ⊤ := hB₀_comp.measure_lt_top.ne
    have h1 := congrArg ENNReal.toReal hvol_smul
    simpa [Measure.real, ω, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs_pos.le n)]
      using h1
  have hvol_ge : s ^ n * ω ≤ volume.real (s • (ρ '' B₀) + s • (ϱ '' B₀)) := by
    rw [← hvol_real_smul, Measure.real, Measure.real]
    exact ENNReal.toReal_mono hsum_fin (measure_mono hsub)
  have hlhs_ge : (s ^ n * ω) ^ ((1 : ℝ) / (m : ℝ)) ≤
      (volume.real (s • (ρ '' B₀) + s • (ϱ '' B₀))) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hvol_ge (by positivity)
  have hlhs_eq : (s ^ n * ω) ^ ((1 : ℝ) / (m : ℝ)) =
      s ^ ((n : ℝ) / (m : ℝ)) * ω ^ ((1 : ℝ) / (m : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hω_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le,
      mul_one_div]
  have hs_pow : s ^ ((n : ℝ) / (m : ℝ)) = M * s := by
    have hexp : (n : ℝ) / (m : ℝ) = ((n : ℝ) / (m : ℝ) - 1) + 1 := by ring
    rw [hexp, Real.rpow_add hs_pos, Real.rpow_one]
    have hpow : s ^ ((n : ℝ) / (m : ℝ) - 1) = M := by
      dsimp [s]
      rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hα, Real.rpow_one]
    rw [hpow]
  have hrhs_eq :
      C₁ * (s * (betaRatio (ρ '' B₀) * volume.real (ρ '' B₀)) ^ ((1 : ℝ) / (m : ℝ)) +
        s * (betaRatio (ϱ '' B₀) * volume.real (ϱ '' B₀)) ^ ((1 : ℝ) / (m : ℝ))) = K * s := by
    dsimp [K]
    ring
  have hstrict : K * s < (max K 0 + 1) * s :=
    mul_lt_mul_of_pos_right (by linarith [le_max_left K 0]) hs_pos
  have hMω : M * ω ^ ((1 : ℝ) / (m : ℝ)) = max K 0 + 1 := by
    dsimp [M]
    exact div_mul_cancel₀ _ hωp_pos.ne'
  rw [hrhs_eq, gt_iff_lt]
  refine lt_of_lt_of_le ?_ hlhs_ge
  rw [hlhs_eq, hs_pow, show M * s * ω ^ ((1 : ℝ) / (m : ℝ)) = (M * ω ^ ((1 : ℝ) / (m : ℝ))) * s
    by ring, hMω]
  exact hstrict

/-- Specialization of the reverse Brunn–Minkowski disproof to exponent `m = 1` for any dimension
`n ≥ 2`. -/
theorem disproof_thm_rev_BM_inequality_m_one {n : ℕ} (hn : 2 ≤ n) (C₁ : ℝ) :
    ∃ (A B : Set (EuclideanSpace ℝ (Fin n)))
      (ρ ϱ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (s t : ℝ),
      IsCompact A ∧ (interior A).Nonempty ∧ IsCompact B ∧ (interior B).Nonempty ∧
      IsVolumePreservingLinear ρ ∧ IsVolumePreservingLinear ϱ ∧
      0 < s ∧ 0 < t ∧
      volume.real (s • (ρ '' A) + t • (ϱ '' B)) >
        C₁ * (s * (betaRatio (ρ '' A) * volume.real (ρ '' A)) +
          t * (betaRatio (ϱ '' B) * volume.real (ϱ '' B))) := by
  rcases disproof_thm_rev_BM_inequality (by omega : 1 ≤ n) (le_refl 1) (by omega) C₁ with
    ⟨A, B, ρ, ϱ, s, t, hA, hAi, hB, hBi, hρ, hϱ, hs, ht, hgt⟩
  refine ⟨A, B, ρ, ϱ, s, t, hA, hAi, hB, hBi, hρ, hϱ, hs, ht, ?_⟩
  simpa using hgt

/-- Sharp dimensional repair (`m = n`) of the reverse Brunn–Minkowski inequality via
circumscribed balls for compact sets with non-empty interior in `ℝ^n` (`1 ≤ n`). -/
theorem thm_rev_BM_inequality_repaired_dim {n : ℕ} (hn : 1 ≤ n)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA_comp : IsCompact A) (hA_int : (interior A).Nonempty)
    (hB_comp : IsCompact B) (hB_int : (interior B).Nonempty)
    (ρ ϱ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (_hρ : IsVolumePreservingLinear ρ) (_hϱ : IsVolumePreservingLinear ϱ)
    {s t C₁ : ℝ} (hs : 0 < s) (ht : 0 < t) (hC₁ : 1 ≤ C₁) :
    (volume.real (s • (ρ '' A) + t • (ϱ '' B))) ^ ((1 : ℝ) / (n : ℝ)) ≤
      C₁ * (s * (betaRatio (ρ '' A) * volume.real (ρ '' A)) ^ ((1 : ℝ) / (n : ℝ)) +
        t * (betaRatio (ϱ '' B) * volume.real (ϱ '' B)) ^ ((1 : ℝ) / (n : ℝ))) := by
  have hρA_comp : IsCompact (ρ '' A) := isCompact_linearEquiv_image ρ hA_comp
  have hρA_int : (interior (ρ '' A)).Nonempty := interior_nonempty_linearEquiv_image ρ hA_int
  have hϱB_comp : IsCompact (ϱ '' B) := isCompact_linearEquiv_image ϱ hB_comp
  have hϱB_int : (interior (ϱ '' B)).Nonempty := interior_nonempty_linearEquiv_image ϱ hB_int
  rcases exists_circumscribed_closedBall hρA_comp (hρA_int.mono interior_subset) with ⟨c₁, hc₁⟩
  rcases exists_circumscribed_closedBall hϱB_comp (hϱB_int.mono interior_subset) with ⟨c₂, hc₂⟩
  set r₁ : ℝ := Metric.minBallRadius (ρ '' A)
  set r₂ : ℝ := Metric.minBallRadius (ϱ '' B)
  have hr₁ : 0 ≤ r₁ := Metric.minBallRadius_nonneg _
  have hr₂ : 0 ≤ r₂ := Metric.minBallRadius_nonneg _
  have hsub : s • (ρ '' A) + t • (ϱ '' B) ⊆ closedBall (s • c₁ + t • c₂) (s * r₁ + t * r₂) := by
    refine Subset.trans ?_ (smul_closedBall_add_smul_closedBall_subset c₁ c₂ hs.le ht.le)
    exact add_subset_add (smul_set_mono hc₁) (smul_set_mono hc₂)
  set ω : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_nn : 0 ≤ ω := measureReal_nonneg
  have hvol_le : volume.real (s • (ρ '' A) + t • (ϱ '' B)) ≤ (s * r₁ + t * r₂) ^ n * ω := by
    have hfin : volume (closedBall (s • c₁ + t • c₂) (s * r₁ + t * r₂)) ≠ ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top.ne
    have hmono : volume.real (s • (ρ '' A) + t • (ϱ '' B)) ≤
        volume.real (closedBall (s • c₁ + t • c₂) (s * r₁ + t * r₂)) := by
      rw [Measure.real, Measure.real]
      exact ENNReal.toReal_mono hfin (measure_mono hsub)
    rwa [volume_real_closedBall_eq _ (by positivity)] at hmono
  have hrpow_le : (volume.real (s • (ρ '' A) + t • (ϱ '' B))) ^ ((1 : ℝ) / (n : ℝ)) ≤
      (s * r₁ + t * r₂) * ω ^ ((1 : ℝ) / (n : ℝ)) := by
    calc
      (volume.real (s • (ρ '' A) + t • (ϱ '' B))) ^ ((1 : ℝ) / (n : ℝ))
        ≤ ((s * r₁ + t * r₂) ^ n * ω) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow measureReal_nonneg hvol_le (by positivity)
      _ = ((s * r₁ + t * r₂) ^ n) ^ ((1 : ℝ) / (n : ℝ)) * ω ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.mul_rpow (by positivity) hω_nn
      _ = (s * r₁ + t * r₂) * ω ^ ((1 : ℝ) / (n : ℝ)) := by
          rw [rpow_pow_inv_nat (by positivity) hn]
  have hcb1 : (betaRatio (ρ '' A) * volume.real (ρ '' A)) ^ ((1 : ℝ) / (n : ℝ)) =
      r₁ * ω ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [betaRatio_mul_volume_real hρA_comp hρA_int, circumBallVol_def,
      volume_real_closedBall_eq 0 hr₁, Real.mul_rpow (by positivity) hω_nn,
      rpow_pow_inv_nat hr₁ hn]
  have hcb2 : (betaRatio (ϱ '' B) * volume.real (ϱ '' B)) ^ ((1 : ℝ) / (n : ℝ)) =
      r₂ * ω ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [betaRatio_mul_volume_real hϱB_comp hϱB_int, circumBallVol_def,
      volume_real_closedBall_eq 0 hr₂, Real.mul_rpow (by positivity) hω_nn,
      rpow_pow_inv_nat hr₂ hn]
  rw [hcb1, hcb2]
  have hsum_eq :
      s * (r₁ * ω ^ ((1 : ℝ) / (n : ℝ))) + t * (r₂ * ω ^ ((1 : ℝ) / (n : ℝ))) =
        (s * r₁ + t * r₂) * ω ^ ((1 : ℝ) / (n : ℝ)) := by
    ring
  rw [hsum_eq]
  have hnn : 0 ≤ (s * r₁ + t * r₂) * ω ^ ((1 : ℝ) / (n : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hω_nn _)
  calc
    (volume.real (s • (ρ '' A) + t • (ϱ '' B))) ^ ((1 : ℝ) / (n : ℝ))
      ≤ (s * r₁ + t * r₂) * ω ^ ((1 : ℝ) / (n : ℝ)) := hrpow_le
    _ = 1 * ((s * r₁ + t * r₂) * ω ^ ((1 : ℝ) / (n : ℝ))) := (one_mul _).symm
    _ ≤ C₁ * ((s * r₁ + t * r₂) * ω ^ ((1 : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hC₁ hnn

/-- Sharp convex-combination repair (`m = 1`, `s + t = 1`) of the reverse Brunn–Minkowski
inequality via circumscribed balls and convexity of `r ↦ r ^ n` on `[0, ∞)`. -/
theorem thm_rev_BM_inequality_repaired_convex_comb {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA_comp : IsCompact A) (hA_int : (interior A).Nonempty)
    (hB_comp : IsCompact B) (hB_int : (interior B).Nonempty)
    (ρ ϱ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (_hρ : IsVolumePreservingLinear ρ) (_hϱ : IsVolumePreservingLinear ϱ)
    {s t C₁ : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) (hC₁ : 1 ≤ C₁) :
    volume.real (s • (ρ '' A) + t • (ϱ '' B)) ≤
      C₁ * (s * (betaRatio (ρ '' A) * volume.real (ρ '' A)) +
        t * (betaRatio (ϱ '' B) * volume.real (ϱ '' B))) := by
  have hρA_comp : IsCompact (ρ '' A) := isCompact_linearEquiv_image ρ hA_comp
  have hρA_int : (interior (ρ '' A)).Nonempty := interior_nonempty_linearEquiv_image ρ hA_int
  have hϱB_comp : IsCompact (ϱ '' B) := isCompact_linearEquiv_image ϱ hB_comp
  have hϱB_int : (interior (ϱ '' B)).Nonempty := interior_nonempty_linearEquiv_image ϱ hB_int
  rcases exists_circumscribed_closedBall hρA_comp (hρA_int.mono interior_subset) with ⟨c₁, hc₁⟩
  rcases exists_circumscribed_closedBall hϱB_comp (hϱB_int.mono interior_subset) with ⟨c₂, hc₂⟩
  set r₁ : ℝ := Metric.minBallRadius (ρ '' A)
  set r₂ : ℝ := Metric.minBallRadius (ϱ '' B)
  have hr₁ : 0 ≤ r₁ := Metric.minBallRadius_nonneg _
  have hr₂ : 0 ≤ r₂ := Metric.minBallRadius_nonneg _
  have hsub : s • (ρ '' A) + t • (ϱ '' B) ⊆ closedBall (s • c₁ + t • c₂) (s * r₁ + t * r₂) := by
    refine Subset.trans ?_ (smul_closedBall_add_smul_closedBall_subset c₁ c₂ hs.le ht.le)
    exact add_subset_add (smul_set_mono hc₁) (smul_set_mono hc₂)
  set ω : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_nn : 0 ≤ ω := measureReal_nonneg
  have hvol_le : volume.real (s • (ρ '' A) + t • (ϱ '' B)) ≤ (s * r₁ + t * r₂) ^ n * ω := by
    have hfin : volume (closedBall (s • c₁ + t • c₂) (s * r₁ + t * r₂)) ≠ ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top.ne
    have hmono : volume.real (s • (ρ '' A) + t • (ϱ '' B)) ≤
        volume.real (closedBall (s • c₁ + t • c₂) (s * r₁ + t * r₂)) := by
      rw [Measure.real, Measure.real]
      exact ENNReal.toReal_mono hfin (measure_mono hsub)
    rwa [volume_real_closedBall_eq _ (by positivity)] at hmono
  have hpow_le : (s * r₁ + t * r₂) ^ n ≤ s * r₁ ^ n + t * r₂ ^ n := by
    simpa [smul_eq_mul] using (convexOn_pow n).2 hr₁ hr₂ hs.le ht.le hst
  have hcb1 : betaRatio (ρ '' A) * volume.real (ρ '' A) = r₁ ^ n * ω := by
    rw [betaRatio_mul_volume_real hρA_comp hρA_int, circumBallVol_def,
      volume_real_closedBall_eq 0 hr₁]
  have hcb2 : betaRatio (ϱ '' B) * volume.real (ϱ '' B) = r₂ ^ n * ω := by
    rw [betaRatio_mul_volume_real hϱB_comp hϱB_int, circumBallVol_def,
      volume_real_closedBall_eq 0 hr₂]
  rw [hcb1, hcb2]
  have hsum_eq : s * (r₁ ^ n * ω) + t * (r₂ ^ n * ω) = (s * r₁ ^ n + t * r₂ ^ n) * ω := by
    ring
  rw [hsum_eq]
  have hnn : 0 ≤ (s * r₁ ^ n + t * r₂ ^ n) * ω := by positivity
  calc
    volume.real (s • (ρ '' A) + t • (ϱ '' B))
      ≤ (s * r₁ + t * r₂) ^ n * ω := hvol_le
    _ ≤ (s * r₁ ^ n + t * r₂ ^ n) * ω := mul_le_mul_of_nonneg_right hpow_le hω_nn
    _ = 1 * ((s * r₁ ^ n + t * r₂ ^ n) * ω) := (one_mul _).symm
    _ ≤ C₁ * ((s * r₁ ^ n + t * r₂ ^ n) * ω) := mul_le_mul_of_nonneg_right hC₁ hnn

/-- Lebesgue volume is non-decreasing under Minkowski averaging of compact sets in `ℝ^n`, proved
via the Brunn–Minkowski inequality. -/
theorem volume_le_volume_minkowskiAvg {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_comp : IsCompact A) {k : ℕ} (hk : 1 ≤ k) :
    volume A ≤ volume (minkowskiAvg A k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [minkowskiAvg_one]
  | succ k hk ih =>
    rw [minkowskiAvg_succ_eq A hk]
    set θ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hθ₀ : 0 < θ := by dsimp [θ]; positivity
    have hθ₁ : θ < 1 := by
      dsimp [θ]
      rw [div_lt_one (by positivity)]
      norm_cast
      omega
    have h1mθ : 1 - θ = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      dsimp [θ]
      field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      push_cast
      ring
    rw [← h1mθ]
    have hbm : volume (minkowskiAvg A k) ^ (1 - θ) * volume A ^ θ ≤
        volume ((1 - θ) • minkowskiAvg A k + θ • A) :=
      TauCeti.volume_rpow_mul_volume_rpow_le
        hA_comp.measurableSet.nullMeasurableSet hθ₀ hθ₁
    calc
      volume A = volume A ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ = volume A ^ ((1 - θ) + θ) := by ring_nf
      _ = volume A ^ (1 - θ) * volume A ^ θ :=
          ENNReal.rpow_add_of_nonneg (1 - θ) θ (sub_nonneg.mpr hθ₁.le) hθ₀.le
      _ ≤ volume (minkowskiAvg A k) ^ (1 - θ) * volume A ^ θ := by
          gcongr
      _ ≤ volume ((1 - θ) • minkowskiAvg A k + θ • A) := hbm

/-- For any compact set `A` with non-empty interior in `ℝ^n`, the circumscribed volume ratios
`β_{A(k)}` are uniformly bounded over all `k ≥ 1`. -/
theorem exists_uniform_betaRatio_bound {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_comp : IsCompact A) (hA_int : (interior A).Nonempty) :
    ∃ C₂' : ℝ, 0 < C₂' ∧ ∀ k : ℕ, 1 ≤ k → betaRatio (minkowskiAvg A k) ≤ C₂' := by
  have hposA : 0 < volume.real A := volume_real_pos_of_interior_nonempty hA_comp hA_int
  have hcomp_hull : IsCompact (convexHull ℝ A) := isCompact_convexHull_euclidean hA_comp
  have hne_hull : (convexHull ℝ A).Nonempty :=
    (hA_int.mono interior_subset).mono (subset_convexHull ℝ A)
  refine ⟨circumBallVol (convexHull ℝ A) / volume.real A, ?_, ?_⟩
  · have hle1 : volume.real A ≤ volume.real (convexHull ℝ A) := by
      rw [Measure.real, Measure.real]
      exact ENNReal.toReal_mono hcomp_hull.measure_lt_top.ne (measure_mono (subset_convexHull ℝ A))
    have hle2 : volume.real (convexHull ℝ A) ≤ circumBallVol (convexHull ℝ A) :=
      volume_real_le_circumBallVol hcomp_hull hne_hull
    exact div_pos (lt_of_lt_of_le hposA (hle1.trans hle2)) hposA
  · intro k hk
    rw [betaRatio_def]
    rcases exists_circumscribed_closedBall hcomp_hull hne_hull with ⟨c, hc⟩
    have hrad : Metric.minBallRadius (minkowskiAvg A k) ≤
        Metric.minBallRadius (convexHull ℝ A) :=
      Metric.minBallRadius_le_of_subset_closedBall (c := c) (Metric.minBallRadius_nonneg _)
        ((minkowskiAvg_subset_convexHull A hk).trans hc)
    have hcb : circumBallVol (minkowskiAvg A k) ≤ circumBallVol (convexHull ℝ A) := by
      rw [circumBallVol_def, circumBallVol_def, Measure.real, Measure.real]
      exact ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne
        (measure_mono (closedBall_subset_closedBall hrad))
    have hvol : volume.real A ≤ volume.real (minkowskiAvg A k) := by
      rw [Measure.real, Measure.real]
      exact ENNReal.toReal_mono (isCompact_minkowskiAvg hA_comp k).measure_lt_top.ne
        (volume_le_volume_minkowskiAvg hA_comp hk)
    exact div_le_div₀ (by rw [circumBallVol_def]; exact measureReal_nonneg) hcb hposA hvol

/-- Iterative upper bound on `Vol_n(A(k))` in terms of `Vol_n(A)` for `k ≥ 2`, derived from the
convex-combination reverse Brunn–Minkowski inequality and a uniform bound on `β_{A(j)}`. -/
theorem lemma2_vol_minkowskiAvg_le {n k : ℕ} (hk : 2 ≤ k)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_comp : IsCompact A) (hA_int : (interior A).Nonempty)
    {C₁ C₂' : ℝ} (hC₁ : 1 ≤ C₁)
    (hC₂' : ∀ j : ℕ, 1 ≤ j → betaRatio (minkowskiAvg A j) ≤ C₂')
    (hC₂ : 1 < C₁ * C₂') :
    let C₂ := C₁ * C₂'
    volume.real (minkowskiAvg A k) ≤
      (2 * C₂ ^ (k - 1) / (k : ℝ) +
        C₂ * (C₂ ^ (k - 2) - 1) / ((k : ℝ) * (C₂ - 1))) * volume.real A := by
  intro C₂
  have hC₂_sub : 0 < C₂ - 1 := sub_pos.mpr hC₂
  have hC₂_pos : 0 < C₂ := lt_trans zero_lt_one hC₂
  have hstep : ∀ j : ℕ, 1 ≤ j →
      ((j + 1 : ℕ) : ℝ) * volume.real (minkowskiAvg A (j + 1)) ≤
        C₂ * ((j : ℝ) * volume.real (minkowskiAvg A j) + volume.real A) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    let s : ℝ := (j : ℝ) / ((j + 1 : ℕ) : ℝ)
    let t : ℝ := 1 / ((j + 1 : ℕ) : ℝ)
    have hs : 0 < s := by dsimp [s]; positivity
    have ht : 0 < t := by dsimp [t]; positivity
    have hst : s + t = 1 := by
      dsimp [s, t]
      field_simp [hj1_pos.ne']
      push_cast
      ring
    have hbm := thm_rev_BM_inequality_repaired_convex_comb
      (isCompact_minkowskiAvg hA_comp j) (interior_nonempty_minkowskiAvg hA_int hj)
      hA_comp hA_int (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _)
      (isVolumePreservingLinear_refl n) (isVolumePreservingLinear_refl n) hs ht hst hC₁
    have hid1 : (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) '' minkowskiAvg A j =
        minkowskiAvg A j := by
      ext x; simp
    have hid2 : (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) '' A = A := by
      ext x; simp
    rw [hid1, hid2] at hbm
    have havg : minkowskiAvg A (j + 1) = s • minkowskiAvg A j + t • A :=
      minkowskiAvg_succ_eq A hj
    rw [havg]
    have hβj : betaRatio (minkowskiAvg A j) ≤ C₂' := hC₂' j hj
    have hβ1 : betaRatio A ≤ C₂' := by simpa [minkowskiAvg_one] using hC₂' 1 (le_refl 1)
    have hbound : volume.real (s • minkowskiAvg A j + t • A) ≤
        C₂ * (s * volume.real (minkowskiAvg A j) + t * volume.real A) := by
      calc
        volume.real (s • minkowskiAvg A j + t • A)
          ≤ C₁ * (s * (betaRatio (minkowskiAvg A j) * volume.real (minkowskiAvg A j)) +
              t * (betaRatio A * volume.real A)) := hbm
        _ ≤ C₁ * (s * (C₂' * volume.real (minkowskiAvg A j)) + t * (C₂' * volume.real A)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by linarith)
            · exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hβj measureReal_nonneg) hs.le
            · exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hβ1 measureReal_nonneg) ht.le
        _ = C₂ * (s * volume.real (minkowskiAvg A j) + t * volume.real A) := by
            dsimp [C₂]; ring
    calc
      ((j + 1 : ℕ) : ℝ) * volume.real (s • minkowskiAvg A j + t • A)
        ≤ ((j + 1 : ℕ) : ℝ) * (C₂ * (s * volume.real (minkowskiAvg A j) + t * volume.real A)) :=
          mul_le_mul_of_nonneg_left hbound hj1_pos.le
      _ = C₂ * ((j : ℝ) * volume.real (minkowskiAvg A j) + volume.real A) := by
          dsimp [s, t]
          field_simp [hj1_pos.ne']
  have hmain : ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) * volume.real (minkowskiAvg A m) ≤
        (2 * C₂ ^ (m - 1) + C₂ * (C₂ ^ (m - 2) - 1) / (C₂ - 1)) * volume.real A := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h1 := hstep 1 (le_refl 1)
      rw [minkowskiAvg_one] at h1
      norm_num at h1 ⊢
      linarith
    | succ m hm ih =>
      have hm1 : 1 ≤ m := by omega
      have hs := hstep m hm1
      have hcomb : C₂ * ((m : ℝ) * volume.real (minkowskiAvg A m) + volume.real A) ≤
          C₂ * ((2 * C₂ ^ (m - 1) + C₂ * (C₂ ^ (m - 2) - 1) / (C₂ - 1) + 1) * volume.real A) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₂_pos.le
        linarith
      have halg : C₂ * (2 * C₂ ^ (m - 1) + C₂ * (C₂ ^ (m - 2) - 1) / (C₂ - 1) + 1) =
          2 * C₂ ^ m + C₂ * (C₂ ^ (m - 1) - 1) / (C₂ - 1) := by
        have hm1_eq : m - 1 + 1 = m := by omega
        have hm2_eq : m - 2 + 1 = m - 1 := by omega
        have hpow1 : C₂ * C₂ ^ (m - 1) = C₂ ^ m := by
          rw [← pow_succ', hm1_eq]
        have hpow2 : C₂ * C₂ ^ (m - 2) = C₂ ^ (m - 1) := by
          rw [← pow_succ', hm2_eq]
        field_simp [hC₂_sub.ne']
        nlinarith [hpow1, hpow2]
      calc
        ((m + 1 : ℕ) : ℝ) * volume.real (minkowskiAvg A (m + 1))
          ≤ C₂ * ((m : ℝ) * volume.real (minkowskiAvg A m) + volume.real A) := hs
        _ ≤ C₂ * ((2 * C₂ ^ (m - 1) + C₂ * (C₂ ^ (m - 2) - 1) / (C₂ - 1) + 1) *
              volume.real A) := hcomb
        _ = (2 * C₂ ^ m + C₂ * (C₂ ^ (m - 1) - 1) / (C₂ - 1)) * volume.real A := by
            rw [← mul_assoc, halg]
        _ = (2 * C₂ ^ ((m + 1) - 1) + C₂ * (C₂ ^ ((m + 1) - 2) - 1) / (C₂ - 1)) *
              volume.real A := by
            have h1 : (m + 1) - 1 = m := by omega
            have h2 : (m + 1) - 2 = m - 1 := by omega
            rw [h1, h2]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_bound := hmain k hk
  rw [← mul_le_mul_iff_right₀ hk_pos]
  calc
    (k : ℝ) * volume.real (minkowskiAvg A k)
      ≤ (2 * C₂ ^ (k - 1) + C₂ * (C₂ ^ (k - 2) - 1) / (C₂ - 1)) * volume.real A := hk_bound
    _ = (k : ℝ) * ((2 * C₂ ^ (k - 1) / (k : ℝ) +
          C₂ * (C₂ ^ (k - 2) - 1) / ((k : ℝ) * (C₂ - 1))) * volume.real A) := by
        field_simp [hk_pos.ne', hC₂_sub.ne']

/-- General volume ratio upper bound for a compact set `T` with non-empty interior whose `k_h`-th
Minkowski average equals its convex hull (`k_h ≥ 2`), together with persistence of the convex
hull for all `k_h + m`. -/
theorem lemma3_vol_ratio_general {n k_h : ℕ} (hkh_ge : 2 ≤ k_h)
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT_comp : IsCompact T) (hT_int : (interior T).Nonempty)
    (hkh : minkowskiAvg T k_h = convexHull ℝ T)
    {C₁ C₂' : ℝ} (hC₁ : 1 ≤ C₁)
    (hC₂' : ∀ j : ℕ, 1 ≤ j → betaRatio (minkowskiAvg T j) ≤ C₂')
    (hC₂ : 1 < C₁ * C₂') :
    let C₂ := C₁ * C₂'
    (∀ m : ℕ, minkowskiAvg T (k_h + m) = convexHull ℝ T) ∧
      volRatio T ≤ 2 * C₂ ^ (k_h - 1) / (k_h : ℝ) +
        C₂ * (C₂ ^ (k_h - 2) - 1) / ((k_h : ℝ) * (C₂ - 1)) := by
  intro C₂
  refine ⟨minkowskiAvg_add_eq_convexHull (by omega) hkh, ?_⟩
  have hpos : 0 < volume.real T := volume_real_pos_of_interior_nonempty hT_comp hT_int
  have hle := lemma2_vol_minkowskiAvg_le hkh_ge hT_comp hT_int hC₁ hC₂' hC₂
  rw [hkh] at hle
  rw [volRatio_def, div_le_iff₀ hpos]
  exact hle

/-- Concrete compact non-convex set in `ℝ^1` with non-empty interior whose second Minkowski
average already equals its convex hull. -/
theorem nonconvex_minkowskiAvg_witness :
    ∃ T : Set (EuclideanSpace ℝ (Fin 1)),
      IsCompact T ∧ (interior T).Nonempty ∧ ¬ Convex ℝ T ∧
        minkowskiAvg T 2 = convexHull ℝ T := by
  let S : Set ℝ := Icc (0 : ℝ) (1 / 3) ∪ Icc (2 / 3) 1
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • EuclideanSpace.single (0 : Fin 1) 1
  let T : Set (EuclideanSpace ℝ (Fin 1)) := e '' S
  have he_cont : Continuous e := continuous_id.smul continuous_const
  have hmemT : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ T ↔ x 0 ∈ S := by
    intro x
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa [e] using ht
    · intro hx
      refine ⟨x 0, hx, ?_⟩
      ext i
      fin_cases i
      simp [e]
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · exact (isCompact_Icc.union isCompact_Icc).image he_cont
  · refine ⟨e (1 / 6), mem_interior.mpr
      ⟨ball (e (1 / 6)) (1 / 12), ?_, isOpen_ball, mem_ball_self (by norm_num)⟩⟩
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have h0 : |x 0 - 1 / 6| < 1 / 12 :=
      lt_of_le_of_lt (by simpa [e] using PiLp.norm_apply_le (x - e (1 / 6)) (0 : Fin 1)) hx
    rw [abs_lt] at h0
    rw [hmemT]
    left
    exact ⟨by linarith, by linarith⟩
  · intro hconv
    have h0 : e 0 ∈ T := ⟨0, Or.inl ⟨le_refl 0, by norm_num⟩, rfl⟩
    have h1 : e 1 ∈ T := ⟨1, Or.inr ⟨by norm_num, le_refl 1⟩, rfl⟩
    have hmid : (1 / 2 : ℝ) • e 0 + (1 / 2 : ℝ) • e 1 ∈ T :=
      hconv h0 h1 (by norm_num) (by norm_num) (by norm_num)
    rw [hmemT] at hmid
    have hval : ((1 / 2 : ℝ) • e 0 + (1 / 2 : ℝ) • e 1) 0 = 1 / 2 := by
      simp [e]
    rw [hval] at hmid
    rcases hmid with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith
  · apply Subset.antisymm
    · exact minkowskiAvg_subset_convexHull T (by omega)
    · let H : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
      have hH_conv : Convex ℝ H := by
        intro x hx y hy a b ha hb hab
        simp only [H, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        exact ⟨by nlinarith, by nlinarith⟩
      have hT_sub : T ⊆ H := by
        intro x hx
        rw [hmemT] at hx
        rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩
      have hHull_sub : convexHull ℝ T ⊆ H := convexHull_min hT_sub hH_conv
      refine hHull_sub.trans ?_
      intro x hx
      rcases hx with ⟨hx0, hx1⟩
      have hex : ∃ a b : ℝ, a ∈ S ∧ b ∈ S ∧ a + b = 2 * x 0 := by
        by_cases h1 : x 0 ≤ 1 / 3
        · exact ⟨x 0, x 0, Or.inl ⟨hx0, h1⟩, Or.inl ⟨hx0, h1⟩, by ring⟩
        · by_cases h2 : x 0 ≤ 1 / 2
          · exact ⟨2 * x 0 - 2 / 3, 2 / 3,
              Or.inl ⟨by linarith, by linarith⟩,
              Or.inr ⟨le_refl _, by norm_num⟩, by ring⟩
          · by_cases h3 : x 0 ≤ 2 / 3
            · exact ⟨1 / 3, 2 * x 0 - 1 / 3,
                Or.inl ⟨by norm_num, le_refl _⟩,
                Or.inr ⟨by linarith, by linarith⟩, by ring⟩
            · exact ⟨x 0, x 0, Or.inr ⟨by linarith, hx1⟩, Or.inr ⟨by linarith, hx1⟩, by ring⟩
      rcases hex with ⟨a, b, ha, hb, hab⟩
      rw [minkowskiAvg_def]
      refine ⟨e a + e b, ?_, ?_⟩
      · rw [show (2 : ℕ) = 1 + 1 from rfl, minkowskiSumPow_succ, minkowskiSumPow_one]
        exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, rfl⟩
      · ext i
        fin_cases i
        simp [e]
        linarith

end

end Papers.arxiv_2208_03398
