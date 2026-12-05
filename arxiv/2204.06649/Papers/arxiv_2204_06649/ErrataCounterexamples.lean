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

public import Papers.arxiv_2204_06649.PointedC0GH
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Metric and Pointed `C^0`-Gromov–Hausdorff Counterexamples

This module formalizes genuine-carrier counterexamples for the metric and pointed
`C^0`-Gromov–Hausdorff statement refinements documented in `README.md#formalization-notes`
for Sections 2 and 3 of `arXiv:2204.06649v1` (*Pointed Gromov-Hausdorff Topological Stability
for non-compact metric spaces* by Henry Mauricio Sánchez Sanabria and Luis Eduardo Osorio
Acevedo), under standard Lean axioms:

- **Properness in pointed zero-distance rigidity (Section 2, L314–317)**:
  `pointedGHApproxDist (0 : ℚ) (0 : ℝ) = 0` while `¬ ArePointedIsometric (0 : ℚ) (0 : ℝ)`.
- **Open-pair quantification and continuity in zero-distance conjugacy (Section 2, L606–622;
  Section 3, L892–909)**:
  `¬ IsLocallyIsometricLiteral (id : ℝ → ℝ) (id : ℝ → ℝ)`,
  `¬ IsLocallyHomeomorphicLiteral (id : ℝ → ℝ) (id : ℝ → ℝ)`, and discontinuous self-maps on
  compact proper `Icc (0 : ℝ) 1` with `c0GHDist = 0` and `pointedC0GHEDist = 0` that are neither
  topologically/isometrically conjugate nor locally homeomorphic/isometric.
- **Basepoint fixed-point compatibility and local `C^0` scale guard (Section 3, L877, L892–909)**:
  divergence `pointedC0GHEDist = ⊤` under fixed-point mismatch `(f x = x) ≠ (g y = y)`, plus
  `localC0Dist 2 0 f g = 0 < pointedC0GHDist 0 f 0 g` on `(ℝ, 0)`.
- **Constant-`2` failure for general `C`-Lipschitz self-maps (Section 3, L903–905)**:
  finite proper pointed subsets of `ℝ` with Lipschitz self-maps violating the unscaled factor `2`
  in the relaxed triangle inequality for `pointedC0GHDist`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_06649

open Set Filter Function Metric
open scoped Topology ENNReal NNReal

/-! ### Section 2: Zero pointed Gromov–Hausdorff distance without properness -/

/-- The non-proper pointed space `(ℚ, 0)` has zero pointed Gromov–Hausdorff distance to
`(ℝ, 0)`. -/
theorem pointedGHApproxDist_rat_real_eq_zero :
    pointedGHApproxDist (0 : ℚ) (0 : ℝ) = 0 := by
  rw [pointedGHApproxDist_def]
  have hcast_dist : ∀ q₁ q₂ : ℚ, dist (q₁ : ℝ) (q₂ : ℝ) = dist q₁ q₂ :=
    (Isometry.of_dist_eq fun q₁ q₂ ↦ by simp [Rat.dist_cast]).dist_eq
  have hadm : ∀ ε > 0, ∃ (i : ℚ → ℝ) (j : ℝ → ℚ),
      IsPointedGHApprox ε (0 : ℚ) (0 : ℝ) i ∧ IsPointedGHApprox ε (0 : ℝ) (0 : ℚ) j := by
    intro ε hε
    classical
    have hdense : ∀ t : ℝ, ∃ q : ℚ, dist (q : ℝ) t < ε / 3 := fun t ↦ by
      obtain ⟨_, ⟨q, rfl⟩, hqt⟩ :=
        Metric.mem_closure_iff.mp (Rat.denseRange_cast (𝕜 := ℝ) t) (ε / 3) (by positivity)
      rw [dist_comm] at hqt
      exact ⟨q, hqt⟩
    let j : ℝ → ℚ := fun t ↦ if t = 0 then 0 else (hdense t).choose
    have hj0 : j 0 = 0 := by simp [j]
    have hj_close : ∀ t : ℝ, dist (j t : ℝ) t < ε / 3 := fun t ↦ by
      by_cases ht : t = 0
      · subst ht; rw [hj0, Rat.cast_zero, dist_self]; positivity
      · simp only [j, ht, ↓reduceIte]; exact (hdense t).choose_spec
    refine ⟨((↑) : ℚ → ℝ), j, isPointedGHApprox_iff.mpr ⟨hε, Rat.cast_zero, ?_, ?_⟩,
      isPointedGHApprox_iff.mpr ⟨hε, hj0, ?_, ?_⟩⟩
    · have hle : edistortionOn ((↑) : ℚ → ℝ) (Metric.ball (0 : ℚ) (1 / ε)) ≤ ENNReal.ofReal 0 :=
        edistortionOn_le_of_forall fun q₁ _ q₂ _ ↦ by rw [Rat.dist_cast, sub_self, abs_zero]
      rw [ENNReal.ofReal_zero] at hle
      exact hle.trans_lt (ENNReal.ofReal_pos.mpr hε)
    · intro t ht
      rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      obtain ⟨q, hqt⟩ := hdense t
      have hqB : q ∈ Metric.ball (0 : ℚ) (1 / ε) := by
        rw [Metric.mem_ball, ← Rat.dist_cast, Rat.cast_zero]
        have htri := dist_triangle (q : ℝ) t 0
        linarith [Metric.mem_ball.mp ht]
      exact ⟨(q : ℝ), ⟨q, hqB, rfl⟩, Metric.mem_ball.mpr (by rw [dist_comm]; linarith)⟩
    · refine (edistortionOn_le_of_forall (c := 2 * ε / 3) fun t₁ _ t₂ _ ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith))
      rw [← Rat.dist_cast]
      have ht₁ := hj_close t₁
      have ht₂ := hj_close t₂
      have htri₁ := dist_triangle4 (j t₁ : ℝ) t₁ t₂ (j t₂ : ℝ)
      have htri₂ := dist_triangle4 t₁ (j t₁ : ℝ) (j t₂ : ℝ) t₂
      rw [dist_comm t₂ (j t₂ : ℝ)] at htri₁
      rw [dist_comm t₁ (j t₁ : ℝ)] at htri₂
      rw [abs_le]; constructor <;> linarith
    · intro q hq
      rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      have htB : (q : ℝ) ∈ Metric.ball (0 : ℝ) (1 / ε) := by
        rw [Metric.mem_ball, ← Rat.cast_zero, Rat.dist_cast]
        linarith [Metric.mem_ball.mp hq]
      refine ⟨j (q : ℝ), ⟨(q : ℝ), htB, rfl⟩, Metric.mem_ball.mpr ?_⟩
      rw [← Rat.dist_cast, dist_comm]
      exact (hj_close (q : ℝ)).trans (by linarith)
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    rw [zero_add]
    obtain ⟨i, j, hi, hj⟩ := hadm (δ / 2) (half_pos hδ)
    have hbdd : BddBelow {ε : ℝ | 0 < ε ∧ (∃ i : ℚ → ℝ, IsPointedGHApprox ε 0 0 i) ∧
        (∃ j : ℝ → ℚ, IsPointedGHApprox ε 0 0 j)} := ⟨0, fun _ h ↦ h.1.le⟩
    have hle := csInf_le hbdd ⟨half_pos hδ, ⟨i, hi⟩, ⟨j, hj⟩⟩
    linarith
  · obtain ⟨i, j, hi, hj⟩ := hadm 1 zero_lt_one
    exact le_csInf ⟨1, zero_lt_one, ⟨i, hi⟩, ⟨j, hj⟩⟩ fun _ h ↦ h.1.le

/-- `(ℚ, 0)` and `(ℝ, 0)` are not pointed isometric because `ℚ` is countable whereas `ℝ` is
uncountable. -/
theorem not_arePointedIsometric_rat_real : ¬ ArePointedIsometric (0 : ℚ) (0 : ℝ) := by
  rintro ⟨h, -⟩
  apply Cardinal.not_countable_real
  rw [← h.surjective.range_eq]
  exact Set.countable_range h

/-- Counterexample showing `[ProperSpace]` cannot be dropped in pointed zero-distance rigidity. -/
theorem pointedGHApproxDist_rat_real_counterexample :
    pointedGHApproxDist (0 : ℚ) (0 : ℝ) = 0 ∧ ¬ ArePointedIsometric (0 : ℚ) (0 : ℝ) :=
  ⟨pointedGHApproxDist_rat_real_eq_zero, not_arePointedIsometric_rat_real⟩

/-! ### Section 2 & 3: Open-set quantifier and discontinuous zero-distance counterexamples -/

/-- Even `id : ℝ → ℝ` fails `IsLocallyIsometricLiteral` under universal quantification over
independent open sets `U, V ⊆ ℝ`. -/
theorem not_isLocallyIsometricLiteral_id_real :
    ¬ IsLocallyIsometricLiteral (id : ℝ → ℝ) (id : ℝ → ℝ) := by
  intro hall
  rcases hall (Ioo 0 1) (Ioo 0 2) isOpen_Ioo isOpen_Ioo with ⟨h, -, -⟩
  let p₁ : ↥(Ioo (0 : ℝ) 2 ∪ id '' Ioo 0 2) := ⟨1 / 4, Or.inl ⟨by norm_num, by norm_num⟩⟩
  let p₂ : ↥(Ioo (0 : ℝ) 2 ∪ id '' Ioo 0 2) := ⟨7 / 4, Or.inl ⟨by norm_num, by norm_num⟩⟩
  have hd : |(h.symm p₁).1 - (h.symm p₂).1| = 3 / 2 := by
    have hdist := h.symm.isometry.dist_eq p₁ p₂
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
    exact hdist.trans (by norm_num [p₁, p₂])
  have h1 : (h.symm p₁).1 ∈ Ioo (0 : ℝ) 1 := by
    rcases (h.symm p₁).2 with hm | ⟨u, hu, rfl⟩
    · exact hm
    · exact hu
  have h2 : (h.symm p₂).1 ∈ Ioo (0 : ℝ) 1 := by
    rcases (h.symm p₂).2 with hm | ⟨u, hu, rfl⟩
    · exact hm
    · exact hu
  have hlt : |(h.symm p₁).1 - (h.symm p₂).1| < 1 :=
    abs_lt.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  rw [hd] at hlt
  norm_num at hlt

/-- `id : ℝ → ℝ` also fails `IsLocallyHomeomorphicLiteral` on nonempty open sets (`U`
disconnected, `V` connected). -/
theorem not_isLocallyHomeomorphicLiteral_id_real :
    ¬ IsLocallyHomeomorphicLiteral (id : ℝ → ℝ) (id : ℝ → ℝ) := by
  intro hall
  let U : Set ℝ := Ioo 0 1 ∪ Ioo 2 3
  let V : Set ℝ := Ioo 0 1
  rcases hall U V (isOpen_Ioo.union isOpen_Ioo) isOpen_Ioo with ⟨h, -, -⟩
  have hV_eq : V ∪ id '' V = V := by simp [V]
  have hconnV : IsPreconnected (V ∪ id '' V) := by rw [hV_eq]; exact isPreconnected_Ioo
  have hconn_sub : PreconnectedSpace ↥(V ∪ id '' V) := Subtype.preconnectedSpace hconnV
  have him_eq : (Subtype.val ∘ h.symm) '' (univ : Set ↥(V ∪ id '' V)) = U := by
    ext x
    simp only [mem_image, Function.comp_apply, mem_univ, true_and]
    refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hx ↦ ⟨h ⟨x, Or.inl hx⟩, by simp⟩⟩
    rw [← hv]
    rcases (h.symm v).2 with hm | ⟨u, hu, rfl⟩
    · exact hm
    · exact hu
  have hconnU : IsPreconnected U := by
    rw [← him_eq]
    exact (@isPreconnected_univ _ _ hconn_sub).image _
      (continuous_subtype_val.comp h.symm.continuous).continuousOn
  rcases hconnU (Iio (3 / 2)) (Ioi (3 / 2)) isOpen_Iio isOpen_Ioi
      (fun z hz ↦ by
        rcases hz with ⟨_, hz1⟩ | ⟨hz2, _⟩
        · exact Or.inl (hz1.trans (by norm_num))
        · exact Or.inr ((by norm_num : (3 / 2 : ℝ) < 2).trans hz2))
      ⟨1 / 2, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩
      ⟨5 / 2, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num⟩ with ⟨z, -, hz_lt, hz_gt⟩
  have hlt : z < 3 / 2 := hz_lt
  have hgt : 3 / 2 < z := hz_gt
  linarith

/-- Compact unit interval `Icc (0 : ℝ) 1` as a metric space. -/
abbrev unitIntervalSpace : Type := ↥(Icc (0 : ℝ) 1)

/-- Basepoint `0` of `unitIntervalSpace`. -/
def unitIntervalBase : unitIntervalSpace := ⟨0, by norm_num⟩

/-- Endpoint `1` of `unitIntervalSpace`. -/
def unitIntervalTop : unitIntervalSpace := ⟨1, by norm_num⟩

/-- Discontinuous self-map on `Icc (0 : ℝ) 1` equal to `1` on the open middle third `(1/3, 2/3)`
and `0` elsewhere. -/
def discontOpenMidMap (x : unitIntervalSpace) : unitIntervalSpace :=
  if (1 / 3 : ℝ) < x.1 ∧ x.1 < 2 / 3 then unitIntervalTop else unitIntervalBase

/-- Discontinuous self-map on `Icc (0 : ℝ) 1` equal to `1` on the closed middle third `[1/3, 2/3]`
and `0` elsewhere. -/
def discontClosedMidMap (x : unitIntervalSpace) : unitIntervalSpace :=
  if (1 / 3 : ℝ) ≤ x.1 ∧ x.1 ≤ 2 / 3 then unitIntervalTop else unitIntervalBase

private lemma exists_ghApprox_discontMidMap {ε : ℝ} (hε : 0 < ε) :
    ∃ (i j : unitIntervalSpace → unitIntervalSpace),
      IsGHApprox ε i ∧ IsGHApprox ε j ∧
      i unitIntervalBase = unitIntervalBase ∧ i unitIntervalTop = unitIntervalTop ∧
      j unitIntervalBase = unitIntervalBase ∧ j unitIntervalTop = unitIntervalTop ∧
      (∀ x, discontClosedMidMap (i x) = i (discontOpenMidMap x)) ∧
      (∀ y, j (discontClosedMidMap y) = discontOpenMidMap (j y)) := by
  set η : ℝ := min (ε / 3) (1 / 8)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_ε : η ≤ ε / 3 := min_le_left _ _
  have hη_8 : η ≤ 1 / 8 := min_le_right _ _
  let p₁ : unitIntervalSpace := ⟨1 / 3, by norm_num⟩
  let p₂ : unitIntervalSpace := ⟨2 / 3, by norm_num⟩
  let p₁_sub : unitIntervalSpace := ⟨1 / 3 - η, ⟨by linarith, by linarith⟩⟩
  let p₂_add : unitIntervalSpace := ⟨2 / 3 + η, ⟨by linarith, by linarith⟩⟩
  let p₁_add : unitIntervalSpace := ⟨1 / 3 + η, ⟨by linarith, by linarith⟩⟩
  let p₂_sub : unitIntervalSpace := ⟨2 / 3 - η, ⟨by linarith, by linarith⟩⟩
  let i : unitIntervalSpace → unitIntervalSpace := fun x ↦
    if x = p₁ then p₁_sub else if x = p₂ then p₂_add else x
  let j : unitIntervalSpace → unitIntervalSpace := fun y ↦
    if y = p₁ then p₁_add else if y = p₂ then p₂_sub else y
  have hi_close : ∀ x, dist (i x) x ≤ η := fun x ↦ by
    dsimp only [i]; split_ifs with h1 h2
    · subst h1; simp only [p₁_sub, p₁, Subtype.dist_eq, Real.dist_eq]
      rw [show 1 / 3 - η - 1 / 3 = -η by ring, abs_neg, abs_of_pos hη_pos]
    · subst h2; simp only [p₂_add, p₂, Subtype.dist_eq, Real.dist_eq]
      rw [show 2 / 3 + η - 2 / 3 = η by ring, abs_of_pos hη_pos]
    · simp [hη_pos.le]
  have hj_close : ∀ y, dist (j y) y ≤ η := fun y ↦ by
    dsimp only [j]; split_ifs with h1 h2
    · subst h1; simp only [p₁_add, p₁, Subtype.dist_eq, Real.dist_eq]
      rw [show 1 / 3 + η - 1 / 3 = η by ring, abs_of_pos hη_pos]
    · subst h2; simp only [p₂_sub, p₂, Subtype.dist_eq, Real.dist_eq]
      rw [show 2 / 3 - η - 2 / 3 = -η by ring, abs_neg, abs_of_pos hη_pos]
    · simp [hη_pos.le]
  have hdis_of_close : ∀ k : unitIntervalSpace → unitIntervalSpace,
      (∀ z, dist (k z) z ≤ η) → edistortion k < ENNReal.ofReal ε := fun k hk ↦ by
    refine (edistortionOn_le_of_forall (c := 2 * η) fun z₁ _ z₂ _ ↦ ?_).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith))
    have ht₁ := dist_triangle4 (k z₁) z₁ z₂ (k z₂)
    have ht₂ := dist_triangle4 z₁ (k z₁) (k z₂) z₂
    rw [dist_comm z₂ (k z₂)] at ht₁; rw [dist_comm z₁ (k z₁)] at ht₂
    rw [abs_le]; constructor <;> linarith [hk z₁, hk z₂]
  have hi_cov : epsTube ε (range i) = univ := eq_univ_of_forall fun z ↦ by
    rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
    by_cases h1 : z = p₁
    · subst h1
      have hfix : i p₁_sub = p₁_sub := by
        dsimp only [i]; split_ifs with ha hb
        · exfalso; have := congr_arg Subtype.val ha; dsimp [p₁_sub, p₁] at this; linarith
        · exfalso; have := congr_arg Subtype.val hb; dsimp [p₁_sub, p₂] at this; linarith
        · rfl
      refine ⟨p₁_sub, ⟨p₁_sub, hfix⟩, Metric.mem_ball.mpr ?_⟩
      simp only [p₁, p₁_sub, Subtype.dist_eq, Real.dist_eq]
      rw [show 1 / 3 - (1 / 3 - η) = η by ring, abs_of_pos hη_pos]; linarith
    · by_cases h2 : z = p₂
      · subst h2
        have hfix : i p₂_add = p₂_add := by
          dsimp only [i]; split_ifs with ha hb
          · exfalso; have := congr_arg Subtype.val ha; dsimp [p₂_add, p₁] at this; linarith
          · exfalso; have := congr_arg Subtype.val hb; dsimp [p₂_add, p₂] at this; linarith
          · rfl
        refine ⟨p₂_add, ⟨p₂_add, hfix⟩, Metric.mem_ball.mpr ?_⟩
        simp only [p₂, p₂_add, Subtype.dist_eq, Real.dist_eq]
        rw [show 2 / 3 - (2 / 3 + η) = -η by ring, abs_neg, abs_of_pos hη_pos]; linarith
      · exact ⟨z, ⟨z, by simp [i, h1, h2]⟩, Metric.mem_ball_self hε⟩
  have hj_cov : epsTube ε (range j) = univ := eq_univ_of_forall fun z ↦ by
    rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
    by_cases h1 : z = p₁
    · subst h1
      have hfix : j p₁_add = p₁_add := by
        dsimp only [j]; split_ifs with ha hb
        · exfalso; have := congr_arg Subtype.val ha; dsimp [p₁_add, p₁] at this; linarith
        · exfalso; have := congr_arg Subtype.val hb; dsimp [p₁_add, p₂] at this; linarith
        · rfl
      refine ⟨p₁_add, ⟨p₁_add, hfix⟩, Metric.mem_ball.mpr ?_⟩
      simp only [p₁, p₁_add, Subtype.dist_eq, Real.dist_eq]
      rw [show 1 / 3 - (1 / 3 + η) = -η by ring, abs_neg, abs_of_pos hη_pos]; linarith
    · by_cases h2 : z = p₂
      · subst h2
        have hfix : j p₂_sub = p₂_sub := by
          dsimp only [j]; split_ifs with ha hb
          · exfalso; have := congr_arg Subtype.val ha; dsimp [p₂_sub, p₁] at this; linarith
          · exfalso; have := congr_arg Subtype.val hb; dsimp [p₂_sub, p₂] at this; linarith
          · rfl
        refine ⟨p₂_sub, ⟨p₂_sub, hfix⟩, Metric.mem_ball.mpr ?_⟩
        simp only [p₂, p₂_sub, Subtype.dist_eq, Real.dist_eq]
        rw [show 2 / 3 - (2 / 3 - η) = η by ring, abs_of_pos hη_pos]; linarith
      · exact ⟨z, ⟨z, by simp [j, h1, h2]⟩, Metric.mem_ball_self hε⟩
  have hi0 : i unitIntervalBase = unitIntervalBase := by
    dsimp only [i]; split_ifs with h1 h2
    · exfalso; have := congr_arg Subtype.val h1; norm_num [unitIntervalBase, p₁] at this
    · exfalso; have := congr_arg Subtype.val h2; norm_num [unitIntervalBase, p₂] at this
    · rfl
  have hi1 : i unitIntervalTop = unitIntervalTop := by
    dsimp only [i]; split_ifs with h1 h2
    · exfalso; have := congr_arg Subtype.val h1; norm_num [unitIntervalTop, p₁] at this
    · exfalso; have := congr_arg Subtype.val h2; norm_num [unitIntervalTop, p₂] at this
    · rfl
  have hj0 : j unitIntervalBase = unitIntervalBase := by
    dsimp only [j]; split_ifs with h1 h2
    · exfalso; have := congr_arg Subtype.val h1; norm_num [unitIntervalBase, p₁] at this
    · exfalso; have := congr_arg Subtype.val h2; norm_num [unitIntervalBase, p₂] at this
    · rfl
  have hj1 : j unitIntervalTop = unitIntervalTop := by
    dsimp only [j]; split_ifs with h1 h2
    · exfalso; have := congr_arg Subtype.val h1; norm_num [unitIntervalTop, p₁] at this
    · exfalso; have := congr_arg Subtype.val h2; norm_num [unitIntervalTop, p₂] at this
    · rfl
  have hp21 : p₂ ≠ p₁ := fun h ↦ by
    have := congr_arg Subtype.val h; norm_num [p₁, p₂] at this
  refine ⟨i, j, isGHApprox_iff.mpr ⟨hε, hdis_of_close i hi_close, hi_cov⟩,
    isGHApprox_iff.mpr ⟨hε, hdis_of_close j hj_close, hj_cov⟩, hi0, hi1, hj0, hj1, ?_, ?_⟩
  · intro x
    by_cases h1 : x = p₁
    · subst h1
      have hip1 : i p₁ = p₁_sub := by simp only [i, ↓reduceIte]
      have hnc : ¬ ((1 / 3 : ℝ) ≤ p₁_sub.1 ∧ p₁_sub.1 ≤ 2 / 3) := fun h ↦ by
        dsimp [p₁_sub] at h; linarith [h.1]
      have hno : ¬ ((1 / 3 : ℝ) < p₁.1 ∧ p₁.1 < 2 / 3) := fun h ↦ by
        dsimp [p₁] at h; linarith [h.1]
      have hLHS : discontClosedMidMap (i p₁) = unitIntervalBase := by
        rw [hip1]; simp only [discontClosedMidMap, hnc, ↓reduceIte]
      have hf : discontOpenMidMap p₁ = unitIntervalBase := by
        simp only [discontOpenMidMap, hno, ↓reduceIte]
      rw [hLHS, hf, hi0]
    · by_cases h2 : x = p₂
      · subst h2
        have hip2 : i p₂ = p₂_add := by simp only [i, hp21, ↓reduceIte]
        have hnc : ¬ ((1 / 3 : ℝ) ≤ p₂_add.1 ∧ p₂_add.1 ≤ 2 / 3) := fun h ↦ by
          dsimp [p₂_add] at h; linarith [h.2]
        have hno : ¬ ((1 / 3 : ℝ) < p₂.1 ∧ p₂.1 < 2 / 3) := fun h ↦ by
          dsimp [p₂] at h; linarith [h.2]
        have hLHS : discontClosedMidMap (i p₂) = unitIntervalBase := by
          rw [hip2]; simp only [discontClosedMidMap, hnc, ↓reduceIte]
        have hf : discontOpenMidMap p₂ = unitIntervalBase := by
          simp only [discontOpenMidMap, hno, ↓reduceIte]
        rw [hLHS, hf, hi0]
      · have hix : i x = x := by simp only [i, h1, h2, ↓reduceIte]
        have hne1 : x.1 ≠ 1 / 3 := fun hx ↦ h1 (Subtype.ext hx)
        have hne2 : x.1 ≠ 2 / 3 := fun hx ↦ h2 (Subtype.ext hx)
        rw [hix]
        by_cases hmid : (1 / 3 : ℝ) < x.1 ∧ x.1 < 2 / 3
        · have hcl : (1 / 3 : ℝ) ≤ x.1 ∧ x.1 ≤ 2 / 3 := ⟨hmid.1.le, hmid.2.le⟩
          have hc_eq : discontClosedMidMap x = unitIntervalTop := by
            simp only [discontClosedMidMap, hcl, and_self, ↓reduceIte]
          have ho_eq : discontOpenMidMap x = unitIntervalTop := by
            simp only [discontOpenMidMap, hmid, and_self, ↓reduceIte]
          rw [hc_eq, ho_eq, hi1]
        · have hncl : ¬ ((1 / 3 : ℝ) ≤ x.1 ∧ x.1 ≤ 2 / 3) := fun hcl ↦ hmid
            ⟨lt_of_le_of_ne hcl.1 hne1.symm, lt_of_le_of_ne hcl.2 hne2⟩
          have hc_eq : discontClosedMidMap x = unitIntervalBase := by
            simp only [discontClosedMidMap, hncl, ↓reduceIte]
          have ho_eq : discontOpenMidMap x = unitIntervalBase := by
            simp only [discontOpenMidMap, hmid, ↓reduceIte]
          rw [hc_eq, ho_eq, hi0]
  · intro y
    by_cases h1 : y = p₁
    · subst h1
      have hc1 : (1 / 3 : ℝ) ≤ p₁.1 ∧ p₁.1 ≤ 2 / 3 := ⟨by norm_num [p₁], by norm_num [p₁]⟩
      have hg : discontClosedMidMap p₁ = unitIntervalTop := by
        simp only [discontClosedMidMap, hc1, and_self, ↓reduceIte]
      have hjp1 : j p₁ = p₁_add := by simp only [j, ↓reduceIte]
      have ho1 : (1 / 3 : ℝ) < p₁_add.1 ∧ p₁_add.1 < 2 / 3 := by
        dsimp [p₁_add]; exact ⟨by linarith, by linarith⟩
      have hRHS : discontOpenMidMap (j p₁) = unitIntervalTop := by
        rw [hjp1]; simp only [discontOpenMidMap, ho1, and_self, ↓reduceIte]
      rw [hg, hj1, hRHS]
    · by_cases h2 : y = p₂
      · subst h2
        have hc2 : (1 / 3 : ℝ) ≤ p₂.1 ∧ p₂.1 ≤ 2 / 3 := ⟨by norm_num [p₂], by norm_num [p₂]⟩
        have hg : discontClosedMidMap p₂ = unitIntervalTop := by
          simp only [discontClosedMidMap, hc2, and_self, ↓reduceIte]
        have hjp2 : j p₂ = p₂_sub := by simp only [j, hp21, ↓reduceIte]
        have ho2 : (1 / 3 : ℝ) < p₂_sub.1 ∧ p₂_sub.1 < 2 / 3 := by
          dsimp [p₂_sub]; exact ⟨by linarith, by linarith⟩
        have hRHS : discontOpenMidMap (j p₂) = unitIntervalTop := by
          rw [hjp2]; simp only [discontOpenMidMap, ho2, and_self, ↓reduceIte]
        rw [hg, hj1, hRHS]
      · have hjy : j y = y := by simp only [j, h1, h2, ↓reduceIte]
        have hne1 : y.1 ≠ 1 / 3 := fun hy ↦ h1 (Subtype.ext hy)
        have hne2 : y.1 ≠ 2 / 3 := fun hy ↦ h2 (Subtype.ext hy)
        rw [hjy]
        by_cases hmid : (1 / 3 : ℝ) < y.1 ∧ y.1 < 2 / 3
        · have hcl : (1 / 3 : ℝ) ≤ y.1 ∧ y.1 ≤ 2 / 3 := ⟨hmid.1.le, hmid.2.le⟩
          have hc_eq : discontClosedMidMap y = unitIntervalTop := by
            simp only [discontClosedMidMap, hcl, and_self, ↓reduceIte]
          have ho_eq : discontOpenMidMap y = unitIntervalTop := by
            simp only [discontOpenMidMap, hmid, and_self, ↓reduceIte]
          rw [hc_eq, ho_eq, hj1]
        · have hncl : ¬ ((1 / 3 : ℝ) ≤ y.1 ∧ y.1 ≤ 2 / 3) := fun hcl ↦ hmid
            ⟨lt_of_le_of_ne hcl.1 hne1.symm, lt_of_le_of_ne hcl.2 hne2⟩
          have hc_eq : discontClosedMidMap y = unitIntervalBase := by
            simp only [discontClosedMidMap, hncl, ↓reduceIte]
          have ho_eq : discontOpenMidMap y = unitIntervalBase := by
            simp only [discontOpenMidMap, hmid, ↓reduceIte]
          rw [hc_eq, ho_eq, hj0]

/-- Compact `c0GHDist discontOpenMidMap discontClosedMidMap = 0` on `Icc (0 : ℝ) 1`. -/
theorem c0GHDist_discontMidMap_eq_zero :
    c0GHDist discontOpenMidMap discontClosedMidMap = 0 := by
  rw [c0GHDist_def]
  have hadm : ∀ ε > 0, ∃ i j, IsGHApprox ε i ∧ IsGHApprox ε j ∧
      ec0Dist (discontClosedMidMap ∘ i) (i ∘ discontOpenMidMap) < ENNReal.ofReal ε ∧
      ec0Dist (j ∘ discontClosedMidMap) (discontOpenMidMap ∘ j) < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨i, j, hi, hj, -, -, -, -, hci, hcj⟩ := exists_ghApprox_discontMidMap hε
    have hc1 : ec0Dist (discontClosedMidMap ∘ i) (i ∘ discontOpenMidMap) ≤ ENNReal.ofReal 0 :=
      ec0Dist_le_of_forall fun x ↦ by simp [hci x]
    have hc2 : ec0Dist (j ∘ discontClosedMidMap) (discontOpenMidMap ∘ j) ≤ ENNReal.ofReal 0 :=
      ec0Dist_le_of_forall fun y ↦ by simp [hcj y]
    rw [ENNReal.ofReal_zero] at hc1 hc2
    exact ⟨i, j, hi, hj, hc1.trans_lt (ENNReal.ofReal_pos.mpr hε),
      hc2.trans_lt (ENNReal.ofReal_pos.mpr hε)⟩
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    rw [zero_add]
    obtain ⟨i, j, hi, hj, hc1, hc2⟩ := hadm (δ / 2) (half_pos hδ)
    have hbdd : BddBelow {ε : ℝ | 0 < ε ∧ ∃ i j, IsGHApprox ε i ∧ IsGHApprox ε j ∧
        ec0Dist (discontClosedMidMap ∘ i) (i ∘ discontOpenMidMap) < ENNReal.ofReal ε ∧
        ec0Dist (j ∘ discontClosedMidMap) (discontOpenMidMap ∘ j) < ENNReal.ofReal ε} :=
      ⟨0, fun _ h ↦ h.1.le⟩
    have hle := csInf_le hbdd ⟨half_pos hδ, i, j, hi, hj, hc1, hc2⟩
    linarith
  · obtain ⟨i, j, hi, hj, hc1, hc2⟩ := hadm 1 zero_lt_one
    exact le_csInf ⟨1, zero_lt_one, i, j, hi, hj, hc1, hc2⟩ fun _ h ↦ h.1.le

/-- Extended pointed `C^0`-GH distance between `discontOpenMidMap` and `discontClosedMidMap`
vanishes on `(Icc (0 : ℝ) 1, 0)`. -/
theorem pointedC0GHEDist_discontMidMap_eq_zero :
    pointedC0GHEDist unitIntervalBase discontOpenMidMap
      unitIntervalBase discontClosedMidMap = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) zero_le
  rw [zero_add]
  by_cases htop : δ = ⊤
  · rw [htop]; exact le_top
  · have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
    obtain ⟨i, j, hi, hj, hi0, -, hj0, -, hci, hcj⟩ :=
      exists_ghApprox_discontMidMap (half_pos hδ_pos)
    have hf0 : discontOpenMidMap unitIntervalBase = unitIntervalBase := by
      dsimp [discontOpenMidMap, unitIntervalBase]; split_ifs with h
      · exfalso; linarith [h.1]
      · rfl
    have hg0 : discontClosedMidMap unitIntervalBase = unitIntervalBase := by
      dsimp [discontClosedMidMap, unitIntervalBase]; split_ifs with h
      · exfalso; linarith [h.1]
      · rfl
    have hc1 : ec0Dist (discontClosedMidMap ∘ i) (i ∘ discontOpenMidMap) ≤ ENNReal.ofReal 0 :=
      ec0Dist_le_of_forall fun x ↦ by simp [hci x]
    have hc2 : ec0Dist (j ∘ discontClosedMidMap) (discontOpenMidMap ∘ j) ≤ ENNReal.ofReal 0 :=
      ec0Dist_le_of_forall fun y ↦ by simp [hcj y]
    rw [ENNReal.ofReal_zero] at hc1 hc2
    have hadm := isPointedC0GHAdmissible_two_mul_of_c0GH hi hj
      (hc1.trans_lt (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)))
      (hc2.trans_lt (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)))
      hi0 (by rw [hf0, hg0, hi0]) hj0 (by rw [hg0, hf0, hj0])
    rw [show 2 * (δ.toReal / 2) = δ.toReal by ring] at hadm
    simpa [ENNReal.ofReal_toReal htop] using pointedC0GHEDist_le_of_admissible hadm

/-- Real-valued `pointedC0GHDist` between `discontOpenMidMap` and `discontClosedMidMap`
vanishes. -/
theorem pointedC0GHDist_discontMidMap_eq_zero :
    pointedC0GHDist unitIntervalBase discontOpenMidMap
      unitIntervalBase discontClosedMidMap = 0 := by
  have hfg : discontOpenMidMap unitIntervalBase = unitIntervalBase ↔
      discontClosedMidMap unitIntervalBase = unitIntervalBase := by
    simp [discontOpenMidMap, discontClosedMidMap, unitIntervalBase]
  rw [pointedC0GHDist_eq_toReal hfg, pointedC0GHEDist_discontMidMap_eq_zero]
  simp

/-- `discontOpenMidMap` and `discontClosedMidMap` are not topologically conjugate by any
homeomorphism of `Icc (0 : ℝ) 1`. -/
theorem not_areTopologicallyConjugate_discontMidMap :
    ¬ Dynamics.IsTopologicallyConjugate discontOpenMidMap discontClosedMidMap := by
  rw [Dynamics.isTopologicallyConjugate_iff]
  rintro ⟨h, hsemi⟩
  rw [Homeomorph.isTopologicalConjugacy_iff] at hsemi
  have h01 : unitIntervalTop ≠ unitIntervalBase := by
    intro heq
    have := congr_arg Subtype.val heq
    norm_num [unitIntervalTop, unitIntervalBase] at this
  have hfix : h unitIntervalBase = unitIntervalBase := by
    have hsemi0 := hsemi unitIntervalBase
    have hf0 : discontOpenMidMap unitIntervalBase = unitIntervalBase := by
      dsimp [discontOpenMidMap, unitIntervalBase]; split_ifs with hm
      · exfalso; linarith [hm.1]
      · rfl
    rw [hf0] at hsemi0
    dsimp only [discontClosedMidMap] at hsemi0
    split_ifs at hsemi0 with hmid
    · exfalso
      rw [hsemi0] at hmid
      norm_num [unitIntervalTop] at hmid
    · exact hsemi0
  let S : Set unitIntervalSpace := {x | x.1 ≤ 1 / 3} ∪ {x | 2 / 3 ≤ x.1}
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_subtype_val continuous_const).union
      (isClosed_le continuous_const continuous_subtype_val)
  have hS_eq : discontOpenMidMap ⁻¹' {unitIntervalBase} = S := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, discontOpenMidMap, S, mem_union, mem_ofPred_eq]
    split_ifs with hm
    · exact ⟨fun h ↦ (h01 h).elim, fun h ↦ by rcases h with h | h <;> linarith [hm.1, hm.2]⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      by_cases hle : x.1 ≤ 1 / 3
      · exact Or.inl hle
      · exact Or.inr (le_of_not_gt fun hlt ↦ hm ⟨lt_of_not_ge hle, hlt⟩)
  let T : Set unitIntervalSpace := discontClosedMidMap ⁻¹' {unitIntervalBase}
  have hT_eq : T = h.symm ⁻¹' S := by
    ext y
    simp only [T, mem_preimage, mem_singleton_iff, ← hS_eq]
    constructor
    · intro hy
      apply h.injective
      rw [hsemi (h.symm y), h.apply_symm_apply, hy, hfix]
    · intro hy
      have hs := hsemi (h.symm y)
      rwa [h.apply_symm_apply, hy, hfix, eq_comm] at hs
  have hT_closed : IsClosed T := hT_eq ▸ hS_closed.preimage h.symm.continuous
  let seq : ℕ → unitIntervalSpace := fun n ↦
    ⟨1 / 3 - 1 / ((n + 4 : ℕ) : ℝ), by
      have hn : (4 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 4 n
      have hdiv : 1 / ((n + 4 : ℕ) : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn
      have hpos : 0 < 1 / ((n + 4 : ℕ) : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩⟩
  have hseq_mem : ∀ n, seq n ∈ T := fun n ↦ by
    simp only [T, mem_preimage, mem_singleton_iff, discontClosedMidMap, seq, ite_eq_right_iff]
    intro hm
    have hpos : 0 < 1 / ((n + 4 : ℕ) : ℝ) := by positivity
    linarith [hm.1]
  let p₁ : unitIntervalSpace := ⟨1 / 3, by norm_num⟩
  have hlim : Tendsto seq atTop (𝓝 p₁) := by
    refine tendsto_subtype_rng.mpr ?_
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n + 4 : ℕ) : ℝ)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)).congr
        fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring
    simpa [seq, p₁] using tendsto_const_nhds.sub hinv
  have hp₁_mem : p₁ ∈ T := hT_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall hseq_mem)
  have hp₁_not : p₁ ∉ T := by
    simp only [T, mem_preimage, mem_singleton_iff, discontClosedMidMap, p₁]
    split_ifs with hm
    · exact h01
    · exfalso; exact hm ⟨by norm_num, by norm_num⟩
  exact hp₁_not hp₁_mem

/-- No open subset `V ⊆ [0, 1]` makes `discontOpenMidMap|_{univ}` locally homeomorphic to
`discontClosedMidMap|_V`. -/
theorem not_exists_isLocallyHomeomorphicOn_univ_discontMidMap :
    ¬ ∃ V : Set unitIntervalSpace, IsOpen V ∧
      IsLocallyHomeomorphicOn discontOpenMidMap discontClosedMidMap univ V := by
  rintro ⟨V, hV_open, h, hUV, hsemi⟩
  have hmem_univ : ({p : ↥((univ : Set unitIntervalSpace) ∪ discontOpenMidMap '' univ) |
      p.1 ∈ (univ : Set unitIntervalSpace)} :
      Set ↥((univ : Set unitIntervalSpace) ∪ discontOpenMidMap '' univ)) = univ := by
    ext p; simp
  have hV_eq : Subtype.val '' (h '' univ) = V := by
    simpa [hmem_univ] using hUV
  have hcompact_dom : IsCompact
      ((univ : Set unitIntervalSpace) ∪ discontOpenMidMap '' univ) := by
    rw [Set.univ_union]; exact isCompact_univ
  have : CompactSpace ↥((univ : Set unitIntervalSpace) ∪ discontOpenMidMap '' univ) :=
    isCompact_iff_compactSpace.mp hcompact_dom
  have hV_compact : IsCompact V := by
    rw [← hV_eq]
    exact (isCompact_univ.image h.continuous).image continuous_subtype_val
  have hV_closed : IsClosed V := hV_compact.isClosed
  have hV_ne : V.Nonempty := by
    rw [← hV_eq]
    exact ⟨(h ⟨unitIntervalBase, Or.inl (mem_univ _)⟩ : unitIntervalSpace),
      ⟨h ⟨unitIntervalBase, Or.inl (mem_univ _)⟩,
        ⟨⟨unitIntervalBase, Or.inl (mem_univ _)⟩, mem_univ _, rfl⟩, rfl⟩⟩
  have : PreconnectedSpace unitIntervalSpace := Subtype.preconnectedSpace isPreconnected_Icc
  have hV_univ : V = univ := IsClopen.eq_univ ⟨hV_closed, hV_open⟩ hV_ne
  let e₁ : unitIntervalSpace ≃ₜ ↥((univ : Set unitIntervalSpace) ∪ discontOpenMidMap '' univ) :=
    { toFun := fun x ↦ ⟨x, Or.inl (mem_univ x)⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  let e₂ : ↥(V ∪ discontClosedMidMap '' V) ≃ₜ unitIntervalSpace :=
    { toFun := Subtype.val
      invFun := fun y ↦ ⟨y, Or.inl (hV_univ ▸ mem_univ y)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let H : unitIntervalSpace ≃ₜ unitIntervalSpace := (e₁.trans h).trans e₂
  refine not_areTopologicallyConjugate_discontMidMap
    (Dynamics.isTopologicallyConjugate_iff.mpr
      ⟨H, Homeomorph.isTopologicalConjugacy_iff.mpr fun x ↦ ?_⟩)
  have hsub : e₁ (discontOpenMidMap x) = ⟨discontOpenMidMap x, Or.inr ⟨x, mem_univ x, rfl⟩⟩ :=
    Subtype.ext rfl
  change (h (e₁ (discontOpenMidMap x)) : unitIntervalSpace) =
    discontClosedMidMap (h (e₁ x) : unitIntervalSpace)
  rw [hsub]
  exact hsemi x (mem_univ x)

/-- No open subset `V ⊆ [0, 1]` makes `discontOpenMidMap|_{univ}` locally isometric to
`discontClosedMidMap|_V`. -/
theorem not_exists_isLocallyIsometricOn_univ_discontMidMap :
    ¬ ∃ V : Set unitIntervalSpace, IsOpen V ∧
      IsLocallyIsometricOn discontOpenMidMap discontClosedMidMap univ V := by
  rintro ⟨V, hV_open, h, hUV, hsemi⟩
  exact not_exists_isLocallyHomeomorphicOn_univ_discontMidMap
    ⟨V, hV_open, h.toHomeomorph, hUV, hsemi⟩

/-- `discontOpenMidMap` and `discontClosedMidMap` are neither unpointed nor pointed isometrically
conjugate, nor locally isometric or locally homeomorphic (under either paired or universal
open-set quantification), despite having `c0GHDist = 0`, `pointedC0GHEDist = 0`, and
`pointedC0GHDist = 0` on compact proper `[0, 1]`. -/
theorem discontMidMap_zero_dist_not_conjugate :
    CompactSpace unitIntervalSpace ∧ ProperSpace unitIntervalSpace ∧
      c0GHDist discontOpenMidMap discontClosedMidMap = 0 ∧
      pointedC0GHEDist unitIntervalBase discontOpenMidMap
        unitIntervalBase discontClosedMidMap = 0 ∧
      pointedC0GHDist unitIntervalBase discontOpenMidMap
        unitIntervalBase discontClosedMidMap = 0 ∧
      ¬ Dynamics.IsTopologicallyConjugate discontOpenMidMap discontClosedMidMap ∧
      ¬ AreIsometricallyConjugate discontOpenMidMap discontClosedMidMap ∧
      ¬ ArePointedIsometricallyConjugate
          unitIntervalBase discontOpenMidMap unitIntervalBase discontClosedMidMap ∧
      ¬ (∀ U : Set unitIntervalSpace, IsOpen U →
          ∃ V : Set unitIntervalSpace, IsOpen V ∧
            IsLocallyHomeomorphicOn discontOpenMidMap discontClosedMidMap U V) ∧
      ¬ (∀ U : Set unitIntervalSpace, IsOpen U →
          ∃ V : Set unitIntervalSpace, IsOpen V ∧
            IsLocallyIsometricOn discontOpenMidMap discontClosedMidMap U V) ∧
      ¬ IsLocallyHomeomorphicLiteral discontOpenMidMap discontClosedMidMap ∧
      ¬ IsLocallyIsometricLiteral discontOpenMidMap discontClosedMidMap :=
  ⟨inferInstance, inferInstance, c0GHDist_discontMidMap_eq_zero,
    pointedC0GHEDist_discontMidMap_eq_zero, pointedC0GHDist_discontMidMap_eq_zero,
    not_areTopologicallyConjugate_discontMidMap,
    fun ⟨h, hs⟩ ↦ not_areTopologicallyConjugate_discontMidMap
      (Dynamics.isTopologicallyConjugate_iff.mpr
        ⟨h.toHomeomorph, Homeomorph.isTopologicalConjugacy_iff.mpr hs⟩),
    fun ⟨h, _, hs⟩ ↦ not_areTopologicallyConjugate_discontMidMap
      (Dynamics.isTopologicallyConjugate_iff.mpr
        ⟨h.toHomeomorph, Homeomorph.isTopologicalConjugacy_iff.mpr hs⟩),
    fun h ↦ not_exists_isLocallyHomeomorphicOn_univ_discontMidMap (h univ isOpen_univ),
    fun h ↦ not_exists_isLocallyIsometricOn_univ_discontMidMap (h univ isOpen_univ),
    fun h ↦ not_exists_isLocallyHomeomorphicOn_univ_discontMidMap
      ⟨univ, isOpen_univ, h univ univ isOpen_univ isOpen_univ⟩,
    fun h ↦ not_exists_isLocallyIsometricOn_univ_discontMidMap
      ⟨univ, isOpen_univ, h univ univ isOpen_univ isOpen_univ⟩⟩

/-! ### Section 3: Basepoint fixed-point mismatch, local `C^0` scale guard, and `4ε`-inverse -/

/-- On `(ℝ, 0)`, `id` fixes `0` whereas `t ↦ t + 1` moves `0`, so `pointedC0GHEDist = ⊤`. -/
theorem pointedC0GHEDist_id_addOne_eq_top :
    pointedC0GHEDist (0 : ℝ) id (0 : ℝ) (fun t ↦ t + 1) = ⊤ :=
  (pointedC0GHEDist_eq_top_iff _ _ _ _).mpr (by simp)

/-- No scale `ε : ℝ` satisfies `IsPointedC0GHAdmissible ε 0 id 0 (fun t ↦ t + 1)`. -/
theorem not_exists_isPointedC0GHAdmissible_id_addOne :
    ¬ ∃ ε : ℝ, IsPointedC0GHAdmissible ε (0 : ℝ) id (0 : ℝ) (fun t ↦ t + 1) := by
  rw [exists_isPointedC0GHAdmissible_iff]; simp

/-- Self-map swapping `0` and `n + 1` on `twoPointSpace n`. -/
def twoPointSwapMap (n : ℕ) (p : twoPointSpace n) : twoPointSpace n :=
  if (p : ℝ) = 0 then twoPointFar n else twoPointBase n

/-- `twoPointSwapMap n ≠ id`, and because `twoPointSwapMap n` moves the basepoint `0` whereas `id`
fixes `{0}`, `pointedC0GHEDist (twoPointBase n) (twoPointSwapMap n) zeroSingletonBase id = ⊤`. -/
theorem pointedC0GHEDist_twoPointSwapMap_eq_top (n : ℕ) :
    twoPointSwapMap n ≠ id ∧
      pointedC0GHEDist (twoPointBase n) (twoPointSwapMap n) zeroSingletonBase id = ⊤ := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun h ↦ hn ?_, (pointedC0GHEDist_eq_top_iff _ _ _ _).mpr ?_⟩
  · have hv := congr_arg Subtype.val (congr_fun h (twoPointBase n))
    simpa [twoPointSwapMap] using hv
  · simp only [id_eq, iff_true]
    intro h
    have hv := congr_arg Subtype.val h
    exact hn (by simpa [twoPointSwapMap] using hv)

/-- Continuous piecewise-linear map `t ↦ max 0 (|t| - 1)` on `ℝ`, vanishing on `[-1, 1]`. -/
def truncatedAbsSubOne (t : ℝ) : ℝ := max 0 (|t| - 1)

/-- At scale `ε₀ = 2` (`1 / ε₀ = 1 / 2`), `localC0Dist 2 0 truncatedAbsSubOne 0 = 0`, yet
`0 < pointedC0GHDist 0 truncatedAbsSubOne 0 0`. -/
theorem localC0Dist_truncatedAbsSubOne_eq_zero_and_pointedC0GHDist_pos :
    localC0Dist 2 (0 : ℝ) truncatedAbsSubOne (fun _ ↦ 0) = 0 ∧
      0 < pointedC0GHDist (0 : ℝ) truncatedAbsSubOne (0 : ℝ) (fun _ ↦ 0) := by
  constructor
  · have hle : elocalC0Dist 2 (0 : ℝ) truncatedAbsSubOne (fun _ ↦ 0) ≤ ENNReal.ofReal 0 := by
      refine elocalC0Dist_le_of_forall fun q hq ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
      have hval : truncatedAbsSubOne q = 0 := max_eq_left (by linarith)
      simp [hval]
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle
    change (elocalC0Dist 2 (0 : ℝ) truncatedAbsSubOne (fun _ ↦ 0)).toReal = 0
    simp [hle]
  · refine lt_of_le_of_ne (pointedC0GHDist_nonneg _ _ _ _) fun h0 ↦ ?_
    have hcompat : truncatedAbsSubOne 0 = 0 ↔ (0 : ℝ) = 0 := by simp [truncatedAbsSubOne]
    obtain ⟨h, hh0, hsemi⟩ :=
      (pointedC0GHDist_eq_zero_and_compat_iff continuous_const).mp ⟨h0.symm, hcompat⟩
    have h2 := hsemi 2
    dsimp only at h2
    rw [← hh0] at h2
    have heq := h.injective h2
    norm_num [truncatedAbsSubOne] at heq

/-! ### Section 3: Constant-`2` failure in Theorem 3.1(5) for general `C`-Lipschitz self-maps -/

/-- First finite subset `{0, 1, 3/2, 30} ⊆ ℝ` in the Lipschitz triangle counterexample. -/
def lipTriSpaceA : Set ℝ := {0, 1, 3 / 2, 30}
/-- Second finite subset `{0, 1, 3/2, 30, 30 + 2/25} ⊆ ℝ` in the Lipschitz triangle
counterexample. -/
def lipTriSpaceB : Set ℝ := {0, 1, 3 / 2, 30, 30 + 2 / 25}
/-- Third finite subset `{0, 1, 3/2, 30, 40} ⊆ ℝ` in the Lipschitz triangle counterexample. -/
def lipTriSpaceC : Set ℝ := {0, 1, 3 / 2, 30, 40}

/-- Basepoint `0` of `lipTriSpaceA`. -/
def lipTriBaseA : lipTriSpaceA := ⟨0, by simp [lipTriSpaceA]⟩
/-- Basepoint `0` of `lipTriSpaceB`. -/
def lipTriBaseB : lipTriSpaceB := ⟨0, by simp [lipTriSpaceB]⟩
/-- Basepoint `0` of `lipTriSpaceC`. -/
def lipTriBaseC : lipTriSpaceC := ⟨0, by simp [lipTriSpaceC]⟩

/-- Properness of the finite subset `lipTriSpaceA`. -/
local instance instProperSpaceLipTriSpaceA : ProperSpace lipTriSpaceA :=
  ProperSpace.of_isClosed (((finite_singleton 30).insert (3 / 2)).insert 1 |>.insert 0).isClosed

/-- Properness of the finite subset `lipTriSpaceB`. -/
local instance instProperSpaceLipTriSpaceB : ProperSpace lipTriSpaceB :=
  ProperSpace.of_isClosed
    ((((finite_singleton (30 + 2 / 25 : ℝ)).insert 30).insert (3 / 2)).insert 1
      |>.insert 0).isClosed

/-- Properness of the finite subset `lipTriSpaceC`. -/
local instance instProperSpaceLipTriSpaceC : ProperSpace lipTriSpaceC :=
  ProperSpace.of_isClosed
    ((((finite_singleton (40 : ℝ)).insert 30).insert (3 / 2)).insert 1 |>.insert 0).isClosed

/-- Lipschitz self-map on `lipTriSpaceA` sending `1` and `3/2` to `30` and `0, 30` to `0`. -/
def lipTriMapA (p : lipTriSpaceA) : lipTriSpaceA :=
  if p.1 = 1 ∨ p.1 = 3 / 2 then ⟨30, by simp [lipTriSpaceA]⟩ else lipTriBaseA

/-- Lipschitz self-map on `lipTriSpaceB` sending `1 ↦ 30`, `3/2 ↦ 30 + 2/25`, and other points
to `0`. -/
def lipTriMapB (p : lipTriSpaceB) : lipTriSpaceB :=
  if p.1 = 1 then ⟨30, by simp [lipTriSpaceB]⟩
  else if p.1 = 3 / 2 then ⟨30 + 2 / 25, by simp [lipTriSpaceB]⟩
  else lipTriBaseB

/-- Lipschitz self-map on `lipTriSpaceC` sending `1 ↦ 30`, `3/2 ↦ 40`, and other points to `0`. -/
def lipTriMapC (p : lipTriSpaceC) : lipTriSpaceC :=
  if p.1 = 1 then ⟨30, by simp [lipTriSpaceC]⟩
  else if p.1 = 3 / 2 then ⟨40, by simp [lipTriSpaceC]⟩
  else lipTriBaseC

private lemma lipTriMapA_base : lipTriMapA lipTriBaseA = lipTriBaseA := by
  dsimp [lipTriMapA, lipTriBaseA]; split_ifs with h
  · rcases h with h | h <;> norm_num at h
  · rfl

private lemma lipTriMapB_base : lipTriMapB lipTriBaseB = lipTriBaseB := by
  dsimp [lipTriMapB, lipTriBaseB]; split_ifs with h1 h2
  · norm_num at h1
  · norm_num at h2
  · rfl

private lemma lipTriMapC_base : lipTriMapC lipTriBaseC = lipTriBaseC := by
  dsimp [lipTriMapC, lipTriBaseC]; split_ifs with h1 h2
  · norm_num at h1
  · norm_num at h2
  · rfl

private lemma lipschitzWith_500_of_sep_and_bdd {S : Set ℝ} {g : S → S}
    (hsep : ∀ u v : S, u ≠ v → 2 / 25 ≤ dist u v)
    (hbdd : ∀ u : S, 0 ≤ (g u : ℝ) ∧ (g u : ℝ) ≤ 40) :
    LipschitzWith 500 g := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · have hs := hsep u v huv
    have hd : dist (g u) (g v) ≤ 40 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [(hbdd u).1, (hbdd v).2], by linarith [(hbdd u).2, (hbdd v).1]⟩
    simp only [NNReal.coe_ofNat]
    linarith

/-- `lipTriMapA` is `500`-Lipschitz. -/
theorem lipschitzWith_lipTriMapA : LipschitzWith 500 lipTriMapA := by
  refine lipschitzWith_500_of_sep_and_bdd (fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_) fun u ↦ ?_
  · have hne : u ≠ v := fun h ↦ huv (Subtype.ext h)
    rw [Subtype.dist_eq, Real.dist_eq]
    rcases (by simpa [lipTriSpaceA] using hu : u = 0 ∨ u = 1 ∨ u = 3 / 2 ∨ u = 30) with
        rfl | rfl | rfl | rfl <;>
      rcases (by simpa [lipTriSpaceA] using hv : v = 0 ∨ v = 1 ∨ v = 3 / 2 ∨ v = 30) with
        rfl | rfl | rfl | rfl <;>
      (try contradiction) <;> norm_num
  · dsimp only [lipTriMapA, lipTriBaseA]; split_ifs <;> norm_num

/-- `lipTriMapB` is `500`-Lipschitz. -/
theorem lipschitzWith_lipTriMapB : LipschitzWith 500 lipTriMapB := by
  refine lipschitzWith_500_of_sep_and_bdd (fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_) fun u ↦ ?_
  · have hne : u ≠ v := fun h ↦ huv (Subtype.ext h)
    rw [Subtype.dist_eq, Real.dist_eq]
    rcases (by simpa [lipTriSpaceB] using hu :
        u = 0 ∨ u = 1 ∨ u = 3 / 2 ∨ u = 30 ∨ u = 30 + 2 / 25) with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases (by simpa [lipTriSpaceB] using hv :
        v = 0 ∨ v = 1 ∨ v = 3 / 2 ∨ v = 30 ∨ v = 30 + 2 / 25) with
        rfl | rfl | rfl | rfl | rfl <;>
      (try contradiction) <;> norm_num
  · dsimp only [lipTriMapB, lipTriBaseB]; split_ifs <;> norm_num

/-- `lipTriMapC` is `500`-Lipschitz. -/
theorem lipschitzWith_lipTriMapC : LipschitzWith 500 lipTriMapC := by
  refine lipschitzWith_500_of_sep_and_bdd (fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_) fun u ↦ ?_
  · have hne : u ≠ v := fun h ↦ huv (Subtype.ext h)
    rw [Subtype.dist_eq, Real.dist_eq]
    rcases (by simpa [lipTriSpaceC] using hu :
        u = 0 ∨ u = 1 ∨ u = 3 / 2 ∨ u = 30 ∨ u = 40) with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases (by simpa [lipTriSpaceC] using hv :
        v = 0 ∨ v = 1 ∨ v = 3 / 2 ∨ v = 30 ∨ v = 40) with
        rfl | rfl | rfl | rfl | rfl <;>
      (try contradiction) <;> norm_num
  · dsimp only [lipTriMapC, lipTriBaseC]; split_ifs <;> norm_num

private lemma mem_low_three_of_ball_ten {S : Set ℝ} {z : S} (hz0 : z.1 = 0)
    (hcases : ∀ p : S, p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 3 / 2 ∨ 30 ≤ p.1)
    {p : S} (hp : p ∈ Metric.ball z (1 / (1 / 10 : ℝ))) :
    p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 3 / 2 := by
  rw [Metric.mem_ball, Subtype.dist_eq, hz0, Real.dist_eq, sub_zero] at hp
  rcases hcases p with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exfalso; rw [abs_of_nonneg (by linarith)] at hp; norm_num at hp; linarith

/-- Upper bound `pointedC0GHDist lipTriBaseA lipTriMapA lipTriBaseB lipTriMapB ≤ 1 / 10`. -/
theorem pointedC0GHDist_lipTri_AB_le :
    pointedC0GHDist lipTriBaseA lipTriMapA lipTriBaseB lipTriMapB ≤ 1 / 10 := by
  have hA_cases : ∀ p : lipTriSpaceA, p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 3 / 2 ∨ 30 ≤ p.1 :=
    fun ⟨t, ht⟩ ↦ by
      rcases (by simpa [lipTriSpaceA] using ht : t = 0 ∨ t = 1 ∨ t = 3 / 2 ∨ t = 30) with
        rfl | rfl | rfl | rfl <;> norm_num
  have hB_cases : ∀ q : lipTriSpaceB, q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 3 / 2 ∨ 30 ≤ q.1 :=
    fun ⟨t, ht⟩ ↦ by
      rcases (by simpa [lipTriSpaceB] using ht :
        t = 0 ∨ t = 1 ∨ t = 3 / 2 ∨ t = 30 ∨ t = 30 + 2 / 25) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num
  let i : lipTriSpaceA → lipTriSpaceB := fun p ↦ ⟨p.1, by
    rcases (by simpa [lipTriSpaceA] using p.2 : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 3 / 2 ∨ p.1 = 30) with
      h | h | h | h <;> simp [lipTriSpaceB, h]⟩
  let j : lipTriSpaceB → lipTriSpaceA := fun q ↦
    if q.1 = 0 then ⟨0, by simp [lipTriSpaceA]⟩
    else if q.1 = 1 then ⟨1, by simp [lipTriSpaceA]⟩
    else if q.1 = 3 / 2 then ⟨3 / 2, by simp [lipTriSpaceA]⟩
    else ⟨30, by simp [lipTriSpaceA]⟩
  have hj_low : ∀ q : lipTriSpaceB, (q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 3 / 2) → (j q).1 = q.1 := by
    rintro q (h | h | h) <;> dsimp [j] <;> split_ifs <;> linarith
  have hi_pt : IsPointedGHApprox (1 / 10) lipTriBaseA lipTriBaseB i := by
    refine isPointedGHApprox_iff.mpr ⟨by norm_num, Subtype.ext rfl, ?_, fun q hq ↦ ?_⟩
    · refine (edistortionOn_le_of_forall (c := 0) fun p₁ _ p₂ _ ↦ ?_).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr (by norm_num))
      simp [i, Subtype.dist_eq]
    · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      have hlow := mem_low_three_of_ball_ten rfl hB_cases
        (Metric.ball_subset_ball (by norm_num) hq)
      let p : lipTriSpaceA := ⟨q.1, by rcases hlow with h | h | h <;> simp [lipTriSpaceA, h]⟩
      have hpB : p ∈ Metric.ball lipTriBaseA (1 / (1 / 10 : ℝ)) := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        rcases hlow with h | h | h <;> norm_num [p, lipTriBaseA, h]
      exact ⟨q, ⟨p, hpB, Subtype.ext rfl⟩, Metric.mem_ball_self (by norm_num)⟩
  have hj_pt : IsPointedGHApprox (1 / 10) lipTriBaseB lipTriBaseA j := by
    refine isPointedGHApprox_iff.mpr
      ⟨by norm_num, Subtype.ext (by simp [j, lipTriBaseB, lipTriBaseA]), ?_, fun p hp ↦ ?_⟩
    · refine (edistortionOn_le_of_forall (c := 0) fun q₁ hq₁ q₂ hq₂ ↦ ?_).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr (by norm_num))
      rw [Subtype.dist_eq, Subtype.dist_eq,
        hj_low q₁ (mem_low_three_of_ball_ten rfl hB_cases hq₁),
        hj_low q₂ (mem_low_three_of_ball_ten rfl hB_cases hq₂), sub_self, abs_zero]
    · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      have hlow := mem_low_three_of_ball_ten rfl hA_cases
        (Metric.ball_subset_ball (by norm_num) hp)
      let q : lipTriSpaceB := ⟨p.1, by rcases hlow with h | h | h <;> simp [lipTriSpaceB, h]⟩
      have hqB : q ∈ Metric.ball lipTriBaseB (1 / (1 / 10 : ℝ)) := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        rcases hlow with h | h | h <;> norm_num [q, lipTriBaseB, h]
      exact ⟨p, ⟨q, hqB, Subtype.ext (hj_low q hlow)⟩, Metric.mem_ball_self (by norm_num)⟩
  have hadm : IsPointedC0GHAdmissible (1 / 10) lipTriBaseA lipTriMapA lipTriBaseB lipTriMapB := by
    refine isPointedC0GHAdmissible_iff.mpr ⟨by norm_num, i, j,
      isTwoPointedGHApprox_iff.mpr ⟨hi_pt, by rw [lipTriMapA_base, lipTriMapB_base]; exact hi_pt⟩,
      isTwoPointedGHApprox_iff.mpr ⟨hj_pt, by rw [lipTriMapB_base, lipTriMapA_base]; exact hj_pt⟩,
      ?_, ?_⟩
    · refine (elocalC0Dist_le_of_forall (c := 2 / 25) fun p hp ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num))
      rw [Function.comp_apply, Function.comp_apply, Subtype.dist_eq, Real.dist_eq]
      rcases mem_low_three_of_ball_ten rfl hA_cases hp with h | h | h
      · have hp0 : p = ⟨0, by simp [lipTriSpaceA]⟩ := Subtype.ext h
        subst hp0
        norm_num [i, lipTriMapA, lipTriMapB, lipTriBaseA, lipTriBaseB]
      · have hp1 : p = ⟨1, by simp [lipTriSpaceA]⟩ := Subtype.ext h
        subst hp1
        norm_num [i, lipTriMapA, lipTriMapB, lipTriBaseA, lipTriBaseB]
      · have hp15 : p = ⟨3 / 2, by simp [lipTriSpaceA]⟩ := Subtype.ext h
        subst hp15
        norm_num [i, lipTriMapA, lipTriMapB, lipTriBaseA, lipTriBaseB]
    · refine (elocalC0Dist_le_of_forall (c := 0) fun q hq ↦ ?_).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr (by norm_num))
      rw [Function.comp_apply, Function.comp_apply, Subtype.dist_eq, Real.dist_eq]
      rcases mem_low_three_of_ball_ten rfl hB_cases hq with h | h | h
      · have hq0 : q = ⟨0, by simp [lipTriSpaceB]⟩ := Subtype.ext h
        subst hq0
        norm_num [j, lipTriMapA, lipTriMapB, lipTriBaseA, lipTriBaseB]
      · have hq1 : q = ⟨1, by simp [lipTriSpaceB]⟩ := Subtype.ext h
        subst hq1
        norm_num [j, lipTriMapA, lipTriMapB, lipTriBaseA, lipTriBaseB]
      · have hq15 : q = ⟨3 / 2, by simp [lipTriSpaceB]⟩ := Subtype.ext h
        subst hq15
        norm_num [j, lipTriMapA, lipTriMapB, lipTriBaseA, lipTriBaseB]
  rw [pointedC0GHDist_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ hadm

/-- Upper bound `pointedC0GHDist lipTriBaseB lipTriMapB lipTriBaseC lipTriMapC ≤ 1 / 10`. -/
theorem pointedC0GHDist_lipTri_BC_le :
    pointedC0GHDist lipTriBaseB lipTriMapB lipTriBaseC lipTriMapC ≤ 1 / 10 := by
  have hB_cases : ∀ q : lipTriSpaceB, q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 3 / 2 ∨ 30 ≤ q.1 :=
    fun ⟨t, ht⟩ ↦ by
      rcases (by simpa [lipTriSpaceB] using ht :
        t = 0 ∨ t = 1 ∨ t = 3 / 2 ∨ t = 30 ∨ t = 30 + 2 / 25) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hC_cases : ∀ r : lipTriSpaceC, r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 3 / 2 ∨ 30 ≤ r.1 :=
    fun ⟨t, ht⟩ ↦ by
      rcases (by simpa [lipTriSpaceC] using ht :
        t = 0 ∨ t = 1 ∨ t = 3 / 2 ∨ t = 30 ∨ t = 40) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num
  let i : lipTriSpaceB → lipTriSpaceC := fun q ↦
    if q.1 = 0 then ⟨0, by simp [lipTriSpaceC]⟩
    else if q.1 = 1 then ⟨1, by simp [lipTriSpaceC]⟩
    else if q.1 = 3 / 2 then ⟨3 / 2, by simp [lipTriSpaceC]⟩
    else if q.1 = 30 then ⟨30, by simp [lipTriSpaceC]⟩
    else ⟨40, by simp [lipTriSpaceC]⟩
  let j : lipTriSpaceC → lipTriSpaceB := fun r ↦
    if r.1 = 0 then ⟨0, by simp [lipTriSpaceB]⟩
    else if r.1 = 1 then ⟨1, by simp [lipTriSpaceB]⟩
    else if r.1 = 3 / 2 then ⟨3 / 2, by simp [lipTriSpaceB]⟩
    else if r.1 = 30 then ⟨30, by simp [lipTriSpaceB]⟩
    else ⟨30 + 2 / 25, by simp [lipTriSpaceB]⟩
  have hi_low : ∀ q : lipTriSpaceB, (q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 3 / 2) → (i q).1 = q.1 := by
    rintro q (h | h | h) <;> dsimp [i] <;> split_ifs <;> linarith
  have hj_low : ∀ r : lipTriSpaceC, (r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 3 / 2) → (j r).1 = r.1 := by
    rintro r (h | h | h) <;> dsimp [j] <;> split_ifs <;> linarith
  have hi_pt : IsPointedGHApprox (1 / 10) lipTriBaseB lipTriBaseC i := by
    refine isPointedGHApprox_iff.mpr
      ⟨by norm_num, Subtype.ext (by simp [i, lipTriBaseB, lipTriBaseC]), ?_, fun r hr ↦ ?_⟩
    · refine (edistortionOn_le_of_forall (c := 0) fun q₁ hq₁ q₂ hq₂ ↦ ?_).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr (by norm_num))
      rw [Subtype.dist_eq, Subtype.dist_eq,
        hi_low q₁ (mem_low_three_of_ball_ten rfl hB_cases hq₁),
        hi_low q₂ (mem_low_three_of_ball_ten rfl hB_cases hq₂), sub_self, abs_zero]
    · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      have hlow := mem_low_three_of_ball_ten rfl hC_cases
        (Metric.ball_subset_ball (by norm_num) hr)
      let q : lipTriSpaceB := ⟨r.1, by rcases hlow with h | h | h <;> simp [lipTriSpaceB, h]⟩
      have hqB : q ∈ Metric.ball lipTriBaseB (1 / (1 / 10 : ℝ)) := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        rcases hlow with h | h | h <;> norm_num [q, lipTriBaseB, h]
      exact ⟨r, ⟨q, hqB, Subtype.ext (hi_low q hlow)⟩, Metric.mem_ball_self (by norm_num)⟩
  have hj_pt : IsPointedGHApprox (1 / 10) lipTriBaseC lipTriBaseB j := by
    refine isPointedGHApprox_iff.mpr
      ⟨by norm_num, Subtype.ext (by simp [j, lipTriBaseB, lipTriBaseC]), ?_, fun q hq ↦ ?_⟩
    · refine (edistortionOn_le_of_forall (c := 0) fun r₁ hr₁ r₂ hr₂ ↦ ?_).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr (by norm_num))
      rw [Subtype.dist_eq, Subtype.dist_eq,
        hj_low r₁ (mem_low_three_of_ball_ten rfl hC_cases hr₁),
        hj_low r₂ (mem_low_three_of_ball_ten rfl hC_cases hr₂), sub_self, abs_zero]
    · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      have hlow := mem_low_three_of_ball_ten rfl hB_cases
        (Metric.ball_subset_ball (by norm_num) hq)
      let r : lipTriSpaceC := ⟨q.1, by rcases hlow with h | h | h <;> simp [lipTriSpaceC, h]⟩
      have hrB : r ∈ Metric.ball lipTriBaseC (1 / (1 / 10 : ℝ)) := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        rcases hlow with h | h | h <;> norm_num [r, lipTriBaseC, h]
      exact ⟨q, ⟨r, hrB, Subtype.ext (hj_low r hlow)⟩, Metric.mem_ball_self (by norm_num)⟩
  have hadm : IsPointedC0GHAdmissible (1 / 10) lipTriBaseB lipTriMapB lipTriBaseC lipTriMapC := by
    refine isPointedC0GHAdmissible_iff.mpr ⟨by norm_num, i, j,
      isTwoPointedGHApprox_iff.mpr ⟨hi_pt, by rw [lipTriMapB_base, lipTriMapC_base]; exact hi_pt⟩,
      isTwoPointedGHApprox_iff.mpr ⟨hj_pt, by rw [lipTriMapC_base, lipTriMapB_base]; exact hj_pt⟩,
      ?_, ?_⟩
    · refine (elocalC0Dist_le_of_forall (c := 0) fun q hq ↦ ?_).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr (by norm_num))
      rw [Function.comp_apply, Function.comp_apply, Subtype.dist_eq, Real.dist_eq]
      rcases mem_low_three_of_ball_ten rfl hB_cases hq with h | h | h
      · have hq0 : q = ⟨0, by simp [lipTriSpaceB]⟩ := Subtype.ext h
        subst hq0
        norm_num [i, lipTriMapB, lipTriMapC, lipTriBaseB, lipTriBaseC]
      · have hq1 : q = ⟨1, by simp [lipTriSpaceB]⟩ := Subtype.ext h
        subst hq1
        norm_num [i, lipTriMapB, lipTriMapC, lipTriBaseB, lipTriBaseC]
      · have hq15 : q = ⟨3 / 2, by simp [lipTriSpaceB]⟩ := Subtype.ext h
        subst hq15
        norm_num [i, lipTriMapB, lipTriMapC, lipTriBaseB, lipTriBaseC]
    · refine (elocalC0Dist_le_of_forall (c := 0) fun r hr ↦ ?_).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr (by norm_num))
      rw [Function.comp_apply, Function.comp_apply, Subtype.dist_eq, Real.dist_eq]
      rcases mem_low_three_of_ball_ten rfl hC_cases hr with h | h | h
      · have hr0 : r = ⟨0, by simp [lipTriSpaceC]⟩ := Subtype.ext h
        subst hr0
        norm_num [j, lipTriMapB, lipTriMapC, lipTriBaseB, lipTriBaseC]
      · have hr1 : r = ⟨1, by simp [lipTriSpaceC]⟩ := Subtype.ext h
        subst hr1
        norm_num [j, lipTriMapB, lipTriMapC, lipTriBaseB, lipTriBaseC]
      · have hr15 : r = ⟨3 / 2, by simp [lipTriSpaceC]⟩ := Subtype.ext h
        subst hr15
        norm_num [j, lipTriMapB, lipTriMapC, lipTriBaseB, lipTriBaseC]
  rw [pointedC0GHDist_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ hadm

/-- Lower bound `9 / 20 ≤ pointedC0GHDist lipTriBaseA lipTriMapA lipTriBaseC lipTriMapC`. -/
theorem pointedC0GHDist_lipTri_AC_ge :
    9 / 20 ≤ pointedC0GHDist lipTriBaseA lipTriMapA lipTriBaseC lipTriMapC := by
  obtain ⟨ε₀, hε₀⟩ :=
    (exists_isPointedC0GHAdmissible_iff lipTriBaseA lipTriMapA lipTriBaseC lipTriMapC).mpr
      (by simp [lipTriMapA_base, lipTriMapC_base])
  rw [pointedC0GHDist_def]
  refine le_csInf ⟨ε₀, hε₀⟩ fun ε hadm ↦ ?_
  by_contra! hlt
  rcases isPointedC0GHAdmissible_iff.mp hadm with ⟨hε_pos, i, _, hi, -, hc0, -⟩
  rcases isPointedGHApprox_iff.mp (isTwoPointedGHApprox_iff.mp hi).1 with ⟨-, hix, hdis, -⟩
  have hrad : (20 / 9 : ℝ) < 1 / ε := by
    simpa using one_div_lt_one_div_of_lt hε_pos hlt
  let p0 : lipTriSpaceA := lipTriBaseA
  let p1 : lipTriSpaceA := ⟨1, by simp [lipTriSpaceA]⟩
  let p15 : lipTriSpaceA := ⟨3 / 2, by simp [lipTriSpaceA]⟩
  let p30 : lipTriSpaceA := ⟨30, by simp [lipTriSpaceA]⟩
  have hp0B : p0 ∈ Metric.ball lipTriBaseA (1 / ε) :=
    Metric.mem_ball_self (one_div_pos.mpr hε_pos)
  have hp1B : p1 ∈ Metric.ball lipTriBaseA (1 / ε) := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hd : |(1 : ℝ) - 0| = 1 := by norm_num
    dsimp [p1, lipTriBaseA]; rw [hd]; linarith
  have hp15B : p15 ∈ Metric.ball lipTriBaseA (1 / ε) := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hd : |(3 / 2 : ℝ) - 0| = 3 / 2 := by norm_num
    dsimp [p15, lipTriBaseA]; rw [hd]; linarith
  have hd1 := abs_dist_sub_le_of_edistortionOn_le hε_pos.le hdis.le hp1B hp0B
  have hd15 := abs_dist_sub_le_of_edistortionOn_le hε_pos.le hdis.le hp15B hp0B
  rw [show i p0 = lipTriBaseC from hix] at hd1 hd15
  have hi1_val : (i p1).1 = 1 := by
    have hmem := (i p1).2
    simp only [Subtype.dist_eq, Real.dist_eq, p1, p0, lipTriBaseA, lipTriBaseC, sub_zero] at hd1
    rcases (by simpa [lipTriSpaceC] using hmem :
      (i p1).1 = 0 ∨ (i p1).1 = 1 ∨ (i p1).1 = 3 / 2 ∨ (i p1).1 = 30 ∨ (i p1).1 = 40) with
      h | h | h | h | h
    · exfalso; rw [h] at hd1; norm_num at hd1; linarith
    · exact h
    · exfalso; rw [h] at hd1; norm_num at hd1; linarith
    · exfalso; rw [h] at hd1; norm_num at hd1; linarith
    · exfalso; rw [h] at hd1; norm_num at hd1; linarith
  have hi15_val : (i p15).1 = 3 / 2 := by
    have hmem := (i p15).2
    simp only [Subtype.dist_eq, Real.dist_eq, p15, p0, lipTriBaseA, lipTriBaseC, sub_zero] at hd15
    rcases (by simpa [lipTriSpaceC] using hmem :
      (i p15).1 = 0 ∨ (i p15).1 = 1 ∨ (i p15).1 = 3 / 2 ∨ (i p15).1 = 30 ∨ (i p15).1 = 40) with
      h | h | h | h | h
    · exfalso; rw [h] at hd15; norm_num at hd15; linarith
    · exfalso; rw [h] at hd15; norm_num at hd15; linarith
    · exact h
    · exfalso; rw [h] at hd15; norm_num at hd15; linarith
    · exfalso; rw [h] at hd15; norm_num at hd15; linarith
  have hc_1 := dist_le_of_elocalC0Dist_le hε_pos.le hc0.le hp1B
  have hc_15 := dist_le_of_elocalC0Dist_le hε_pos.le hc0.le hp15B
  have hf1 : lipTriMapA p1 = p30 := by ext; simp [lipTriMapA, p1, p30]
  have hf15 : lipTriMapA p15 = p30 := by ext; simp [lipTriMapA, p15, p30]
  have hg1 : (lipTriMapC (i p1)).1 = 30 := by simp [lipTriMapC, hi1_val]
  have hg15 : (lipTriMapC (i p15)).1 = 40 := by
    dsimp [lipTriMapC]; rw [hi15_val]; split_ifs <;> norm_num at *
  simp only [Function.comp_apply, hf1, Subtype.dist_eq, hg1, Real.dist_eq] at hc_1
  simp only [Function.comp_apply, hf15, Subtype.dist_eq, hg15, Real.dist_eq] at hc_15
  linarith [abs_sub_le (30 : ℝ) (i p30).1 40, abs_sub_comm (30 : ℝ) (i p30).1,
    show |(30 : ℝ) - 40| = 10 by norm_num]

/-- Counterexample showing that the constant `2` in the pointed `C^0`-GH relaxed triangle
inequality fails for general `C`-Lipschitz self-maps on proper pointed metric spaces, even when
both adjacent distances are `≤ 1 / 10 < 1 / 2`. -/
theorem pointedC0GHDist_constant_two_lipschitz_counterexample :
    ProperSpace lipTriSpaceA ∧ ProperSpace lipTriSpaceB ∧ ProperSpace lipTriSpaceC ∧
      (∃ K, LipschitzWith K lipTriMapA) ∧ (∃ K, LipschitzWith K lipTriMapB) ∧
      (∃ K, LipschitzWith K lipTriMapC) ∧
      pointedC0GHDist lipTriBaseA lipTriMapA lipTriBaseB lipTriMapB ≤ 1 / 10 ∧
      pointedC0GHDist lipTriBaseB lipTriMapB lipTriBaseC lipTriMapC ≤ 1 / 10 ∧
      2 * (pointedC0GHDist lipTriBaseA lipTriMapA lipTriBaseB lipTriMapB +
        pointedC0GHDist lipTriBaseB lipTriMapB lipTriBaseC lipTriMapC) <
        pointedC0GHDist lipTriBaseA lipTriMapA lipTriBaseC lipTriMapC := by
  refine ⟨inferInstance, inferInstance, inferInstance, ⟨500, lipschitzWith_lipTriMapA⟩,
    ⟨500, lipschitzWith_lipTriMapB⟩, ⟨500, lipschitzWith_lipTriMapC⟩,
    pointedC0GHDist_lipTri_AB_le, pointedC0GHDist_lipTri_BC_le, ?_⟩
  linarith [pointedC0GHDist_lipTri_AB_le, pointedC0GHDist_lipTri_BC_le,
    pointedC0GHDist_lipTri_AC_ge]

/-! ### Section 2–3: Ball inclusion `r - ε`, Lemma 2.2, and two-pointed `4ε`-inverse remark -/

/-- Counterexample showing that `IsPointedGHApprox ε x y i` does not imply the literal
`ball y (r - ε) ⊆ epsTube ε (i '' ball x r)` inclusion (`pGHstable1.tex:294–297`), even on finite
proper subsets of `ℝ`, requiring the repaired radius `r - 2 * ε`. -/
theorem pointedGHApprox_ball_sub_eps_counterexample :
    ∃ (X Y : Set ℝ) (x : ↥X) (y : ↥Y) (i : ↥X → ↥Y),
      ProperSpace ↥X ∧ ProperSpace ↥Y ∧
      IsPointedGHApprox (1 / 4) x y i ∧
      ¬ Metric.ball y (1 - 1 / 4) ⊆ epsTube (1 / 4) (i '' Metric.ball x 1) := by
  let X : Set ℝ := {0, 101 / 100}
  let Y : Set ℝ := {0, 3 / 5, 4 / 5}
  let x : ↥X := ⟨0, by simp [X]⟩
  let y : ↥Y := ⟨0, by simp [Y]⟩
  let y35 : ↥Y := ⟨3 / 5, by simp [Y]⟩
  let y45 : ↥Y := ⟨4 / 5, by simp [Y]⟩
  let i : ↥X → ↥Y := fun p ↦ if p.1 = 0 then y else y45
  have hPX : ProperSpace ↥X :=
    ProperSpace.of_isClosed ((finite_singleton (101 / 100 : ℝ)).insert 0).isClosed
  have hPY : ProperSpace ↥Y :=
    ProperSpace.of_isClosed
      (((finite_singleton (4 / 5 : ℝ)).insert (3 / 5)).insert 0).isClosed
  have hi_pgh : IsPointedGHApprox (1 / 4) x y i := by
    refine isPointedGHApprox_iff.mpr ⟨by norm_num, by simp [i, x], ?_, fun q _ ↦ ?_⟩
    · refine (edistortionOn_le_of_forall (c := 21 / 100) fun a _ b _ ↦ ?_).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
      have ha' := a.2; have hb' := b.2
      simp only [X, mem_insert_iff, mem_singleton_iff] at ha' hb'
      rcases ha' with ha | ha <;> rcases hb' with hb | hb <;>
        simp only [i, Subtype.dist_eq, Real.dist_eq, ha, hb, y, y45] <;> norm_num
    · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      have hq' := q.2
      simp only [Y, mem_insert_iff, mem_singleton_iff] at hq'
      rcases hq' with hq | hq | hq
      · refine ⟨y, ⟨x, Metric.mem_ball_self (by norm_num), by simp [i, x]⟩, ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hq]; simp only [y]; norm_num
      · refine ⟨y45, ⟨⟨101 / 100, by simp [X]⟩, ?_, ?_⟩, ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; simp only [x]; norm_num
        · simp [i]
        · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hq]; simp only [y45]; norm_num
      · refine ⟨y45, ⟨⟨101 / 100, by simp [X]⟩, ?_, ?_⟩, ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; simp only [x]; norm_num
        · simp [i]
        · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hq]; simp only [y45]; norm_num
  refine ⟨X, Y, x, y, i, hPX, hPY, hi_pgh, fun hsub ↦ ?_⟩
  have hy35_ball : y35 ∈ Metric.ball y (1 - 1 / 4) := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; simp only [y35, y]; norm_num
  have hmem := hsub hy35_ball
  rw [epsTube_eq_biUnion_ball, mem_iUnion₂] at hmem
  rcases hmem with ⟨_, ⟨p, hp_ball, rfl⟩, hdist⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hp_ball hdist
  have hp' := p.2
  simp only [X, mem_insert_iff, mem_singleton_iff] at hp'
  rcases hp' with hp | hp
  · simp only [i, hp, ↓reduceIte, y35, y] at hdist
    norm_num at hdist
  · simp only [hp, x] at hp_ball
    norm_num at hp_ball

/-- Counterexample showing that Lemma 2.2(1) (`pGHstable1.tex:549–556`) fails without local
boundedness of `f_k` on compact proper `X = {0, 1}` into proper `Y = ℝ`, even when `f_k` is
equicontinuous and fixes the basepoint `0`. -/
theorem lemma2_2_missing_local_boundedness_counterexample :
    ∃ (X : Set ℝ) (x : ↥X) (fSeq : ℕ → ↥X → ℝ),
      CompactSpace ↥X ∧ ProperSpace ↥X ∧ ProperSpace ℝ ∧
      IsEquicontinuousFamily fSeq ∧
      (∀ k, fSeq k x = 0) ∧
      (∀ k : ℕ, IsPointedGHApprox (1 / ((k : ℝ) + 1)) x x id) ∧
      (∀ k : ℕ, IsPointedGHApprox (1 / ((k : ℝ) + 1)) (0 : ℝ) (0 : ℝ) id) ∧
      ¬ ∃ f : ↥X → ℝ, TendstoMapPointedGH (fun _ ↦ id) (fun _ ↦ id) fSeq f := by
  let X : Set ℝ := {0, 1}
  let x : ↥X := ⟨0, by simp [X]⟩
  let x1 : ↥X := ⟨1, by simp [X]⟩
  let fSeq : ℕ → ↥X → ℝ := fun k p ↦ if p.1 = 0 then 0 else (k : ℝ)
  have hCX : CompactSpace ↥X :=
    isCompact_iff_compactSpace.mp ((finite_singleton (1 : ℝ)).insert 0).isCompact
  have hPX : ProperSpace ↥X :=
    ProperSpace.of_isClosed ((finite_singleton (1 : ℝ)).insert 0).isClosed
  have hequi : IsEquicontinuousFamily fSeq := fun ε hε ↦ ⟨1 / 2, by norm_num, fun k a b hab ↦ by
    rw [Subtype.dist_eq, Real.dist_eq] at hab
    have hEq : a = b := by
      ext
      have ha' := a.2; have hb' := b.2
      simp only [X, mem_insert_iff, mem_singleton_iff] at ha' hb'
      rcases ha' with ha | ha <;> rcases hb' with hb | hb
      · rw [ha, hb]
      · rw [ha, hb] at hab; norm_num at hab
      · rw [ha, hb] at hab; norm_num at hab
      · rw [ha, hb]
    rw [hEq, dist_self]
    exact hε⟩
  have hid_pgh : ∀ {Z : Type} [MetricSpace Z] (z : Z) (k : ℕ),
      IsPointedGHApprox (1 / ((k : ℝ) + 1)) z z id := fun z k ↦ by
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    refine isPointedGHApprox_iff.mpr ⟨hpos, rfl, ?_, fun q hq ↦ ?_⟩
    · refine (edistortionOn_le_of_forall (c := 0) fun _ _ _ _ ↦ by simp).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hpos)
    · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      exact ⟨q, ⟨q, Metric.ball_subset_ball (by linarith) hq, rfl⟩, Metric.mem_ball_self hpos⟩
  refine ⟨X, x, fSeq, hCX, hPX, inferInstance, hequi, fun k ↦ by simp [fSeq, x],
    fun k ↦ hid_pgh x k, fun k ↦ hid_pgh (0 : ℝ) k, ?_⟩
  rintro ⟨f, φ, hφ, hlim⟩
  have h1 := hlim (fun _ ↦ x1) x1 (by simp)
  have hlt := (Metric.tendsto_nhds.mp h1) 1 zero_lt_one
  rw [Filter.eventually_atTop] at hlt
  obtain ⟨N, hN⟩ := hlt
  let j : ℕ := max N (Nat.ceil (|f x1| + 2))
  have hj := hN j (le_max_left _ _)
  have hφj : (j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφ.id_le j
  have hceil : |f x1| + 2 ≤ (j : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N (Nat.ceil (|f x1| + 2)))
  have hfx1 : fSeq (φ j) x1 = (φ j : ℝ) := by simp [fSeq, x1]
  simp only [id_eq, hfx1, Real.dist_eq, sub_zero, abs_abs] at hj
  linarith [abs_sub_abs_le_abs_sub (φ j : ℝ) (f x1),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (φ j))]

/-- Counterexample showing that Lemma 2.2 (`pGHstable1.tex:549–560`) cannot conclude global
`TendstoMapPointedGH` without bounding sequences `p_k` inside balls `ball x_k R`, even when
`X_k = Y_k = X = Y = ℝ` and `f_k = id` is isometric. -/
theorem lemma2_2_global_tendstoMapPointedGH_counterexample :
    ∃ (iSeq : ℕ → ℝ → ℝ),
      ProperSpace ℝ ∧
      IsEquicontinuousFamily (fun _ : ℕ ↦ (id : ℝ → ℝ)) ∧
      (∀ _ : ℕ, Isometry (id : ℝ → ℝ)) ∧
      (∀ k : ℕ, IsPointedGHApprox (1 / ((k : ℝ) + 1)) (0 : ℝ) (0 : ℝ) (iSeq k)) ∧
      (∀ k : ℕ, IsPointedGHApprox (1 / ((k : ℝ) + 1)) (0 : ℝ) (0 : ℝ) id) ∧
      ¬ ∃ f : ℝ → ℝ, TendstoMapPointedGH iSeq (fun _ ↦ id) (fun _ ↦ id) f := by
  let iSeq : ℕ → ℝ → ℝ := fun k t ↦ if |t| < (k : ℝ) + 1 then t else 0
  have hi_pgh : ∀ k : ℕ, IsPointedGHApprox (1 / ((k : ℝ) + 1)) (0 : ℝ) (0 : ℝ) (iSeq k) :=
    fun k ↦ by
      have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      have hinv : 1 / (1 / ((k : ℝ) + 1)) = (k : ℝ) + 1 := one_div_one_div _
      have heq_on : ∀ t ∈ Metric.ball (0 : ℝ) (1 / (1 / ((k : ℝ) + 1))), iSeq k t = t :=
        fun t ht ↦ by
          rw [hinv, Metric.mem_ball, Real.dist_eq, sub_zero] at ht
          simp [iSeq, ht]
      refine isPointedGHApprox_iff.mpr ⟨hpos, by simp [iSeq], ?_, fun q hq ↦ ?_⟩
      · refine (edistortionOn_le_of_forall (c := 0) fun a ha b hb ↦ by
          rw [heq_on a ha, heq_on b hb, sub_self, abs_zero]).trans_lt
            (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hpos)
      · have hqB : q ∈ Metric.ball (0 : ℝ) (1 / (1 / ((k : ℝ) + 1))) :=
          Metric.ball_subset_ball (by linarith) hq
        rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
        exact ⟨q, ⟨q, hqB, heq_on q hqB⟩, Metric.mem_ball_self hpos⟩
  have hid_pgh : ∀ k : ℕ, IsPointedGHApprox (1 / ((k : ℝ) + 1)) (0 : ℝ) (0 : ℝ) id := fun k ↦ by
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    refine isPointedGHApprox_iff.mpr ⟨hpos, rfl, ?_, fun q hq ↦ ?_⟩
    · refine (edistortionOn_le_of_forall (c := 0) fun _ _ _ _ ↦ by simp).trans_lt
        (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hpos)
    · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      exact ⟨q, ⟨q, Metric.ball_subset_ball (by linarith) hq, rfl⟩, Metric.mem_ball_self hpos⟩
  refine ⟨iSeq, inferInstance, fun ε hε ↦ ⟨ε, hε, fun _ _ _ h ↦ h⟩, fun _ ↦ isometry_id,
    hi_pgh, hid_pgh, ?_⟩
  rintro ⟨f, φ, hφ, hlim⟩
  have hconv : Tendsto (fun j ↦ dist (iSeq (φ j) ((φ j : ℝ) + 2)) (0 : ℝ)) atTop (𝓝 0) := by
    have hzero : ∀ j, iSeq (φ j) ((φ j : ℝ) + 2) = 0 := fun j ↦ by
      have hge : ¬ |((φ j : ℝ) + 2)| < (φ j : ℝ) + 1 := by
        rw [abs_of_pos (by positivity)]
        linarith
      simp [iSeq, hge]
    simp [hzero]
  have hf0 := hlim (fun j ↦ (φ j : ℝ) + 2) 0 hconv
  have hlt := (Metric.tendsto_nhds.mp hf0) 1 zero_lt_one
  rw [Filter.eventually_atTop] at hlt
  obtain ⟨N, hN⟩ := hlt
  let j : ℕ := max N (Nat.ceil (|f 0| + 2))
  have hj := hN j (le_max_left _ _)
  have hφj : (j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφ.id_le j
  have hceil : |f 0| + 2 ≤ (j : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N (Nat.ceil (|f 0| + 2)))
  simp only [id_eq, Real.dist_eq, sub_zero, abs_abs] at hj
  linarith [abs_sub_abs_le_abs_sub ((φ j : ℝ) + 2) (f 0),
    abs_of_pos (by positivity : (0 : ℝ) < (φ j : ℝ) + 2)]

/-- Counterexample showing that the unguarded two-pointed `4ε`-inverse remark at
`pGHstable1.tex:869` fails without controlling the separation between basepoint pairs
`(x, f x)` and `(y, g y)`: on proper finite subsets `X = {0, 10}` and `Y = {0, 1 / 8}` of `ℝ` at
`ε = 1 / 4`, `i` satisfies `IsTwoPointedGHApprox (1 / 4)` and `elocalC0Dist = 0`, yet no
`i' : Y → X` satisfies `IsTwoPointedGHApprox (4 * (1 / 4))`. -/
theorem twoPointed_four_mul_symm_counterexample :
    ∃ (X Y : Set ℝ) (x : ↥X) (y : ↥Y) (f : ↥X → ↥X) (g : ↥Y → ↥Y) (i : ↥X → ↥Y),
      ProperSpace ↥X ∧ ProperSpace ↥Y ∧
      IsTwoPointedGHApprox (1 / 4) x (f x) y (g y) i ∧
      elocalC0Dist (1 / 4) x (i ∘ f) (g ∘ i) < ENNReal.ofReal (1 / 4) ∧
      ¬ ∃ i' : ↥Y → ↥X, IsTwoPointedGHApprox (4 * (1 / 4)) y (g y) x (f x) i' := by
  let X : Set ℝ := {0, 10}
  let Y : Set ℝ := {0, 1 / 8}
  let x : ↥X := ⟨0, by simp [X]⟩
  let x10 : ↥X := ⟨10, by simp [X]⟩
  let y : ↥Y := ⟨0, by simp [Y]⟩
  let y8 : ↥Y := ⟨1 / 8, by simp [Y]⟩
  let f : ↥X → ↥X := fun p ↦ if p.1 = 0 then x10 else x
  let g : ↥Y → ↥Y := fun q ↦ if q.1 = 0 then y8 else y
  let i : ↥X → ↥Y := fun p ↦ if p.1 = 0 then y else y8
  have hPX : ProperSpace ↥X :=
    ProperSpace.of_isClosed ((finite_singleton (10 : ℝ)).insert 0).isClosed
  have hPY : ProperSpace ↥Y :=
    ProperSpace.of_isClosed ((finite_singleton (1 / 8 : ℝ)).insert 0).isClosed
  have hfx : f x = x10 := by simp [f, x]
  have hgy : g y = y8 := by simp [g, y]
  have hball_x : ∀ p ∈ Metric.ball x (1 / (1 / 4 : ℝ)), p = x := fun p hp ↦ by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hp
    ext
    have hp' := p.2
    simp only [X, mem_insert_iff, mem_singleton_iff] at hp'
    rcases hp' with h | h
    · exact h
    · rw [h] at hp; simp only [x] at hp; norm_num at hp
  have hball_x10 : ∀ p ∈ Metric.ball x10 (1 / (1 / 4 : ℝ)), p = x10 := fun p hp ↦ by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hp
    ext
    have hp' := p.2
    simp only [X, mem_insert_iff, mem_singleton_iff] at hp'
    rcases hp' with h | h
    · rw [h] at hp; simp only [x10] at hp; norm_num at hp
    · exact h
  have hi_two : IsTwoPointedGHApprox (1 / 4) x (f x) y (g y) i := by
    rw [hfx, hgy, isTwoPointedGHApprox_iff]
    refine ⟨isPointedGHApprox_iff.mpr ⟨by norm_num, by simp [i, x], ?_, fun q _ ↦ ?_⟩,
      isPointedGHApprox_iff.mpr ⟨by norm_num, by simp [i, x10], ?_, fun q _ ↦ ?_⟩⟩
    · refine (edistortionOn_le_of_forall (c := 0) fun a ha b hb ↦ by
        rw [hball_x a ha, hball_x b hb]; simp).trans_lt
          (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr (by norm_num))
    · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      refine ⟨y, ⟨x, Metric.mem_ball_self (by norm_num), by simp [i, x]⟩, ?_⟩
      have hq' := q.2; simp only [Y, mem_insert_iff, mem_singleton_iff] at hq'
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      rcases hq' with hq | hq <;> rw [hq] <;> simp only [y] <;> norm_num
    · refine (edistortionOn_le_of_forall (c := 0) fun a ha b hb ↦ by
        rw [hball_x10 a ha, hball_x10 b hb]; simp).trans_lt
          (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr (by norm_num))
    · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
      refine ⟨y8, ⟨x10, Metric.mem_ball_self (by norm_num), by simp [i, x10]⟩, ?_⟩
      have hq' := q.2; simp only [Y, mem_insert_iff, mem_singleton_iff] at hq'
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      rcases hq' with hq | hq <;> rw [hq] <;> simp only [y8] <;> norm_num
  have hloc : elocalC0Dist (1 / 4) x (i ∘ f) (g ∘ i) < ENNReal.ofReal (1 / 4) := by
    refine (elocalC0Dist_le_of_forall (c := 0) fun p hp ↦ ?_).trans_lt
      (by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr (by norm_num))
    rw [hball_x p hp]
    simp [Function.comp_apply, f, g, i, x, x10, y]
  refine ⟨X, Y, x, y, f, g, i, hPX, hPY, hi_two, hloc, ?_⟩
  rintro ⟨i', hi'⟩
  rcases isTwoPointedGHApprox_iff.mp hi' with ⟨h1, h2⟩
  have hi'y : i' y = x := (isPointedGHApprox_iff.mp h1).2.1
  have hi'y8 : i' y8 = x10 := by
    have := (isPointedGHApprox_iff.mp h2).2.1
    rwa [hgy, hfx] at this
  have hdis := (isPointedGHApprox_iff.mp h1).2.2.1
  have hy_mem : y ∈ Metric.ball y (1 / (4 * (1 / 4 : ℝ))) := Metric.mem_ball_self (by norm_num)
  have hy8_mem : y8 ∈ Metric.ball y (1 / (4 * (1 / 4 : ℝ))) := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; simp only [y8, y]; norm_num
  have hbd := abs_dist_sub_le_of_edistortionOn_le (by norm_num) hdis.le hy_mem hy8_mem
  rw [hi'y, hi'y8, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at hbd
  simp only [x, x10, y, y8] at hbd
  norm_num at hbd

end Papers.arxiv_2204_06649
