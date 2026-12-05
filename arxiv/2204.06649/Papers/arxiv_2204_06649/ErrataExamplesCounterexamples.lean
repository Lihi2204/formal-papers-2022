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

public import Papers.arxiv_2204_06649.ErrataStabilityCounterexamples
public import Papers.arxiv_2204_06649.CherryAndCircleExamples
public import PaperLib.Dynamics.Circle.ExpandingMap
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 4 Remark 4.2 and Example 2–3 Counterexamples

This module formalizes genuine-carrier counterexamples for Remark 4.2 and Examples 2–3 in Section 4
of `arXiv:2204.06649v1` (*Pointed Gromov-Hausdorff Topological Stability for non-compact metric
spaces* by Henry Mauricio Sánchez Sanabria and Luis Eduardo Osorio Acevedo), as documented in
`README.md#formalization-notes`, under standard Lean axioms:

- **Example 2 & Example 3 hypotheses on `UnitAddCircle` and `CherryFlowSystem` (Section 4,
  L1324–1332, L1366–1368)**:
  Irrational circle rotation `irrationalCircleRot` has no periodic orbits
  (`∀ n > 0, (f ^ n) z ≠ z`) and everywhere dense orbits yet fails
  `Dynamics.HasTopologicalShadowing`, `Dynamics.HasTwoSidedShadowing`, `IsCExpansive`, and all six
  topological/GH stability predicates (`irrationalCircleRot_not_stable`); any compact metric
  `CherryFlowSystem` time-`1` map fails both `IsCExpansive` and `Dynamics.IsTwoSidedExpansive`; and
  the circle doubling map `Dynamics.circleMulMap 2` is non-injective (`2`-to-`1`), hence not a
  homeomorphism.
- **Remark 4.2 (`𝒞(X)`-shadowing vs uniform POTP on non-compact proper spaces, Section 4,
  L1152–1154)**:
  `exists_proper_hasTopologicalShadowing_not_hasTwoSidedShadowing` conjugates `doublingHomeomorph`
  on proper non-compact `ℝ` by `t ↦ sgn(t) · log(1 + |t|)` to obtain a homeomorphism `f : ℝ ≃ₜ ℝ`
  satisfying `Dynamics.HasTopologicalShadowing f.toEquiv` while failing
  `Dynamics.HasTwoSidedShadowing f`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_06649

open Set Filter Function Metric Dynamics
open scoped Topology ENNReal

/-! ### Section 4 Examples 2 & 3: Irrational circle rotation and non-injectivity of `2θ` -/

/-- Irrational rotation `z ↦ z + √2` on the compact connected metric circle `UnitAddCircle`. -/
def irrationalCircleRot : UnitAddCircle ≃ₜ UnitAddCircle :=
  Homeomorph.addRight ((Real.sqrt 2 : ℝ) : UnitAddCircle)

private lemma addRight_zpow_apply (α z : UnitAddCircle) (n : ℤ) :
    (Homeomorph.addRight α ^ n) z = z + n • α := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply, ih]
    change (z + (k : ℤ) • α) + α = z + (1 + (k : ℤ)) • α
    rw [add_zsmul, one_zsmul, add_assoc, add_comm α]
  | pred k ih =>
    have hstep : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by ring
    rw [hstep, zpow_add, zpow_neg_one, Homeomorph.mul_apply, ih]
    change (z + (-(k : ℤ)) • α) + -α = z + (-1 + -(k : ℤ)) • α
    rw [add_zsmul, neg_one_zsmul, add_assoc, add_comm (-α)]

/-- `irrationalCircleRot` has no periodic points of any positive period `n > 0`. -/
theorem irrationalCircleRot_no_periodic_pts :
    ∀ (z : UnitAddCircle) (n : ℕ), 0 < n → (irrationalCircleRot ^ (n : ℤ)) z ≠ z := by
  intro z n hn heq
  rw [irrationalCircleRot, addRight_zpow_apply, natCast_zsmul, add_eq_left] at heq
  have hcoe : (((n : ℝ) * Real.sqrt 2 : ℝ) : UnitAddCircle) = 0 := by
    simpa [AddCircle.coe_nsmul] using heq
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hcoe
  have hrat : Real.sqrt 2 = ((k : ℚ) / (n : ℚ) : ℚ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    rw [eq_div_iff hn0, mul_comm]
    simpa [zsmul_one] using hk.symm
  exact irrational_sqrt_two ⟨(k : ℚ) / (n : ℚ), hrat.symm⟩

/-- Every rotation `Homeomorph.addRight α` on `UnitAddCircle` fails both
`Dynamics.HasTopologicalShadowing` and `IsCExpansive`. -/
theorem not_hasCShadowing_and_not_isCExpansive_addRight (α : UnitAddCircle) :
    ¬ Dynamics.HasTopologicalShadowing (Homeomorph.addRight α).toEquiv ∧
      ¬ IsCExpansive (Homeomorph.addRight α) := by
  constructor
  · intro hshad
    obtain ⟨δ, hδ⟩ :=
      (Dynamics.hasTopologicalShadowing_iff.mp hshad)
        (Dynamics.PositiveContinuousMap.const (X := UnitAddCircle) (1 / 8) (by norm_num))
    obtain ⟨p₀, -, hp₀_min⟩ :=
      isCompact_univ.exists_isMinOn ⟨(0 : UnitAddCircle), mem_univ _⟩ δ.continuous.continuousOn
    set η : ℝ := min (δ p₀ / 2) (1 / 8)
    have hη_pos : 0 < η := lt_min (half_pos (δ.pos p₀)) (by norm_num)
    have hη_lt_δ : ∀ x, η < δ x := fun x ↦
      (min_le_left _ _).trans_lt ((half_lt_self (δ.pos p₀)).trans_le (hp₀_min (mem_univ x)))
    have hη_8 : η ≤ 1 / 8 := min_le_right _ _
    let ξ : ℤ → UnitAddCircle := fun n ↦ n • α + (((n : ℝ) * η : ℝ) : UnitAddCircle)
    have hpo : Dynamics.IsTopologicalPseudoOrbit (Homeomorph.addRight α).toEquiv δ ξ := by
      rw [Dynamics.isTopologicalPseudoOrbit_iff]
      intro n
      have hfx : Homeomorph.addRight α (ξ n) =
          (n + 1) • α + (((n : ℝ) * η : ℝ) : UnitAddCircle) := by
        change (n • α + (((n : ℝ) * η : ℝ) : UnitAddCircle)) + α = _
        rw [add_zsmul, one_zsmul]
        abel
      have hξ_next : ξ (n + 1) = (n + 1) • α + ((((n : ℝ) + 1) * η : ℝ) : UnitAddCircle) := by
        dsimp only [ξ]
        push_cast
        rfl
      have hd : dist (Homeomorph.addRight α (ξ n)) (ξ (n + 1)) = η := by
        rw [hfx, hξ_next, dist_add_left,
          UnitAddCircle.dist_coe_eq_abs_of_le_half
            (by rw [show (n : ℝ) * η - ((n : ℝ) + 1) * η = -η by ring, abs_neg, abs_of_pos hη_pos]
                linarith)]
        rw [show (n : ℝ) * η - ((n : ℝ) + 1) * η = -η by ring, abs_neg, abs_of_pos hη_pos]
      change dist (Homeomorph.addRight α (ξ n)) (ξ (n + 1)) < δ (Homeomorph.addRight α (ξ n))
      rw [hd]
      exact hη_lt_δ _
    obtain ⟨z, hz⟩ := hδ ξ hpo
    rw [Dynamics.topologicalShadows_iff] at hz
    have hz0 : dist z 0 < 1 / 8 := by
      have h := hz 0
      rw [homeomorph_toEquiv_zpow_apply, Dynamics.PositiveContinuousMap.const_apply] at h
      simpa [ξ] using h
    let N : ℕ := ⌊(1 / 2 : ℝ) / η⌋₊
    have hN_le : (N : ℝ) * η ≤ 1 / 2 :=
      (le_div_iff₀ hη_pos).mp (Nat.floor_le (by positivity))
    have hN_gt : 3 / 8 < (N : ℝ) * η := by
      have hlt := (div_lt_iff₀ hη_pos).mp (Nat.lt_floor_add_one ((1 / 2 : ℝ) / η))
      linarith
    have hzN : dist z (((N : ℝ) * η : ℝ) : UnitAddCircle) < 1 / 8 := by
      have h := hz (N : ℤ)
      rw [homeomorph_toEquiv_zpow_apply, addRight_zpow_apply,
        Dynamics.PositiveContinuousMap.const_apply] at h
      simpa [ξ, add_comm z (N • α), dist_add_left] using h
    have hd_0N : dist (0 : UnitAddCircle) (((N : ℝ) * η : ℝ) : UnitAddCircle) = (N : ℝ) * η := by
      rw [← AddCircle.coe_zero,
        UnitAddCircle.dist_coe_eq_abs_of_le_half
          (by rw [zero_sub, abs_neg, abs_of_pos (by positivity)]; exact hN_le),
        zero_sub, abs_neg, abs_of_pos (by positivity)]
    linarith [dist_triangle (0 : UnitAddCircle) z (((N : ℝ) * η : ℝ) : UnitAddCircle),
      dist_comm z 0]
  · rintro ⟨e, he⟩
    obtain ⟨p₀, -, hp₀_min⟩ :=
      isCompact_univ.exists_isMinOn ⟨(0 : UnitAddCircle), mem_univ _⟩ e.continuous.continuousOn
    set r : ℝ := min (e p₀ / 2) (1 / 4)
    have hr_pos : 0 < r := lt_min (half_pos (e.pos p₀)) (by norm_num)
    have hr_half : r ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
    have hd_r0 : dist (r : UnitAddCircle) 0 = r := by
      rw [← AddCircle.coe_zero, UnitAddCircle.dist_coe_eq_abs_of_le_half
        (by rw [sub_zero, abs_of_pos hr_pos]; exact hr_half), sub_zero, abs_of_pos hr_pos]
    have hne : (r : UnitAddCircle) ≠ 0 := fun h ↦ by rw [h, dist_self] at hd_r0; linarith
    refine hne (he fun n ↦ ?_)
    rw [addRight_zpow_apply, addRight_zpow_apply]
    change dist ((r : UnitAddCircle) + n • α) ((0 : UnitAddCircle) + n • α) < _
    rw [dist_add_right, hd_r0]
    exact (min_le_left _ _).trans_lt
      ((half_lt_self (e.pos p₀)).trans_le (hp₀_min (mem_univ _)))

/-- Every two-sided orbit of `irrationalCircleRot` is dense in `UnitAddCircle` (Kronecker's
theorem). -/
theorem dense_orbit_irrationalCircleRot (z : UnitAddCircle) :
    Dense (range fun n : ℤ ↦ (irrationalCircleRot ^ n) z) := by
  let α : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  have hord : addOrderOf α = 0 := addOrderOf_eq_zero_iff.mpr fun hfin ↦ by
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    refine irrationalCircleRot_no_periodic_pts 0 n hn_pos ?_
    rw [irrationalCircleRot, addRight_zpow_apply, zero_add, natCast_zsmul]
    exact hn0
  have hdense0 : Dense (range fun n : ℤ ↦ n • α) :=
    (AddCircle.denseRange_zsmul_iff (p := (1 : ℝ)) (a := α)).mpr hord
  intro w
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (hdense0 (w - z)) r hr
  refine ⟨(irrationalCircleRot ^ n) z, ⟨n, rfl⟩, ?_⟩
  rw [irrationalCircleRot, addRight_zpow_apply]
  have hd : dist w (z + n • α) = dist (w - z) (n • α) := by
    calc dist w (z + n • α)
        = dist (w - z + z) (n • α + z) := by rw [sub_add_cancel, add_comm z]
      _ = dist (w - z) (n • α) := dist_add_right (w - z) (n • α) z
  rwa [hd]

/-- Absence of periodic orbits and orbit density on a compact connected manifold (`UnitAddCircle`)
do not imply `Dynamics.HasTopologicalShadowing`, `Dynamics.HasTwoSidedShadowing`, or
`IsCExpansive`. -/
theorem irrationalCircleRot_no_periodic_not_cShadowing :
    CompactSpace UnitAddCircle ∧ ProperSpace UnitAddCircle ∧
      (∀ (z : UnitAddCircle) (n : ℕ), 0 < n → (irrationalCircleRot ^ (n : ℤ)) z ≠ z) ∧
      (∀ z : UnitAddCircle, Dense (range fun n : ℤ ↦ (irrationalCircleRot ^ n) z)) ∧
      ¬ Dynamics.HasTopologicalShadowing irrationalCircleRot.toEquiv ∧
      ¬ Dynamics.HasTwoSidedShadowing irrationalCircleRot ∧
      ¬ IsCExpansive irrationalCircleRot := by
  have h := not_hasCShadowing_and_not_isCExpansive_addRight ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  refine ⟨inferInstance, inferInstance, irrationalCircleRot_no_periodic_pts,
    dense_orbit_irrationalCircleRot, h.1,
    fun htwo ↦ h.1 (hasCShadowing_of_hasTwoSidedShadowing htwo), h.2⟩

private lemma semiconj_irrationalCircleRot_of_rat_addRight_false (r : ℚ)
    {h : UnitAddCircle → UnitAddCircle}
    (hsemi : Function.Semiconj h (Homeomorph.addRight ((r : ℝ) : UnitAddCircle))
      irrationalCircleRot) : False := by
  let g : UnitAddCircle ≃ₜ UnitAddCircle := Homeomorph.addRight ((r : ℝ) : UnitAddCircle)
  have hiter : ∀ n : ℕ, h ((g ^ (n : ℤ)) 0) = (irrationalCircleRot ^ (n : ℤ)) (h 0) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : ((k + 1 : ℕ) : ℤ) = (1 : ℤ) + (k : ℤ) := by push_cast; ring
      rw [hk, zpow_add g, zpow_add irrationalCircleRot, zpow_one, zpow_one,
        Homeomorph.mul_apply, Homeomorph.mul_apply, hsemi _, ih]
  have hg_per : (g ^ (r.den : ℤ)) 0 = 0 := by
    rw [addRight_zpow_apply, zero_add, natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      show (r.den : ℝ) * (r : ℝ) = ((r.num : ℤ) : ℝ) by exact_mod_cast r.den_mul_eq_num]
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨r.num, by simp⟩
  have hfix := hiter r.den
  rw [hg_per] at hfix
  exact irrationalCircleRot_no_periodic_pts (h 0) r.den r.pos hfix.symm

private lemma exists_rat_addRight_close {η : ℝ} (hη : 0 < η) :
    ∃ (r : ℚ) (g : UnitAddCircle ≃ₜ UnitAddCircle),
      g = Homeomorph.addRight ((r : ℝ) : UnitAddCircle) ∧
      (∀ z : UnitAddCircle, dist (irrationalCircleRot z) (g z) < η) ∧
      pointedC0GHEDist (0 : UnitAddCircle) irrationalCircleRot (0 : UnitAddCircle) g <
        ENNReal.ofReal η := by
  let δ : ℝ := min (η / 8) (1 / 16)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_16 : δ ≤ 1 / 16 := min_le_right _ _
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (Real.sqrt 2) hδ_pos)
  let α : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  let β : UnitAddCircle := ((r : ℝ) : UnitAddCircle)
  let g : UnitAddCircle ≃ₜ UnitAddCircle := Homeomorph.addRight β
  have hsqrt_gt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := hsqrt_gt1.trans hr_gt
  have hr_lt2 : (r : ℝ) < 2 := hr_lt.trans (by linarith)
  have hα_ne0 : α ≠ 0 := by
    intro h0
    refine irrationalCircleRot_no_periodic_pts 0 1 zero_lt_one ?_
    rw [irrationalCircleRot, addRight_zpow_apply, zero_add, natCast_zsmul, one_nsmul]
    exact h0
  have hβ_ne0 : β ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h0
    rw [zsmul_one] at hk
    have hk1 : (1 : ℤ) < k := by exact_mod_cast hk.symm ▸ hr_gt1
    have hk2 : k < (2 : ℤ) := by exact_mod_cast hk.symm ▸ hr_lt2
    omega
  have hdiff_lt : |(Real.sqrt 2 : ℝ) - (r : ℝ)| < δ := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hr_gt)]
    linarith
  have hd_αβ : dist α β = |(Real.sqrt 2 : ℝ) - (r : ℝ)| :=
    UnitAddCircle.dist_coe_eq_abs_of_le_half (hdiff_lt.le.trans (by linarith))
  have hd_pt : ∀ z : UnitAddCircle, dist (irrationalCircleRot z) (g z) < δ := fun z ↦ by
    change dist (z + α) (z + β) < δ
    rw [dist_add_left, hd_αβ]
    exact hdiff_lt
  let η' : ℝ := min (η / 2) (1 / 4)
  have hη'_pos : 0 < η' := lt_min (half_pos hη) (by norm_num)
  have hη'_lt : η' < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hη'_le4 : η' ≤ 1 / 4 := min_le_right _ _
  have hδ_le_η'4 : δ ≤ η' / 4 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr <|
    le_min (by linarith [min_le_left (η / 8) (1 / 16)])
      (by linarith [min_le_right (η / 8) (1 / 16)])
  have hball_univ : ∀ z : UnitAddCircle, Metric.ball z (1 / η') = univ := fun z ↦
    eq_univ_of_forall fun w ↦ Metric.mem_ball.mpr <|
      (Dynamics.dist_le_half_unitAddCircle w z).trans_lt <| by
        have h4 : (4 : ℝ) ≤ 1 / η' := by
          simpa using one_div_le_one_div_of_le hη'_pos hη'_le4
        linarith
  let i : UnitAddCircle → UnitAddCircle := fun z ↦ if z = α then β else z
  let j : UnitAddCircle → UnitAddCircle := fun z ↦ if z = β then α else z
  have hi_close : ∀ z, dist (i z) z ≤ δ := fun z ↦ by
    dsimp only [i]
    split_ifs with hz
    · rw [hz, dist_comm, hd_αβ]; exact hdiff_lt.le
    · rw [dist_self]; exact hδ_pos.le
  have hj_close : ∀ z, dist (j z) z ≤ δ := fun z ↦ by
    dsimp only [j]
    split_ifs with hz
    · rw [hz, hd_αβ]; exact hdiff_lt.le
    · rw [dist_self]; exact hδ_pos.le
  have hi0 : i 0 = 0 := ite_eq_right fun h ↦ absurd h.symm hα_ne0
  have hj0 : j 0 = 0 := ite_eq_right fun h ↦ absurd h.symm hβ_ne0
  have hf0 : irrationalCircleRot 0 = α := by
    change (0 : UnitAddCircle) + α = α; rw [zero_add]
  have hg0 : g 0 = β := by change (0 : UnitAddCircle) + β = β; rw [zero_add]
  have hif0 : i (irrationalCircleRot 0) = g 0 := by rw [hf0, hg0]; simp [i]
  have hjg0 : j (g 0) = irrationalCircleRot 0 := by rw [hf0, hg0]; simp [j]
  have hdis : ∀ (k : UnitAddCircle → UnitAddCircle),
      (∀ z, dist (k z) z ≤ δ) → ∀ z₀ : UnitAddCircle,
        edistortionOn k (Metric.ball z₀ (1 / η')) < ENNReal.ofReal η' := fun k hk z₀ ↦ by
    refine (edistortionOn_le_of_forall (c := 2 * δ) fun z₁ _ z₂ _ ↦ ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hη'_pos).mpr (by linarith))
    have ht1 := dist_triangle4 (k z₁) z₁ z₂ (k z₂)
    have ht2 := dist_triangle4 z₁ (k z₁) (k z₂) z₂
    rw [dist_comm z₂ (k z₂)] at ht1
    rw [dist_comm z₁ (k z₁)] at ht2
    rw [abs_le]
    constructor <;> linarith [hk z₁, hk z₂]
  have hcov : ∀ (k : UnitAddCircle → UnitAddCircle),
      (∀ z, dist (k z) z ≤ δ) → ∀ z₀ w₀ : UnitAddCircle,
        Metric.ball w₀ (1 / η' - η') ⊆ epsTube η' (k '' Metric.ball z₀ (1 / η')) :=
    fun k hk z₀ w₀ p _ ↦ by
      rw [hball_univ z₀, image_univ, epsTube_eq_biUnion_ball, mem_iUnion₂]
      exact ⟨k p, ⟨p, rfl⟩, Metric.mem_ball.mpr (by linarith [hk p, dist_comm p (k p)])⟩
  have hadm : IsPointedC0GHAdmissible η' (0 : UnitAddCircle) irrationalCircleRot
      (0 : UnitAddCircle) g := by
    refine isPointedC0GHAdmissible_iff.mpr ⟨hη'_pos, i, j,
      isTwoPointedGHApprox_iff.mpr
        ⟨isPointedGHApprox_iff.mpr ⟨hη'_pos, hi0, hdis i hi_close 0, hcov i hi_close 0 0⟩,
         isPointedGHApprox_iff.mpr ⟨hη'_pos, hif0, hdis i hi_close _, hcov i hi_close _ _⟩⟩,
      isTwoPointedGHApprox_iff.mpr
        ⟨isPointedGHApprox_iff.mpr ⟨hη'_pos, hj0, hdis j hj_close 0, hcov j hj_close 0 0⟩,
         isPointedGHApprox_iff.mpr ⟨hη'_pos, hjg0, hdis j hj_close _, hcov j hj_close _ _⟩⟩,
      ?_, ?_⟩
    · refine (elocalC0Dist_le_of_forall (c := 3 * δ) fun z _ ↦ ?_).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hη'_pos).mpr (by linarith))
      simp only [Function.comp_apply]
      have h1 := hi_close (irrationalCircleRot z)
      have h2 : dist (irrationalCircleRot z) (g z) < δ := hd_pt z
      have h3 : dist (g z) (g (i z)) ≤ δ := by
        change dist (z + β) (i z + β) ≤ δ
        rw [dist_add_right, dist_comm]
        exact hi_close z
      linarith [dist_triangle4 (i (irrationalCircleRot z)) (irrationalCircleRot z) (g z) (g (i z))]
    · refine (elocalC0Dist_le_of_forall (c := 3 * δ) fun z _ ↦ ?_).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hη'_pos).mpr (by linarith))
      simp only [Function.comp_apply]
      have h1 := hj_close (g z)
      have h2 : dist (g z) (irrationalCircleRot z) < δ := by rw [dist_comm]; exact hd_pt z
      have h3 : dist (irrationalCircleRot z) (irrationalCircleRot (j z)) ≤ δ := by
        change dist (z + α) (j z + α) ≤ δ
        rw [dist_add_right, dist_comm]
        exact hj_close z
      linarith [dist_triangle4 (j (g z)) (g z) (irrationalCircleRot z) (irrationalCircleRot (j z))]
  refine ⟨r, g, rfl, fun z ↦ (hd_pt z).trans_le (hδ_le_η'4.trans (by linarith)), ?_⟩
  exact (pointedC0GHEDist_le_of_admissible hadm).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hη).mpr hη'_lt)

/-- Despite having no periodic orbits and everywhere dense orbits on compact `UnitAddCircle`,
`irrationalCircleRot` fails all six topological and Gromov–Hausdorff stability properties
(`IsTopologicallyStable`, `IsTopologicallyGHStable`, `IsCTopologicallyStable`,
`IsBoundedDiamPointedGHStable`, `IsCTopologicallyGHStable`, and
`IsTopologicallyPointedGHStableLiteral`), because arbitrarily small perturbations by rational
rotations introduce periodic orbits. -/
theorem irrationalCircleRot_not_stable :
    ¬ IsTopologicallyStable irrationalCircleRot ∧
      ¬ IsTopologicallyGHStable irrationalCircleRot ∧
      ¬ IsCTopologicallyStable irrationalCircleRot ∧
      ¬ IsBoundedDiamPointedGHStable (0 : UnitAddCircle) irrationalCircleRot ∧
      ¬ IsCTopologicallyGHStable (0 : UnitAddCircle) irrationalCircleRot ∧
      ¬ IsTopologicallyPointedGHStableLiteral (0 : UnitAddCircle) irrationalCircleRot := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hstab
    obtain ⟨δ, hδ_pos, hδ⟩ := (isTopologicallyStable_iff.mp hstab) 1 zero_lt_one
    obtain ⟨r, g, rfl, hdist, -⟩ := exists_rat_addRight_close (half_pos hδ_pos)
    have hec : ec0Dist (⇑irrationalCircleRot) (⇑(Homeomorph.addRight ((r : ℝ) : UnitAddCircle))) <
        ENNReal.ofReal δ :=
      (ec0Dist_le_of_forall fun z ↦ (hdist z).le).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (half_lt_self hδ_pos))
    obtain ⟨h, -, hsemi⟩ := hδ _ hec
    exact semiconj_irrationalCircleRot_of_rat_addRight_false r hsemi
  · intro hstab
    obtain ⟨δ, hδ_pos, hδ⟩ := (isTopologicallyGHStable_def _).mp hstab 1 zero_lt_one
    obtain ⟨r, g, rfl, hdist, -⟩ := exists_rat_addRight_close (half_pos hδ_pos)
    have hec : ec0Dist (⇑irrationalCircleRot) (⇑(Homeomorph.addRight ((r : ℝ) : UnitAddCircle))) <
        ENNReal.ofReal δ :=
      (ec0Dist_le_of_forall fun z ↦ (hdist z).le).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (half_lt_self hδ_pos))
    obtain ⟨h, -, hsemi⟩ := hδ UnitAddCircle _ (c0GHDist_lt_of_ec0Dist_lt hδ_pos hec)
    exact semiconj_irrationalCircleRot_of_rat_addRight_false r hsemi
  · intro hstab
    obtain ⟨δ, hδ⟩ := (isCTopologicallyStable_iff.mp hstab)
      (Dynamics.PositiveContinuousMap.const (X := UnitAddCircle) 1 zero_lt_one)
    obtain ⟨p₀, -, hp₀_min⟩ :=
      isCompact_univ.exists_isMinOn ⟨(0 : UnitAddCircle), mem_univ _⟩ δ.continuous.continuousOn
    obtain ⟨r, g, rfl, hdist, -⟩ := exists_rat_addRight_close (δ.pos p₀)
    obtain ⟨h, hsemi, -⟩ := hδ _ fun z ↦ (hdist z).trans_le (hp₀_min (mem_univ _))
    exact semiconj_irrationalCircleRot_of_rat_addRight_false r hsemi
  · intro hstab
    obtain ⟨δ, hδ_pos, hδ⟩ := hstab 1 zero_lt_one 1 zero_lt_one
    obtain ⟨r, g, rfl, -, hpgh⟩ := exists_rat_addRight_close hδ_pos
    obtain ⟨h, -, hsemi⟩ := hδ UnitAddCircle 0 _
      (fun q₁ q₂ ↦ (Dynamics.dist_le_half_unitAddCircle q₁ q₂).trans (by norm_num)) hpgh
    exact semiconj_irrationalCircleRot_of_rat_addRight_false r hsemi
  · intro hstab
    obtain ⟨δ, δ₀, hδ₀_pos, hδ⟩ :=
      hstab (Dynamics.PositiveContinuousMap.const (X := UnitAddCircle) 1 zero_lt_one) 1 zero_lt_one
    obtain ⟨p₀, -, hp₀_min⟩ :=
      isCompact_univ.exists_isMinOn ⟨(0 : UnitAddCircle), mem_univ _⟩ δ.continuous.continuousOn
    obtain ⟨r, g, rfl, hdist, -⟩ := exists_rat_addRight_close (δ.pos p₀)
    have hid_pgh : IsPointedGHApprox δ₀ (0 : UnitAddCircle) (0 : UnitAddCircle) id := by
      refine isPointedGHApprox_iff.mpr ⟨hδ₀_pos, rfl, ?_, fun p hp ↦ ?_⟩
      · have hle := edistortionOn_le_of_forall (i := (id : UnitAddCircle → UnitAddCircle))
          (U := Metric.ball 0 (1 / δ₀)) (c := 0) fun _ _ _ _ ↦ by simp
        rw [ENNReal.ofReal_zero] at hle
        exact hle.trans_lt (ENNReal.ofReal_pos.mpr hδ₀_pos)
      · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
        exact ⟨p, ⟨p, Metric.ball_subset_ball (by linarith) hp, rfl⟩, Metric.mem_ball_self hδ₀_pos⟩
    obtain ⟨h, hsemi, -⟩ := hδ UnitAddCircle 0 _ id hid_pgh
      (fun q ↦ (hdist q).trans_le (hp₀_min (mem_univ _)))
      (fun q₁ q₂ _ ↦ lt_add_of_pos_right _ (δ.pos q₁))
    exact semiconj_irrationalCircleRot_of_rat_addRight_false r hsemi
  · intro hstab
    obtain ⟨δ, hδ⟩ := hstab
      (Dynamics.PositiveContinuousMap.const (X := UnitAddCircle) 1 zero_lt_one)
    obtain ⟨r, g, rfl, -, hpgh⟩ := exists_rat_addRight_close (δ.pos (irrationalCircleRot 0))
    obtain ⟨h, -, hsemi⟩ := hδ UnitAddCircle 0 _ hpgh
    exact semiconj_irrationalCircleRot_of_rat_addRight_false r hsemi

/-- The time-`1` map `C.φ.toHomeomorph 1` of any compact metric `CherryFlowSystem` is neither
`𝒞(M)`-expansive nor uniformly two-sided expansive, because nonstationary flow points `z` and
`C.φ t z` remain arbitrarily uniformly close along all `ℤ`-iterates for small `t > 0`. -/
theorem CherryFlowSystem.not_isCExpansive_and_not_isTwoSidedExpansive_timeOne
    {M : Type*} [MetricSpace M] [CompactSpace M] (C : CherryFlowSystem M) :
    ¬ IsCExpansive (C.φ.toHomeomorph 1) ∧
      ¬ Dynamics.IsTwoSidedExpansive (C.φ.toHomeomorph 1) := by
  have hzpow : ∀ (n : ℤ) (w : M), ((C.φ.toHomeomorph 1) ^ n) w = C.φ (n : ℝ) w := by
    intro n w
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show ((k : ℤ) + 1 : ℤ) = 1 + (k : ℤ) by ring, zpow_add, zpow_one,
        Homeomorph.mul_apply, ih, Flow.toHomeomorph_apply, ← C.φ.map_add]
      congr 1; push_cast; ring
    | pred k ih =>
      rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
        Homeomorph.mul_apply, ih]
      change (C.φ.toHomeomorph 1).symm _ = _
      rw [Homeomorph.symm_apply_eq, Flow.toHomeomorph_apply, ← C.φ.map_add]
      congr 1; push_cast; ring
  have hnotC : ¬ IsCExpansive (C.φ.toHomeomorph 1) := by
    rintro ⟨e, he⟩
    let z : M := C.sec (C.a : UnitAddCircle)
    have hz_nonstat : ¬ C.φ.IsStationaryPt z := by
      intro hstat
      have hconst : (fun t : ℝ ↦ C.φ t z) = fun _ ↦ z := funext hstat
      have hz_eq : z = C.σ :=
        tendsto_nhds_unique (hconst ▸ tendsto_const_nhds) C.tendsto_σ_at_a
      exact C.σ_notMem_section ⟨(C.a : UnitAddCircle), by simpa [z] using hz_eq⟩
    obtain ⟨p₀, -, hp₀_min⟩ :=
      isCompact_univ.exists_isMinOn ⟨z, mem_univ z⟩ e.continuous.continuousOn
    let Φ : ↥(Icc (0 : ℝ) 1) × M → M := fun p ↦ C.φ p.1.1 p.2
    have hΦ : Continuous Φ :=
      C.φ.cont'.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hΦ)
        (e p₀) (e.pos p₀)
    let t : ℝ := min (δ / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) zero_lt_one
    have ht_le1 : t ≤ 1 := min_le_right _ _
    have ht_lt : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hneq : C.φ t z ≠ z := C.no_nonstationary_periodic_orbit hz_nonstat ht_pos
    refine hneq.symm (he fun n ↦ ?_)
    rw [hzpow, hzpow]
    have hflow_comm : C.φ (n : ℝ) (C.φ t z) = C.φ t (C.φ (n : ℝ) z) := by
      rw [← C.φ.map_add, ← C.φ.map_add, add_comm]
    rw [hflow_comm, dist_comm]
    have hpair_dist : dist ((⟨t, ⟨ht_pos.le, ht_le1⟩⟩ : ↥(Icc (0 : ℝ) 1)), C.φ (n : ℝ) z)
        ((⟨0, ⟨le_rfl, zero_le_one⟩⟩ : ↥(Icc (0 : ℝ) 1)), C.φ (n : ℝ) z) < δ := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      refine ⟨?_, hδ_pos⟩
      simpa [Subtype.dist_eq, Real.dist_eq, abs_of_pos ht_pos] using ht_lt
    have hclose := hδ hpair_dist
    change dist (C.φ t (C.φ (n : ℝ) z)) (C.φ 0 (C.φ (n : ℝ) z)) < e p₀ at hclose
    rw [C.φ.map_zero_apply] at hclose
    exact hclose.trans_le (hp₀_min (mem_univ _))
  exact ⟨hnotC, fun htwo ↦ hnotC (isCExpansive_of_isTwoSidedExpansive htwo)⟩

/-- The circle doubling map `Dynamics.circleMulMap 2` (`θ ↦ 2θ` on `UnitAddCircle`) maps both `0`
and `1 / 2` to `0`, so it is neither injective nor a homeomorphism. -/
theorem not_injective_circleMulMap_two :
    Dynamics.circleMulMap 2 (0 : UnitAddCircle) = 0 ∧
      Dynamics.circleMulMap 2 ((1 / 2 : ℝ) : UnitAddCircle) = 0 ∧
      (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) ∧
      ¬ Function.Injective (Dynamics.circleMulMap 2) ∧
      ¬ Function.Bijective (Dynamics.circleMulMap 2) := by
  have h0 : Dynamics.circleMulMap 2 (0 : UnitAddCircle) = 0 := Dynamics.circleMulMap_zero 2
  have hhalf : Dynamics.circleMulMap 2 ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    have h2 : (2 : ℕ) • (1 / 2 : ℝ) = (1 : ℝ) := by norm_num
    rw [Dynamics.circleMulMap_apply, ← AddCircle.coe_nsmul, h2, AddCircle.coe_period]
  have hne : (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun heq ↦ by
    have hd : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
      rw [← AddCircle.coe_zero, UnitAddCircle.dist_coe_eq_abs_of_le_half (by norm_num)]
      norm_num
    rw [heq, dist_self] at hd
    norm_num at hd
  have hnot_inj : ¬ Function.Injective (Dynamics.circleMulMap 2) :=
    fun hinj ↦ hne (hinj (h0.trans hhalf.symm))
  exact ⟨h0, hhalf, hne, hnot_inj, fun hbij ↦ hnot_inj hbij.1⟩

/-- Counterexample showing that Remark 4.2 (`pGHstable1.tex:1152–1154`) fails on non-compact proper
metric spaces: conjugating `doublingHomeomorph` by `t ↦ sgn(t) · log(1 + |t|)` yields a
homeomorphism `f : ℝ ≃ₜ ℝ` with `Dynamics.HasTopologicalShadowing` (`𝒞(ℝ)`-shadowing) that fails
uniform `Dynamics.HasTwoSidedShadowing` (POTP). -/
theorem exists_proper_hasTopologicalShadowing_not_hasTwoSidedShadowing :
    ¬ CompactSpace ℝ ∧ ProperSpace ℝ ∧
      ∃ f : ℝ ≃ₜ ℝ, Dynamics.HasTopologicalShadowing f.toEquiv ∧
        ¬ Dynamics.HasTwoSidedShadowing f := by
  let φ : ℝ ≃ₜ ℝ :=
    { toFun := fun t ↦ if 0 ≤ t then Real.log (1 + max t 0) else -Real.log (1 + max (-t) 0)
      invFun := fun y ↦ if 0 ≤ y then Real.exp y - 1 else -(Real.exp (-y) - 1)
      left_inv := fun t ↦ by
        dsimp only; split_ifs with h1 h2 h3
        · rw [max_eq_left h1, Real.exp_log (by linarith)]; ring
        · exact (h2 (Real.log_nonneg (by linarith [le_max_right t 0]))).elim
        · linarith [Real.log_pos (show 1 < 1 + max (-t) 0 by linarith [le_max_left (-t) 0])]
        · rw [neg_neg, max_eq_left (by linarith), Real.exp_log (by linarith)]; ring
      right_inv := fun y ↦ by
        dsimp only; split_ifs with h1 h2 h3
        · rw [max_eq_left h2, add_sub_cancel, Real.log_exp]
        · linarith [Real.one_le_exp h1]
        · linarith [Real.one_lt_exp_iff.mpr (show 0 < -y by linarith)]
        · rw [neg_neg, max_eq_left (by linarith [Real.one_le_exp (show 0 ≤ -y by linarith)]),
            add_sub_cancel, Real.log_exp, neg_neg]
      continuous_toFun := Continuous.if_le
        (Real.continuousOn_log.comp_continuous
          (continuous_const.add (continuous_id.max continuous_const))
          fun t ↦ ne_of_gt (by change (0 : ℝ) < 1 + max t 0; linarith [le_max_right t (0 : ℝ)]))
        ((Real.continuousOn_log.comp_continuous
          (continuous_const.add (continuous_neg.max continuous_const))
          fun t ↦ ne_of_gt (by
            change (0 : ℝ) < 1 + max (-t) 0; linarith [le_max_right (-t) (0 : ℝ)])).neg)
        continuous_const continuous_id (fun t ht ↦ by rw [← ht]; simp)
      continuous_invFun := Continuous.if_le (Real.continuous_exp.sub continuous_const)
        ((Real.continuous_exp.comp continuous_neg).sub continuous_const).neg
        continuous_const continuous_id (fun y hy ↦ by rw [← hy]; simp) }
  let f : ℝ ≃ₜ ℝ := (φ.symm.trans doublingHomeomorph).trans φ
  have hshad : Dynamics.HasTopologicalShadowing f.toEquiv := by
    rw [Dynamics.hasTopologicalShadowing_iff]; intro ε
    let φC : C(ℝ, ℝ) := ⟨φ, φ.continuous⟩
    let φSymmC : C(ℝ, ℝ) := ⟨φ.symm, φ.symm.continuous⟩
    obtain ⟨ε₁, hε₁⟩ := Dynamics.exists_posContinuousMap_dist_map_lt φC (ε.comp φC)
    obtain ⟨δ₁, hδ₁⟩ := Dynamics.hasTopologicalShadowing_iff.mp hasCShadowing_doublingHomeomorph ε₁
    obtain ⟨δ, hδ⟩ := Dynamics.exists_posContinuousMap_dist_map_lt φSymmC (δ₁.comp φSymmC)
    refine ⟨δ, fun ξ hξ ↦ ?_⟩
    obtain ⟨z, hz⟩ := hδ₁ (fun n ↦ φ.symm (ξ n)) (Dynamics.isTopologicalPseudoOrbit_iff.mpr fun n ↦
      by simpa [f, φSymmC, Dynamics.PositiveContinuousMap.comp_apply] using
        hδ (f (ξ n)) (ξ (n + 1)) (Dynamics.isTopologicalPseudoOrbit_iff.mp hξ n))
    let ψ : (ℝ ≃ ℝ) →* (ℝ ≃ ℝ) :=
      { toFun := fun e ↦ (φ.toEquiv.symm.trans e).trans φ.toEquiv
        map_one' := by ext x; simp
        map_mul' := fun a b ↦ by ext x; simp }
    exact ⟨φ z, Dynamics.topologicalShadows_iff.mpr fun n ↦ by
      have hzpow : (f.toEquiv ^ n) (φ z) = φ ((doublingHomeomorph.toEquiv ^ n) z) :=
        (DFunLike.congr_fun (map_zpow ψ doublingHomeomorph.toEquiv n).symm (φ z)).trans
          (by simp [ψ])
      rw [hzpow]
      simpa [φC, Dynamics.PositiveContinuousMap.comp_apply] using
        hε₁ _ (φ.symm (ξ n)) (Dynamics.topologicalShadows_iff.mp hz n)⟩
  have hnot_unif : ¬ Dynamics.HasTwoSidedShadowing f := by
    rw [Dynamics.hasTwoSidedShadowing_iff]; intro h
    obtain ⟨δ, hδ_pos, hδ⟩ := h 1 zero_lt_one
    set c : ℝ := min (δ / 2) (1 / 2)
    have hc_pos : 0 < c := lt_min (half_pos hδ_pos) (by norm_num)
    have hf_nn : ∀ y : ℝ, 0 ≤ y → 0 ≤ f y ∧ Real.exp (f y) - 1 = 2 * (Real.exp y - 1) := by
      intro y hy
      have h1 : 0 ≤ 2 * (Real.exp y - 1) := by linarith [Real.one_le_exp hy]
      have hfy : f y = Real.log (1 + 2 * (Real.exp y - 1)) := by
        change (if 0 ≤ 2 * (if 0 ≤ y then Real.exp y - 1 else -(Real.exp (-y) - 1))
          then Real.log (1 + max (2 * (if 0 ≤ y then Real.exp y - 1 else -(Real.exp (-y) - 1))) 0)
          else _) = _
        simp only [hy, h1, ↓reduceIte, max_eq_left]
      rw [hfy, Real.exp_log (by linarith)]
      exact ⟨Real.log_nonneg (by linarith), by ring⟩
    let a : ℕ → ℝ := Nat.rec 1 (fun _ prev ↦ f prev + c)
    have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦
      Nat.rec (by norm_num) (fun k ih ↦ by linarith [(hf_nn (a k) ih).1]) n
    have ha_grow : ∀ n : ℕ, (2 * Real.exp c) ^ n * (Real.exp 1 - 1) ≤ Real.exp (a n) - 1 := by
      intro n; induction n with
      | zero => simp [a]
      | succ k ih =>
        have hstep : Real.exp c * (Real.exp (f (a k)) - 1) ≤ Real.exp (f (a k) + c) - 1 := by
          rw [Real.exp_add,
            mul_comm (Real.exp (f (a k)))]; linarith [Real.one_lt_exp_iff.mpr hc_pos]
        rw [(hf_nn (a k) (ha_nn k)).2] at hstep
        have hmul := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 2 * Real.exp c)
        have : (2 * Real.exp c) ^ (k + 1) * (Real.exp 1 - 1) =
            (2 * Real.exp c) * ((2 * Real.exp c) ^ k * (Real.exp 1 - 1)) := by ring
        linarith
    let ξ : ℤ → ℝ := fun n ↦ if 0 ≤ n then a n.toNat else (f ^ n) 1
    obtain ⟨z, hz⟩ := hδ ξ (Dynamics.isTwoSidedPseudoOrbit_iff.mpr ⟨hδ_pos, fun n ↦ by
      by_cases hn : 0 ≤ n
      · have hn1 : 0 ≤ n + 1 := by omega
        have hto : (n + 1).toNat = n.toNat + 1 := by omega
        simp only [ξ, hn, hn1, ↓reduceIte, hto, a, Real.dist_eq]
        rw [show f (a n.toNat) - (f (a n.toNat) + c) = -c by ring, abs_neg, abs_of_pos hc_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      · by_cases hn1 : 0 ≤ n + 1
        · have : n = -1 := by omega
          subst this; simp only [ξ, show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte]
          rw [zpow_neg_one]
          change dist (f (f.symm 1)) 1 < δ
          rw [f.apply_symm_apply, dist_self]; exact hδ_pos
        · simp only [ξ, hn, hn1, ↓reduceIte]
          rw [show (f ^ (n + 1)) 1 = f ((f ^ n) 1) by
            rw [add_comm, Dynamics.homeomorph_zpow_add_apply, zpow_one], dist_self]; exact hδ_pos⟩)
    have hz_dist := (Dynamics.twoSidedShadows_iff.mp hz).2
    have hz0 : 0 ≤ z := by
      have h0 := hz_dist 0
      simp only [zpow_zero, Homeomorph.one_apply, ξ, le_rfl, ↓reduceIte, Real.dist_eq] at h0
      change |z - 1| < 1 at h0; linarith [(abs_lt.mp h0).1]
    have hfz : ∀ n : ℕ, 0 ≤ (f ^ (n : ℤ)) z ∧
        Real.exp ((f ^ (n : ℤ)) z) - 1 = (2 : ℝ) ^ n * (Real.exp z - 1) := fun n ↦ by
      induction n with
      | zero => simp [hz0]
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, add_comm, Dynamics.homeomorph_zpow_add_apply, zpow_one]
        exact ⟨(hf_nn _ ih.1).1, by rw [(hf_nn _ ih.1).2, ih.2]; ring⟩
    have he1_pos : 0 < Real.exp 1 - 1 := by linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
      (Real.exp 1 * Real.exp z / (Real.exp 1 - 1) + 1) (Real.one_lt_exp_iff.mpr hc_pos)
    have hzn := hz_dist (n : ℤ)
    simp only [ξ, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, Real.dist_eq] at hzn
    have hexp_lt : Real.exp (a n) < Real.exp ((f ^ (n : ℤ)) z) * Real.exp 1 := by
      rw [← Real.exp_add]; exact Real.exp_lt_exp.mpr (by linarith [(abs_lt.mp hzn).1])
    have hg := ha_grow n; rw [mul_pow] at hg
    have h2 : Real.exp ((f ^ (n : ℤ)) z) ≤ (2 : ℝ) ^ n * Real.exp z := by
      linarith [(hfz n).2, one_le_pow₀ (a := (2 : ℝ)) (n := n) (by norm_num)]
    have h3 : (2 : ℝ) ^ n * ((Real.exp c) ^ n * (Real.exp 1 - 1)) ≤
        (2 : ℝ) ^ n * (Real.exp 1 * Real.exp z) := by nlinarith [Real.exp_pos 1]
    have hbn := le_of_mul_le_mul_left h3 (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
    have hmul := mul_lt_mul_of_pos_right hn he1_pos
    have hdiv : (Real.exp 1 * Real.exp z / (Real.exp 1 - 1) + 1) * (Real.exp 1 - 1) =
        Real.exp 1 * Real.exp z + (Real.exp 1 - 1) := by field_simp
    linarith
  exact ⟨not_compactSpace_iff.mpr inferInstance, inferInstance, f, hshad, hnot_unif⟩

end Papers.arxiv_2204_06649
