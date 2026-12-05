module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.LineDistance
import Mathlib.Tactic.FinCases

/-!
# Sections 3.4.3–3.4.4: Parameter Spaces for Defining Lines (`ℒ` and `ℒ'`)

This module formalizes the cuboctahedral parameter space `ℒ` (`lineCuboctahedronParamSpace`),
the planar/circle-at-infinity parameter space `ℒ'` (`lineAltParamSpace`), and the gnomonic
bijection `gnomonicLineEquiv` between the upper half of `ℒ` and non-horizontal lines in `ℒ'`,
including exact characterizations of faces, edges, vertices, and gnomonic images.
-/

public section

namespace Papers.arxiv_2207_07865

open Metric Set

section LineParameterSpaces

/-- The cuboctahedral parameter space
`ℒ = ∂ {a ∈ ℝ³ | max{|a₀|, |a₁|, |a₂|} ≤ 1 ∧ d(a, 0) ≤ 2}` for defining lines. -/
def lineCuboctahedronParamSpace : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  frontier {a | planeMaxNorm a ≤ 1 ∧ dist a 0 ≤ 2}

theorem lineCuboctahedronParamSpace_def :
    lineCuboctahedronParamSpace =
      frontier {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | planeMaxNorm a ≤ 1 ∧ dist a 0 ≤ 2} := by rfl

private lemma continuous_planeMaxNorm :
    Continuous (planeMaxNorm : PiLp 1 (fun _ : Fin 3 ↦ ℝ) → ℝ) := by
  have h : (planeMaxNorm : PiLp 1 (fun _ : Fin 3 ↦ ℝ) → ℝ) =
      fun a ↦ max (|a 0|) (max (|a 1|) (|a 2|)) := by
    ext a; exact planeMaxNorm_def a
  rw [h]
  fun_prop

/-- Explicit algebraic characterization of the cuboctahedron `ℒ`. -/
theorem mem_lineCuboctahedronParamSpace_iff {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    a ∈ lineCuboctahedronParamSpace ↔
      (planeMaxNorm a = 1 ∧ dist a 0 ≤ 2) ∨ (planeMaxNorm a ≤ 1 ∧ dist a 0 = 2) := by
  let K : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := {a | planeMaxNorm a ≤ 1 ∧ dist a 0 ≤ 2}
  let U : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := {a | planeMaxNorm a < 1 ∧ dist a 0 < 2}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | planeMaxNorm a ≤ 1} :=
      isClosed_le continuous_planeMaxNorm continuous_const
    have h2 : IsClosed {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | dist a 0 ≤ 2} :=
      isClosed_le (continuous_id.dist continuous_const) continuous_const
    exact h1.inter h2
  have hU_open : IsOpen U := by
    have h1 : IsOpen {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | planeMaxNorm a < 1} :=
      isOpen_lt continuous_planeMaxNorm continuous_const
    have h2 : IsOpen {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | dist a 0 < 2} :=
      isOpen_lt (continuous_id.dist continuous_const) continuous_const
    exact h1.inter h2
  have hU_sub : U ⊆ K := fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩
  have hInt : interior K = U := by
    refine subset_antisymm ?_ (interior_maximal hU_sub hU_open)
    intro x hx
    have hK_mem : x ∈ K := interior_subset hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    by_contra hxU
    have hx_bd : planeMaxNorm x = 1 ∨ dist x 0 = 2 := by
      rcases eq_or_lt_of_le hK_mem.1 with hm | hm
      · exact Or.inl hm
      · rcases eq_or_lt_of_le hK_mem.2 with hd | hd
        · exact Or.inr hd
        · exact absurd ⟨hm, hd⟩ hxU
    have hx_ne : x ≠ 0 := by
      intro hz; simp [hz, planeMaxNorm_def] at hx_bd
    have hdist_pos : 0 < dist x 0 := dist_pos.mpr hx_ne
    let δ := min (ε / (2 * dist x 0)) (1 / 2)
    have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
    let y : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := (1 + δ) • x
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, show y = (δ • x) + x by dsimp [y]; rw [add_smul, one_smul, add_comm],
        dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos,
        ← dist_zero_right x]
      calc δ * dist x 0
        _ ≤ (ε / (2 * dist x 0)) * dist x 0 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg
        _ = ε / 2 := by field_simp [hdist_pos.ne']
        _ < ε := by linarith
    have hyK : y ∈ K := hball hy_ball
    rcases hx_bd with hm | hd
    · have hyM : planeMaxNorm y = (1 + δ) * planeMaxNorm x := by
        dsimp [y]; rw [planeMaxNorm_smul, abs_of_pos (by linarith)]
      rw [hm, mul_one] at hyM
      linarith [hyK.1]
    · have hyd : dist y 0 = (1 + δ) * dist x 0 := by
        dsimp [y]
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
          ← dist_zero_right x]
      rw [hd] at hyd
      linarith [hyK.2]
  rw [lineCuboctahedronParamSpace_def]
  change a ∈ frontier K ↔ _
  rw [hK_closed.frontier_eq, hInt]
  constructor
  · rintro ⟨⟨hm, hd⟩, hnot⟩
    by_cases hm1 : planeMaxNorm a = 1
    · exact Or.inl ⟨hm1, hd⟩
    · refine Or.inr ⟨hm, ?_⟩
      have hm_lt : planeMaxNorm a < 1 := lt_of_le_of_ne hm hm1
      by_contra hd2
      exact hnot ⟨hm_lt, lt_of_le_of_ne hd hd2⟩
  · rintro (⟨hm, hd⟩ | ⟨hm, hd⟩)
    · refine ⟨⟨hm.le, hd⟩, fun h ↦ ?_⟩
      linarith [h.1]
    · refine ⟨⟨hm, hd.le⟩, fun h ↦ ?_⟩
      linarith [h.2]

theorem ne_zero_of_mem_lineCuboctahedronParamSpace {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ∈ lineCuboctahedronParamSpace) : a ≠ 0 := by
  rw [mem_lineCuboctahedronParamSpace_iff] at ha
  intro hz
  rcases ha with ⟨hm, _⟩ | ⟨_, hd⟩
  · simp [hz, planeMaxNorm_def] at hm
  · simp [hz] at hd

/-- The planar parameter space `ℒ' = {a | a 2 = 1} ∪ {a ≠ 0 | a 2 = 0}` for defining lines. -/
def lineAltParamSpace : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {a | a 2 = 1} ∪ {a | a ≠ 0 ∧ a 2 = 0}

theorem lineAltParamSpace_def :
    lineAltParamSpace =
      {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | a 2 = 1} ∪ {a | a ≠ 0 ∧ a 2 = 0} := by rfl

@[simp]
theorem mem_lineAltParamSpace_iff {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    a ∈ lineAltParamSpace ↔ a 2 = 1 ∨ (a ≠ 0 ∧ a 2 = 0) := by rfl

/-- Gnomonic bijection between `{a ∈ ℒ | a 2 > 0}` and `{a ∈ ℒ' | a 2 = 1}`. -/
noncomputable def gnomonicLineEquiv :
    {a ∈ lineCuboctahedronParamSpace | 0 < a 2} ≃ {a ∈ lineAltParamSpace | a 2 = 1} where
  toFun a := ⟨(a.1 2)⁻¹ • a.1, by
    refine ⟨Or.inl ?_, ?_⟩ <;> simp [inv_mul_cancel₀ a.2.2.ne']⟩
  invFun a := ⟨(max (planeMaxNorm a.1) (dist a.1 0 / 2))⁻¹ • a.1, by
    let s := max (planeMaxNorm a.1) (dist a.1 0 / 2)
    have hMge1 : 1 ≤ planeMaxNorm a.1 := by
      have := abs_coord_le_planeMaxNorm a.1 2
      rw [a.2.2, abs_one] at this
      exact this
    have hspos : 0 < s := by
      dsimp [s]
      linarith [le_max_left (planeMaxNorm a.1) (dist a.1 0 / 2)]
    refine ⟨?_, ?_⟩
    · rw [mem_lineCuboctahedronParamSpace_iff]
      have hm_smul : planeMaxNorm (s⁻¹ • a.1) = planeMaxNorm a.1 / s := by
        rw [planeMaxNorm_smul, abs_of_pos (inv_pos.mpr hspos), inv_mul_eq_div]
      have hd_smul : dist (s⁻¹ • a.1) 0 = dist a.1 0 / s := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspos),
          ← dist_zero_right a.1, inv_mul_eq_div]
      rcases le_total (planeMaxNorm a.1) (dist a.1 0 / 2) with hle | hge
      · refine Or.inr ⟨?_, ?_⟩
        · rw [hm_smul]
          exact (div_le_one hspos).mpr (hle.trans (le_max_right _ _))
        · have hs_eq : s = dist a.1 0 / 2 := max_eq_right hle
          rw [hd_smul, hs_eq]
          have hdpos : 0 < dist a.1 0 := by linarith
          field_simp [hdpos.ne']
      · refine Or.inl ⟨?_, ?_⟩
        · have hs_eq : s = planeMaxNorm a.1 := max_eq_left hge
          rw [hm_smul, hs_eq, div_self (by linarith)]
        · rw [hd_smul]
          have : dist a.1 0 ≤ 2 * s := by
            have := le_max_right (planeMaxNorm a.1) (dist a.1 0 / 2)
            change dist a.1 0 / 2 ≤ s at this
            linarith
          exact (div_le_iff₀ hspos).mpr this
    · simp only [PiLp.smul_apply, smul_eq_mul, a.2.2, mul_one]
      exact inv_pos.mpr hspos⟩
  left_inv a := by
    ext i
    let u := (a.1 2)⁻¹ • a.1
    have hpos : 0 < a.1 2 := a.2.2
    have ha_mem := mem_lineCuboctahedronParamSpace_iff.mp a.2.1
    have hM_smul : planeMaxNorm u = planeMaxNorm a.1 / a.1 2 := by
      dsimp [u]
      rw [planeMaxNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div]
    have hd_smul : dist u 0 = dist a.1 0 / a.1 2 := by
      dsimp [u]
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        ← dist_zero_right a.1, inv_mul_eq_div]
    have hs_eq : max (planeMaxNorm u) (dist u 0 / 2) = (a.1 2)⁻¹ := by
      rw [hM_smul, hd_smul, div_div, mul_comm (a.1 2) 2, ← div_div]
      rcases ha_mem with ⟨hm1, hd2⟩ | ⟨hm1, hd2⟩
      · rw [hm1, ← inv_eq_one_div]
        refine max_eq_left ?_
        rw [div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
        linarith
      · rw [hd2]
        have h1 : (2 : ℝ) / 2 / a.1 2 = (a.1 2)⁻¹ := by field_simp [hpos.ne']
        rw [h1]
        refine max_eq_right ?_
        rw [div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
        exact hm1
    change ((max (planeMaxNorm u) (dist u 0 / 2))⁻¹ * ((a.1 2)⁻¹ * a.1 i)) = a.1 i
    rw [hs_eq, inv_inv]
    field_simp [hpos.ne']
  right_inv a := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, a.2.2, mul_one, inv_inv]
    let s := max (planeMaxNorm a.1) (dist a.1 0 / 2)
    have hMge1 : 1 ≤ planeMaxNorm a.1 := by
      have := abs_coord_le_planeMaxNorm a.1 2
      rw [a.2.2, abs_one] at this
      exact this
    have hspos : 0 < s := by
      dsimp [s]
      linarith [le_max_left (planeMaxNorm a.1) (dist a.1 0 / 2)]
    field_simp [hspos.ne']

private lemma planeMaxNorm_le_one_of_mem_cuboctahedron {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ∈ lineCuboctahedronParamSpace) : planeMaxNorm a ≤ 1 := by
  rcases mem_lineCuboctahedronParamSpace_iff.mp ha with ⟨hm, _⟩ | ⟨hm, _⟩
  · exact hm.le
  · exact hm

private lemma dist_zero_le_two_of_mem_cuboctahedron {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ∈ lineCuboctahedronParamSpace) : dist a 0 ≤ 2 := by
  rcases mem_lineCuboctahedronParamSpace_iff.mp ha with ⟨_, hd⟩ | ⟨_, hd⟩
  · exact hd
  · exact hd.le

private lemma abs_coord_add_erase_eq_dist_zero (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    |a i| + ∑ m ∈ Finset.univ.erase i, |a m| = dist a 0 := by
  have h := Finset.add_sum_erase Finset.univ (fun m : Fin 3 ↦ |a m|) (Finset.mem_univ i)
  rw [Fin.sum_univ_three] at h
  rw [h, dist_taxicab_fin3]
  simp

private lemma dominates_iff_of_mem_cuboctahedron {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ∈ lineCuboctahedronParamSpace) {i j k : Fin 3} (hjk : j ≠ k)
    (herase : Finset.univ.erase i = {j, k}) :
    Dominates a i ↔ |a i| = 1 ∧ |a j| + |a k| < 1 := by
  have hm_le := planeMaxNorm_le_one_of_mem_cuboctahedron ha
  have hd_le := dist_zero_le_two_of_mem_cuboctahedron ha
  have hsum := abs_coord_add_erase_eq_dist_zero a i
  rw [herase, Finset.sum_pair hjk] at hsum
  rw [dominates_def, herase, Finset.sum_pair hjk]
  constructor
  · intro hdom
    have hai_le : |a i| ≤ 1 := (abs_coord_le_planeMaxNorm a i).trans hm_le
    have hjk_lt : |a j| + |a k| < 1 := by linarith
    have hd_lt : dist a 0 < 2 := by linarith
    have hm_eq : planeMaxNorm a = 1 := by
      rcases mem_lineCuboctahedronParamSpace_iff.mp ha with ⟨hm, _⟩ | ⟨_, hd⟩
      · exact hm
      · exact absurd hd hd_lt.ne
    obtain ⟨m₀, hm₀⟩ := exists_coord_eq_planeMaxNorm a
    have hm₀_le : |a m₀| ≤ |a i| := by
      by_cases hmi : m₀ = i
      · subst hmi; exact le_rfl
      · have hmem : m₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m₀⟩
        rw [herase, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · linarith [abs_nonneg (a k)]
        · linarith [abs_nonneg (a j)]
    have hai_eq : |a i| = 1 := le_antisymm hai_le (by linarith [hm₀.trans hm_eq])
    exact ⟨hai_eq, hjk_lt⟩
  · rintro ⟨hai_eq, hjk_lt⟩
    linarith

/-- On `ℒ`, `ℓ_a` is steep iff `a` lies on the open top or bottom square face
(`|a₂| = 1` and `|a₀| + |a₁| < 1`). -/
theorem isSteepLine_iff_of_mem_cuboctahedron {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ∈ lineCuboctahedronParamSpace) :
    IsSteepLine a ↔ |a 2| = 1 ∧ |a 0| + |a 1| < 1 := by
  have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext i; fin_cases i <;> simp
  exact dominates_iff_of_mem_cuboctahedron ha (by decide) hf2

/-- On `ℒ`, `ℓ_a` is shallow iff `a` lies on the open vertical square faces
(`(|a₀| = 1 ∧ |a₁| + |a₂| < 1) ∨ (|a₁| = 1 ∧ |a₀| + |a₂| < 1)`). -/
theorem isShallowLine_iff_of_mem_cuboctahedron {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ∈ lineCuboctahedronParamSpace) :
    IsShallowLine a ↔ (|a 0| = 1 ∧ |a 1| + |a 2| < 1) ∨ (|a 1| = 1 ∧ |a 0| + |a 2| < 1) := by
  have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext i; fin_cases i <;> simp
  have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by ext i; fin_cases i <;> simp
  rw [isShallowLine_def, dominates_iff_of_mem_cuboctahedron ha (by decide) hf0,
    dominates_iff_of_mem_cuboctahedron ha (by decide) hf1]

/-- On `ℒ`, `ℓ_a` is transitional iff `a` lies on the edges or vertices of `ℒ`
(`planeMaxNorm a = 1` and `dist a 0 = 2`). -/
theorem isTransitionalLine_iff_of_mem_cuboctahedron {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ∈ lineCuboctahedronParamSpace) :
    IsTransitionalLine a ↔ planeMaxNorm a = 1 ∧ dist a 0 = 2 := by
  have hne := ne_zero_of_mem_lineCuboctahedronParamSpace ha
  have hm_le := planeMaxNorm_le_one_of_mem_cuboctahedron ha
  have hd_le := dist_zero_le_two_of_mem_cuboctahedron ha
  rw [isTransitionalLine_def, and_iff_right hne]
  constructor
  · rintro ⟨i, hi⟩
    rw [transitionallyDominates_def] at hi
    have hsum := abs_coord_add_erase_eq_dist_zero a i
    rw [← hi] at hsum
    have hai_le : |a i| ≤ 1 := (abs_coord_le_planeMaxNorm a i).trans hm_le
    have hd_eq : dist a 0 = 2 := by
      by_contra hd_ne
      have hd_lt : dist a 0 < 2 := lt_of_le_of_ne hd_le hd_ne
      have hm_eq : planeMaxNorm a = 1 := by
        rcases mem_lineCuboctahedronParamSpace_iff.mp ha with ⟨hm, _⟩ | ⟨_, hd⟩
        · exact hm
        · exact absurd hd hd_lt.ne
      obtain ⟨m₀, hm₀⟩ := exists_coord_eq_planeMaxNorm a
      have hm₀_le : |a m₀| ≤ |a i| := by
        by_cases hmi : m₀ = i
        · subst hmi; exact le_rfl
        · have hmem : m₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m₀⟩
          calc |a m₀|
            _ ≤ ∑ k ∈ Finset.univ.erase i, |a k| :=
                Finset.single_le_sum (f := fun k ↦ |a k|) (fun _ _ ↦ abs_nonneg _) hmem
            _ = |a i| := hi.symm
      have hai_eq : |a i| = 1 := le_antisymm hai_le (by linarith [hm₀.trans hm_eq])
      linarith
    have hai_eq : |a i| = 1 := by linarith
    exact ⟨le_antisymm hm_le (hai_eq ▸ abs_coord_le_planeMaxNorm a i), hd_eq⟩
  · rintro ⟨hm_eq, hd_eq⟩
    obtain ⟨i, hi⟩ := exists_coord_eq_planeMaxNorm a
    have hai_eq : |a i| = 1 := hi.trans hm_eq
    have hsum := abs_coord_add_erase_eq_dist_zero a i
    refine ⟨i, ?_⟩
    rw [transitionallyDominates_def]
    linarith

/-- On `ℒ`, `ℓ_a` is intermediate iff `a` lies on the open triangular faces of `ℒ`
(`planeMaxNorm a < 1` and `dist a 0 = 2`). -/
theorem isIntermediateLine_iff_of_mem_cuboctahedron {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha : a ∈ lineCuboctahedronParamSpace) :
    IsIntermediateLine a ↔ planeMaxNorm a < 1 ∧ dist a 0 = 2 := by
  have hne := ne_zero_of_mem_lineCuboctahedronParamSpace ha
  have hm_le := planeMaxNorm_le_one_of_mem_cuboctahedron ha
  have hd_le := dist_zero_le_two_of_mem_cuboctahedron ha
  rw [isIntermediateLine_def, and_iff_right hne]
  constructor
  · rintro ⟨hnd, hntd⟩
    have hm_lt : planeMaxNorm a < 1 := by
      by_contra hnot
      have hm_eq : planeMaxNorm a = 1 := le_antisymm hm_le (not_lt.mp hnot)
      obtain ⟨i, hi⟩ := exists_coord_eq_planeMaxNorm a
      have hai_eq : |a i| = 1 := hi.trans hm_eq
      have hsum := abs_coord_add_erase_eq_dist_zero a i
      rcases lt_trichotomy (∑ m ∈ Finset.univ.erase i, |a m|) 1 with hlt | heq | hgt
      · exact hnd i (by rw [dominates_def, hai_eq]; exact hlt)
      · exact hntd i (by rw [transitionallyDominates_def, hai_eq, heq])
      · linarith
    rcases mem_lineCuboctahedronParamSpace_iff.mp ha with ⟨hm_eq, _⟩ | ⟨_, hd_eq⟩
    · exact absurd hm_eq hm_lt.ne
    · exact ⟨hm_lt, hd_eq⟩
  · rintro ⟨hm_lt, hd_eq⟩
    refine ⟨fun i hd ↦ ?_, fun i htd ↦ ?_⟩
    · have hai_lt : |a i| < 1 := (abs_coord_le_planeMaxNorm a i).trans_lt hm_lt
      have hsum := abs_coord_add_erase_eq_dist_zero a i
      rw [dominates_def] at hd
      linarith
    · have hai_lt : |a i| < 1 := (abs_coord_le_planeMaxNorm a i).trans_lt hm_lt
      have hsum := abs_coord_add_erase_eq_dist_zero a i
      rw [transitionallyDominates_def] at htd
      linarith

/-- The gnomonic projection `l` preserves the defining line `ℓ_a`. -/
theorem taxicabLine_gnomonicLineEquiv (a : {a ∈ lineCuboctahedronParamSpace | 0 < a 2}) :
    taxicabLine (gnomonicLineEquiv a).1 = taxicabLine a.1 :=
  taxicabLine_smul_eq (inv_pos.mpr a.2.2).ne'

private lemma dominates_smul_pos {c : ℝ} (hc : 0 < c) (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    (j : Fin 3) :
    Dominates (c • a) j ↔ Dominates a j := by
  simp only [dominates_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, ← Finset.mul_sum]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hc.le, fun h ↦ mul_lt_mul_of_pos_left h hc⟩

private lemma transitionallyDominates_smul_pos {c : ℝ} (hc : 0 < c)
    (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (j : Fin 3) :
    TransitionallyDominates (c • a) j ↔ TransitionallyDominates a j := by
  simp only [transitionallyDominates_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
    ← Finset.mul_sum]
  exact mul_eq_mul_left_iff.trans (or_iff_left hc.ne')

theorem isSteepLine_gnomonicLineEquiv (a : {a ∈ lineCuboctahedronParamSpace | 0 < a 2}) :
    IsSteepLine (gnomonicLineEquiv a).1 ↔ IsSteepLine a.1 :=
  dominates_smul_pos (inv_pos.mpr a.2.2) a.1 2

theorem isShallowLine_gnomonicLineEquiv (a : {a ∈ lineCuboctahedronParamSpace | 0 < a 2}) :
    IsShallowLine (gnomonicLineEquiv a).1 ↔ IsShallowLine a.1 := by
  simp only [isShallowLine_def]
  exact or_congr (dominates_smul_pos (inv_pos.mpr a.2.2) a.1 0)
    (dominates_smul_pos (inv_pos.mpr a.2.2) a.1 1)

theorem isTransitionalLine_gnomonicLineEquiv (a : {a ∈ lineCuboctahedronParamSpace | 0 < a 2}) :
    IsTransitionalLine (gnomonicLineEquiv a).1 ↔ IsTransitionalLine a.1 := by
  have hne1 : (gnomonicLineEquiv a).1 ≠ 0 :=
    fun hz ↦ by have h2 := (gnomonicLineEquiv a).2.2; simp [hz] at h2
  have hne2 : a.1 ≠ 0 := ne_zero_of_mem_lineCuboctahedronParamSpace a.2.1
  simp only [isTransitionalLine_def, and_iff_right hne1, and_iff_right hne2]
  exact exists_congr fun i ↦ transitionallyDominates_smul_pos (inv_pos.mpr a.2.2) a.1 i

theorem isIntermediateLine_gnomonicLineEquiv (a : {a ∈ lineCuboctahedronParamSpace | 0 < a 2}) :
    IsIntermediateLine (gnomonicLineEquiv a).1 ↔ IsIntermediateLine a.1 := by
  have hne1 : (gnomonicLineEquiv a).1 ≠ 0 :=
    fun hz ↦ by have h2 := (gnomonicLineEquiv a).2.2; simp [hz] at h2
  have hne2 : a.1 ≠ 0 := ne_zero_of_mem_lineCuboctahedronParamSpace a.2.1
  simp only [isIntermediateLine_def, and_iff_right hne1, and_iff_right hne2]
  exact and_congr
    (forall_congr' fun i ↦ not_congr (dominates_smul_pos (inv_pos.mpr a.2.2) a.1 i))
    (forall_congr' fun i ↦ not_congr (transitionallyDominates_smul_pos (inv_pos.mpr a.2.2) a.1 i))

private lemma gnomonicLineEquiv_image_eq {P Q : PiLp 1 (fun _ : Fin 3 ↦ ℝ) → Prop}
    (hPQ : ∀ a : {a ∈ lineCuboctahedronParamSpace | 0 < a 2}, P a.1 ↔ Q (gnomonicLineEquiv a).1) :
    (fun a : {a ∈ lineCuboctahedronParamSpace | 0 < a 2} ↦ (gnomonicLineEquiv a).1) ''
        {a | P a.1} =
      {b | b 2 = 1 ∧ Q b} := by
  ext b
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨a, haP, rfl⟩
    exact ⟨(gnomonicLineEquiv a).2.2, (hPQ a).mp haP⟩
  · rintro ⟨hb2, hbQ⟩
    let b' : {b ∈ lineAltParamSpace | b 2 = 1} := ⟨b, Or.inl hb2, hb2⟩
    refine ⟨gnomonicLineEquiv.symm b', ?_, ?_⟩
    · have h := (hPQ (gnomonicLineEquiv.symm b')).mpr
        (by simp [b', hbQ])
      exact h
    · simp [b']

/-- `gnomonicLineEquiv` maps the top square `{a ∈ ℒ | a₂ = 1 ∧ d(a, 0) < 2}` onto the central
steep square `{b | b₂ = 1 ∧ |b₀| + |b₁| < 1}`. -/
theorem gnomonicLineEquiv_image_topSquare :
    (fun a : {a ∈ lineCuboctahedronParamSpace | 0 < a 2} ↦ (gnomonicLineEquiv a).1) ''
        {a | a.1 2 = 1 ∧ dist a.1 0 < 2} =
      {b | b 2 = 1 ∧ |b 0| + |b 1| < 1} := by
  refine gnomonicLineEquiv_image_eq
    (P := fun x ↦ x 2 = 1 ∧ dist x 0 < 2)
    (Q := fun b ↦ |b 0| + |b 1| < 1) fun a ↦ ?_
  rw [← isSteepLine_iff_of_z_eq_one (gnomonicLineEquiv a).2.2, isSteepLine_gnomonicLineEquiv,
    isSteepLine_iff_of_mem_cuboctahedron a.2.1, abs_of_pos a.2.2]
  constructor
  · rintro ⟨ha2, hd⟩
    rw [dist_taxicab_fin3] at hd
    simp only [PiLp.zero_apply, sub_zero, ha2, abs_one] at hd
    exact ⟨ha2, by linarith⟩
  · rintro ⟨ha2, h01⟩
    refine ⟨ha2, ?_⟩
    rw [dist_taxicab_fin3]
    simp only [PiLp.zero_apply, sub_zero, ha2, abs_one]
    linarith

/-- `gnomonicLineEquiv` maps the upper four open triangular faces
`{a ∈ ℒ | a₂ > 0 ∧ max{|a₀|, |a₁|, |a₂|} < 1 ∧ d(a, 0) = 2}` onto the four semi-infinite
intermediate strips. -/
theorem gnomonicLineEquiv_image_upperTriangles :
    (fun a : {a ∈ lineCuboctahedronParamSpace | 0 < a 2} ↦ (gnomonicLineEquiv a).1) ''
        {a | planeMaxNorm a.1 < 1 ∧ dist a.1 0 = 2} =
      {b | b 2 = 1 ∧ 1 < |b 0| + |b 1| ∧ |b 0| < |b 1| + 1 ∧ |b 1| < |b 0| + 1} := by
  refine gnomonicLineEquiv_image_eq
    (P := fun x ↦ planeMaxNorm x < 1 ∧ dist x 0 = 2)
    (Q := fun b ↦ 1 < |b 0| + |b 1| ∧ |b 0| < |b 1| + 1 ∧ |b 1| < |b 0| + 1) fun a ↦ ?_
  rw [← isIntermediateLine_iff_of_z_eq_one (gnomonicLineEquiv a).2.2,
    isIntermediateLine_gnomonicLineEquiv, isIntermediateLine_iff_of_mem_cuboctahedron a.2.1]

/-- `gnomonicLineEquiv` maps the upper halves of the four vertical square faces of `ℒ` onto the
four open shallow quadrants. -/
theorem gnomonicLineEquiv_image_verticalSquares :
    (fun a : {a ∈ lineCuboctahedronParamSpace | 0 < a 2} ↦ (gnomonicLineEquiv a).1) ''
        {a | (|a.1 0| = 1 ∧ |a.1 1| + a.1 2 < 1) ∨ (|a.1 1| = 1 ∧ |a.1 0| + a.1 2 < 1)} =
      {b | b 2 = 1 ∧ (|b 1| + 1 < |b 0| ∨ |b 0| + 1 < |b 1|)} := by
  refine gnomonicLineEquiv_image_eq
    (P := fun x ↦ (|x 0| = 1 ∧ |x 1| + x 2 < 1) ∨ (|x 1| = 1 ∧ |x 0| + x 2 < 1))
    (Q := fun b ↦ |b 1| + 1 < |b 0| ∨ |b 0| + 1 < |b 1|) fun a ↦ ?_
  rw [← isShallowLine_iff_of_z_eq_one (gnomonicLineEquiv a).2.2,
    isShallowLine_gnomonicLineEquiv, isShallowLine_iff_of_mem_cuboctahedron a.2.1,
    abs_of_pos a.2.2]

/-- `gnomonicLineEquiv` maps the upper transitional edges and vertices of `ℒ` onto the four
diagonal transitional lines in `ℒ'`. -/
theorem gnomonicLineEquiv_image_transitional :
    (fun a : {a ∈ lineCuboctahedronParamSpace | 0 < a 2} ↦ (gnomonicLineEquiv a).1) ''
        {a | planeMaxNorm a.1 = 1 ∧ dist a.1 0 = 2} =
      {b | b 2 = 1 ∧ (|b 0| + |b 1| = 1 ∨ |b 0| = |b 1| + 1 ∨ |b 1| = |b 0| + 1)} := by
  refine gnomonicLineEquiv_image_eq
    (P := fun x ↦ planeMaxNorm x = 1 ∧ dist x 0 = 2)
    (Q := fun b ↦ |b 0| + |b 1| = 1 ∨ |b 0| = |b 1| + 1 ∨ |b 1| = |b 0| + 1) fun a ↦ ?_
  rw [← isTransitionalLine_iff_of_z_eq_one (gnomonicLineEquiv a).2.2,
    isTransitionalLine_gnomonicLineEquiv, isTransitionalLine_iff_of_mem_cuboctahedron a.2.1]

end LineParameterSpaces


end Papers.arxiv_2207_07865
