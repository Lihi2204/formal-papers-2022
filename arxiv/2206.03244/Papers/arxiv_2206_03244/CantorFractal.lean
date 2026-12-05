module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03244.FractalExamples

/-!
# Example 5.2 & Remark 5.4: The Ternary Cantor Set in `ℝ` and `OnePoint ℝ`

This module formalizes the ternary Cantor set (`cantorIFS`, `cantorSetCompact`, `cantorSet`),
its Remark 5.4 hole-retracted global-basin constructions on `ℝ` and `OnePoint ℝ`,
and the exterior-basin counterexample (`-1 / 10`) to Theorem 5.1 outside `D = [0, 1]`.
The commuting ALR-map `cantorCommutingALR` and Theorem 5.1 on `[0, 1]` and `ℝ` are formalized in
`Papers.arxiv_2206_03244.CantorCommuting`.

## Main declarations

- `Papers.arxiv_2206_03244.cantorLeftMap`,
  `Papers.arxiv_2206_03244.cantorRightMap`,
  `Papers.arxiv_2206_03244.cantorIFS`,
  `Papers.arxiv_2206_03244.cantorSetCompact`,
  `Papers.arxiv_2206_03244.cantorSet`,
  `Papers.arxiv_2206_03244.isStrictAttractor_cantorIFS`
- `Papers.arxiv_2206_03244.exists_ifs_cantorSet_retracted_hole_real`,
  `Papers.arxiv_2206_03244.exists_ifs_onePointReal_cantorSet`,
  `Papers.arxiv_2206_03244.not_mem_pointwiseBasin_cantor_of_eq_quad_on_middle`

## Source correspondence

- `arXiv:2206.03244v1`, Section 5:
  - Example 5.2 & Remark 5.4 ($\varphi = \varphi_0 \circ r_0$ on `\R` and `\hat{\R}`):
    `exists_ifs_cantorSet_retracted_hole_real`, `exists_ifs_onePointReal_cantorSet`.
  - Theorem 5.1 exterior-point counterexample:
    `not_mem_pointwiseBasin_cantor_of_eq_quad_on_middle`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped NNReal OnePoint Topology

namespace Papers.arxiv_2206_03244

section CantorSet

/-! ### Part 1: Standard Ternary Cantor IFS and Compact Set -/

/-- Left ternary contraction `x ↦ x / 3` on `ℝ`. -/
noncomputable def cantorLeftMap : C(ℝ, ℝ) := ⟨fun x ↦ x / 3, by fun_prop⟩

/-- Right ternary contraction `x ↦ (x + 2) / 3` on `ℝ`. -/
noncomputable def cantorRightMap : C(ℝ, ℝ) := ⟨fun x ↦ (x + 2) / 3, by fun_prop⟩

@[simp] lemma cantorLeftMap_apply (x : ℝ) : cantorLeftMap x = x / 3 := rfl
@[simp] lemma cantorRightMap_apply (x : ℝ) : cantorRightMap x = (x + 2) / 3 := rfl

lemma contractingWith_cantorLeftMap : ContractingWith (1 / 3 : ℝ≥0) cantorLeftMap := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq,
    cantorLeftMap_apply, cantorLeftMap_apply, show x / 3 - y / 3 = (x - y) / 3 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

lemma contractingWith_cantorRightMap : ContractingWith (1 / 3 : ℝ≥0) cantorRightMap := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq,
    cantorRightMap_apply, cantorRightMap_apply,
    show (x + 2) / 3 - (y + 2) / 3 = (x - y) / 3 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- Standard two-map ternary Cantor IFS `{x ↦ x / 3, x ↦ (x + 2) / 3}` on `ℝ`. -/
noncomputable def cantorIFS : Finset C(ℝ, ℝ) := by
  classical exact {cantorLeftMap, cantorRightMap}

@[simp] lemma mem_cantorIFS_iff (f : C(ℝ, ℝ)) :
    f ∈ cantorIFS ↔ f = cantorLeftMap ∨ f = cantorRightMap := by
  classical
  simp [cantorIFS]

lemma cantorIFS_nonempty : cantorIFS.Nonempty := by
  classical exact Finset.insert_nonempty _ _

instance : Nonempty ↥cantorIFS := cantorIFS_nonempty.coe_sort

lemma cantorIFS_contracting : ∀ f ∈ cantorIFS, ∃ r : ℝ≥0, ContractingWith r f := by
  classical
  intro f hf
  simp only [cantorIFS, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · exact ⟨1 / 3, contractingWith_cantorLeftMap⟩
  · exact ⟨1 / 3, contractingWith_cantorRightMap⟩

lemma cantorIFS_isHyperbolic :
    Dynamics.IsHyperbolicIFS (fun f : ↥cantorIFS ↦ (f.1 : ℝ → ℝ)) := by
  have hw : Dynamics.IsHyperbolicIFSWith (1 / 3 : ℝ≥0) (fun f : ↥cantorIFS ↦ (f.1 : ℝ → ℝ)) := by
    refine ⟨by norm_num, fun f ↦ ?_⟩
    dsimp only
    classical
    have hf := f.2
    simp only [cantorIFS, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with h1 | h2
    · rw [h1]; exact contractingWith_cantorLeftMap.2
    · rw [h2]; exact contractingWith_cantorRightMap.2
  exact hw.isHyperbolicIFS

/-- The ternary Cantor set as a nonempty compact subset of `ℝ`. -/
noncomputable def cantorSetCompact : NonemptyCompacts ℝ :=
  cantorIFS_isHyperbolic.attractor

/-- The ternary Cantor set `C ⊆ ℝ` as a set. -/
noncomputable def cantorSet : Set ℝ :=
  (cantorSetCompact : Set ℝ)

lemma ifsSetOp_cantorIFS_cantorSet : ifsSetOp cantorIFS cantorSet = cantorSet := by
  have h := Dynamics.iUnion_image_attractor cantorIFS_isHyperbolic
  have h_eq : (⋃ f : ↥cantorIFS, (f.1 : ℝ → ℝ) '' (cantorSetCompact : Set ℝ)) =
      ifsSetOp cantorIFS cantorSet := by
    rw [ifsSetOp_def]
    ext x
    simp [cantorSet]
  exact h_eq.symm.trans h

theorem isStrictAttractor_cantorIFS :
    IsStrictAttractor cantorIFS cantorSetCompact ∧
      strictBasin cantorIFS cantorSetCompact = Set.univ ∧
      pointwiseBasin cantorIFS cantorSetCompact = Set.univ ∧
      IsPointwiseAttractor cantorIFS cantorSetCompact :=
  isStrictAttractor_of_contracting_of_ifsSetOp_eq cantorIFS_nonempty cantorIFS_contracting
    ifsSetOp_cantorIFS_cantorSet

lemma cantorSet_subset_Icc : cantorSet ⊆ Icc (0 : ℝ) 1 := by
  have h := Dynamics.attractor_subset_of_mapsTo cantorIFS_isHyperbolic isClosed_Icc
    (nonempty_Icc.mpr zero_le_one) fun f ↦ by
    classical
    intro x hx
    rw [mem_Icc] at hx ⊢
    have hf := f.2
    simp only [cantorIFS, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with h1 | h2
    · rw [h1, cantorLeftMap_apply]; exact ⟨by linarith, by linarith⟩
    · rw [h2, cantorRightMap_apply]; exact ⟨by linarith, by linarith⟩
  exact h

lemma cantorLeftMap_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) : x / 3 ∈ cantorSet := by
  rw [← ifsSetOp_cantorIFS_cantorSet, mem_ifsSetOp_iff]
  classical
  exact ⟨cantorLeftMap, Finset.mem_insert_self _ _, x, hx, rfl⟩

lemma cantorRightMap_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) : (x + 2) / 3 ∈ cantorSet := by
  rw [← ifsSetOp_cantorIFS_cantorSet, mem_ifsSetOp_iff]
  classical
  exact ⟨cantorRightMap, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), x, hx, rfl⟩

lemma mem_cantorSet_of_fixedPt {f : C(ℝ, ℝ)} (hf : f ∈ cantorIFS) {x : ℝ} (hx : f x = x) :
    x ∈ cantorSet := by
  by_contra hxC
  have h_infDist0 : ∀ ε : ℝ, 0 < ε → ∃ c ∈ cantorSet, dist x c < ε := by
    intro ε hε
    let V : Set ℝ := {z : ℝ | ∃ c ∈ cantorSet, dist z c < ε}
    have hV_open : IsOpen V := by
      have heq : V = ⋃ c ∈ cantorSet, Metric.ball c ε := by
        ext z; simp [V]
      rw [heq]; exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hCV : cantorSet ⊆ V := fun c hc ↦ ⟨c, hc, by simpa using hε⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_nonemptyCompacts_iff.mp
        ((mem_pointwiseBasin_iff_of_nonempty cantorIFS_nonempty).mp
          (isStrictAttractor_cantorIFS.2.2.1 ▸ mem_univ x))).1 V hV_open hCV)
    have hxM : x ∈ (ifsPointOrbit cantorIFS_nonempty x M : Set ℝ) := by
      clear hM
      induction M with
      | zero => simp
      | succ m ihm =>
        rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff]
        exact ⟨f, hf, x, by rwa [← coe_ifsPointOrbit], hx⟩
    exact hM M le_rfl hxM
  have hx_cl : x ∈ closure (cantorSetCompact : Set ℝ) := by
    rw [Metric.mem_closure_iff]
    exact fun ε hε ↦ h_infDist0 ε hε
  rw [cantorSetCompact.isCompact.isClosed.closure_eq] at hx_cl
  exact hxC hx_cl

lemma zero_mem_cantorSet : (0 : ℝ) ∈ cantorSet := by
  classical
  exact mem_cantorSet_of_fixedPt (Finset.mem_insert_self _ _) (by simp)

lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  classical
  exact mem_cantorSet_of_fixedPt (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (by norm_num)

lemma one_third_mem_cantorSet : (1 / 3 : ℝ) ∈ cantorSet :=
  cantorLeftMap_mem_cantorSet one_mem_cantorSet

lemma two_thirds_mem_cantorSet : (2 / 3 : ℝ) ∈ cantorSet := by
  simpa using cantorRightMap_mem_cantorSet zero_mem_cantorSet

lemma cantorSet_disjoint_Ioo : Disjoint (Ioo (1 / 3 : ℝ) (2 / 3)) cantorSet := by
  rw [Set.disjoint_left]
  intro x hxI hxC
  rw [← ifsSetOp_cantorIFS_cantorSet, mem_ifsSetOp_iff] at hxC
  classical
  obtain ⟨f, hf, y, hyC, rfl⟩ := hxC
  have hy := cantorSet_subset_Icc hyC
  rw [mem_Icc] at hy
  rw [mem_Ioo] at hxI
  simp only [cantorIFS, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · simp only [cantorLeftMap_apply] at hxI; linarith
  · simp only [cantorRightMap_apply] at hxI; linarith

lemma frontier_Ioo_one_third_two_thirds_subset_cantorSet :
    frontier (Ioo (1 / 3 : ℝ) (2 / 3)) ⊆ cantorSet := by
  rw [frontier_Ioo (by norm_num : (1 / 3 : ℝ) < 2 / 3)]
  rintro x (rfl | rfl)
  · exact one_third_mem_cantorSet
  · exact two_thirds_mem_cantorSet

/-! ### Part 2: Remark 5.4 & Example 5.2 Global-Basin Constructions on `ℝ` and `OnePoint ℝ` -/

/-- Clamping retraction `x ↦ max 0 (min 1 x)` onto `[0, 1]`. -/
noncomputable def unitIntervalClamp : C(ℝ, ℝ) := ⟨fun x ↦ max 0 (min 1 x), by fun_prop⟩

@[simp] lemma unitIntervalClamp_apply (x : ℝ) : unitIntervalClamp x = max 0 (min 1 x) := rfl

lemma unitIntervalClamp_mem_Icc (x : ℝ) : unitIntervalClamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

lemma unitIntervalClamp_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : unitIntervalClamp x = x := by
  rw [unitIntervalClamp_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- Tent retraction `x ↦ max 0 (min x (2 - x))` onto `[0, 1]`: fixes `[0, 1]`, maps all of `ℝ` into
`[0, 1]`, and vanishes outside `Icc 0 2`. -/
noncomputable def unitIntervalTentClamp : C(ℝ, ℝ) := ⟨fun x ↦ max 0 (min x (2 - x)), by fun_prop⟩

@[simp] lemma unitIntervalTentClamp_apply (x : ℝ) :
    unitIntervalTentClamp x = max 0 (min x (2 - x)) := rfl

lemma unitIntervalTentClamp_mem_Icc (x : ℝ) : unitIntervalTentClamp x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left 0 _, max_le zero_le_one ?_⟩
  have h1 := min_le_left x (2 - x)
  have h2 := min_le_right x (2 - x)
  linarith

lemma unitIntervalTentClamp_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unitIntervalTentClamp x = x := by
  rw [unitIntervalTentClamp_apply, min_eq_left (by linarith [hx.2]), max_eq_right hx.1]

lemma unitIntervalTentClamp_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 2) :
    unitIntervalTentClamp x = 0 := by
  rw [unitIntervalTentClamp_apply, max_eq_left_iff]
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hlt | hgt
  · exact (min_le_left _ _).trans hlt.le
  · exact (min_le_right _ _).trans (by linarith)

/-- Middle-third clamping retraction `r₀(x) = max (1/3) (min (2/3) x)` onto `[1/3, 2/3]`. -/
noncomputable def cantorMiddleRetraction : C(ℝ, ℝ) :=
  ⟨fun x ↦ max (1 / 3) (min (2 / 3) x), by fun_prop⟩

lemma isContinuousRetractionOnto_cantorMiddleRetraction :
    IsContinuousRetractionOnto cantorMiddleRetraction (closure (Ioo (1 / 3 : ℝ) (2 / 3))) := by
  rw [closure_Ioo (by norm_num : (1 / 3 : ℝ) ≠ 2 / 3)]
  refine ⟨fun x ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, fun x hx ↦ ?_⟩
  dsimp only [cantorMiddleRetraction, ContinuousMap.coe_mk]
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma cantorMiddleRetraction_compl_mem_frontier {x : ℝ} (hx : x ∉ Ioo (1 / 3 : ℝ) (2 / 3)) :
    cantorMiddleRetraction x ∈ frontier (Ioo (1 / 3 : ℝ) (2 / 3)) := by
  rw [frontier_Ioo (by norm_num : (1 / 3 : ℝ) < 2 / 3)]
  dsimp only [cantorMiddleRetraction, ContinuousMap.coe_mk]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hle | hge
  · left
    rw [min_eq_right (hle.trans (by norm_num)), max_eq_left hle]
  · right
    rw [min_eq_left hge, max_eq_right (by norm_num), mem_singleton_iff]

/-- ALR-map `φ₀` on `closure (Ioo (1/3) (2/3))` conjugated from `intervalQuadALR (1/3) (2/3)`. -/
noncomputable def cantorMiddleALR :
    C(↥(closure (Ioo (1 / 3 : ℝ) (2 / 3))), ↥(closure (Ioo (1 / 3 : ℝ) (2 / 3)))) :=
  let e : Icc (1 / 3 : ℝ) (2 / 3) ≃ₜ ↥(closure (Ioo (1 / 3 : ℝ) (2 / 3))) :=
    Homeomorph.setCongr (closure_Ioo (by norm_num : (1 / 3 : ℝ) ≠ 2 / 3)).symm
  let halr := (isALRMap_conj_iff e).mpr
    (isALRMap_intervalQuadALR (1 / 3) (2 / 3) (by norm_num))
  ⟨e ∘ intervalQuadALR (1 / 3) (2 / 3) (by norm_num) ∘ e.symm, halr.continuous⟩

lemma isALRMap_cantorMiddleALR : IsALRMap (⇑cantorMiddleALR) := by
  let e : Icc (1 / 3 : ℝ) (2 / 3) ≃ₜ ↥(closure (Ioo (1 / 3 : ℝ) (2 / 3))) :=
    Homeomorph.setCongr (closure_Ioo (by norm_num : (1 / 3 : ℝ) ≠ 2 / 3)).symm
  exact (isALRMap_conj_iff e).mpr (isALRMap_intervalQuadALR (1 / 3) (2 / 3) (by norm_num))

lemma fixedPoints_cantorMiddleALR :
    fixedPoints (⇑cantorMiddleALR) =
      {z : ↥(closure (Ioo (1 / 3 : ℝ) (2 / 3))) |
        (z : ℝ) ∈ frontier (Ioo (1 / 3 : ℝ) (2 / 3))} := by
  let e : Icc (1 / 3 : ℝ) (2 / 3) ≃ₜ ↥(closure (Ioo (1 / 3 : ℝ) (2 / 3))) :=
    Homeomorph.setCongr (closure_Ioo (by norm_num : (1 / 3 : ℝ) ≠ 2 / 3)).symm
  change fixedPoints (e ∘ intervalQuadALR (1 / 3) (2 / 3) (by norm_num) ∘ e.symm) = _
  rw [fixedPoints_conj, fixedPoints_intervalQuadALR,
    frontier_Ioo (by norm_num : (1 / 3 : ℝ) < 2 / 3)]
  ext z
  simp only [mem_image, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨w, hw, h_eq, rfl⟩
    rcases h_eq with h_eq | h_eq
    · left; exact congrArg Subtype.val h_eq
    · right; exact congrArg Subtype.val h_eq
  · rintro (hz | hz)
    · refine ⟨1 / 3, ⟨le_rfl, by norm_num⟩, Or.inl rfl, Subtype.ext hz.symm⟩
    · refine ⟨2 / 3, ⟨by norm_num, le_rfl⟩, Or.inr rfl, Subtype.ext hz.symm⟩

lemma clamped_cantorIFS_props (r : C(ℝ, ℝ))
    (hr_mem : ∀ x : ℝ, r x ∈ Icc (0 : ℝ) 1) (hr_id : ∀ x ∈ Icc (0 : ℝ) 1, r x = x) :
    let _ := Classical.decEq C(ℝ, ℝ)
    let W_r : Finset C(ℝ, ℝ) := cantorIFS.image (fun w ↦ w.comp r)
    ∃ hW_r_ne : W_r.Nonempty,
      (∀ u ∈ W_r, ∀ x : ℝ, u x ∈ Icc (0 : ℝ) 1) ∧
      ifsSetOp W_r cantorSet = cantorSet ∧
      (∀ S : NonemptyCompacts ℝ,
        Tendsto (fun n ↦ (ifsOp hW_r_ne)^[n] S) atTop (𝓝 cantorSetCompact)) := by
  classical
  intro _ W_r
  have hW_r_ne : W_r.Nonempty := cantorIFS_nonempty.image _
  have hW_r_eq_on_Icc : ∀ w ∈ cantorIFS, ∀ x ∈ Icc (0 : ℝ) 1, (w.comp r) x = w x :=
    fun w _ x hx ↦ by simp [hr_id x hx]
  have hW_r_mem_Icc : ∀ u ∈ W_r, ∀ x : ℝ, u x ∈ Icc (0 : ℝ) 1 := by
    intro u hu x
    rw [Finset.mem_image] at hu; obtain ⟨w, hw, rfl⟩ := hu
    have hx01 := hr_mem x; rw [mem_Icc] at hx01
    simp only [cantorIFS, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simp only [ContinuousMap.comp_apply, cantorLeftMap_apply, mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · simp only [ContinuousMap.comp_apply, cantorRightMap_apply, mem_Icc]
      exact ⟨by linarith, by linarith⟩
  have hW_r_A : ifsSetOp W_r cantorSet = cantorSet := by
    have heq : ifsSetOp W_r cantorSet = ifsSetOp cantorIFS cantorSet := by
      ext x
      simp only [W_r, ifsSetOp_def, Finset.mem_image, mem_iUnion, exists_prop, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, a, ha, rfl⟩
        exact ⟨w, hw, a, ha, (hW_r_eq_on_Icc w hw a (cantorSet_subset_Icc ha)).symm⟩
      · rintro ⟨w, hw, a, ha, rfl⟩
        exact ⟨w.comp r, ⟨w, hw, rfl⟩, a, ha, hW_r_eq_on_Icc w hw a (cantorSet_subset_Icc ha)⟩
    exact heq.trans ifsSetOp_cantorIFS_cantorSet
  have hW_r_strict : ∀ S : NonemptyCompacts ℝ,
      Tendsto (fun n ↦ (ifsOp hW_r_ne)^[n] S) atTop (𝓝 cantorSetCompact) := by
    intro S
    rw [← tendsto_add_atTop_iff_nat 1]
    have hstep : ∀ n : ℕ, (ifsOp hW_r_ne)^[n + 1] S =
        (ifsOp cantorIFS_nonempty)^[n] (ifsOp hW_r_ne S) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply', ih, iterate_succ_apply']
        clear ih
        apply NonemptyCompacts.ext
        rw [coe_ifsOp, coe_ifsOp]
        have hsub_Icc : ((ifsOp cantorIFS_nonempty)^[n] (ifsOp hW_r_ne S) : Set ℝ) ⊆
            Icc (0 : ℝ) 1 := by
          induction n with
          | zero =>
            intro z hz
            rw [iterate_zero, id_eq, coe_ifsOp, mem_ifsSetOp_iff] at hz
            obtain ⟨u, hu, y, _, rfl⟩ := hz
            exact hW_r_mem_Icc u hu y
          | succ m ihm =>
            intro z hz
            rw [coe_ifsOp_iterate, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hz
            obtain ⟨w, hw, y, hy, rfl⟩ := hz
            have hy01 := ihm (by rwa [coe_ifsOp_iterate])
            rw [mem_Icc] at hy01
            simp only [cantorIFS, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · simp only [cantorLeftMap_apply, mem_Icc]; exact ⟨by linarith, by linarith⟩
            · simp only [cantorRightMap_apply, mem_Icc]; exact ⟨by linarith, by linarith⟩
        ext x
        simp only [W_r, ifsSetOp_def, Finset.mem_image, mem_iUnion, exists_prop, mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, y, hy, rfl⟩
          exact ⟨w, hw, y, hy, (hW_r_eq_on_Icc w hw y (hsub_Icc hy)).symm⟩
        · rintro ⟨w, hw, y, hy, rfl⟩
          exact ⟨w.comp r, ⟨w, hw, rfl⟩, y, hy, hW_r_eq_on_Icc w hw y (hsub_Icc hy)⟩
    simp_rw [hstep]
    exact tendsto_ifsOp_iterate_of_contracting_of_ifsSetOp_eq cantorIFS_nonempty
      cantorIFS_contracting ifsSetOp_cantorIFS_cantorSet (ifsOp hW_r_ne S)
  exact ⟨hW_r_ne, hW_r_mem_Icc, hW_r_A, hW_r_strict⟩

private lemma clamped_cantor_hole_attractor (r : C(ℝ, ℝ))
    (hr_mem : ∀ x : ℝ, r x ∈ Icc (0 : ℝ) 1) (hr_id : ∀ x ∈ Icc (0 : ℝ) 1, r x = x) :
    let _ := Classical.decEq C(ℝ, ℝ)
    let W_r : Finset C(ℝ, ℝ) := cantorIFS.image (fun w ↦ w.comp r)
    let φ := retractedHoleMap cantorMiddleRetraction
      isContinuousRetractionOnto_cantorMiddleRetraction.1 cantorMiddleALR
    (∀ u ∈ W_r, ∀ x : ℝ, u x ∈ Icc (0 : ℝ) 1) ∧
      pointwiseBasin (insert φ W_r) cantorSetCompact = univ ∧
      IsPointwiseAttractor (insert φ W_r) cantorSetCompact ∧
      ¬ IsStrictAttractor (insert φ W_r) cantorSetCompact := by
  classical
  intro _ W_r φ
  obtain ⟨hW_r_ne, hW_r_mem_Icc, hW_r_A, hW_r_strict⟩ := clamped_cantorIFS_props r hr_mem hr_id
  have hW_r_miss : ∀ u ∈ W_r, ∀ x : ℝ, u x ∉ Ioo (1 / 3 : ℝ) (2 / 3) := by
    intro u hu x
    rw [Finset.mem_image] at hu; obtain ⟨w, hw, rfl⟩ := hu
    have hx01 := hr_mem x; rw [mem_Icc] at hx01
    rw [mem_Ioo, not_and_or, not_lt, not_lt]
    simp only [cantorIFS, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · left; simp only [ContinuousMap.comp_apply, cantorLeftMap_apply]; linarith
    · right; simp only [ContinuousMap.comp_apply, cantorRightMap_apply]; linarith
  have hcl_comp : IsCompact (closure (Ioo (1 / 3 : ℝ) (2 / 3))) := by
    rw [closure_Ioo (by norm_num : (1 / 3 : ℝ) ≠ 2 / 3)]; exact isCompact_Icc
  obtain ⟨hb, hp, hns⟩ := retracted_hole_alr_attractor hW_r_ne hW_r_strict hW_r_A
    isOpen_Ioo ⟨1 / 2, by norm_num⟩ hcl_comp cantorSet_disjoint_Ioo
    frontier_Ioo_one_third_two_thirds_subset_cantorSet
    isContinuousRetractionOnto_cantorMiddleRetraction
    (fun _ hx ↦ cantorMiddleRetraction_compl_mem_frontier hx)
    isALRMap_cantorMiddleALR fixedPoints_cantorMiddleALR hW_r_miss
  exact ⟨hW_r_mem_Icc, hb, hp, hns⟩

/-- **Example 5.2 & Remark 5.4 on `ℝ`**: adding the hole-retracted ALR-map
`φ = cantorMiddleALR ∘ cantorMiddleRetraction` to the clamped Cantor IFS `{w₁ ∘ r, w₂ ∘ r}` makes
`cantorSetCompact` a pointwise, non-strict attractor with global basin `Set.univ`. -/
theorem exists_ifs_cantorSet_retracted_hole_real :
    ∃ F : Finset C(ℝ, ℝ),
      pointwiseBasin F cantorSetCompact = univ ∧
      IsPointwiseAttractor F cantorSetCompact ∧
      ¬ IsStrictAttractor F cantorSetCompact := by
  classical
  obtain ⟨_, hb, hp, hns⟩ := clamped_cantor_hole_attractor unitIntervalClamp
    unitIntervalClamp_mem_Icc (fun _ hx ↦ unitIntervalClamp_eq_self hx)
  exact ⟨_, hb, hp, hns⟩

/-- **Example 5.2 on `OnePoint ℝ` ($\hat{\mathbb{R}}$)**: the image of the ternary Cantor set in
`OnePoint ℝ` is a pointwise, non-strict attractor with global basin `Set.univ` for the continuous
extension of the tent-clamped Cantor IFS and hole ALR-map. -/
theorem exists_ifs_onePointReal_cantorSet :
    let A_hat := cantorSetCompact.map ((↑) : ℝ → OnePoint ℝ) OnePoint.continuous_coe
    ∃ F_hat : Finset C(OnePoint ℝ, OnePoint ℝ),
      pointwiseBasin F_hat A_hat = univ ∧
      IsPointwiseAttractor F_hat A_hat ∧
      ¬ IsStrictAttractor F_hat A_hat := by
  classical
  intro A_hat
  let W_tent : Finset C(ℝ, ℝ) := cantorIFS.image (fun w ↦ w.comp unitIntervalTentClamp)
  let φ_raw := retractedHoleMap cantorMiddleRetraction
    isContinuousRetractionOnto_cantorMiddleRetraction.1 cantorMiddleALR
  obtain ⟨hW_tent_mem_Icc, hbasin_R, _, hnonstrict_R⟩ := clamped_cantor_hole_attractor
    unitIntervalTentClamp unitIntervalTentClamp_mem_Icc
    (fun _ hx ↦ unitIntervalTentClamp_eq_self hx)
  let F_R : Finset C(ℝ, ℝ) := insert φ_raw W_tent
  have hF_R_ne : F_R.Nonempty := Finset.insert_nonempty _ _
  have hF_R_Icc : ∀ f ∈ F_R, ∀ x : ℝ, f x ∈ Icc (0 : ℝ) 1 := by
    intro f hf x
    rcases Finset.mem_insert.mp hf with rfl | hu
    · set y : ℝ := ↑(cantorMiddleALR ⟨cantorMiddleRetraction x,
        isContinuousRetractionOnto_cantorMiddleRetraction.1 x⟩)
      have hz : y ∈ closure (Ioo (1 / 3 : ℝ) (2 / 3)) := Subtype.prop _
      rw [closure_Ioo (by norm_num : (1 / 3 : ℝ) ≠ 2 / 3), mem_Icc] at hz
      change y ∈ Icc (0 : ℝ) 1
      exact ⟨by linarith, by linarith⟩
    · exact hW_tent_mem_Icc f hu x
  let liftTent : C(ℝ, ℝ) → C(OnePoint ℝ, OnePoint ℝ) := fun f ↦
    onePointExtendOfConstOutsideCompact (f.comp unitIntervalTentClamp)
      (isCompact_Icc (a := (0 : ℝ)) (b := (2 : ℝ))) (f 0)
      fun x hx ↦ by simp [unitIntervalTentClamp_eq_zero_of_notMem_Icc hx]
  let F_hat : Finset C(OnePoint ℝ, OnePoint ℝ) := F_R.image liftTent
  have hF_hat_ne : F_hat.Nonempty := hF_R_ne.image liftTent
  have horb_coe : ∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ),
      (ifsPointOrbit hF_hat_ne (x : OnePoint ℝ) n : Set (OnePoint ℝ)) ⊆
        ((↑) : ℝ → OnePoint ℝ) '' (ifsPointOrbit hF_R_ne x n : Set ℝ) := by
    intro x hx n
    induction n with
    | zero =>
      intro p hp
      simp only [coe_ifsPointOrbit, ifsSetOp_iterate_zero, mem_singleton_iff] at hp ⊢
      exact ⟨x, rfl, hp.symm⟩
    | succ n ih =>
      intro p hp
      rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hp
      obtain ⟨fh, hfh, q, hq, rfl⟩ := hp
      rw [Finset.mem_image] at hfh
      obtain ⟨f, hf, rfl⟩ := hfh
      obtain ⟨w, hw, rfl⟩ := ih (by simpa [coe_ifsPointOrbit] using hq)
      have hw_Icc : w ∈ Icc (0 : ℝ) 1 := by
        rcases n with _ | n
        · simp only [coe_ifsPointOrbit, ifsSetOp_iterate_zero, mem_singleton_iff] at hw
          rwa [hw]
        · rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hw
          obtain ⟨f', hf', y, _, rfl⟩ := hw
          exact hF_R_Icc f' hf' y
      refine ⟨f w, ?_, ?_⟩
      · rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff]
        exact ⟨f, hf, w, by simpa [coe_ifsPointOrbit] using hw, rfl⟩
      · simp [liftTent, unitIntervalTentClamp_eq_self hw_Icc]
  have hbasin_hat : pointwiseBasin F_hat A_hat = univ := by
    ext p
    simp only [mem_univ, iff_true, mem_pointwiseBasin_iff_of_nonempty hF_hat_ne]
    rw [← tendsto_add_atTop_iff_nat 1]
    have hfin1 : (ifsPointOrbit hF_hat_ne p 1 : Set (OnePoint ℝ)).Finite :=
      finite_coe_ifsPointOrbit hF_hat_ne p 1
    have hstep1_sub : ∀ q ∈ (ifsPointOrbit hF_hat_ne p 1 : Set (OnePoint ℝ)),
        ∃ x ∈ Icc (0 : ℝ) 1, q = (x : OnePoint ℝ) := by
      intro q hq
      rw [coe_ifsPointOrbit, iterate_one, mem_ifsSetOp_iff] at hq
      obtain ⟨fh, hfh, p₀, hp₀, rfl⟩ := hq
      rw [mem_singleton_iff] at hp₀
      subst hp₀
      rw [Finset.mem_image] at hfh
      obtain ⟨f, hf, rfl⟩ := hfh
      induction p₀ using OnePoint.rec with
      | infty => exact ⟨f 0, hF_R_Icc f hf 0, rfl⟩
      | coe y => exact ⟨f (unitIntervalTentClamp y), hF_R_Icc f hf _, rfl⟩
    have h_ex : ∀ q : ↥(ifsPointOrbit hF_hat_ne p 1 : Set (OnePoint ℝ)),
        ∃ x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ (q : OnePoint ℝ) = (x : OnePoint ℝ) :=
      fun q ↦ hstep1_sub q.1 q.2
    choose x_of hx_Icc hx_eq using h_ex
    let t : Finset (OnePoint ℝ) := hfin1.toFinset
    have ht : t.Nonempty := hfin1.toFinset_nonempty.mpr (ifsPointOrbit hF_hat_ne p 1).nonempty
    have horb1 : ifsPointOrbit hF_hat_ne p 1 = t.sup' ht (fun q ↦ ({q} : NonemptyCompacts _)) := by
      apply NonemptyCompacts.ext; rw [coe_finset_sup']; ext q; simp [t, eq_comm]
    have hsplit : ∀ n : ℕ, ifsPointOrbit hF_hat_ne p (n + 1) =
        t.sup' ht (fun q ↦ ifsPointOrbit hF_hat_ne q n) := fun n ↦ by
      rw [ifsPointOrbit_def, Function.iterate_add_apply, ← ifsPointOrbit_def hF_hat_ne p 1,
        horb1, ifsOp_iterate_finset_sup']
      simp only [ifsPointOrbit_def]
    simp_rw [hsplit]
    let f_orb : OnePoint ℝ → ℕ → NonemptyCompacts (OnePoint ℝ) :=
      fun q n ↦ ifsPointOrbit hF_hat_ne q n
    have hsup_tend := tendsto_finset_sup' (F_seq := f_orb) (A := fun _ ↦ A_hat) ht fun q hq ↦ by
      · dsimp only [f_orb]
        have hq1 : q ∈ (ifsPointOrbit hF_hat_ne p 1 : Set (OnePoint ℝ)) := hfin1.mem_toFinset.mp hq
        let x0 := x_of ⟨q, hq1⟩
        have hq_eq : q = (x0 : OnePoint ℝ) := hx_eq ⟨q, hq1⟩
        have hx0_tend := tendsto_nonemptyCompacts_iff.mp
          ((mem_pointwiseBasin_iff_of_nonempty hF_R_ne).mp (hbasin_R ▸ mem_univ x0))
        rw [tendsto_nonemptyCompacts_iff]
        · refine ⟨fun V hV hAV ↦ ?_, fun U hU hAU ↦ ?_⟩
          · have hV_pre : IsOpen (((↑) : ℝ → OnePoint ℝ) ⁻¹' V) :=
              hV.preimage OnePoint.continuous_coe
            have hAV_pre : cantorSet ⊆ ((↑) : ℝ → OnePoint ℝ) ⁻¹' V :=
              fun a ha ↦ hAV ⟨a, ha, rfl⟩
            obtain ⟨N, hN⟩ := eventually_atTop.mp (hx0_tend.1 _ hV_pre hAV_pre)
            refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
            rw [hq_eq]
            exact (horb_coe x0 (hx_Icc ⟨q, hq1⟩) n).trans (image_subset_iff.mpr (hN n hn))
          · have hU_pre : IsOpen (((↑) : ℝ → OnePoint ℝ) ⁻¹' U) :=
              hU.preimage OnePoint.continuous_coe
            obtain ⟨_, ⟨a, haA, rfl⟩, haU⟩ := hAU
            obtain ⟨N, hN⟩ := eventually_atTop.mp (hx0_tend.2 _ hU_pre ⟨a, haA, haU⟩)
            refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
            obtain ⟨w, hw_orb, hwU⟩ := hN n hn
            have hlift_sub : ∀ (m : ℕ) (u : ℝ), u ∈ (ifsPointOrbit hF_R_ne x0 m : Set ℝ) →
                (u : OnePoint ℝ) ∈
                  (ifsPointOrbit hF_hat_ne (x0 : OnePoint ℝ) m : Set (OnePoint ℝ)) := by
              intro m
              induction m with
              | zero =>
                intro u hu
                simp only [coe_ifsPointOrbit, ifsSetOp_iterate_zero, mem_singleton_iff] at hu ⊢
                rw [hu]
              | succ m ihm =>
                intro u hu
                rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hu
                obtain ⟨f, hf, v, hv, rfl⟩ := hu
                rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff]
                have hv_Icc : v ∈ Icc (0 : ℝ) 1 := by
                  rcases m with _ | m
                  · simp only [ifsSetOp_iterate_zero, mem_singleton_iff] at hv
                    rw [hv]; exact hx_Icc ⟨q, hq1⟩
                  · rw [ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hv
                    obtain ⟨f', hf', y', _, rfl⟩ := hv
                    exact hF_R_Icc f' hf' y'
                have hv_orb : v ∈ (ifsPointOrbit hF_R_ne x0 m : Set ℝ) := by
                  rw [coe_ifsPointOrbit]; exact hv
                refine ⟨liftTent f, Finset.mem_image_of_mem liftTent hf,
                  (v : OnePoint ℝ), by rw [← coe_ifsPointOrbit]; exact ihm v hv_orb, ?_⟩
                simp [liftTent, unitIntervalTentClamp_eq_self hv_Icc]
            rw [hq_eq]
            exact ⟨(w : OnePoint ℝ), hlift_sub n w hw_orb, hwU⟩
    simpa only [Finset.sup'_const ht A_hat] using hsup_tend
  have hnonstrict_hat : ¬ IsStrictAttractor F_hat A_hat := by
    obtain ⟨a₀, u₀, hu₀⟩ := isALRMap_cantorMiddleALR.hasLocalRepellor
    have hfix₀ := fixedPoints_cantorMiddleALR
    have ha₀_fr : (a₀ : ℝ) ∈ frontier (Ioo (1 / 3 : ℝ) (2 / 3)) := by
      have : a₀ ∈ fixedPoints (⇑cantorMiddleALR) := hu₀.1
      rwa [hfix₀] at this
    have hu₀_not_fr : (u₀ 0 : ℝ) ∉ frontier (Ioo (1 / 3 : ℝ) (2 / 3)) := by
      intro hmem; exact hu₀.2.2.1 (hfix₀.symm ▸ hmem)
    have hu₀_I₀ : (u₀ 0 : ℝ) ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
      have hmem : (u₀ 0 : ℝ) ∈ closure (Ioo (1 / 3 : ℝ) (2 / 3)) \
          frontier (Ioo (1 / 3 : ℝ) (2 / 3)) := ⟨(u₀ 0).2, hu₀_not_fr⟩
      rw [frontier, Set.sdiff_sdiff_cancel_left (interior_subset.trans subset_closure),
        isOpen_Ioo.interior_eq] at hmem
      exact hmem
    have hcl_sub_Icc : closure (Ioo (1 / 3 : ℝ) (2 / 3)) ⊆ Icc (0 : ℝ) 1 := by
      rw [closure_Ioo (by norm_num : (1 / 3 : ℝ) ≠ 2 / 3)]
      exact Icc_subset_Icc (by norm_num) (by norm_num)
    have hφ_hat_step : ∀ z : ↥(closure (Ioo (1 / 3 : ℝ) (2 / 3))),
        liftTent φ_raw (z : OnePoint ℝ) = ((cantorMiddleALR z : ℝ) : OnePoint ℝ) := fun z ↦ by
      simp only [liftTent, onePointExtendOfConstOutsideCompact_coe, ContinuousMap.comp_apply,
        unitIntervalTentClamp_eq_self (hcl_sub_Icc z.2), φ_raw, retractedHoleMap_apply]
      have hr_eq : (⟨cantorMiddleRetraction (z : ℝ),
          isContinuousRetractionOnto_cantorMiddleRetraction.1 (z : ℝ)⟩ :
          ↥(closure (Ioo (1 / 3 : ℝ) (2 / 3)))) = z :=
        Subtype.ext (isContinuousRetractionOnto_cantorMiddleRetraction.2 (z : ℝ) z.2)
      rw [hr_eq]
    have hfix₀_mem : ∀ z : ↥(closure (Ioo (1 / 3 : ℝ) (2 / 3))),
        (z : ℝ) ∈ frontier (Ioo (1 / 3 : ℝ) (2 / 3)) → cantorMiddleALR z = z := fun z hz ↦ by
      have hmem : z ∈ fixedPoints (⇑cantorMiddleALR) := hfix₀.symm ▸ hz
      exact hmem.eq
    have hwit_hat : IsWitnessingSeq (⇑(liftTent φ_raw)) ((a₀ : ℝ) : OnePoint ℝ)
        (fun n ↦ ((u₀ n : ℝ) : OnePoint ℝ)) := by
      refine ⟨?_, (OnePoint.continuous_coe.tendsto (a₀ : ℝ)).comp
        ((continuous_subtype_val.tendsto a₀).comp hu₀.2.1), ?_, fun n ↦ ?_⟩
      · change liftTent φ_raw ((a₀ : ℝ) : OnePoint ℝ) = ((a₀ : ℝ) : OnePoint ℝ)
        rw [hφ_hat_step a₀, hfix₀_mem a₀ ha₀_fr]
      · intro hfix_u
        have h1 : liftTent φ_raw ((u₀ 0 : ℝ) : OnePoint ℝ) = ((u₀ 0 : ℝ) : OnePoint ℝ) :=
          hfix_u.eq
        rw [hφ_hat_step (u₀ 0)] at h1
        exact hu₀.2.2.1 (Subtype.ext (OnePoint.coe_injective h1))
      · dsimp only
        rw [hφ_hat_step (u₀ (n + 1)), hu₀.2.2.2 n]
    have ha₀_hat : ((a₀ : ℝ) : OnePoint ℝ) ∈ (A_hat : Set (OnePoint ℝ)) :=
      ⟨(a₀ : ℝ), frontier_Ioo_one_third_two_thirds_subset_cantorSet ha₀_fr, rfl⟩
    have hu₀_not_hat : ((u₀ 0 : ℝ) : OnePoint ℝ) ∉ (A_hat : Set (OnePoint ℝ)) := by
      rintro ⟨x, hxA, hx_eq⟩
      rw [OnePoint.coe_injective hx_eq] at hxA
      exact cantorSet_disjoint_Ioo.notMem_of_mem_left hu₀_I₀ hxA
    exact not_isStrictAttractor_of_isLocalRepellor
      (Finset.mem_image_of_mem liftTent (Finset.mem_insert_self _ _))
      ha₀_hat hwit_hat hu₀_not_hat
  exact ⟨F_hat, hbasin_hat, isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin_hat,
    hnonstrict_hat⟩

/-- **Theorem 5.1 exterior-basin counterexample**: for the standard Cantor IFS `cantorIFS` on
`ℝ` with `D = [0, 1]`, any continuous map `φ : C(ℝ, ℝ)` extending the quadratic middle-third
ALR-map `t ↦ 3 * (t - 1 / 3) ^ 2 + 1 / 3` on `[1 / 3, 2 / 3]` satisfies
`-1 / 10 ∈ pointwiseBasin cantorIFS cantorSetCompact` while
`-1 / 10 ∉ pointwiseBasin (insert φ cantorIFS) cantorSetCompact`. -/
theorem not_mem_pointwiseBasin_cantor_of_eq_quad_on_middle
    (φ : C(ℝ, ℝ))
    (hφ_mid : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), φ t = 3 * (t - 1 / 3) ^ 2 + 1 / 3) :
    let _ := Classical.decEq C(ℝ, ℝ)
    (-1 / 10 : ℝ) ∈ pointwiseBasin cantorIFS cantorSetCompact ∧
      (-1 / 10 : ℝ) ∉ pointwiseBasin (insert φ cantorIFS) cantorSetCompact := by
  classical
  intro _
  refine ⟨by rw [isStrictAttractor_cantorIFS.2.2.1]; exact mem_univ _, fun hmem ↦ ?_⟩
  let F : Finset C(ℝ, ℝ) := insert φ cantorIFS
  have hF : F.Nonempty := Finset.insert_nonempty _ _
  let U : Set ℝ := Iio (5 / 12 : ℝ) ∪ Ioi (7 / 12 : ℝ)
  have hAU : cantorSet ⊆ U := by
    intro a ha
    have ha01 := cantorSet_subset_Icc ha; rw [mem_Icc] at ha01
    have hnot := cantorSet_disjoint_Ioo.notMem_of_mem_right ha
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hle | hge
    · left; change a < 5 / 12; linarith
    · right; change 7 / 12 < a; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_nonemptyCompacts_iff.mp
      ((mem_pointwiseBasin_iff_of_nonempty hF).mp hmem)).1 U (isOpen_Iio.union isOpen_Ioi) hAU)
  have hleft_iter : ∀ (k : ℕ) (x : ℝ), (⇑cantorLeftMap)^[k] x = x / (3 : ℝ) ^ k := by
    intro k; induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [iterate_succ_apply', ih, cantorLeftMap_apply, pow_succ, div_div]
  let z₀ : ℝ := cantorRightMap ((⇑cantorLeftMap)^[N] (-1 / 10))
  have hz₀_val : z₀ = 2 / 3 - 1 / (30 * (3 : ℝ) ^ N) := by
    dsimp only [z₀]; rw [hleft_iter, cantorRightMap_apply]; ring
  have hpow_ge : (1 : ℝ) ≤ (3 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hz₀_gt : 7 / 12 < z₀ := by
    have hpos : (0 : ℝ) < 30 * (3 : ℝ) ^ N := by positivity
    have hle : 1 / (30 * (3 : ℝ) ^ N) ≤ 1 / 30 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hz₀_lt : z₀ < 2 / 3 := by
    have hpos : (0 : ℝ) < 1 / (30 * (3 : ℝ) ^ N) := by positivity
    linarith
  let g : ℝ → ℝ := fun t ↦ 3 * (t - 1 / 3) ^ 2 + 1 / 3
  have hg_mem : ∀ {t : ℝ}, t ∈ Icc (1 / 3 : ℝ) (2 / 3) → g t ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
    intro t ht; rw [mem_Icc] at ht ⊢; dsimp only [g]; exact ⟨by nlinarith, by nlinarith⟩
  have hg_iter_mem : ∀ m : ℕ, g^[m] z₀ ∈ Icc (1 / 3 : ℝ) (2 / 3) := fun m ↦ by
    induction m with
    | zero => simp only [iterate_zero, id_eq, mem_Icc]; exact ⟨by linarith, hz₀_lt.le⟩
    | succ m ih => rw [iterate_succ_apply']; exact hg_mem ih
  have hφ_iter : ∀ m : ℕ, (⇑φ)^[m] z₀ = g^[m] z₀ := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply', ih, iterate_succ_apply', hφ_mid _ (hg_iter_mem m)]
  have hg_pow : ∀ m : ℕ, g^[m] z₀ - 1 / 3 = (3 * (z₀ - 1 / 3)) ^ (2 ^ m) / 3 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iterate_succ_apply']; dsimp only [g]
      have hpow2 : (3 * (z₀ - 1 / 3)) ^ (2 ^ (m + 1)) = ((3 * (z₀ - 1 / 3)) ^ (2 ^ m)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [ih, hpow2]; ring
  have h_ex_le : ∃ m : ℕ, g^[m] z₀ ≤ 7 / 12 := by
    have htend : Tendsto (fun m : ℕ ↦ (3 * (z₀ - 1 / 3)) ^ (2 ^ m)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    have hm1 := hm m le_rfl; have heq := hg_pow m; exact ⟨m, by linarith⟩
  let m₀ := Nat.find h_ex_le
  have hm₀_le : g^[m₀] z₀ ≤ 7 / 12 := Nat.find_spec h_ex_le
  have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by
    have hle0 : g^[0] z₀ ≤ 7 / 12 := h0 ▸ hm₀_le; simp at hle0; linarith
  obtain ⟨m', hm₀_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
  rw [hm₀_eq] at hm₀_le
  have hm'_gt : 7 / 12 < g^[m'] z₀ := not_le.mp (Nat.find_min h_ex_le (by omega))
  have hm'_le : g^[m'] z₀ ≤ 2 / 3 := (hg_iter_mem m').2
  have hm₀_gt : 5 / 12 < g^[m' + 1] z₀ := by rw [iterate_succ_apply']; dsimp only [g]; nlinarith
  have horb_mem : ∀ (j : ℕ) (f : C(ℝ, ℝ)) (hf : f ∈ F) (n : ℕ) (y : ℝ),
      y ∈ (ifsPointOrbit hF (-1 / 10) n : Set ℝ) →
      (⇑f)^[j] y ∈ (ifsPointOrbit hF (-1 / 10) (j + n) : Set ℝ) := by
    intro j f hf; induction j with
    | zero => intro n y hy; simpa using hy
    | succ j ih =>
      intro n y hy
      rw [Nat.succ_add, iterate_succ_apply', coe_ifsPointOrbit, ifsSetOp_iterate_succ,
        mem_ifsSetOp_iff]
      exact ⟨f, hf, (⇑f)^[j] y, by rw [← coe_ifsPointOrbit]; exact ih n y hy, rfl⟩
  have hz₀_orb : z₀ ∈ (ifsPointOrbit hF (-1 / 10) (1 + N) : Set ℝ) := by
    have h1 := horb_mem N cantorLeftMap
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) 0 (-1 / 10) (by simp)
    rw [add_zero] at h1
    simpa [z₀] using horb_mem 1 cantorRightMap
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      N ((⇑cantorLeftMap)^[N] (-1 / 10)) h1
  have h_in_U := hN (m' + 1 + (1 + N)) (by omega)
    (horb_mem (m' + 1) φ (Finset.mem_insert_self _ _) (1 + N) z₀ hz₀_orb)
  rw [hφ_iter] at h_in_U
  rcases h_in_U with hlt | hgt
  · change g^[m' + 1] z₀ < 5 / 12 at hlt; linarith
  · change 7 / 12 < g^[m' + 1] z₀ at hgt; linarith

end CantorSet

end Papers.arxiv_2206_03244
