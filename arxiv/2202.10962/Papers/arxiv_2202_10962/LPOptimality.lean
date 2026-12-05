module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Turner, Thorsten Koch, Felipe Serrano,
   Michael Winkler, "Adaptive Cut Selection in Mixed-Integer Linear Programming",
   arXiv:2202.10962v3, https://arxiv.org/abs/2202.10962. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10962.Polytope

import PaperLib.Optimization.IntegerProgramming.SimplexTruncation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LP Optimality Across Cutting-Plane Stages and Persistent Fractional Certificate

Proofs of Lemmas A.12–A.15 (`\label{lem:lp_opt}` through `\label{lem:objparal_lp_optimal}`) of
Mark Turner, Thorsten Koch, Felipe Serrano, and Michael Winkler, *Adaptive Cut Selection in
Mixed-Integer Linear Programming* (`main.tex`, `arXiv:2202.10962v3`),
establishing LP-optimal solutions before and after adding `goodCut`, `intSupCut`, and `objParalCut`
across both `[0, maxA d]` and `[0, 6]`, together with the persistent fractional witness
`persistentFracPoint = (1 / 4, 2, 1 / 4)` certifying that no family of non-`goodCut` candidate cuts
ever makes an integer-feasible point LP optimal.

## Main declarations

- **LP optimality across cutting-plane stages**: `isLPOptimal_vFrac_of_le_six`, `isLPOptimal_vFrac`,
  `isLPOptimal_v110_addCut_goodCut_of_le_six`, `isLPOptimal_v110_addCut_goodCut`,
  `exists_isLPOptimal_addCut_intSupCut_of_le_six`, `exists_isLPOptimal_addCut_intSupCut`,
  `isLPOptimal_addCut_intSupCut_mem_newFacet`,
  `not_isLPOptimal_addCut_intSupCut_of_mem_intFeasibleSet`,
  `exists_isLPOptimal_addCut_objParalCut_of_le_six`, `exists_isLPOptimal_addCut_objParalCut`,
  `isLPOptimal_addCut_objParalCut_mem_newFacet`,
  `not_isLPOptimal_addCut_objParalCut_of_mem_intFeasibleSet`.
- **Persistent fractional witness**: `persistentFracPoint`,
  `persistentFracPoint_mem_lpFeasibleSet`, `persistentFracPoint_mem_intSupCut_halfspace`,
  `persistentFracPoint_mem_objParalCut_halfspace`,
  `persistentFracPoint_mem_deepObjParalCut_halfspace`,
  `mipObj_persistentFracPoint_lt_intFeasible`.

## Source correspondence

- `main.tex` (`arXiv:2202.10962v3`):
  - `\label{lem:lp_opt}` (`lines 419–428`): `isLPOptimal_vFrac`, `isLPOptimal_vFrac_of_le_six`.
  - `\label{lem:int_opt}` (`lines 430–439`): `isLPOptimal_v110_addCut_goodCut`,
    `isLPOptimal_v110_addCut_goodCut_of_le_six`.
  - `\label{lem:intsup_lp_optimal}` (`lines 441–451`): `exists_isLPOptimal_addCut_intSupCut`,
    `exists_isLPOptimal_addCut_intSupCut_of_le_six`, `isLPOptimal_addCut_intSupCut_mem_newFacet`,
    `not_isLPOptimal_addCut_intSupCut_of_mem_intFeasibleSet`.
  - `\label{lem:objparal_lp_optimal}` (`lines 453–459`): `exists_isLPOptimal_addCut_objParalCut`,
    `exists_isLPOptimal_addCut_objParalCut_of_le_six`,
    `isLPOptimal_addCut_objParalCut_mem_newFacet`,
    `not_isLPOptimal_addCut_objParalCut_of_mem_intFeasibleSet`.
-/

public section

namespace Papers.arxiv_2202_10962

open Optimization

section LPOptimality

private noncomputable def dotLinear (c : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ c ⬝ᵥ x, map_add' := dotProduct_add c,
    map_smul' := fun r x ↦ by simp [dotProduct_smul] }
private lemma dot_fin3 (c x : Fin 3 → ℝ) : c ⬝ᵥ x = c 0 * x 0 + c 1 * x 1 + c 2 * x 2 := by
  simp [dotProduct, Fin.sum_univ_three]
private noncomputable def intVerticesFinset : Finset (Fin 3 → ℝ) := by
  classical exact {v000, v100, v110}

private lemma mem_convexHull_subset_of_linear_ge {S F : Finset (Fin 3 → ℝ)}
    {g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {r : ℝ} {x : Fin 3 → ℝ}
    (hF : F ⊆ S) (hle : ∀ u ∈ S, g u ≤ r) (hlt : ∀ u ∈ S, u ∉ F → g u < r)
    (hx : x ∈ convexHull ℝ (S : Set (Fin 3 → ℝ))) (hge : r ≤ g x) :
    x ∈ convexHull ℝ (F : Set (Fin 3 → ℝ)) := by
  classical
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hx
  have hgx_eq : g (∑ u ∈ S, w u • u) = ∑ u ∈ S, w u * g u := by simp [map_sum, smul_eq_mul]
  have hnn : ∀ u ∈ S, 0 ≤ w u * (r - g u) := fun u hu ↦
    mul_nonneg (hw0 u hu) (sub_nonneg.mpr (hle u hu))
  have hsum_le : ∑ u ∈ S, w u * (r - g u) ≤ 0 := by
    have h2 : ∑ u ∈ S, w u * (r - g u) = (∑ u ∈ S, w u) * r - ∑ u ∈ S, w u * g u := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hw1, one_mul] at h2; linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hsum_le (Finset.sum_nonneg hnn))
  have hw_zero : ∀ u ∈ S, u ∉ F → w u = 0 := fun u hu huF ↦ by
    have hpos : 0 < r - g u := sub_pos.mpr (hlt u hu huF)
    rcases mul_eq_zero.mp (hterm u hu) with hwu | hdiff
    · exact hwu
    · linarith
  exact Finset.mem_convexHull'.mpr ⟨w, fun u hu ↦ hw0 u (hF hu),
    by rw [Finset.sum_subset hF hw_zero, hw1],
    Finset.sum_subset hF fun u hu huF ↦ by rw [hw_zero u hu huF, zero_smul]⟩

private lemma maxA_lt_six_aux {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) : maxA d < 6 := by
  have hs2_lo : (141 : ℝ) / 100 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs101_lo : (1004 : ℝ) / 100 < Real.sqrt 101 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs101_hi : Real.sqrt 101 < 1005 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs201_lo : (1417 : ℝ) / 100 < Real.sqrt 201 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs201_hi : Real.sqrt 201 < 1418 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden : 0 < 6767 * Real.sqrt 2 - 202 * Real.sqrt 201 := by linarith
  have hslope : 0 < 2020 * Real.sqrt 201 - 2680 * Real.sqrt 101 := by linarith
  rw [maxA_def, div_lt_iff₀ hden]; nlinarith [hd.1, hd.2]

private lemma unique_lpOptimal_of_quad {m : Type*} {P : MixedIntegerLP m (Fin 3)}
    {v u₁ u₂ u₃ : Fin 3 → ℝ}
    (hfe : P.lpFeasibleSet = convexHull ℝ ({v, u₁, u₂, u₃} : Set (Fin 3 → ℝ)))
    (h1 : P.obj ⬝ᵥ v < P.obj ⬝ᵥ u₁) (h2 : P.obj ⬝ᵥ v < P.obj ⬝ᵥ u₂)
    (h3 : P.obj ⬝ᵥ v < P.obj ⬝ᵥ u₃) :
    P.IsLPOptimal v ∧ ∀ y ∈ P.lpFeasibleSet, y ≠ v → P.obj ⬝ᵥ v < P.obj ⬝ᵥ y := by
  classical
  let S : Finset (Fin 3 → ℝ) := {v, u₁, u₂, u₃}
  have hS : P.lpFeasibleSet = convexHull ℝ (S : Set (Fin 3 → ℝ)) := by simpa [S] using hfe
  have huniq : ∀ y ∈ convexHull ℝ (S : Set (Fin 3 → ℝ)),
      dotLinear P.obj v ≤ dotLinear P.obj y ∧ (dotLinear P.obj y = dotLinear P.obj v ↔ y = v) := by
    refine convexHull_finset_unique_min (by simp [S]) fun u hu hne ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> [exact absurd rfl hne; exact h1; exact h2; exact h3]
  refine ⟨MixedIntegerLP.isLPOptimal_iff.mpr
      ⟨hS ▸ subset_convexHull ℝ _ (by simp [S]), fun y hy ↦ (huniq y (hS ▸ hy)).1⟩,
    fun y hy hne ↦ lt_of_le_of_ne (huniq y (hS ▸ hy)).1
      fun heq ↦ hne ((huniq y (hS ▸ hy)).2.mp heq.symm)⟩

/-- For `a ∈ [0, 6]` and `d ∈ [0, 1]`, `vFrac` is uniquely LP optimal for `mipInstance a d`. -/
theorem isLPOptimal_vFrac_of_le_six {a d : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 6)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    (mipInstance a d).IsLPOptimal vFrac ∧
      ∀ y ∈ (mipInstance a d).lpFeasibleSet, y ≠ vFrac →
        mipObj a d ⬝ᵥ vFrac < mipObj a d ⬝ᵥ y := by
  simpa using unique_lpOptimal_of_quad (P := mipInstance a d) (v := vFrac) (u₁ := v000) (u₂ := v100)
    (u₃ := v110)
    (by rw [mipInstance_lpFeasibleSet_eq_convexHull]; congr 1; ext y; simp; tauto)
    (by rw [mipInstance_obj, dot_fin3, dot_fin3]; simp; linarith [ha.1, hd.1])
    (by rw [mipInstance_obj, dot_fin3, dot_fin3]; simp; linarith [ha.1, hd.1])
    (by rw [mipInstance_obj, dot_fin3, dot_fin3]; simp; linarith [ha.1, hd.1])

/-- For `a ∈ [0, maxA d]` and `d ∈ [0, 1]`, `vFrac` is uniquely LP optimal for `mipInstance a d`. -/
theorem isLPOptimal_vFrac {a d : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (maxA d))
    (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    (mipInstance a d).IsLPOptimal vFrac ∧
      ∀ y ∈ (mipInstance a d).lpFeasibleSet, y ≠ vFrac →
        mipObj a d ⬝ᵥ vFrac < mipObj a d ⬝ᵥ y :=
  isLPOptimal_vFrac_of_le_six ⟨ha.1, ha.2.trans (maxA_lt_six_aux hd).le⟩ hd

/-- For `a ∈ [0, 6]` and `d ∈ [0, 1]`, `v110` is uniquely LP optimal and integer optimal for
`(mipInstance a d).addCut goodCut`. -/
theorem isLPOptimal_v110_addCut_goodCut_of_le_six {a d : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 6)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    ((mipInstance a d).addCut goodCut).IsLPOptimal v110 ∧
      ((mipInstance a d).addCut goodCut).IsIntOptimal v110 ∧
      ∀ y ∈ ((mipInstance a d).addCut goodCut).lpFeasibleSet, y ≠ v110 →
        mipObj a d ⬝ᵥ v110 < mipObj a d ⬝ᵥ y := by
  have ⟨hlp, huniq⟩ := unique_lpOptimal_of_quad (P := (mipInstance a d).addCut goodCut)
    (v := v110) (u₁ := v000) (u₂ := v100) (u₃ := gcFracVertex)
    (by rw [addCut_goodCut_lpFeasibleSet]; congr 1; ext y; simp; tauto)
    (by rw [MixedIntegerLP.addCut_obj, mipInstance_obj, dot_fin3, dot_fin3]; simp; linarith [hd.1])
    (by rw [MixedIntegerLP.addCut_obj, mipInstance_obj, dot_fin3, dot_fin3]; simp; linarith [hd.1])
    (by rw [MixedIntegerLP.addCut_obj, mipInstance_obj, dot_fin3, dot_fin3]; simp
        linarith [ha.2, hd.1])
  have hint : v110 ∈ mixedIntPoints ((mipInstance a d).addCut goodCut).intVars := by
    rw [MixedIntegerLP.addCut_intVars, mipInstance_intVars, mem_mixedIntPoints_iff]
    intro i hi; rw [mem_mipIntVars_iff] at hi
    rcases hi with rfl | rfl <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  exact ⟨hlp, MixedIntegerLP.isIntOptimal_of_isLPOptimal_of_mem hlp hint, by simpa using huniq⟩

/-- For `a ∈ [0, maxA d]` and `d ∈ [0, 1]`, `v110` is uniquely LP optimal and integer optimal for
`(mipInstance a d).addCut goodCut`. -/
theorem isLPOptimal_v110_addCut_goodCut {a d : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (maxA d))
    (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    ((mipInstance a d).addCut goodCut).IsLPOptimal v110 ∧
      ((mipInstance a d).addCut goodCut).IsIntOptimal v110 ∧
      ∀ y ∈ ((mipInstance a d).addCut goodCut).lpFeasibleSet, y ≠ v110 →
        mipObj a d ⬝ᵥ v110 < mipObj a d ⬝ᵥ y :=
  isLPOptimal_v110_addCut_goodCut_of_le_six ⟨ha.1, ha.2.trans (maxA_lt_six_aux hd).le⟩ hd

private lemma addCut_triple_lpOptimal_props {a d : ℝ} (hd : 0 ≤ d) (cut : LinearCut (Fin 3))
    {u₁ u₂ u₃ : Fin 3 → ℝ}
    (hfe : ((mipInstance a d).addCut cut).lpFeasibleSet =
      convexHull ℝ (intVertices ∪ {u₁, u₂, u₃}))
    (hvalid : cut.ValidFor (mipInstance a d).intFeasibleSet)
    (h0 : mipObj a d ⬝ᵥ u₂ < mipObj a d ⬝ᵥ v000)
    (h1 : mipObj a d ⬝ᵥ u₂ < mipObj a d ⬝ᵥ v100)
    (h2 : mipObj a d ⬝ᵥ u₂ < mipObj a d ⬝ᵥ v110) :
    (∃ x ∈ ({u₁, u₂, u₃} : Set (Fin 3 → ℝ)), ((mipInstance a d).addCut cut).IsLPOptimal x) ∧
      (∀ x, ((mipInstance a d).addCut cut).IsLPOptimal x →
        x ∈ convexHull ℝ ({u₁, u₂, u₃} : Set (Fin 3 → ℝ))) ∧
      ∀ y ∈ ((mipInstance a d).addCut cut).intFeasibleSet,
        ¬ ((mipInstance a d).addCut cut).IsLPOptimal y := by
  classical
  let B : Finset (Fin 3 → ℝ) := {u₁, u₂, u₃}
  have hB : (B : Set (Fin 3 → ℝ)) = {u₁, u₂, u₃} := by simp [B]
  have hfe' : ((mipInstance a d).addCut cut).lpFeasibleSet =
      convexHull ℝ ((intVerticesFinset ∪ B : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
    rw [hfe]; congr 1; ext y; simp [intVerticesFinset, B]; tauto
  obtain ⟨b, hbB, hbmin⟩ := Finset.exists_min_image B (dotLinear (mipObj a d)) ⟨u₂, by simp [B]⟩
  have hblt : ∀ v ∈ intVerticesFinset, mipObj a d ⬝ᵥ b < mipObj a d ⬝ᵥ v := fun v hv ↦ by
    refine lt_of_le_of_lt (hbmin u₂ (by simp [B])) ?_
    simp only [intVerticesFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hbmin_all : ∀ u ∈ intVerticesFinset ∪ B,
      dotLinear (mipObj a d) b ≤ dotLinear (mipObj a d) u := fun u hu ↦ by
    rcases Finset.mem_union.mp hu with huA | huB
    · exact (hblt u huA).le
    · exact hbmin u huB
  refine ⟨⟨b, by simpa [B] using hbB, MixedIntegerLP.isLPOptimal_iff.mpr
      ⟨hfe' ▸ subset_convexHull ℝ _ (Finset.mem_union_right intVerticesFinset hbB), fun y hy ↦ by
        simpa [dotLinear] using convexHull_finset_min (f := dotLinear (mipObj a d))
          (Finset.mem_union_right intVerticesFinset hbB) hbmin_all y (hfe' ▸ hy)⟩⟩,
    fun x hx ↦ ?_,
    fun y hy hopt ↦ ?_⟩
  · rw [MixedIntegerLP.isLPOptimal_iff] at hx
    have hxb : mipObj a d ⬝ᵥ x ≤ mipObj a d ⬝ᵥ b := by
      simpa using hx.2 b (hfe' ▸ subset_convexHull ℝ _ (Finset.mem_union_right _ hbB))
    exact hB ▸ mem_convexHull_subset_of_linear_ge (g := -(dotLinear (mipObj a d)))
      (r := -(mipObj a d ⬝ᵥ b)) Finset.subset_union_right (fun u hu ↦ neg_le_neg (hbmin_all u hu))
      (fun u hu huB ↦ by rcases Finset.mem_union.mp hu with huA | huB'
                         · exact neg_lt_neg (hblt u huA)
                         · exact absurd huB' huB)
      (hfe' ▸ hx.1)
      (show -(mipObj a d ⬝ᵥ b) ≤ -(dotLinear (mipObj a d) x) from neg_le_neg hxb)
  · rw [MixedIntegerLP.addCut_intFeasibleSet_of_validFor hvalid] at hy
    rw [MixedIntegerLP.isLPOptimal_iff] at hopt
    have h110 := MixedIntegerLP.isIntOptimal_iff.mp (isIntOptimal_v110 (a := a) hd).1
    have hle_v110 : mipObj a d ⬝ᵥ v110 ≤ mipObj a d ⬝ᵥ y := by simpa using h110.2 y hy
    have hle_u2 : mipObj a d ⬝ᵥ y ≤ mipObj a d ⬝ᵥ u₂ := by
      simpa using hopt.2 u₂ (hfe ▸ subset_convexHull ℝ _ (by simp))
    linarith

private lemma intSupCut_lpOptimal_props {a d ε : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    (∃ x ∈ ({iscVertex1 ε, iscVertex2 ε, iscVertex3 ε} : Set (Fin 3 → ℝ)),
        ((mipInstance a d).addCut (intSupCut ε)).IsLPOptimal x) ∧
      (∀ x, ((mipInstance a d).addCut (intSupCut ε)).IsLPOptimal x →
        x ∈ convexHull ℝ ({iscVertex1 ε, iscVertex2 ε, iscVertex3 ε} : Set (Fin 3 → ℝ))) ∧
      ∀ y ∈ ((mipInstance a d).addCut (intSupCut ε)).intFeasibleSet,
        ¬ ((mipInstance a d).addCut (intSupCut ε)).IsLPOptimal y :=
  addCut_triple_lpOptimal_props hd (intSupCut ε)
    (by rw [addCut_intSupCut_lpFeasibleSet a d hε₀ hε₁, intSupCutVertices_def])
    (intSupCut_validFor_intFeasibleSet a d (by linarith))
    (by rw [dot_fin3, dot_fin3]; simp; nlinarith) (by rw [dot_fin3, dot_fin3]; simp; nlinarith)
    (by rw [dot_fin3, dot_fin3]; simp; nlinarith)

private lemma objParalCut_lpOptimal_props {a d ε : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    (∃ x ∈ ({opcVertex1 ε, opcVertex2 ε, opcVertex3 ε} : Set (Fin 3 → ℝ)),
        ((mipInstance a d).addCut (objParalCut ε)).IsLPOptimal x) ∧
      (∀ x, ((mipInstance a d).addCut (objParalCut ε)).IsLPOptimal x →
        x ∈ convexHull ℝ ({opcVertex1 ε, opcVertex2 ε, opcVertex3 ε} : Set (Fin 3 → ℝ))) ∧
      ∀ y ∈ ((mipInstance a d).addCut (objParalCut ε)).intFeasibleSet,
        ¬ ((mipInstance a d).addCut (objParalCut ε)).IsLPOptimal y :=
  addCut_triple_lpOptimal_props hd (objParalCut ε)
    (by rw [addCut_objParalCut_lpFeasibleSet a d hε₀ hε₁, objParalCutVertices_def])
    (objParalCut_validFor_intFeasibleSet a d (by linarith))
    (by rw [dot_fin3, dot_fin3]; simp; nlinarith) (by rw [dot_fin3, dot_fin3]; simp; nlinarith)
    (by rw [dot_fin3, dot_fin3]; simp; nlinarith)

/-- For `a ∈ [0, 6]`, `d ∈ [0, 1]`, `0 < ε < 1 / 10`, some vertex in
`intSupCutVertices ε \ intVertices` is LP optimal after adding `intSupCut ε`. -/
theorem exists_isLPOptimal_addCut_intSupCut_of_le_six {a d ε : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 6)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    ∃ x ∈ intSupCutVertices ε \ intVertices,
      ((mipInstance a d).addCut (intSupCut ε)).IsLPOptimal x := by
  rw [intSupCutVertices_diff_intVertices hε₁]
  exact (intSupCut_lpOptimal_props ha.1 hd.1 hε₀ hε₁).1
/-- For `a ∈ [0, maxA d]`, `d ∈ [0, 1]`, `0 < ε < 1 / 10`, some vertex in
`intSupCutVertices ε \ intVertices` is LP optimal after adding `intSupCut ε`. -/
theorem exists_isLPOptimal_addCut_intSupCut {a d ε : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (maxA d))
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    ∃ x ∈ intSupCutVertices ε \ intVertices,
      ((mipInstance a d).addCut (intSupCut ε)).IsLPOptimal x :=
  exists_isLPOptimal_addCut_intSupCut_of_le_six ⟨ha.1, ha.2.trans (maxA_lt_six_aux hd).le⟩
    hd hε₀ hε₁
/-- Every LP-optimal solution after adding `intSupCut ε` lies in its new facet. -/
theorem isLPOptimal_addCut_intSupCut_mem_newFacet {a d ε : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) {x : Fin 3 → ℝ}
    (hx : ((mipInstance a d).addCut (intSupCut ε)).IsLPOptimal x) :
    x ∈ convexHull ℝ ({iscVertex1 ε, iscVertex2 ε, iscVertex3 ε} : Set (Fin 3 → ℝ)) :=
  (intSupCut_lpOptimal_props ha hd hε₀ hε₁).2.1 x hx
/-- No mixed-integer feasible point is LP optimal after adding `intSupCut ε`. -/
theorem not_isLPOptimal_addCut_intSupCut_of_mem_intFeasibleSet {a d ε : ℝ} (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) {y : Fin 3 → ℝ}
    (hy : y ∈ ((mipInstance a d).addCut (intSupCut ε)).intFeasibleSet) :
    ¬ ((mipInstance a d).addCut (intSupCut ε)).IsLPOptimal y :=
  (intSupCut_lpOptimal_props ha hd hε₀ hε₁).2.2 y hy
/-- For `a ∈ [0, 6]`, `d ∈ [0, 1]`, `0 < ε < 1 / 10`, some vertex in
`objParalCutVertices ε \ intVertices` is LP optimal after adding `objParalCut ε`. -/
theorem exists_isLPOptimal_addCut_objParalCut_of_le_six {a d ε : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 6)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    ∃ x ∈ objParalCutVertices ε \ intVertices,
      ((mipInstance a d).addCut (objParalCut ε)).IsLPOptimal x := by
  rw [objParalCutVertices_diff_intVertices hε₁]
  exact (objParalCut_lpOptimal_props ha.1 hd.1 hε₀ hε₁).1
/-- For `a ∈ [0, maxA d]`, `d ∈ [0, 1]`, `0 < ε < 1 / 10`, some vertex in
`objParalCutVertices ε \ intVertices` is LP optimal after adding `objParalCut ε`. -/
theorem exists_isLPOptimal_addCut_objParalCut {a d ε : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (maxA d))
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    ∃ x ∈ objParalCutVertices ε \ intVertices,
      ((mipInstance a d).addCut (objParalCut ε)).IsLPOptimal x :=
  exists_isLPOptimal_addCut_objParalCut_of_le_six ⟨ha.1, ha.2.trans (maxA_lt_six_aux hd).le⟩
    hd hε₀ hε₁
/-- Every LP-optimal solution after adding `objParalCut ε` lies in its new facet. -/
theorem isLPOptimal_addCut_objParalCut_mem_newFacet {a d ε : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) {x : Fin 3 → ℝ}
    (hx : ((mipInstance a d).addCut (objParalCut ε)).IsLPOptimal x) :
    x ∈ convexHull ℝ ({opcVertex1 ε, opcVertex2 ε, opcVertex3 ε} : Set (Fin 3 → ℝ)) :=
  (objParalCut_lpOptimal_props ha hd hε₀ hε₁).2.1 x hx
/-- No mixed-integer feasible point is LP optimal after adding `objParalCut ε`. -/
theorem not_isLPOptimal_addCut_objParalCut_of_mem_intFeasibleSet {a d ε : ℝ} (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) {y : Fin 3 → ℝ}
    (hy : y ∈ ((mipInstance a d).addCut (objParalCut ε)).intFeasibleSet) :
    ¬ ((mipInstance a d).addCut (objParalCut ε)).IsLPOptimal y :=
  (objParalCut_lpOptimal_props ha hd hε₀ hε₁).2.2 y hy

end LPOptimality

/-! ### Persistent fractional point surviving all non-`goodCut` candidate cuts -/

section PersistentFractional

private lemma dot_fin3' (c x : Fin 3 → ℝ) : c ⬝ᵥ x = c 0 * x 0 + c 1 * x 1 + c 2 * x 2 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- The midpoint `(1 / 4, 2, 1 / 4)` of `v110` and `vFrac`, which remains feasible after
intersecting `(mipInstance a d).lpFeasibleSet` with all `intSupCut`, `objParalCut`, and
`deepObjParalCut` half-spaces for `ε < 1 / 10` while strictly outperforming every integer-feasible
solution. -/
noncomputable def persistentFracPoint : Fin 3 → ℝ := ![1 / 4, 2, 1 / 4]
lemma persistentFracPoint_def : persistentFracPoint = ![1 / 4, 2, 1 / 4] := by rfl
@[simp, grind =] lemma persistentFracPoint_zero : persistentFracPoint 0 = 1 / 4 := by rfl
@[simp, grind =] lemma persistentFracPoint_one : persistentFracPoint 1 = 2 := by rfl
@[simp, grind =] lemma persistentFracPoint_two : persistentFracPoint 2 = 1 / 4 := by rfl

/-- `persistentFracPoint` belongs to `(mipInstance a d).lpFeasibleSet` for all `a, d : ℝ`. -/
theorem persistentFracPoint_mem_lpFeasibleSet (a d : ℝ) :
    persistentFracPoint ∈ (mipInstance a d).lpFeasibleSet := by
  rw [mem_mipInstance_lpFeasibleSet_iff]; simp; norm_num

/-- `persistentFracPoint` satisfies `intSupCut ε` whenever `ε ≤ 1`. -/
theorem persistentFracPoint_mem_intSupCut_halfspace {ε : ℝ} (hε : ε ≤ 1) :
    persistentFracPoint ∈ (intSupCut ε).halfspace := by
  rw [LinearCut.mem_halfspace_iff, dot_fin3']; simp; linarith

/-- `persistentFracPoint` satisfies `objParalCut ε` whenever `ε ≤ 43 / 4`. -/
theorem persistentFracPoint_mem_objParalCut_halfspace {ε : ℝ} (hε : ε ≤ 43 / 4) :
    persistentFracPoint ∈ (objParalCut ε).halfspace := by
  rw [LinearCut.mem_halfspace_iff, dot_fin3']; simp; linarith

/-- `persistentFracPoint` satisfies `deepObjParalCut ε` whenever `ε < 1 / 10`. -/
theorem persistentFracPoint_mem_deepObjParalCut_halfspace {ε : ℝ} (hε : ε < 1 / 10) :
    persistentFracPoint ∈ (deepObjParalCut ε).halfspace := by
  rw [deepObjParalCut_def]; exact persistentFracPoint_mem_objParalCut_halfspace (by linarith)

/-- For `0 ≤ a` and `0 ≤ d`, `persistentFracPoint` strictly beats every mixed-integer feasible
solution of `mipInstance a d` in objective value. -/
theorem mipObj_persistentFracPoint_lt_intFeasible {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    {y : Fin 3 → ℝ} (hy : y ∈ (mipInstance a d).intFeasibleSet) :
    mipObj a d ⬝ᵥ persistentFracPoint < mipObj a d ⬝ᵥ y := by
  have h110 := MixedIntegerLP.isIntOptimal_iff.mp (isIntOptimal_v110 (a := a) hd).1
  have hle : mipObj a d ⬝ᵥ v110 ≤ mipObj a d ⬝ᵥ y := by simpa using h110.2 y hy
  have hlt : mipObj a d ⬝ᵥ persistentFracPoint < mipObj a d ⬝ᵥ v110 := by
    rw [dot_fin3', dot_fin3']; simp; linarith
  exact lt_of_lt_of_le hlt hle

end PersistentFractional

end Papers.arxiv_2202_10962
