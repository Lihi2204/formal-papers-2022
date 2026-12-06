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

public import Papers.arxiv_2202_10962.Defs

import PaperLib.Optimization.IntegerProgramming.SimplexTruncation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LP Relaxation Polytope, Truncated Vertex Sets, and Dominated Facets

Polyhedral geometry of the LP relaxation 3-simplex, integer feasible set, candidate cuts,
truncated vertex sets, and dominated facets for Section 3 and Appendix A of Mark Turner,
Thorsten Koch, Felipe Serrano, and Michael Winkler, *Adaptive Cut Selection in Mixed-Integer Linear
Programming* (`main.tex`, `arXiv:2202.10962v3`).

## Main declarations

- **LP relaxation & extreme points**: `mipInstance_lpFeasibleSet_eq_convexHull`,
  `extremePoints_mipInstance_lpFeasibleSet`.
- **Integer feasible set & optimality**: `mipInstance_intFeasibleSet_eq`,
  `isIntOptimal_interior_imp_v100_and_v110`, `isIntOptimal_v110`.
- **Candidate cuts**: `goodCut_validFor_intFeasibleSet`, `goodCut_separates_vFrac`,
  `intSupCut_validFor_intFeasibleSet`, `intSupCut_separates_vFrac`,
  `intSupCut_halfspace_antitone`, `objParalCut_validFor_intFeasibleSet`,
  `objParalCut_separates_vFrac`, `objParalCut_halfspace_antitone`,
  `deepObjParalCut_validFor_intFeasibleSet`, `deepObjParalCut_separates_vFrac`.
- **Truncated LP relaxations & extreme points**: `addCut_goodCut_lpFeasibleSet`,
  `extremePoints_addCut_goodCut_lpFeasibleSet`, `addCut_intSupCut_lpFeasibleSet`,
  `extremePoints_addCut_intSupCut_lpFeasibleSet`, `addCut_objParalCut_lpFeasibleSet`,
  `extremePoints_addCut_objParalCut_lpFeasibleSet`, and `IsValidEpsSeq` specializations.
- **Dominated facets**: `intSupCut_newFacet_eq`, `intSupCutVertices_diff_intVertices`,
  `goodCut_separates_intSupCut_newFacet`, `objParalCut_separates_intSupCut_newFacet`,
  `deepObjParalCut_separates_intSupCut_newFacet`, `intSupCut_separates_intSupCut_newFacet`,
  `objParalCut_newFacet_eq`, `objParalCutVertices_diff_intVertices`,
  `goodCut_separates_objParalCut_newFacet`, `intSupCut_separates_objParalCut_newFacet`,
  `intSupCut_succ_separates_objParalCut_newFacet`, `objParalCut_separates_objParalCut_newFacet`.

## Source correspondence

- `main.tex` (`arXiv:2202.10962v3`):
  - LP relaxation polytope (`lines 696–700`):
    `mipInstance_lpFeasibleSet_eq_convexHull`, `extremePoints_mipInstance_lpFeasibleSet`.
  - Lemma A.1 (`lines 710–719`): `mipInstance_intFeasibleSet_eq`,
    `isIntOptimal_interior_imp_v100_and_v110`, `isIntOptimal_v110`.
  - Candidate cuts (`lines 728–741`, Equations (19)–(21) and (27)):
    `goodCut_validFor_intFeasibleSet`, `goodCut_separates_vFrac`,
    `intSupCut_validFor_intFeasibleSet`, `intSupCut_separates_vFrac`,
    `intSupCut_halfspace_antitone`, `objParalCut_validFor_intFeasibleSet`,
    `objParalCut_separates_vFrac`, `objParalCut_halfspace_antitone`,
    `deepObjParalCut_validFor_intFeasibleSet`, `deepObjParalCut_separates_vFrac`.
  - Lemma A.2 (`lines 745–756`, Equations (22)–(24)): `addCut_goodCut_lpFeasibleSet`,
    `extremePoints_addCut_goodCut_lpFeasibleSet`, `addCut_intSupCut_lpFeasibleSet`,
    `extremePoints_addCut_intSupCut_lpFeasibleSet`, `addCut_objParalCut_lpFeasibleSet`,
    `extremePoints_addCut_objParalCut_lpFeasibleSet`.
  - Lemma A.3 (`lines 764–777`, Equation (27)): `intSupCut_newFacet_eq`,
    `intSupCutVertices_diff_intVertices`, `goodCut_separates_intSupCut_newFacet`,
    `objParalCut_separates_intSupCut_newFacet`, `deepObjParalCut_separates_intSupCut_newFacet`,
    `intSupCut_separates_intSupCut_newFacet`.
  - Lemma A.4 (`lines 779–785`): `objParalCut_newFacet_eq`,
    `objParalCutVertices_diff_intVertices`, `goodCut_separates_objParalCut_newFacet`,
    `intSupCut_separates_objParalCut_newFacet`, `intSupCut_succ_separates_objParalCut_newFacet`,
    `objParalCut_separates_objParalCut_newFacet`.
-/

public section

namespace Papers.arxiv_2202_10962

open Optimization

section Helpers

private noncomputable def dotLinear (c : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ c ⬝ᵥ x, map_add' := dotProduct_add c,
    map_smul' := fun r x ↦ by simp [dotProduct_smul] }
private lemma dotLinear_apply (c x : Fin 3 → ℝ) : dotLinear c x = c ⬝ᵥ x := rfl
private lemma dot_fin3 (c x : Fin 3 → ℝ) : c ⬝ᵥ x = c 0 * x 0 + c 1 * x 1 + c 2 * x 2 := by
  simp [dotProduct, Fin.sum_univ_three]
private lemma fin3_ext_iff {x y : Fin 3 → ℝ} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩
private noncomputable def intVerticesFinset : Finset (Fin 3 → ℝ) := by
  classical exact {v000, v100, v110}
private lemma coe_intVerticesFinset : (intVerticesFinset : Set (Fin 3 → ℝ)) = intVertices := by
  classical ext x; simp [intVerticesFinset]

private lemma mem_extremePoints_of_exposedFace {T : Set (Fin 3 → ℝ)}
    {g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {r : ℝ} {v : Fin 3 → ℝ}
    (hle : ∀ x ∈ T, g x ≤ r) (hv : v ∈ Set.extremePoints ℝ (T ∩ {x | g x = r})) :
    v ∈ Set.extremePoints ℝ T := by
  refine ⟨hv.1.1, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hsum : a * g x₁ + b * g x₂ = r := by
    have h := congrArg g hcomb
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv.1.2] at h; exact h
  have hzero : a * (r - g x₁) + b * (r - g x₂) = 0 := by
    calc a * (r - g x₁) + b * (r - g x₂) = (a + b) * r - (a * g x₁ + b * g x₂) := by ring
      _ = 0 := by rw [hab, one_mul, hsum, sub_self]
  have hnn1 : 0 ≤ a * (r - g x₁) := mul_nonneg ha.le (sub_nonneg.mpr (hle x₁ hx₁))
  have hnn2 : 0 ≤ b * (r - g x₂) := mul_nonneg hb.le (sub_nonneg.mpr (hle x₂ hx₂))
  have h1 : a * (r - g x₁) = 0 := by linarith
  have h2 : b * (r - g x₂) = 0 := by linarith
  have hgx₁ : g x₁ = r := by rcases mul_eq_zero.mp h1 with h | h <;> linarith
  have hgx₂ : g x₂ = r := by rcases mul_eq_zero.mp h2 with h | h <;> linarith
  exact hv.2 ⟨hx₁, hgx₁⟩ ⟨hx₂, hgx₂⟩ ⟨a, b, ha, hb, hab, hcomb⟩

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

private lemma convexHull_triple_strict_gt {u₁ u₂ u₃ c : Fin 3 → ℝ} {r : ℝ}
    (h1 : r < c ⬝ᵥ u₁) (h2 : r < c ⬝ᵥ u₂) (h3 : r < c ⬝ᵥ u₃) :
    ∀ x ∈ convexHull ℝ ({u₁, u₂, u₃} : Set (Fin 3 → ℝ)), r < c ⬝ᵥ x := by
  classical
  let S : Finset (Fin 3 → ℝ) := {u₁, u₂, u₃}
  rw [show ({u₁, u₂, u₃} : Set (Fin 3 → ℝ)) = (S : Set (Fin 3 → ℝ)) by simp [S]]
  refine convexHull_finset_strict_gt (f := dotLinear c) ⟨u₁, by simp [S]⟩ fun u hu ↦ ?_
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> assumption

private lemma mem_extremePoints_triple {u₁ u₂ u₃ c : Fin 3 → ℝ}
    (h12 : c ⬝ᵥ u₁ < c ⬝ᵥ u₂) (h13 : c ⬝ᵥ u₁ < c ⬝ᵥ u₃) :
    u₁ ∈ Set.extremePoints ℝ (convexHull ℝ ({u₁, u₂, u₃} : Set (Fin 3 → ℝ))) := by
  classical
  let S : Finset (Fin 3 → ℝ) := {u₁, u₂, u₃}
  rw [show ({u₁, u₂, u₃} : Set (Fin 3 → ℝ)) = (S : Set (Fin 3 → ℝ)) by simp [S]]
  refine mem_extremePoints_convexHull_of_strict_min (f := dotLinear c) (by simp [S]) ?_
  intro u hu h; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> [exact absurd rfl h; exact h12; exact h13]

private lemma mem_extremePoints_quad {v u₁ u₂ u₃ c : Fin 3 → ℝ}
    (h1 : c ⬝ᵥ v < c ⬝ᵥ u₁) (h2 : c ⬝ᵥ v < c ⬝ᵥ u₂) (h3 : c ⬝ᵥ v < c ⬝ᵥ u₃) :
    v ∈ Set.extremePoints ℝ (convexHull ℝ ({v, u₁, u₂, u₃} : Set (Fin 3 → ℝ))) := by
  classical
  let S : Finset (Fin 3 → ℝ) := {v, u₁, u₂, u₃}
  rw [show ({v, u₁, u₂, u₃} : Set (Fin 3 → ℝ)) = (S : Set (Fin 3 → ℝ)) by simp [S]]
  refine mem_extremePoints_convexHull_of_strict_min (f := dotLinear c) (by simp [S]) ?_
  intro u hu h; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> [exact absurd rfl h; exact h1; exact h2; exact h3]

end Helpers

/-! ### 1. LP relaxation polytope and extreme points -/

section LPRelaxation

/-- The LP relaxation feasible region of `mipInstance a d` is `convexHull ℝ lpVertices`. -/
theorem mipInstance_lpFeasibleSet_eq_convexHull (a d : ℝ) :
    (mipInstance a d).lpFeasibleSet = convexHull ℝ lpVertices := by
  apply Set.Subset.antisymm
  · intro x hx; rw [mem_mipInstance_lpFeasibleSet_iff] at hx
    rcases hx with ⟨h0, _, h2, h3, hl, _⟩
    let w : Fin 4 → ℝ := ![1 - x 0 - 3 * x 2, x 0 - x 1 + 7 * x 2, x 1 - 6 * x 2, 2 * x 2]
    let z : Fin 4 → Fin 3 → ℝ := ![v000, v100, v110, vFrac]
    refine mem_convexHull_of_exists_fintype w z (fun i ↦ by fin_cases i <;> simp [w] <;> linarith)
      (by simp [w, Fin.sum_univ_four]; ring) (fun i ↦ by fin_cases i <;> simp [z])
      (by ext j; fin_cases j <;> simp [w, z, Fin.sum_univ_four] <;> ring)
  · refine convexHull_min (fun x hx ↦ ?_) (mipInstance a d).convex_lpFeasibleSet
    rw [mem_lpVertices_iff] at hx; rw [mem_mipInstance_lpFeasibleSet_iff]
    rcases hx with rfl | rfl | rfl | rfl <;> [simp; simp; simp; (simp; norm_num)]

/-- The extreme points of `(mipInstance a d).lpFeasibleSet` are precisely `lpVertices`. -/
theorem extremePoints_mipInstance_lpFeasibleSet (a d : ℝ) :
    Set.extremePoints ℝ (mipInstance a d).lpFeasibleSet = lpVertices := by
  rw [mipInstance_lpFeasibleSet_eq_convexHull]
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun x hx ↦ ?_
  rw [mem_lpVertices_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [lpVertices_def]
    exact mem_extremePoints_quad (c := ![1, 0, 3]) (by rw [dot_fin3, dot_fin3]; simp)
      (by rw [dot_fin3, dot_fin3]; simp) (by rw [dot_fin3, dot_fin3]; simp)
  · rw [show lpVertices = {v100, v000, v110, vFrac} from by ext y; simp; tauto]
    exact mem_extremePoints_quad (c := ![-1, 1, 7]) (by rw [dot_fin3, dot_fin3]; simp)
      (by rw [dot_fin3, dot_fin3]; simp) (by rw [dot_fin3, dot_fin3]; simp; norm_num)
  · rw [show lpVertices = {v110, v000, v100, vFrac} from by ext y; simp; tauto]
    exact mem_extremePoints_quad (c := ![0, -1, 6]) (by rw [dot_fin3, dot_fin3]; simp)
      (by rw [dot_fin3, dot_fin3]; simp) (by rw [dot_fin3, dot_fin3]; simp; norm_num)
  · rw [show lpVertices = {vFrac, v000, v100, v110} from by ext y; simp; tauto]
    exact mem_extremePoints_quad (c := ![0, 0, -1]) (by rw [dot_fin3, dot_fin3]; simp)
      (by rw [dot_fin3, dot_fin3]; simp) (by rw [dot_fin3, dot_fin3]; simp)

end LPRelaxation

/-! ### 2. Integer feasible set and integer optimality -/

section IntegerFeasible

/-- Explicit description of `(mipInstance a d).intFeasibleSet`. -/
theorem mipInstance_intFeasibleSet_eq (a d : ℝ) :
    (mipInstance a d).intFeasibleSet =
      {v000} ∪ {x | ∃ x₂ ∈ Set.Icc (0 : ℝ) 1, x = ![1, x₂, 0]} := by
  ext x
  rw [mem_mipInstance_intFeasibleSet_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3, ⟨z, hz⟩, hx2 | hx2⟩
    · have hz0 : 0 ≤ z := by exact_mod_cast (show (0 : ℝ) ≤ (z : ℝ) by linarith)
      have hz1 : z ≤ 1 := by exact_mod_cast (show (z : ℝ) ≤ 1 by linarith)
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
      · left; rw [fin3_ext_iff]; simp only [v000_zero, v000_one, v000_two]
        have hx0 : x 0 = 0 := by simpa using hz.symm
        exact ⟨hx0, by linarith, hx2⟩
      · right; have hx0 : x 0 = 1 := by simpa using hz.symm
        exact ⟨x 1, ⟨by linarith, by linarith⟩, fin3_ext_iff.mpr ⟨hx0, rfl, hx2⟩⟩
    · exfalso; linarith
  · rintro (rfl | ⟨x₂, ⟨hx20, hx21⟩, rfl⟩)
    · exact ⟨by simp, by simp, by simp, by simp, ⟨0, by simp⟩, Or.inl (by simp)⟩
    · exact ⟨by simp; linarith, by simp, by simp; linarith, by simp, ⟨1, by simp⟩, Or.inl rfl⟩

/-- An interior integer-optimal point `![1, x₂, 0]` (`0 < x₂ < 1`) forces `v100` and `v110` to be
integer optimal as well. -/
theorem isIntOptimal_interior_imp_v100_and_v110 {a d x₂ : ℝ}
    (hx₂ : x₂ ∈ Set.Ioo (0 : ℝ) 1) (hopt : (mipInstance a d).IsIntOptimal ![1, x₂, 0]) :
    (mipInstance a d).IsIntOptimal v100 ∧ (mipInstance a d).IsIntOptimal v110 := by
  rw [MixedIntegerLP.isIntOptimal_iff] at hopt
  have hv100 : v100 ∈ (mipInstance a d).intFeasibleSet := by
    rw [mipInstance_intFeasibleSet_eq]
    exact Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, fin3_ext_iff.mpr (by simp)⟩
  have hv110 : v110 ∈ (mipInstance a d).intFeasibleSet := by
    rw [mipInstance_intFeasibleSet_eq]
    exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, fin3_ext_iff.mpr (by simp)⟩
  have hle100 := hopt.2 v100 hv100; have hle110 := hopt.2 v110 hv110
  simp only [mipInstance_obj, dot_fin3, mipObj_zero, mipObj_one, mipObj_two, v100_zero, v100_one,
    v100_two, v110_zero, v110_one, v110_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hle100 hle110
  have hd_eq : 10 + d = 0 := by nlinarith [hx₂.1, hx₂.2]
  have h100 : mipObj a d ⬝ᵥ v100 = mipObj a d ⬝ᵥ ![1, x₂, 0] := by
    rw [dot_fin3, dot_fin3]; simp [hd_eq]
  have h110 : mipObj a d ⬝ᵥ v110 = mipObj a d ⬝ᵥ ![1, x₂, 0] := by
    rw [dot_fin3, dot_fin3]; simp [hd_eq]
  exact ⟨MixedIntegerLP.isIntOptimal_iff.mpr ⟨hv100,
      fun y hy ↦ by simpa [h100] using hopt.2 y hy⟩,
    MixedIntegerLP.isIntOptimal_iff.mpr ⟨hv110,
      fun y hy ↦ by simpa [h110] using hopt.2 y hy⟩⟩

/-- For `0 ≤ d`, `v110` is the unique mixed-integer optimal solution of `mipInstance a d`. -/
theorem isIntOptimal_v110 {a d : ℝ} (hd : 0 ≤ d) :
    (mipInstance a d).IsIntOptimal v110 ∧
      ∀ y ∈ (mipInstance a d).intFeasibleSet, y ≠ v110 →
        mipObj a d ⬝ᵥ v110 < mipObj a d ⬝ᵥ y := by
  have hv110 : v110 ∈ (mipInstance a d).intFeasibleSet := by
    rw [mipInstance_intFeasibleSet_eq]
    exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, fin3_ext_iff.mpr (by simp)⟩
  have hstrict : ∀ y ∈ (mipInstance a d).intFeasibleSet, y ≠ v110 →
      mipObj a d ⬝ᵥ v110 < mipObj a d ⬝ᵥ y := by
    intro y hy hne; rw [mipInstance_intFeasibleSet_eq] at hy
    rcases hy with rfl | ⟨x₂, ⟨_, hx21⟩, rfl⟩
    · rw [dot_fin3, dot_fin3]; simp; linarith
    · have hlt1 : x₂ < 1 := lt_of_le_of_ne hx21 fun h ↦ hne (fin3_ext_iff.mpr (by simp [h]))
      rw [dot_fin3, dot_fin3]; simp; nlinarith
  refine ⟨MixedIntegerLP.isIntOptimal_iff.mpr ⟨hv110, fun y hy ↦ ?_⟩, hstrict⟩
  rw [mipInstance_obj]
  by_cases h : y = v110
  · subst h; exact le_rfl
  · exact (hstrict y hy h).le

end IntegerFeasible

/-! ### 3. Candidate cut validity, separation, and halfspace monotonicity -/

section CandidateCutProps

/-- `goodCut` is valid for `(mipInstance a d).intFeasibleSet`. -/
theorem goodCut_validFor_intFeasibleSet (a d : ℝ) :
    goodCut.ValidFor (mipInstance a d).intFeasibleSet := by
  rw [LinearCut.validFor_iff]; intro x hx
  rw [mipInstance_intFeasibleSet_eq] at hx
  rcases hx with rfl | ⟨x₂, ⟨_, hx21⟩, rfl⟩
  · rw [dot_fin3]; simp
  · rw [dot_fin3]; simp; linarith
/-- `goodCut` strictly separates `vFrac`. -/
theorem goodCut_separates_vFrac : goodCut.Separates vFrac := by
  rw [LinearCut.separates_iff, dot_fin3]; simp; norm_num
/-- `intSupCut ε` is valid for `(mipInstance a d).intFeasibleSet` whenever `ε ≤ 1`. -/
theorem intSupCut_validFor_intFeasibleSet (a d : ℝ) {ε : ℝ} (hε : ε ≤ 1) :
    (intSupCut ε).ValidFor (mipInstance a d).intFeasibleSet := by
  rw [LinearCut.validFor_iff]; intro x hx
  rw [mipInstance_intFeasibleSet_eq] at hx
  rcases hx with rfl | ⟨x₂, _, rfl⟩ <;> rw [dot_fin3] <;> simp <;> linarith
/-- `intSupCut ε` strictly separates `vFrac` whenever `0 < ε`. -/
theorem intSupCut_separates_vFrac {ε : ℝ} (hε : 0 < ε) : (intSupCut ε).Separates vFrac := by
  rw [LinearCut.separates_iff, dot_fin3]; simp; linarith
/-- Larger shift parameters `ε` produce smaller half-spaces for `intSupCut`. -/
theorem intSupCut_halfspace_antitone {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    (intSupCut ε₂).halfspace ⊆ (intSupCut ε₁).halfspace := fun _ hx ↦ by
  rw [LinearCut.mem_halfspace_iff, dot_fin3] at hx ⊢
  simp only [intSupCut_coeff_zero, intSupCut_coeff_one, intSupCut_coeff_two, intSupCut_rhs] at hx ⊢
  linarith
/-- `objParalCut ε` is valid for `(mipInstance a d).intFeasibleSet` whenever `ε ≤ 43 / 2`. -/
theorem objParalCut_validFor_intFeasibleSet (a d : ℝ) {ε : ℝ} (hε : ε ≤ 43 / 2) :
    (objParalCut ε).ValidFor (mipInstance a d).intFeasibleSet := by
  rw [LinearCut.validFor_iff]; intro x hx
  rw [mipInstance_intFeasibleSet_eq] at hx
  rcases hx with rfl | ⟨x₂, ⟨_, hx21⟩, rfl⟩ <;> rw [dot_fin3] <;> simp <;> linarith
/-- `objParalCut ε` strictly separates `vFrac` whenever `0 < ε`. -/
theorem objParalCut_separates_vFrac {ε : ℝ} (hε : 0 < ε) : (objParalCut ε).Separates vFrac := by
  rw [LinearCut.separates_iff, dot_fin3]; simp; linarith
/-- Larger shift parameters `ε` produce smaller half-spaces for `objParalCut`. -/
theorem objParalCut_halfspace_antitone {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    (objParalCut ε₂).halfspace ⊆ (objParalCut ε₁).halfspace := fun _ hx ↦ by
  rw [LinearCut.mem_halfspace_iff, dot_fin3] at hx ⊢
  simp only [objParalCut_coeff_zero, objParalCut_coeff_one, objParalCut_coeff_two,
    objParalCut_rhs] at hx ⊢
  linarith
/-- `deepObjParalCut ε` is valid for `(mipInstance a d).intFeasibleSet` whenever `ε < 1 / 10`. -/
theorem deepObjParalCut_validFor_intFeasibleSet (a d : ℝ) {ε : ℝ} (hε : ε < 1 / 10) :
    (deepObjParalCut ε).ValidFor (mipInstance a d).intFeasibleSet := by
  rw [deepObjParalCut_def]; exact objParalCut_validFor_intFeasibleSet a d (by linarith)
/-- `deepObjParalCut ε` strictly separates `vFrac` whenever `0 < ε`. -/
theorem deepObjParalCut_separates_vFrac {ε : ℝ} (hε : 0 < ε) :
    (deepObjParalCut ε).Separates vFrac := by
  rw [deepObjParalCut_def]; exact objParalCut_separates_vFrac (by linarith)

end CandidateCutProps

/-! ### 4. Truncated LP relaxations and extreme points -/

section TruncatedPolytopes

private lemma addCut_lpFeasibleSet_eq_edgeCutPoints (a d : ℝ) (cut : LinearCut (Fin 3))
    (h0 : cut.coeff ⬝ᵥ v000 ≤ cut.rhs) (h1 : cut.coeff ⬝ᵥ v100 ≤ cut.rhs)
    (h2 : cut.coeff ⬝ᵥ v110 ≤ cut.rhs) (hf : cut.rhs < cut.coeff ⬝ᵥ vFrac) :
    ((mipInstance a d).addCut cut).lpFeasibleSet = convexHull ℝ (intVertices ∪
      {edgeCutPoint (dotLinear cut.coeff) cut.rhs vFrac v000,
       edgeCutPoint (dotLinear cut.coeff) cut.rhs vFrac v100,
       edgeCutPoint (dotLinear cut.coeff) cut.rhs vFrac v110}) := by
  classical
  have hins : insert vFrac (intVerticesFinset : Set (Fin 3 → ℝ)) = lpVertices := by
    rw [coe_intVerticesFinset]; ext x; simp; tauto
  rw [MixedIntegerLP.addCut_lpFeasibleSet, mipInstance_lpFeasibleSet_eq_convexHull, ← hins]
  have hB : ∀ b ∈ intVerticesFinset, dotLinear cut.coeff b ≤ cut.rhs := fun b hb ↦ by
    simp only [intVerticesFinset, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  rw [cut.halfspace_def, show {x : Fin 3 → ℝ | cut.coeff ⬝ᵥ x ≤ cut.rhs} =
      {x | dotLinear cut.coeff x ≤ cut.rhs} from rfl,
    convexHull_insert_inter_halfspace_eq hB hf, coe_intVerticesFinset]
  congr 1; congr 1; ext x
  simp only [Set.mem_image, mem_intVertices_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hb, h⟩ ↦ by rcases hb with rfl | rfl | rfl <;> simp [← h],
    fun h ↦ by rcases h with rfl | rfl | rfl <;> [exact ⟨v000, Or.inl rfl, rfl⟩;
      exact ⟨v100, Or.inr (Or.inl rfl), rfl⟩; exact ⟨v110, Or.inr (Or.inr rfl), rfl⟩]⟩

private lemma intVertices_subset_extremePoints_addCut (a d : ℝ) (cut : LinearCut (Fin 3))
    (h0 : cut.coeff ⬝ᵥ v000 ≤ cut.rhs) (h1 : cut.coeff ⬝ᵥ v100 ≤ cut.rhs)
    (h2 : cut.coeff ⬝ᵥ v110 ≤ cut.rhs) :
    intVertices ⊆ Set.extremePoints ℝ ((mipInstance a d).addCut cut).lpFeasibleSet := by
  intro v hv
  have hv_ext : v ∈ Set.extremePoints ℝ (mipInstance a d).lpFeasibleSet := by
    rw [extremePoints_mipInstance_lpFeasibleSet, mem_lpVertices_iff]
    rw [mem_intVertices_iff] at hv; rcases hv with rfl | rfl | rfl <;> tauto
  have hsub : ((mipInstance a d).addCut cut).lpFeasibleSet ⊆ (mipInstance a d).lpFeasibleSet := by
    rw [MixedIntegerLP.addCut_lpFeasibleSet]; exact Set.inter_subset_left
  refine ⟨?_, fun _ hx₁ _ hx₂ hseg ↦ hv_ext.2 (hsub hx₁) (hsub hx₂) hseg⟩
  rw [MixedIntegerLP.addCut_lpFeasibleSet, Set.mem_inter_iff, LinearCut.mem_halfspace_iff]
  refine ⟨hv_ext.1, ?_⟩
  rw [mem_intVertices_iff] at hv; rcases hv with rfl | rfl | rfl <;> assumption

private lemma addCut_newFacet_eq_triple (a d : ℝ) (cut : LinearCut (Fin 3))
    (u₁ u₂ u₃ : Fin 3 → ℝ)
    (hfe : ((mipInstance a d).addCut cut).lpFeasibleSet =
      convexHull ℝ (intVertices ∪ {u₁, u₂, u₃}))
    (h0 : cut.coeff ⬝ᵥ v000 < cut.rhs) (h1 : cut.coeff ⬝ᵥ v100 < cut.rhs)
    (h2 : cut.coeff ⬝ᵥ v110 < cut.rhs) (he1 : cut.coeff ⬝ᵥ u₁ = cut.rhs)
    (he2 : cut.coeff ⬝ᵥ u₂ = cut.rhs) (he3 : cut.coeff ⬝ᵥ u₃ = cut.rhs) :
    ((mipInstance a d).addCut cut).lpFeasibleSet ∩ {x | cut.coeff ⬝ᵥ x = cut.rhs} =
      convexHull ℝ ({u₁, u₂, u₃} : Set (Fin 3 → ℝ)) := by
  classical
  rw [hfe]
  let S : Finset (Fin 3 → ℝ) := {v000, v100, v110, u₁, u₂, u₃}
  let F : Finset (Fin 3 → ℝ) := {u₁, u₂, u₃}
  rw [show intVertices ∪ {u₁, u₂, u₃} = (S : Set (Fin 3 → ℝ)) by ext y; simp [S]; tauto,
    show ({u₁, u₂, u₃} : Set (Fin 3 → ℝ)) = (F : Set (Fin 3 → ℝ)) by simp [F]]
  refine Set.Subset.antisymm (fun x ⟨hx, hgx⟩ ↦
      mem_convexHull_subset_of_linear_ge (g := dotLinear cut.coeff) (r := cut.rhs)
        (fun u hu ↦ by simp only [S, F, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
        (fun u hu ↦ by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
                       rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
                         simp only [dotLinear_apply] <;> linarith)
        (fun u hu huF ↦ by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
          simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at huF
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | assumption | exact absurd rfl huF.1 | exact absurd rfl huF.2.1 |
              exact absurd rfl huF.2.2)
        hx (le_of_eq hgx.symm))
    (convexHull_min (fun u hu ↦ ⟨subset_convexHull ℝ _ (by
          simp only [S, F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto),
        by simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
           rcases hu with rfl | rfl | rfl <;> assumption⟩)
      ((convex_convexHull ℝ _).inter fun x hx y hy c₁ c₂ _ _ h12 ↦ by
        change cut.coeff ⬝ᵥ (c₁ • x + c₂ • y) = cut.rhs
        have hx' : cut.coeff ⬝ᵥ x = cut.rhs := hx; have hy' : cut.coeff ⬝ᵥ y = cut.rhs := hy
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hx', hy', ← add_mul, h12, one_mul]))

private lemma extremePoints_addCut_triple (a d : ℝ) (cut : LinearCut (Fin 3))
    (u₁ u₂ u₃ c₁ c₂ c₃ : Fin 3 → ℝ)
    (hfe : ((mipInstance a d).addCut cut).lpFeasibleSet =
      convexHull ℝ (intVertices ∪ {u₁, u₂, u₃}))
    (hface : ((mipInstance a d).addCut cut).lpFeasibleSet ∩ {x | cut.coeff ⬝ᵥ x = cut.rhs} =
      convexHull ℝ ({u₁, u₂, u₃} : Set (Fin 3 → ℝ)))
    (h0 : cut.coeff ⬝ᵥ v000 ≤ cut.rhs) (h1 : cut.coeff ⬝ᵥ v100 ≤ cut.rhs)
    (h2 : cut.coeff ⬝ᵥ v110 ≤ cut.rhs)
    (h12 : c₁ ⬝ᵥ u₁ < c₁ ⬝ᵥ u₂) (h13 : c₁ ⬝ᵥ u₁ < c₁ ⬝ᵥ u₃)
    (h21 : c₂ ⬝ᵥ u₂ < c₂ ⬝ᵥ u₁) (h23 : c₂ ⬝ᵥ u₂ < c₂ ⬝ᵥ u₃)
    (h31 : c₃ ⬝ᵥ u₃ < c₃ ⬝ᵥ u₁) (h32 : c₃ ⬝ᵥ u₃ < c₃ ⬝ᵥ u₂) :
    Set.extremePoints ℝ ((mipInstance a d).addCut cut).lpFeasibleSet =
      intVertices ∪ {u₁, u₂, u₃} := by
  refine Set.Subset.antisymm (hfe ▸ extremePoints_convexHull_subset) ?_
  have hle : ∀ x ∈ ((mipInstance a d).addCut cut).lpFeasibleSet,
      dotLinear cut.coeff x ≤ cut.rhs := fun x hx ↦ by
    rw [MixedIntegerLP.addCut_lpFeasibleSet, Set.mem_inter_iff, LinearCut.mem_halfspace_iff] at hx
    exact hx.2
  have hface' : ((mipInstance a d).addCut cut).lpFeasibleSet ∩
      {y | dotLinear cut.coeff y = cut.rhs} = convexHull ℝ ({u₁, u₂, u₃} : Set (Fin 3 → ℝ)) := hface
  have hswap2 : ({u₁, u₂, u₃} : Set (Fin 3 → ℝ)) = {u₂, u₁, u₃} := by ext y; simp; tauto
  have hswap3 : ({u₁, u₂, u₃} : Set (Fin 3 → ℝ)) = {u₃, u₁, u₂} := by ext y; simp; tauto
  have hint := intVertices_subset_extremePoints_addCut a d cut h0 h1 h2
  rintro x (hx_int | rfl | rfl | rfl)
  · exact hint hx_int
  · exact mem_extremePoints_of_exposedFace hle (hface'.symm ▸ mem_extremePoints_triple h12 h13)
  · exact mem_extremePoints_of_exposedFace hle
      ((hface'.trans (congrArg _ hswap2)).symm ▸ mem_extremePoints_triple h21 h23)
  · exact mem_extremePoints_of_exposedFace hle
      ((hface'.trans (congrArg _ hswap3)).symm ▸ mem_extremePoints_triple h31 h32)

/-- Applying `goodCut` to `mipInstance a d` yields `convexHull ℝ goodCutVertices`. -/
theorem addCut_goodCut_lpFeasibleSet (a d : ℝ) :
    ((mipInstance a d).addCut goodCut).lpFeasibleSet = convexHull ℝ goodCutVertices := by
  have h0 : goodCut.coeff ⬝ᵥ v000 = goodCut.rhs := by rw [dot_fin3]; simp
  have h1 : goodCut.coeff ⬝ᵥ v100 ≤ goodCut.rhs := by rw [dot_fin3]; simp
  have h2 : goodCut.coeff ⬝ᵥ v110 = goodCut.rhs := by rw [dot_fin3]; simp
  have hf := LinearCut.separates_iff.mp goodCut_separates_vFrac
  have he0 : edgeCutPoint (dotLinear goodCut.coeff) goodCut.rhs vFrac v000 = v000 :=
    edgeCutPoint_eq_self_of_eq h0 hf
  have he2 : edgeCutPoint (dotLinear goodCut.coeff) goodCut.rhs vFrac v110 = v110 :=
    edgeCutPoint_eq_self_of_eq h2 hf
  have he1 : edgeCutPoint (dotLinear goodCut.coeff) goodCut.rhs vFrac v100 = gcFracVertex := by
    rw [fin3_ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> simp [edgeCutPoint_def, dotLinear_apply, dot_fin3] <;> norm_num
  rw [addCut_lpFeasibleSet_eq_edgeCutPoints a d goodCut h0.le h1 h2.le hf, he0, he1, he2]
  congr 1; ext x; simp; tauto

/-- The extreme points of `((mipInstance a d).addCut goodCut).lpFeasibleSet` are
`goodCutVertices`. -/
theorem extremePoints_addCut_goodCut_lpFeasibleSet (a d : ℝ) :
    Set.extremePoints ℝ ((mipInstance a d).addCut goodCut).lpFeasibleSet = goodCutVertices := by
  refine Set.Subset.antisymm (addCut_goodCut_lpFeasibleSet a d ▸ extremePoints_convexHull_subset) ?_
  have hint := intVertices_subset_extremePoints_addCut a d goodCut
    (by rw [dot_fin3]; simp) (by rw [dot_fin3]; simp) (by rw [dot_fin3]; simp)
  intro x hx; rw [mem_goodCutVertices_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hint (by simp)
  · exact hint (by simp)
  · exact hint (by simp)
  · rw [addCut_goodCut_lpFeasibleSet,
      show goodCutVertices = {gcFracVertex, v000, v100, v110} from by ext y; simp; tauto]
    exact mem_extremePoints_quad (c := ![0, 0, -1]) (by rw [dot_fin3, dot_fin3]; simp)
      (by rw [dot_fin3, dot_fin3]; simp) (by rw [dot_fin3, dot_fin3]; simp)

/-- Applying `intSupCut ε` (`0 < ε < 1 / 10`) yields `convexHull ℝ (intSupCutVertices ε)`. -/
theorem addCut_intSupCut_lpFeasibleSet (a d : ℝ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    ((mipInstance a d).addCut (intSupCut ε)).lpFeasibleSet =
      convexHull ℝ (intSupCutVertices ε) := by
  rw [addCut_lpFeasibleSet_eq_edgeCutPoints a d (intSupCut ε) (by rw [dot_fin3]; simp; linarith)
    (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith)
    (LinearCut.separates_iff.mp (intSupCut_separates_vFrac hε₀)),
    show edgeCutPoint (dotLinear (intSupCut ε).coeff) (intSupCut ε).rhs vFrac v000 = iscVertex3 ε
      from by rw [fin3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;>
        simp [edgeCutPoint_def, dotLinear_apply, dot_fin3] <;> ring,
    show edgeCutPoint (dotLinear (intSupCut ε).coeff) (intSupCut ε).rhs vFrac v100 = iscVertex1 ε
      from by rw [fin3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;>
        simp [edgeCutPoint_def, dotLinear_apply, dot_fin3] <;> ring,
    show edgeCutPoint (dotLinear (intSupCut ε).coeff) (intSupCut ε).rhs vFrac v110 = iscVertex2 ε
      from by rw [fin3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;>
        simp [edgeCutPoint_def, dotLinear_apply, dot_fin3] <;> ring]
  congr 1; ext x; simp; tauto

/-- Applying `objParalCut ε` (`0 < ε < 1 / 10`) yields `convexHull ℝ (objParalCutVertices ε)`. -/
theorem addCut_objParalCut_lpFeasibleSet (a d : ℝ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    ((mipInstance a d).addCut (objParalCut ε)).lpFeasibleSet =
      convexHull ℝ (objParalCutVertices ε) := by
  rw [addCut_lpFeasibleSet_eq_edgeCutPoints a d (objParalCut ε) (by rw [dot_fin3]; simp; linarith)
    (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith)
    (LinearCut.separates_iff.mp (objParalCut_separates_vFrac hε₀)),
    show edgeCutPoint (dotLinear (objParalCut ε).coeff) (objParalCut ε).rhs vFrac v000 =
      opcVertex3 ε from by rw [fin3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;>
        simp [edgeCutPoint_def, dotLinear_apply, dot_fin3] <;> ring,
    show edgeCutPoint (dotLinear (objParalCut ε).coeff) (objParalCut ε).rhs vFrac v100 =
      opcVertex1 ε from by rw [fin3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;>
        simp [edgeCutPoint_def, dotLinear_apply, dot_fin3] <;> ring,
    show edgeCutPoint (dotLinear (objParalCut ε).coeff) (objParalCut ε).rhs vFrac v110 =
      opcVertex2 ε from by rw [fin3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;>
        simp [edgeCutPoint_def, dotLinear_apply, dot_fin3] <;> ring]
  congr 1; ext x; simp; tauto

/-- The new facet of `((mipInstance a d).addCut (intSupCut ε)).lpFeasibleSet` on the cut hyperplane
equals `convexHull ℝ {iscVertex1 ε, iscVertex2 ε, iscVertex3 ε}`. -/
theorem intSupCut_newFacet_eq (a d : ℝ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    ((mipInstance a d).addCut (intSupCut ε)).lpFeasibleSet ∩
        {x | (intSupCut ε).coeff ⬝ᵥ x = (intSupCut ε).rhs} =
      convexHull ℝ ({iscVertex1 ε, iscVertex2 ε, iscVertex3 ε} : Set (Fin 3 → ℝ)) :=
  addCut_newFacet_eq_triple a d (intSupCut ε) _ _ _
    (by rw [addCut_intSupCut_lpFeasibleSet a d hε₀ hε₁, intSupCutVertices_def])
    (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith)
    (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; ring)
    (by rw [dot_fin3]; simp; ring) (by rw [dot_fin3]; simp; ring)

/-- The extreme points of `((mipInstance a d).addCut (intSupCut ε)).lpFeasibleSet` are
`intSupCutVertices ε`. -/
theorem extremePoints_addCut_intSupCut_lpFeasibleSet (a d : ℝ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    Set.extremePoints ℝ ((mipInstance a d).addCut (intSupCut ε)).lpFeasibleSet =
      intSupCutVertices ε := by
  rw [intSupCutVertices_def]
  exact extremePoints_addCut_triple a d (intSupCut ε) _ _ _ ![0, 1, -10] ![0, -1, 0] ![0, 1, 0]
    (by rw [addCut_intSupCut_lpFeasibleSet a d hε₀ hε₁, intSupCutVertices_def])
    (intSupCut_newFacet_eq a d hε₀ hε₁)
    (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith)
    (by rw [dot_fin3]; simp; linarith)
    (by rw [dot_fin3, dot_fin3]; simp; linarith) (by rw [dot_fin3, dot_fin3]; simp; linarith)
    (by rw [dot_fin3, dot_fin3]; simp; linarith) (by rw [dot_fin3, dot_fin3]; simp; linarith)
    (by rw [dot_fin3, dot_fin3]; simp; linarith) (by rw [dot_fin3, dot_fin3]; simp; linarith)

/-- The new facet of `((mipInstance a d).addCut (objParalCut ε)).lpFeasibleSet` on the cut
hyperplane equals `convexHull ℝ {opcVertex1 ε, opcVertex2 ε, opcVertex3 ε}`. -/
theorem objParalCut_newFacet_eq (a d : ℝ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    ((mipInstance a d).addCut (objParalCut ε)).lpFeasibleSet ∩
        {x | (objParalCut ε).coeff ⬝ᵥ x = (objParalCut ε).rhs} =
      convexHull ℝ ({opcVertex1 ε, opcVertex2 ε, opcVertex3 ε} : Set (Fin 3 → ℝ)) :=
  addCut_newFacet_eq_triple a d (objParalCut ε) _ _ _
    (by rw [addCut_objParalCut_lpFeasibleSet a d hε₀ hε₁, objParalCutVertices_def])
    (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith)
    (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; ring)
    (by rw [dot_fin3]; simp; ring) (by rw [dot_fin3]; simp; ring)

/-- The extreme points of `((mipInstance a d).addCut (objParalCut ε)).lpFeasibleSet` are
`objParalCutVertices ε`. -/
theorem extremePoints_addCut_objParalCut_lpFeasibleSet (a d : ℝ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 10) :
    Set.extremePoints ℝ ((mipInstance a d).addCut (objParalCut ε)).lpFeasibleSet =
      objParalCutVertices ε := by
  rw [objParalCutVertices_def]
  exact extremePoints_addCut_triple a d (objParalCut ε) _ _ _ ![0, 0, -1] ![-1, 0, 0] ![1, 0, 0]
    (by rw [addCut_objParalCut_lpFeasibleSet a d hε₀ hε₁, objParalCutVertices_def])
    (objParalCut_newFacet_eq a d hε₀ hε₁)
    (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith)
    (by rw [dot_fin3]; simp; linarith)
    (by rw [dot_fin3, dot_fin3]; simp; linarith) (by rw [dot_fin3, dot_fin3]; simp; linarith)
    (by rw [dot_fin3, dot_fin3]; simp; linarith) (by rw [dot_fin3, dot_fin3]; simp; linarith)
    (by rw [dot_fin3, dot_fin3]; simp; linarith) (by rw [dot_fin3, dot_fin3]; simp; linarith)

/-- Sequence specialization of `addCut_intSupCut_lpFeasibleSet`. -/
theorem addCut_intSupCut_lpFeasibleSet_of_isValidEpsSeq (a d : ℝ) {eps : ℕ → ℝ}
    (heps : IsValidEpsSeq eps) (n : ℕ) :
    ((mipInstance a d).addCut (intSupCut (eps n))).lpFeasibleSet =
      convexHull ℝ (intSupCutVertices (eps n)) :=
  addCut_intSupCut_lpFeasibleSet a d (heps.pos n) (eps_lt_one_tenth_of_isValidEpsSeq heps n)
/-- Sequence specialization of `extremePoints_addCut_intSupCut_lpFeasibleSet`. -/
theorem extremePoints_addCut_intSupCut_lpFeasibleSet_of_isValidEpsSeq (a d : ℝ) {eps : ℕ → ℝ}
    (heps : IsValidEpsSeq eps) (n : ℕ) :
    Set.extremePoints ℝ ((mipInstance a d).addCut (intSupCut (eps n))).lpFeasibleSet =
      intSupCutVertices (eps n) :=
  extremePoints_addCut_intSupCut_lpFeasibleSet a d (heps.pos n)
    (eps_lt_one_tenth_of_isValidEpsSeq heps n)
/-- Sequence specialization of `addCut_objParalCut_lpFeasibleSet`. -/
theorem addCut_objParalCut_lpFeasibleSet_of_isValidEpsSeq (a d : ℝ) {eps : ℕ → ℝ}
    (heps : IsValidEpsSeq eps) (n : ℕ) :
    ((mipInstance a d).addCut (objParalCut (eps n))).lpFeasibleSet =
      convexHull ℝ (objParalCutVertices (eps n)) :=
  addCut_objParalCut_lpFeasibleSet a d (heps.pos n) (eps_lt_one_tenth_of_isValidEpsSeq heps n)
/-- Sequence specialization of `extremePoints_addCut_objParalCut_lpFeasibleSet`. -/
theorem extremePoints_addCut_objParalCut_lpFeasibleSet_of_isValidEpsSeq (a d : ℝ) {eps : ℕ → ℝ}
    (heps : IsValidEpsSeq eps) (n : ℕ) :
    Set.extremePoints ℝ ((mipInstance a d).addCut (objParalCut (eps n))).lpFeasibleSet =
      objParalCutVertices (eps n) :=
  extremePoints_addCut_objParalCut_lpFeasibleSet a d (heps.pos n)
    (eps_lt_one_tenth_of_isValidEpsSeq heps n)

end TruncatedPolytopes

/-! ### 5. Dominated facets and strict separation -/

section DominatedFacets

private lemma union_triple_sdiff_intVertices {u₁ u₂ u₃ : Fin 3 → ℝ}
    (h1 : u₁ 2 ≠ 0) (h2 : u₂ 2 ≠ 0) (h3 : u₃ 2 ≠ 0) :
    (intVertices ∪ {u₁, u₂, u₃}) \ intVertices = {u₁, u₂, u₃} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, mem_intVertices_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_left hnot, fun hx ↦ ⟨Or.inr hx, ?_⟩⟩
  rintro (rfl | rfl | rfl) <;>
    (rcases hx with h | h | h <;> have h0 := congrFun h 2 <;> simp at h0 <;> tauto)

/-- For `ε < 1 / 10`, `intSupCutVertices ε \ intVertices` is
`{iscVertex1 ε, iscVertex2 ε, iscVertex3 ε}`. -/
theorem intSupCutVertices_diff_intVertices {ε : ℝ} (hε₁ : ε < 1 / 10) :
    intSupCutVertices ε \ intVertices = {iscVertex1 ε, iscVertex2 ε, iscVertex3 ε} := by
  rw [intSupCutVertices_def]
  exact union_triple_sdiff_intVertices (by simp; linarith) (by simp; linarith) (by simp; linarith)
/-- For `ε < 1 / 10`, `goodCut` strictly separates the new facet of `intSupCut ε`. -/
theorem goodCut_separates_intSupCut_newFacet {ε : ℝ} (hε₁ : ε < 1 / 10) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ ({iscVertex1 ε, iscVertex2 ε, iscVertex3 ε} : Set (Fin 3 → ℝ))) :
    goodCut.Separates x :=
  LinearCut.separates_iff.mpr <|
    convexHull_triple_strict_gt (by rw [dot_fin3]; simp; linarith)
      (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith) x hx
/-- For `0 < ε` and `61 * ε / 2 < ε'`, `objParalCut ε'` strictly separates the new facet of
`intSupCut ε`. -/
theorem objParalCut_separates_intSupCut_newFacet {ε ε' : ℝ} (hε₀ : 0 < ε)
    (hε' : 61 * ε / 2 < ε') {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ ({iscVertex1 ε, iscVertex2 ε, iscVertex3 ε} : Set (Fin 3 → ℝ))) :
    (objParalCut ε').Separates x :=
  LinearCut.separates_iff.mpr <|
    convexHull_triple_strict_gt (by rw [dot_fin3]; simp; linarith)
      (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith) x hx
/-- For `0 < ε`, `deepObjParalCut ε` strictly separates the new facet of `intSupCut ε`. -/
theorem deepObjParalCut_separates_intSupCut_newFacet {ε : ℝ} (hε₀ : 0 < ε) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ ({iscVertex1 ε, iscVertex2 ε, iscVertex3 ε} : Set (Fin 3 → ℝ))) :
    (deepObjParalCut ε).Separates x := by
  rw [deepObjParalCut_def]
  exact objParalCut_separates_intSupCut_newFacet hε₀ (by linarith) hx
/-- Whenever `ε < ε'`, `intSupCut ε'` strictly separates the new facet of `intSupCut ε`. -/
theorem intSupCut_separates_intSupCut_newFacet {ε ε' : ℝ} (hε : ε < ε') {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ ({iscVertex1 ε, iscVertex2 ε, iscVertex3 ε} : Set (Fin 3 → ℝ))) :
    (intSupCut ε').Separates x :=
  LinearCut.separates_iff.mpr <|
    convexHull_triple_strict_gt (by rw [dot_fin3]; simp; linarith)
      (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith) x hx
/-- For `ε < 1 / 10`, `objParalCutVertices ε \ intVertices` is
`{opcVertex1 ε, opcVertex2 ε, opcVertex3 ε}`. -/
theorem objParalCutVertices_diff_intVertices {ε : ℝ} (hε₁ : ε < 1 / 10) :
    objParalCutVertices ε \ intVertices = {opcVertex1 ε, opcVertex2 ε, opcVertex3 ε} := by
  rw [objParalCutVertices_def]
  exact union_triple_sdiff_intVertices (by simp; linarith) (by simp; linarith) (by simp; linarith)
/-- For `ε < 1 / 10`, `goodCut` strictly separates the new facet of `objParalCut ε`. -/
theorem goodCut_separates_objParalCut_newFacet {ε : ℝ} (hε₁ : ε < 1 / 10) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ ({opcVertex1 ε, opcVertex2 ε, opcVertex3 ε} : Set (Fin 3 → ℝ))) :
    goodCut.Separates x :=
  LinearCut.separates_iff.mpr <|
    convexHull_triple_strict_gt (by rw [dot_fin3]; simp; linarith)
      (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith) x hx
/-- For `0 < ε` and `4 * ε / 43 < ε'`, `intSupCut ε'` strictly separates the new facet of
`objParalCut ε`. -/
theorem intSupCut_separates_objParalCut_newFacet {ε ε' : ℝ} (hε₀ : 0 < ε)
    (hε' : 4 * ε / 43 < ε') {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ ({opcVertex1 ε, opcVertex2 ε, opcVertex3 ε} : Set (Fin 3 → ℝ))) :
    (intSupCut ε').Separates x :=
  LinearCut.separates_iff.mpr <|
    convexHull_triple_strict_gt (by rw [dot_fin3]; simp; linarith)
      (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith) x hx
/-- For admissible `eps`, `intSupCut (eps (n + 1))` strictly separates the new facet of
`objParalCut (eps n)`. -/
theorem intSupCut_succ_separates_objParalCut_newFacet {eps : ℕ → ℝ} (heps : IsValidEpsSeq eps)
    (n : ℕ) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ
      ({opcVertex1 (eps n), opcVertex2 (eps n), opcVertex3 (eps n)} : Set (Fin 3 → ℝ))) :
    (intSupCut (eps (n + 1))).Separates x :=
  intSupCut_separates_objParalCut_newFacet (heps.pos n)
    (by linarith [heps.pos n, heps.strictMono (Nat.lt_succ_self n)]) hx
/-- Whenever `ε < ε'`, `objParalCut ε'` strictly separates the new facet of `objParalCut ε`. -/
theorem objParalCut_separates_objParalCut_newFacet {ε ε' : ℝ} (hε : ε < ε') {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ ({opcVertex1 ε, opcVertex2 ε, opcVertex3 ε} : Set (Fin 3 → ℝ))) :
    (objParalCut ε').Separates x :=
  LinearCut.separates_iff.mpr <|
    convexHull_triple_strict_gt (by rw [dot_fin3]; simp; linarith)
      (by rw [dot_fin3]; simp; linarith) (by rw [dot_fin3]; simp; linarith) x hx

end DominatedFacets

end Papers.arxiv_2202_10962
