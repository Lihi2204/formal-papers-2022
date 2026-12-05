module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Osajda, Piotr Przytycki, "Coxeter
   groups are biautomatic", arXiv:2206.07804, https://arxiv.org/abs/2206.07804. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07804.VoraciousProjection

import PaperLib.Combinatorics.CoxeterPoset.ChamberInterval
import PaperLib.GroupTheory.Coxeter.DihedralArtin
import PaperLib.GroupTheory.Coxeter.ParallelWall
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Nth
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Bounding the Voracious Projection

This module formalizes Section 4 of Damian Osajda and Piotr Przytycki,
*"Coxeter groups are biautomatic"* (`arXiv:2206.07804`):

* `parallel_wall_theorem` (**Theorem 4.2**, ): the Brink–Howlett Parallel
  Wall Theorem bounding the Cayley distance from `g` to any wall not separated from `g` by another
  wall.
* `exists_rightWeakLE_dist_le_wallSeparatesVertices` (**Lemma 4.3**, ): for every
  `g : W` and every minimal wall `r ∈ cs.minimalWalls g`, there exists `h : W` with
  `cs.RightWeakLE h g`, `cs.cayleyGraph.dist h g ≤ C₀`, and `cs.WallSeparatesVertices r h g`, for a
  uniform constant `C₀` depending only on `(W, S)`.
* `exists_bound_length_voraciousProjection_inv_mul` (**Proposition 4.1**, ):
  there exists a uniform constant `C : ℕ` with `cs.length ((voraciousProjection cs g)⁻¹ * g) ≤ C`
  for all `g : W`.

## Source correspondence

* Section 4 (`sec:bound`), Theorem 4.2: `parallel_wall_theorem`.
* Section 4 (`sec:bound`), Lemma 4.3:
  `exists_rightWeakLE_dist_le_wallSeparatesVertices`.
* Section 4 (`sec:bound`), Proposition 4.1:
  `exists_bound_length_voraciousProjection_inv_mul`.
-/

public section

namespace Papers.arxiv_2206_07804

section BoundedProjection

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Theorem 4.2 (, Brink–Howlett Parallel Wall Theorem)**: for a Coxeter
system `(W, S)` of finite rank, there exists `Q : ℕ` (namely `cs.parallelWallBound`) such that for
every `g : W` and every reflection `r : W` whose wall is at vertex distance `> Q` from `g` in the
Cayley graph `cs.cayleyGraph`, some wall `q` separates `g` from `r`. -/
theorem parallel_wall_theorem [Finite B] :
    ∃ Q : ℕ, ∀ (g r : W), cs.IsReflection r → Q < cs.wallVertexDist g r →
      ∃ q : W, cs.WallSeparatesFromWall q g r := by
  refine ⟨cs.parallelWallBound, fun g r hr hgt ↦ ?_⟩
  apply cs.exists_wallSeparatesFromWall_of_wallDist_gt hr
  have hgt' : (cs.parallelWallBound : ℝ) < (cs.wallVertexDist g r : ℝ) := by exact_mod_cast hgt
  change (cs.parallelWallBound : ℝ) + (1 / 2 : ℝ) < (cs.wallVertexDist g r : ℝ) + (1 / 2 : ℝ)
  linarith

/-! ### Dual-representation and Tits-cone finiteness lemmas for Lemma 4.3 -/

private noncomputable def sumDual {B : Type*} : Module.Dual ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ))

private lemma sumDual_apply [Fintype B] (v : B →₀ ℝ) : sumDual v = ∑ b : B, v b := by
  simp [sumDual, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

private lemma sumDual_single (i : B) : sumDual (Finsupp.single i 1) = 1 := by
  simp [sumDual]

private lemma sumDual_mem_openFundamentalChamber :
    (sumDual : Module.Dual ℝ (B →₀ ℝ)) ∈ cs.openFundamentalChamber := by
  rw [cs.mem_openFundamentalChamber]
  intro i
  simp [sumDual]

private lemma one_le_sumDual_of_mem_posGeometricRoots [Finite B] {β : B →₀ ℝ}
    (hβ : β ∈ cs.posGeometricRoots) : 1 ≤ sumDual β := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  have hβ_pos : 0 < β := (cs.mem_posGeometricRoots.mp hβ).2
  have hβ_nonneg : ∀ b : B, 0 ≤ β b := fun b ↦ Finsupp.le_def.mp hβ_pos.le b
  have hform_one : M.geometricForm β β = 1 :=
    cs.geometricForm_self_of_mem_geometricRoots (cs.posGeometricRoots_subset_geometricRoots hβ)
  have hβ_eq : β = ∑ i : B, β i • Finsupp.single i (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.univ_sum_single β]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hform_expand : M.geometricForm β β =
      ∑ i : B, ∑ j : B, β i * β j * -Real.cos (Real.pi / (M i j : ℝ)) := by
    conv_lhs => rw [hβ_eq]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      M.geometricForm_single_single]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [M.symmetric i j]
    ring
  have hle_prod : M.geometricForm β β ≤ (∑ i : B, β i) * (∑ j : B, β j) := by
    rw [hform_expand, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hcos : -Real.cos (Real.pi / (M i j : ℝ)) ≤ 1 := by
      have := Real.neg_one_le_cos (Real.pi / (M i j : ℝ))
      linarith
    have hnn : 0 ≤ β i * β j := mul_nonneg (hβ_nonneg i) (hβ_nonneg j)
    nlinarith
  rw [hform_one] at hle_prod
  rw [sumDual_apply]
  have hsum_nn : 0 ≤ ∑ i : B, β i := Finset.sum_nonneg fun i _ ↦ hβ_nonneg i
  nlinarith

private lemma sum_abs_geometricReflection_le [Fintype B] (j : B) (v : B →₀ ℝ) :
    ∑ b : B, |M.geometricReflection j v b| ≤ 3 * ∑ b : B, |v b| := by
  classical
  have hform_le : |M.geometricForm (Finsupp.single j 1) v| ≤ ∑ k : B, |v k| := by
    have hv_eq : v = ∑ k : B, v k • Finsupp.single k (1 : ℝ) := by
      conv_lhs => rw [← Finsupp.univ_sum_single v]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hform_eq : M.geometricForm (Finsupp.single j 1) v =
        ∑ k : B, v k * -Real.cos (Real.pi / (M j k : ℝ)) := by
      conv_lhs => rw [hv_eq]
      simp only [map_sum, map_smul, smul_eq_mul, M.geometricForm_single_single]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hform_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_neg]
    have hcos_le : |Real.cos (Real.pi / (M j k : ℝ))| ≤ 1 := Real.abs_cos_le_one _
    exact mul_le_of_le_one_right (abs_nonneg _) hcos_le
  have hterm : ∀ b : B, |M.geometricReflection j v b| ≤
      |v b| + 2 * |M.geometricForm (Finsupp.single j 1) v| *
        (Finsupp.single j (1 : ℝ) b) := by
    intro b
    rw [M.geometricReflection_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hbj : b = j
    · subst hbj
      simp only [Finsupp.single_eq_same, mul_one]
      calc
        |v b - 2 * M.geometricForm (Finsupp.single b 1) v|
            ≤ |v b| + |2 * M.geometricForm (Finsupp.single b 1) v| := abs_sub _ _
        _ = |v b| + 2 * |M.geometricForm (Finsupp.single b 1) v| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · rw [Finsupp.single_eq_of_ne hbj]
      simp
  calc
    ∑ b : B, |M.geometricReflection j v b|
        ≤ ∑ b : B, (|v b| + 2 * |M.geometricForm (Finsupp.single j 1) v| *
            (Finsupp.single j (1 : ℝ) b)) := Finset.sum_le_sum fun b _ ↦ hterm b
    _ = (∑ b : B, |v b|) + 2 * |M.geometricForm (Finsupp.single j 1) v| *
          ∑ b : B, (Finsupp.single j (1 : ℝ) b) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∑ b : B, |v b|) + 2 * |M.geometricForm (Finsupp.single j 1) v| := by
        simp
    _ ≤ (∑ b : B, |v b|) + 2 * ∑ b : B, |v b| := by linarith
    _ = 3 * ∑ b : B, |v b| := by ring

private lemma sum_abs_geometricRepresentation_le [Fintype B] (w : W) (v : B →₀ ℝ) :
    ∑ b : B, |cs.geometricRepresentation w v b| ≤ (3 : ℝ) ^ (cs.length w) * ∑ b : B, |v b| := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [hω.eq]
  clear hω
  induction ω with
  | nil => simp
  | cons j l ih =>
    rw [cs.wordProd_cons, List.length_cons, map_mul, mul_apply_eq_comp,
      cs.geometricRepresentation_simple]
    calc
      ∑ b : B, |M.geometricReflection j (cs.geometricRepresentation (cs.wordProd l) v) b|
          ≤ 3 * ∑ b : B, |cs.geometricRepresentation (cs.wordProd l) v b| :=
        sum_abs_geometricReflection_le j _
      _ ≤ 3 * ((3 : ℝ) ^ l.length * ∑ b : B, |v b|) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (3 : ℝ) ^ (l.length + 1) * ∑ b : B, |v b| := by
        rw [pow_succ']; ring

private lemma abs_dualRepresentation_single_le_of_wallVertexDist_le [Finite B]
    {g : W} {s : B} {Q : ℕ} (hdist : cs.wallVertexDist g (cs.simple s) ≤ Q) :
    |(cs.dualRepresentation g sumDual) (Finsupp.single s 1)| ≤ (3 : ℝ) ^ Q := by
  let _ : Fintype B := Fintype.ofFinite B
  let S_d := {d : ℕ | ∃ e ∈ cs.wallEdges (cs.simple s), ∃ u ∈ e, cs.cayleyGraph.dist g u = d}
  have hne : S_d.Nonempty := by
    refine ⟨cs.cayleyGraph.dist g 1, s(1, cs.simple s), ?_, 1, Sym2.mem_mk_left _ _, rfl⟩
    exact cs.pair_mem_wallEdges_iff.mpr ⟨cs.isReflection_simple s, s, by simp, by simp⟩
  have hmem : cs.wallVertexDist g (cs.simple s) ∈ S_d := by
    rw [cs.wallVertexDist_def]
    exact Nat.sInf_mem hne
  obtain ⟨e, he, u, hu, hdu⟩ := hmem
  induction e using Sym2.ind with | _ x y =>
  obtain ⟨_, i, rfl, h_eq⟩ := (cs.pair_mem_wallEdges_iff).mp he
  have hu_conj : u * cs.simple i * u⁻¹ = cs.simple s := by
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact h_eq.symm
    · calc
        (x * cs.simple i) * cs.simple i * (x * cs.simple i)⁻¹
            = x * (cs.simple i * cs.simple i) * (cs.simple i * x⁻¹) := by
          simp [mul_assoc, mul_inv_rev]
        _ = x * cs.simple i * x⁻¹ := by
          rw [cs.simple_mul_simple_self, mul_one, mul_assoc]
        _ = cs.simple s := h_eq.symm
  have hlen_ug : cs.length (u⁻¹ * g) ≤ Q := by
    rw [← cs.cayleyGraph_dist_eq_length u g, SimpleGraph.dist_comm, hdu]
    exact hdist
  have hroot_eq : cs.geometricRepresentation u (Finsupp.single i 1) = Finsupp.single s 1 ∨
      cs.geometricRepresentation u (Finsupp.single i 1) = -Finsupp.single s 1 := by
    have href : (cs.reflectionOfPosRoot
        ⟨Finsupp.single s 1, cs.single_mem_posGeometricRoots s⟩).1 =
        u * (cs.reflectionOfPosRoot
          ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩).1 * u⁻¹ := by
      rw [cs.reflectionOfPosRoot_single, cs.reflectionOfPosRoot_single]
      exact hu_conj.symm
    have hmem_gr : cs.geometricRepresentation u (Finsupp.single i 1) ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff u).mpr
        (cs.single_mem_geometricRoots i)
    rcases cs.pos_or_neg_of_mem_geometricRoots hmem_gr with hp | hn
    · left
      have hp_mem : cs.geometricRepresentation u (Finsupp.single i 1) ∈ cs.posGeometricRoots :=
        cs.mem_posGeometricRoots.mpr ⟨hmem_gr, hp⟩
      have hrefl_u : (cs.reflectionOfPosRoot ⟨_, hp_mem⟩ : W) = u * cs.simple i * u⁻¹ :=
        cs.reflectionOfPosRoot_coe_of_eq (β := ⟨_, hp_mem⟩) rfl
      have href' : (cs.reflectionOfPosRoot
          ⟨Finsupp.single s 1, cs.single_mem_posGeometricRoots s⟩ : W) = u * cs.simple i * u⁻¹ := by
        rw [cs.reflectionOfPosRoot_single]
        exact hu_conj.symm
      have hinj := cs.reflectionOfPosRoot.injective (Subtype.ext (href'.trans hrefl_u.symm))
      exact (congrArg Subtype.val hinj).symm
    · right
      have hneg_pos :
          -cs.geometricRepresentation u (Finsupp.single i 1) ∈ cs.posGeometricRoots := by
        rw [cs.neg_mem_posGeometricRoots_iff, cs.mem_negGeometricRoots]
        exact ⟨hmem_gr, hn⟩
      have hneg_eq : cs.geometricRepresentation (u * cs.simple i) (Finsupp.single i 1) =
          -cs.geometricRepresentation u (Finsupp.single i 1) :=
        cs.geometricRepresentation_mul_simple_single u i
      have hrefl_u : (cs.reflectionOfPosRoot ⟨_, hneg_pos⟩ : W) =
          (u * cs.simple i) * cs.simple i * (u * cs.simple i)⁻¹ :=
        cs.reflectionOfPosRoot_coe_of_eq (β := ⟨_, hneg_pos⟩) hneg_eq
      have href2 : (cs.reflectionOfPosRoot
          ⟨Finsupp.single s 1, cs.single_mem_posGeometricRoots s⟩ : W) =
          (u * cs.simple i) * cs.simple i * (u * cs.simple i)⁻¹ := by
        rw [cs.reflectionOfPosRoot_single, ← hu_conj]
        calc
          u * cs.simple i * u⁻¹ = u * (cs.simple i * cs.simple i * cs.simple i) * u⁻¹ := by
            rw [cs.simple_mul_simple_self, one_mul]
          _ = (u * cs.simple i) * cs.simple i * (u * cs.simple i)⁻¹ := by
            simp [mul_assoc, mul_inv_rev]
      have hinj := cs.reflectionOfPosRoot.injective (Subtype.ext (href2.trans hrefl_u.symm))
      have hval : Finsupp.single s 1 = -cs.geometricRepresentation u (Finsupp.single i 1) :=
        congrArg Subtype.val hinj
      calc
        cs.geometricRepresentation u (Finsupp.single i 1)
            = -(-cs.geometricRepresentation u (Finsupp.single i 1)) := (neg_neg _).symm
        _ = -Finsupp.single s 1 := congrArg Neg.neg hval.symm
  have habs_eq : |(cs.dualRepresentation g sumDual) (Finsupp.single s 1)| =
      |(cs.dualRepresentation (u⁻¹ * g) sumDual) (Finsupp.single i 1)| := by
    rw [cs.dualRepresentation_apply, cs.dualRepresentation_apply, mul_inv_rev, inv_inv, map_mul,
      mul_apply_eq_comp]
    rcases hroot_eq with hpos | hneg
    · rw [← hpos]
    · have hpos' : cs.geometricRepresentation u (-Finsupp.single i 1) = Finsupp.single s 1 := by
        rw [map_neg, hneg, neg_neg]
      rw [← hpos']
      simp only [map_neg, abs_neg]
  rw [habs_eq, cs.dualRepresentation_apply, sumDual_apply]
  calc
    |∑ b : B, cs.geometricRepresentation (u⁻¹ * g)⁻¹ (Finsupp.single i 1) b|
        ≤ ∑ b : B, |cs.geometricRepresentation (u⁻¹ * g)⁻¹ (Finsupp.single i 1) b| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (3 : ℝ) ^ (cs.length (u⁻¹ * g)⁻¹) * ∑ b : B, |(Finsupp.single i (1 : ℝ)) b| :=
      sum_abs_geometricRepresentation_le cs (u⁻¹ * g)⁻¹ (Finsupp.single i 1)
    _ = (3 : ℝ) ^ (cs.length (u⁻¹ * g)) * 1 := by
      rw [cs.length_inv, Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    _ ≤ (3 : ℝ) ^ Q := by
      rw [mul_one]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hlen_ug

private lemma det_geometricRepresentation_abs_eq_one (w : W) :
    |LinearMap.det (cs.geometricRepresentation w)| = 1 := by
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced w
  induction ω with
  | nil => simp
  | cons i l ih =>
    rw [cs.wordProd_cons, map_mul, Module.End.mul_eq_comp, LinearMap.det_comp, abs_mul, ih,
      mul_one, cs.geometricRepresentation_simple]
    have hsq : (LinearMap.det (M.geometricReflection i)) ^ 2 = 1 := by
      rw [sq, ← map_mul, M.geometricReflection_mul_self, map_one]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · rw [h1, abs_one]
    · rw [hm1, abs_neg, abs_one]

section MatrixCompactness

open scoped Matrix.Norms.Elementwise

private lemma finite_setOf_abs_dualRepresentation_le [Finite B] (C : ℝ) :
    {w : W | ∀ b : B, |(cs.dualRepresentation w sumDual) (Finsupp.single b 1)| ≤ C}.Finite := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  by_contra hinf
  have hinf' : Set.Infinite
      {w : W | ∀ b : B, |(cs.dualRepresentation w sumDual) (Finsupp.single b 1)| ≤ C} := hinf
  let emb := hinf'.natEmbedding
  let g : ℕ → W := fun k ↦ (emb k).1
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ emb.injective (Subtype.ext h)
  have hg_mem : ∀ k : ℕ, ∀ b : B,
      |(cs.dualRepresentation (g k) sumDual) (Finsupp.single b 1)| ≤ C := fun k ↦ (emb k).2
  let basisB : Module.Basis B ℝ (B →₀ ℝ) := Finsupp.basisSingleOne
  let A : ℕ → Matrix B B ℝ := fun k ↦
    LinearMap.toMatrix basisB basisB (cs.geometricRepresentation (g k)⁻¹)
  have hA_apply : ∀ k a b, A k a b =
      (cs.geometricRepresentation (g k)⁻¹ (Finsupp.single b 1)) a := by
    intro k a b
    simp [A, basisB, LinearMap.toMatrix_apply]
  have hA_bound : ∀ k : ℕ, A k ∈ Metric.closedBall (0 : Matrix B B ℝ) (max C 0) := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (le_max_right C 0)]
    intro a b
    rw [Real.norm_eq_abs, hA_apply]
    let β := cs.geometricRepresentation (g k)⁻¹ (Finsupp.single b 1)
    have hβ_mem : β ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff (g k)⁻¹).mpr
        (cs.single_mem_geometricRoots b)
    have hsum_le : ∑ a' : B, |β a'| ≤ C := by
      rcases cs.pos_or_neg_of_mem_geometricRoots hβ_mem with hp | hn
      · have hnn : ∀ a' : B, 0 ≤ β a' := fun a' ↦ Finsupp.le_def.mp hp.le a'
        have habs_eq : ∑ a' : B, |β a'| =
            |(cs.dualRepresentation (g k) sumDual) (Finsupp.single b 1)| := by
          rw [cs.dualRepresentation_apply, sumDual_apply]
          have h1 : ∑ a' : B, |β a'| = ∑ a' : B, β a' :=
            Finset.sum_congr rfl fun a' _ ↦ abs_of_nonneg (hnn a')
          rw [h1, abs_of_nonneg (Finset.sum_nonneg fun a' _ ↦ hnn a')]
        rw [habs_eq]
        exact hg_mem k b
      · have hnp : ∀ a' : B, β a' ≤ 0 := fun a' ↦ Finsupp.le_def.mp hn.le a'
        have habs_eq : ∑ a' : B, |β a'| =
            |(cs.dualRepresentation (g k) sumDual) (Finsupp.single b 1)| := by
          rw [cs.dualRepresentation_apply, sumDual_apply]
          have h1 : ∑ a' : B, |β a'| = -∑ a' : B, β a' := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun a' _ ↦ abs_of_nonpos (hnp a')
          rw [h1, abs_of_nonpos (Finset.sum_nonpos fun a' _ ↦ hnp a')]
        rw [habs_eq]
        exact hg_mem k b
    have ha_le : |β a| ≤ ∑ a' : B, |β a'| :=
      Finset.single_le_sum (fun a' _ ↦ abs_nonneg (β a')) (Finset.mem_univ a)
    exact (ha_le.trans hsum_le).trans (le_max_left C 0)
  obtain ⟨A_lim, _, ψ, hψ_mono, hψ_tendsto⟩ :=
    (isCompact_closedBall (0 : Matrix B B ℝ) (max C 0)).tendsto_subseq hA_bound
  have hdet_one : ∀ k : ℕ, |(A (ψ k)).det| = 1 := by
    intro k
    rw [LinearMap.det_toMatrix]
    exact det_geometricRepresentation_abs_eq_one cs (g (ψ k))⁻¹
  have hdet_tendsto : Filter.Tendsto (fun k ↦ |(A (ψ k)).det|) Filter.atTop
      (nhds |A_lim.det|) :=
    (continuous_abs.comp (Continuous.matrix_det continuous_id)).continuousAt.tendsto.comp
      hψ_tendsto
  have hdet_const : Filter.Tendsto (fun k ↦ |(A (ψ k)).det|) Filter.atTop (nhds 1) := by
    simp [hdet_one]
  have hdet_lim : |A_lim.det| = 1 := tendsto_nhds_unique hdet_tendsto hdet_const
  have hunit_det : IsUnit A_lim.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, abs_zero] at hdet_lim
    norm_num at hdet_lim
  have hinv_eq_adj : ∀ X : Matrix B B ℝ, IsUnit X.det → X⁻¹ = X.det⁻¹ • X.adjugate := by
    intro X _
    rw [Matrix.inv_def, Ring.inverse_eq_inv' (G₀ := ℝ)]
  have hinv_cont : ContinuousAt (fun X : Matrix B B ℝ ↦ X.det⁻¹ • X.adjugate) A_lim := by
    have hdet_ne : A_lim.det ≠ 0 := hunit_det.ne_zero
    exact ((Continuous.matrix_det continuous_id).continuousAt.inv₀ hdet_ne).smul
      (Continuous.matrix_adjugate continuous_id).continuousAt
  have hinv_tendsto : Filter.Tendsto (fun k ↦ (A (ψ k))⁻¹) Filter.atTop (nhds A_lim⁻¹) := by
    have hev : ∀ᶠ k in Filter.atTop,
        (A (ψ k))⁻¹ = (A (ψ k)).det⁻¹ • (A (ψ k)).adjugate := by
      refine Filter.Eventually.of_forall fun k ↦ hinv_eq_adj (A (ψ k)) ?_
      rw [isUnit_iff_ne_zero]
      intro h0
      have h1 := hdet_one k
      rw [h0, abs_zero] at h1
      norm_num at h1
    rw [hinv_eq_adj A_lim hunit_det]
    exact (hinv_cont.tendsto.comp hψ_tendsto).congr' (hev.mono fun _ h ↦ h.symm)
  have hψ_succ : Filter.Tendsto (fun k ↦ A (ψ (k + 1))) Filter.atTop (nhds A_lim) :=
    hψ_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
  have hprod_tendsto : Filter.Tendsto (fun k ↦ A (ψ (k + 1)) * (A (ψ k))⁻¹) Filter.atTop
      (nhds 1) := by
    have hmul := hψ_succ.mul hinv_tendsto
    rwa [Matrix.mul_nonsing_inv A_lim hunit_det] at hmul
  have hdiag_ev : ∀ i : B, ∀ᶠ k in Filter.atTop,
      (0 : ℝ) < (A (ψ (k + 1)) * (A (ψ k))⁻¹) i i := by
    intro i
    have hcont_ii : Continuous (fun X : Matrix B B ℝ ↦ X i i) :=
      continuous_apply_apply i i
    have hcoord : Filter.Tendsto (fun k ↦ (A (ψ (k + 1)) * (A (ψ k))⁻¹) i i)
        Filter.atTop (nhds ((1 : Matrix B B ℝ) i i)) :=
      hcont_ii.continuousAt.tendsto.comp hprod_tendsto
    rw [Matrix.one_apply_eq] at hcoord
    exact hcoord.eventually (Ioi_mem_nhds zero_lt_one)
  obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr hdiag_ev).exists
  let u := (g (ψ (k + 1)))⁻¹ * g (ψ k)
  have hAu_eq : A (ψ (k + 1)) * (A (ψ k))⁻¹ =
      LinearMap.toMatrix basisB basisB (cs.geometricRepresentation u) := by
    have hdet_k : IsUnit (A (ψ k)).det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have h1 := hdet_one k
      rw [h0, abs_zero] at h1
      norm_num at h1
    have hunit_k : IsUnit (A (ψ k)) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet_k
    have hinv_k : (A (ψ k))⁻¹ =
        LinearMap.toMatrix basisB basisB (cs.geometricRepresentation (g (ψ k))) := by
      apply hunit_k.mul_left_cancel
      rw [Matrix.mul_nonsing_inv _ hdet_k, ← LinearMap.toMatrix_mul,
        ← map_mul, inv_mul_cancel, map_one, LinearMap.toMatrix_one]
    rw [hinv_k, ← LinearMap.toMatrix_mul, ← map_mul]
  have hu_one : u = 1 := by
    by_contra hu_ne
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hu_ne
    have hneg : cs.geometricRepresentation u (Finsupp.single i 1) < 0 :=
      (cs.geometricRepresentation_single_neg_iff u i).mpr hi
    have hle0 : (cs.geometricRepresentation u (Finsupp.single i 1)) i ≤ 0 :=
      Finsupp.le_def.mp hneg.le i
    have hgt0 := hk i
    rw [hAu_eq, LinearMap.toMatrix_apply] at hgt0
    change (0 : ℝ) < (cs.geometricRepresentation u (Finsupp.single i 1)) i at hgt0
    linarith
  have hgk_eq : g (ψ (k + 1)) = g (ψ k) := inv_mul_eq_one.mp hu_one
  have hne_succ : k + 1 ≠ k := Nat.succ_ne_self k
  exact hne_succ (hψ_mono.injective (hg_inj hgk_eq))

end MatrixCompactness

private lemma exists_strictMono_norm_ge {E : Type*} [SeminormedAddCommGroup E] (φ : ℕ → E)
    (hunbdd : ∀ C : ℝ, ∃ k : ℕ, C < ‖φ k‖) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, (k + 1 : ℝ) ≤ ‖φ (ψ k)‖ := by
  have hex : ∀ (B_nat : ℕ) (C : ℝ), ∃ m : ℕ, B_nat ≤ m ∧ C ≤ ‖φ m‖ := by
    intro B_nat C
    have hbd_fin : ∀ N : ℕ, ∃ M_max : ℝ, C ≤ M_max ∧ ∀ j < N, ‖φ j‖ ≤ M_max := by
      intro N
      induction N with
      | zero => exact ⟨C, le_rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
      | succ N ih =>
        obtain ⟨M_prev, hCM, hle_prev⟩ := ih
        refine ⟨max M_prev ‖φ N‖, hCM.trans (le_max_left _ _), fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact (hle_prev j hlt).trans (le_max_left _ _)
        · exact le_max_right _ _
    obtain ⟨M_max, hCM, hle_fin⟩ := hbd_fin B_nat
    obtain ⟨m, hm⟩ := hunbdd M_max
    refine ⟨m, ?_, hCM.trans hm.le⟩
    by_contra hlt
    push Not at hlt
    have := hle_fin m hlt
    linarith
  let step : ℕ → {p : ℕ // (0 : ℝ) ≤ ‖φ p‖} := fun k ↦
    Nat.rec ⟨(hex 0 1).choose, norm_nonneg _⟩
      (fun n prev ↦ ⟨(hex (prev.1 + 1) (n + 2 : ℝ)).choose, norm_nonneg _⟩) k
  refine ⟨fun k ↦ (step k).1, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
  · exact (hex ((step k).1 + 1) (k + 2 : ℝ)).choose_spec.1
  · cases k with
    | zero =>
      simpa [step] using (hex 0 1).choose_spec.2
    | succ n =>
      have h := (hex ((step n).1 + 1) (n + 2 : ℝ)).choose_spec.2
      have heq : ((n : ℝ) + 1 + 1) = (n + 2 : ℝ) := by ring
      simpa [step, heq] using h

private lemma mapDomain_univ_sum_single {I B : Type*} [Fintype I]
    (f : I → B) (α : I →₀ ℝ) :
    α.mapDomain f = ∑ j : I, α j • Finsupp.single (f j) (1 : ℝ) := by
  classical
  have h1 : α = ∑ j : I, α j • Finsupp.single j (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.univ_sum_single α]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [h1]
  have hadd : ∀ s : Finset I,
      (∑ j ∈ s, α j • Finsupp.single j (1 : ℝ)).mapDomain f =
        ∑ j ∈ s, α j • Finsupp.single (f j) (1 : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih =>
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs, Finsupp.mapDomain_add,
        Finsupp.mapDomain_smul, Finsupp.mapDomain_single, ih]
  exact hadd Finset.univ

private lemma sumDual_mapDomain {I : Type*} [Finite I] (f : I → B) (v : I →₀ ℝ) :
    sumDual (v.mapDomain f) = sumDual v := by
  let _ : Fintype I := Fintype.ofFinite I
  rw [mapDomain_univ_sum_single f v, map_sum]
  simp only [map_smul, smul_eq_mul, sumDual_single, mul_one]
  exact (sumDual_apply v).symm

private lemma isLeftDescent_iff_isRightDescent_inv (w : W) (i : B) :
    cs.IsLeftDescent w i ↔ cs.IsRightDescent w⁻¹ i := by
  rw [cs.isLeftDescent_iff, cs.isRightDescent_iff, cs.length_inv,
    ← cs.length_inv (cs.simple i * w), mul_inv_rev, cs.inv_simple]

private lemma geometricRepresentation_parabolicHom_mapDomain (I : Set B)
    (z : (M.restrict I).Group) (v : I →₀ ℝ) :
    let cs_I := (M.restrict I).toCoxeterSystem
    let ι := cs_I.parabolicHom cs (f := Subtype.val) (fun _ _ ↦ rfl)
    cs.geometricRepresentation (ι z) (v.mapDomain Subtype.val) =
      (cs_I.geometricRepresentation z v).mapDomain Subtype.val := by
  intro cs_I ι
  obtain ⟨ω, -, rfl⟩ := cs_I.exists_isReduced z
  induction ω with
  | nil => simp [ι]
  | cons j l ih =>
    have hsimp : ι (cs_I.simple j) = cs.simple j.1 :=
      CoxeterSystem.parabolicHom_simple cs_I (cs' := cs) (f := Subtype.val) (fun _ _ ↦ rfl) j
    rw [cs_I.wordProd_cons, map_mul, hsimp, map_mul, mul_apply_eq_comp,
      map_mul, mul_apply_eq_comp, ih, cs.geometricRepresentation_simple,
      cs_I.geometricRepresentation_simple]
    exact (CoxeterMatrix.mapDomain_geometricReflection (M := M.restrict I) (M' := M)
      (f := Subtype.val) (fun _ _ ↦ rfl) j
      (cs_I.geometricRepresentation (cs_I.wordProd l) v)).symm

private lemma dualRepresentation_parabolicHom_single (I : Set B) [Finite I]
    (z : (M.restrict I).Group) (j : I) :
    let cs_I := (M.restrict I).toCoxeterSystem
    let ι := cs_I.parabolicHom cs (f := Subtype.val) (fun _ _ ↦ rfl)
    (cs_I.dualRepresentation z sumDual) (Finsupp.single j 1) =
      (cs.dualRepresentation (ι z) sumDual) (Finsupp.single j.1 1) := by
  intro cs_I ι
  let _ : Fintype I := Fintype.ofFinite I
  rw [cs_I.dualRepresentation_apply, cs.dualRepresentation_apply, ← map_inv,
    ← Finsupp.mapDomain_single, geometricRepresentation_parabolicHom_mapDomain,
    sumDual_mapDomain]

private lemma geometricRepresentation_parabolic_single_of_notMem {I : Set B}
    {u : W} (hu : u ∈ cs.parabolic I) {t : B} (ht : t ∉ I) :
    (cs.geometricRepresentation u (Finsupp.single t 1)) t = 1 ∧
      ∀ b : B, b ∉ insert t I → (cs.geometricRepresentation u (Finsupp.single t 1)) b = 0 := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hu
  clear hu
  induction ω with
  | nil =>
    refine ⟨by simp, fun b hb ↦ ?_⟩
    simp only [Set.mem_insert_iff, not_or] at hb
    rw [cs.wordProd_nil, map_one, one_apply_eq_self, Finsupp.single_eq_of_ne hb.1]
  | cons j l ih =>
    have hj : j ∈ I := hω j (by simp)
    have hjt : t ≠ j := fun h ↦ ht (h ▸ hj)
    obtain ⟨iht, ihb⟩ := ih fun b hb ↦ hω b (by simp [hb])
    rw [cs.wordProd_cons, map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple]
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rw [M.geometricReflection_apply_apply_of_ne hjt, iht]
    · simp only [Set.mem_insert_iff, not_or] at hb
      have hbj : b ≠ j := fun h ↦ hb.2 (h ▸ hj)
      rw [M.geometricReflection_apply_apply_of_ne hbj]
      exact ihb b (by simp [hb.1, hb.2])

private lemma finite_group_setOf_abs_dualRepresentation_single_le_of_one_le :
    ∀ (n : ℕ) {B : Type*} [Fintype B] (M : CoxeterMatrix B),
      Fintype.card B ≤ n → ∀ (s : B) (M₀ : ℝ),
        let cs := M.toCoxeterSystem
        {w : M.Group | |(cs.dualRepresentation w sumDual) (Finsupp.single s 1)| ≤ M₀ ∧
          ∀ t : B, t ≠ s → 1 ≤ (cs.dualRepresentation w sumDual) (Finsupp.single t 1)}.Finite
  | 0, B, _, M, hcard, s, _ => by
    have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨s⟩
    omega
  | n + 1, B, _, M, hcard, s, M₀ => by
    classical
    intro cs
    by_contra hinf
    have hinf' : Set.Infinite {w : M.Group |
        |(cs.dualRepresentation w sumDual) (Finsupp.single s 1)| ≤ M₀ ∧
        ∀ t : B, t ≠ s → 1 ≤ (cs.dualRepresentation w sumDual) (Finsupp.single t 1)} := hinf
    let emb := hinf'.natEmbedding
    let g : ℕ → M.Group := fun k ↦ (emb k).1
    have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ emb.injective (Subtype.ext h)
    have hg_s : ∀ k : ℕ, |(cs.dualRepresentation (g k) sumDual) (Finsupp.single s 1)| ≤ M₀ :=
      fun k ↦ (emb k).2.1
    have hg_t : ∀ (k : ℕ) {t : B}, t ≠ s →
        1 ≤ (cs.dualRepresentation (g k) sumDual) (Finsupp.single t 1) :=
      fun k t hts ↦ (emb k).2.2 t hts
    let φ : ℕ → (B → ℝ) := fun k b ↦ (cs.dualRepresentation (g k) sumDual) (Finsupp.single b 1)
    by_cases hbdd : ∃ C : ℝ, ∀ k : ℕ, ‖φ k‖ ≤ C
    · obtain ⟨C, hC⟩ := hbdd
      have hsub : Set.range g ⊆
          {w : M.Group |
            ∀ b : B, |(cs.dualRepresentation w sumDual) (Finsupp.single b 1)| ≤ C} := by
        rintro _ ⟨k, rfl⟩ b
        have hb : |φ k b| ≤ ‖φ k‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (φ k) b
        exact hb.trans (hC k)
      exact Set.infinite_range_of_injective hg_inj
        ((finite_setOf_abs_dualRepresentation_le cs C).subset hsub)
    · push Not at hbdd
      obtain ⟨ψ, hψ_mono, hψ_norm⟩ := exists_strictMono_norm_ge φ hbdd
      let η : ℕ → (B → ℝ) := fun k ↦ ‖φ (ψ k)‖⁻¹ • φ (ψ k)
      have hη_sphere : ∀ k : ℕ, η k ∈ Metric.sphere (0 : B → ℝ) 1 := by
        intro k
        have hpos : 0 < ‖φ (ψ k)‖ := lt_of_lt_of_le (by positivity) (hψ_norm k)
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      obtain ⟨η_star, hη_star_mem, ρ, hρ_mono, hρ_tendsto⟩ :=
        (isCompact_sphere (0 : B → ℝ) 1).tendsto_subseq hη_sphere
      have hη_star_s : η_star s = 0 := by
        have hcoord : Filter.Tendsto (fun k ↦ (η (ρ k)) s) Filter.atTop (nhds (η_star s)) :=
          (continuous_apply s).continuousAt.tendsto.comp hρ_tendsto
        have hzero : Filter.Tendsto (fun k ↦ (η (ρ k)) s) Filter.atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (g := fun k : ℕ ↦ max M₀ 0 / ((k : ℝ) + 1))
            (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
          · have hpos : 0 < ‖φ (ψ (ρ k))‖ := lt_of_lt_of_le (by positivity) (hψ_norm (ρ k))
            have hge : ((k : ℝ) + 1) ≤ ‖φ (ψ (ρ k))‖ := by
              have h1 : (k : ℝ) + 1 ≤ (ρ k : ℝ) + 1 := by
                have := hρ_mono.id_le k
                exact_mod_cast Nat.add_le_add_right this 1
              exact h1.trans (hψ_norm (ρ k))
            simp only [η, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
              abs_of_pos (inv_pos.mpr hpos)]
            calc
              ‖φ (ψ (ρ k))‖⁻¹ * |φ (ψ (ρ k)) s|
                  ≤ ((k : ℝ) + 1)⁻¹ * max M₀ 0 := by
                refine mul_le_mul (inv_anti₀ (by positivity) hge)
                  ((hg_s (ψ (ρ k))).trans (le_max_left M₀ 0)) (abs_nonneg _) (by positivity)
              _ = max M₀ 0 / ((k : ℝ) + 1) := by ring
          · exact tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
        exact tendsto_nhds_unique hcoord hzero
      have hη_star_nonneg : ∀ b : B, 0 ≤ η_star b := by
        intro b
        by_cases hbs : b = s
        · rw [hbs, hη_star_s]
        · have hcoord : Filter.Tendsto (fun k ↦ (η (ρ k)) b) Filter.atTop (nhds (η_star b)) :=
            (continuous_apply b).continuousAt.tendsto.comp hρ_tendsto
          refine ge_of_tendsto' hcoord fun k ↦ ?_
          have hpos : 0 < ‖φ (ψ (ρ k))‖ := lt_of_lt_of_le (by positivity) (hψ_norm (ρ k))
          simp only [η, Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hpos.le) ((by norm_num : (0 : ℝ) ≤ 1).trans (hg_t _ hbs))
      let I : Set B := {b : B | η_star b = 0}
      have hsI : s ∈ I := hη_star_s
      have hI_ne_univ : I ≠ Set.univ := by
        intro huniv
        have hzero : η_star = 0 := by
          ext b
          have hb : b ∈ I := by rw [huniv]; trivial
          exact hb
        rw [mem_sphere_zero_iff_norm, hzero, norm_zero] at hη_star_mem
        norm_num at hη_star_mem
      have hcard_I_lt : Fintype.card I < Fintype.card B := by
        have hsub : (Finset.univ.filter (fun b : B ↦ b ∈ I)) ⊂ Finset.univ := by
          refine ⟨Finset.subset_univ _, fun hsub ↦ hI_ne_univ ?_⟩
          ext b
          simp only [Set.mem_univ, iff_true]
          have hb := hsub (Finset.mem_univ b)
          simpa using hb
        have hc := Finset.card_lt_card hsub
        simpa [Fintype.card_subtype] using hc
      let cs_I := (M.restrict I).toCoxeterSystem
      let ι := cs_I.parabolicHom cs (f := Subtype.val) (fun _ _ ↦ rfl)
      have hrange : ι.range = cs.parabolic I := by
        have h := cs_I.range_parabolicHom (cs' := cs) (f := Subtype.val) (hf := fun _ _ ↦ rfl)
        simpa [ι, Subtype.range_coe_subtype] using h
      have hex_xv : ∀ k : ℕ, ∃ (y : (M.restrict I).Group) (v : M.Group),
          (∀ i ∈ I, ¬ cs.IsLeftDescent v i) ∧ g (ψ (ρ k)) = ι y * v := by
        intro k
        obtain ⟨⟨x, v⟩, ⟨hxP, hv_nd, hxv⟩, _⟩ := cs.existsUnique_mem_parabolic_mul I (g (ψ (ρ k)))
        have hx_range : x ∈ ι.range := hrange ▸ hxP
        obtain ⟨y, rfl⟩ := hx_range
        exact ⟨y, v, hv_nd, hxv⟩
      let y : ℕ → (M.restrict I).Group := fun k ↦ (hex_xv k).choose
      let v : ℕ → M.Group := fun k ↦ (hex_xv k).choose_spec.choose
      have hv_nd : ∀ (k : ℕ), ∀ i ∈ I, ¬ cs.IsLeftDescent (v k) i :=
        fun k ↦ (hex_xv k).choose_spec.choose_spec.1
      have hg_xv : ∀ k : ℕ, g (ψ (ρ k)) = ι (y k) * v k :=
        fun k ↦ (hex_xv k).choose_spec.choose_spec.2
      let s_I : I := ⟨s, hsI⟩
      have hy_mem : ∀ k : ℕ,
          |(cs_I.dualRepresentation (y k) sumDual) (Finsupp.single s_I 1)| ≤ M₀ ∧
            ∀ t_I : I, t_I ≠ s_I →
              1 ≤ (cs_I.dualRepresentation (y k) sumDual) (Finsupp.single t_I 1) := by
        intro k
        have hlen_xv : ∀ u ∈ cs.parabolic I, cs.length (u * v k) = cs.length u + cs.length (v k) :=
          fun u hu ↦ cs.length_mul_of_forall_not_isLeftDescent hu (hv_nd k)
        have hx_par : ι (y k) ∈ cs.parabolic I := hrange ▸ ⟨y k, rfl⟩
        refine ⟨?_, fun t_I hts_I ↦ ?_⟩
        · let α := cs_I.geometricRepresentation (y k)⁻¹ (Finsupp.single s_I 1)
          have hv_ge1 : ∀ j : I,
              1 ≤ (cs.dualRepresentation (v k) sumDual) (Finsupp.single j.1 1) := by
            intro j
            have hpos_j : cs.geometricRepresentation (v k)⁻¹ (Finsupp.single j.1 1) ∈
                cs.posGeometricRoots := by
              rw [cs.geometricRepresentation_single_mem_posGeometricRoots_iff]
              intro hrd
              exact hv_nd k j.1 j.2 ((isLeftDescent_iff_isRightDescent_inv cs (v k) j.1).mpr hrd)
            rw [cs.dualRepresentation_apply]
            exact one_le_sumDual_of_mem_posGeometricRoots cs hpos_j
          have hdual_gv : (cs.dualRepresentation (g (ψ (ρ k))) sumDual) (Finsupp.single s 1) =
              ∑ j : I, α j * (cs.dualRepresentation (v k) sumDual) (Finsupp.single j.1 1) := by
            rw [hg_xv k, cs.dualRepresentation_apply, mul_inv_rev, map_mul, mul_apply_eq_comp]
            have hmap : cs.geometricRepresentation (ι (y k))⁻¹ (Finsupp.single s 1) =
                α.mapDomain Subtype.val := by
              rw [← map_inv, ← Finsupp.mapDomain_single (f := (Subtype.val : I → B)) (a := s_I)]
              exact geometricRepresentation_parabolicHom_mapDomain cs I (y k)⁻¹
                (Finsupp.single s_I 1)
            rw [hmap, mapDomain_univ_sum_single Subtype.val α, map_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, map_smul, smul_eq_mul, cs.dualRepresentation_apply]
          have hdual_y : (cs_I.dualRepresentation (y k) sumDual) (Finsupp.single s_I 1) =
              ∑ j : I, α j := by
            rw [cs_I.dualRepresentation_apply, sumDual_apply]
          rw [hdual_y]
          have hα_gr : α ∈ cs_I.geometricRoots :=
            (cs_I.geometricRepresentation_apply_mem_geometricRoots_iff (y k)⁻¹).mpr
              (cs_I.single_mem_geometricRoots s_I)
          rcases cs_I.pos_or_neg_of_mem_geometricRoots hα_gr with hp | hn
          · have hnn : ∀ j : I, 0 ≤ α j := fun j ↦ Finsupp.le_def.mp hp.le j
            have hle : ∑ j : I, α j ≤
                ∑ j : I, α j * (cs.dualRepresentation (v k) sumDual) (Finsupp.single j.1 1) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact le_mul_of_one_le_right (hnn j) (hv_ge1 j)
            rw [← hdual_gv] at hle
            have hsum_nn : 0 ≤ ∑ j : I, α j := Finset.sum_nonneg fun j _ ↦ hnn j
            rw [abs_of_nonneg hsum_nn]
            exact hle.trans ((le_abs_self _).trans (hg_s (ψ (ρ k))))
          · have hnp : ∀ j : I, α j ≤ 0 := fun j ↦ Finsupp.le_def.mp hn.le j
            have hle :
                ∑ j : I, α j * (cs.dualRepresentation (v k) sumDual) (Finsupp.single j.1 1) ≤
                  ∑ j : I, α j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact (mul_le_mul_of_nonpos_left (hv_ge1 j) (hnp j)).trans_eq (mul_one _)
            rw [← hdual_gv] at hle
            have hsum_np : ∑ j : I, α j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hnp j
            rw [abs_of_nonpos hsum_np]
            have habs_g := hg_s (ψ (ρ k))
            have hneg_le := neg_le_abs ((cs.dualRepresentation (g (ψ (ρ k))) sumDual)
              (Finsupp.single s 1))
            linarith
        · have hts : t_I.1 ≠ s := fun h ↦ hts_I (Subtype.ext h)
          have hnot_g : ¬ cs.IsLeftDescent (g (ψ (ρ k))) t_I.1 := by
            intro hd
            have hneg :
                cs.geometricRepresentation (g (ψ (ρ k)))⁻¹ (Finsupp.single t_I.1 1) < 0 := by
              rw [cs.geometricRepresentation_single_neg_iff,
                ← isLeftDescent_iff_isRightDescent_inv]
              exact hd
            have hlt0 :
                (cs.dualRepresentation (g (ψ (ρ k))) sumDual) (Finsupp.single t_I.1 1) < 0 := by
              rw [cs.dualRepresentation_apply]
              have hneg_pos : -cs.geometricRepresentation (g (ψ (ρ k)))⁻¹ (Finsupp.single t_I.1 1) ∈
                  cs.posGeometricRoots := by
                rw [cs.neg_mem_posGeometricRoots_iff, cs.mem_negGeometricRoots]
                exact ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff _).mpr
                  (cs.single_mem_geometricRoots _), hneg⟩
              have h1 := one_le_sumDual_of_mem_posGeometricRoots cs hneg_pos
              rw [map_neg] at h1
              linarith
            have hge1 := hg_t (ψ (ρ k)) hts
            linarith
          have hnot_x : ¬ cs.IsLeftDescent (ι (y k)) t_I.1 := by
            intro hd
            apply hnot_g
            rw [cs.isLeftDescent_iff, hg_xv k, ← mul_assoc,
              hlen_xv _ (cs.parabolic I |>.mul_mem (cs.simple_mem_parabolic t_I.2) hx_par),
              hlen_xv _ hx_par]
            have h1 := cs.isLeftDescent_iff.mp hd
            omega
          rw [dualRepresentation_parabolicHom_single cs I (y k) t_I, cs.dualRepresentation_apply]
          have hpos_x : cs.geometricRepresentation (ι (y k))⁻¹ (Finsupp.single t_I.1 1) ∈
              cs.posGeometricRoots := by
            rw [cs.geometricRepresentation_single_mem_posGeometricRoots_iff]
            intro hrd
            exact hnot_x ((isLeftDescent_iff_isRightDescent_inv cs (ι (y k)) t_I.1).mpr hrd)
          exact one_le_sumDual_of_mem_posGeometricRoots cs hpos_x
      have hy_fin : (Set.range y).Finite :=
        (finite_group_setOf_abs_dualRepresentation_single_le_of_one_le n (M.restrict I)
          (by omega) s_I M₀).subset (Set.range_subset_iff.mpr hy_mem)
      let _ : Finite (Set.range y) := hy_fin.to_subtype
      obtain ⟨⟨y₀, _⟩, hy₀_inf'⟩ := Finite.exists_infinite_fiber
        (fun k : ℕ ↦ (⟨y k, k, rfl⟩ : Set.range y))
      have hy₀_inf : (Set.ofPred (fun k ↦ y k = y₀)).Infinite :=
        (Set.infinite_coe_iff.mp hy₀_inf').mono fun k hk ↦ by
          simpa [Set.ofPred, Subtype.ext_iff] using hk
      let τ : ℕ → ℕ := Nat.nth (fun k ↦ y k = y₀)
      have hτ_mono : StrictMono τ := Nat.nth_strictMono hy₀_inf
      have hy_τ : ∀ k : ℕ, y (τ k) = y₀ := fun k ↦ Nat.nth_mem_of_infinite hy₀_inf k
      let x₀ : M.Group := ι y₀
      have hx_τ : ∀ k : ℕ, ι (y (τ k)) = x₀ := fun k ↦ congrArg ι (hy_τ k)
      have hv_ne_inf : (Set.ofPred (fun k ↦ v (τ k) ≠ 1)).Infinite := by
        have hsub : {k : ℕ | v (τ k) = 1}.Subsingleton := by
          intro k₁ hk₁ k₂ hk₂
          have h1 : g (ψ (ρ (τ k₁))) = g (ψ (ρ (τ k₂))) := by
            rw [hg_xv (τ k₁), hx_τ k₁, hk₁, mul_one, hg_xv (τ k₂), hx_τ k₂, hk₂, mul_one]
          exact hτ_mono.injective (hρ_mono.injective (hψ_mono.injective (hg_inj h1)))
        exact (Set.infinite_univ.sdiff hsub.finite).mono fun k hk ↦ by
          simpa [Set.ofPred] using hk
      let τ' : ℕ → ℕ := Nat.nth (fun k ↦ v (τ k) ≠ 1)
      have hτ'_mono : StrictMono τ' := Nat.nth_strictMono hv_ne_inf
      have hv_ne : ∀ k : ℕ, v (τ (τ' k)) ≠ 1 := fun k ↦ Nat.nth_mem_of_infinite hv_ne_inf k
      let t_of : ℕ → B := fun k ↦ (cs.exists_leftDescent_of_ne_one (hv_ne k)).choose
      have ht_desc : ∀ k : ℕ, cs.IsLeftDescent (v (τ (τ' k))) (t_of k) :=
        fun k ↦ (cs.exists_leftDescent_of_ne_one (hv_ne k)).choose_spec
      obtain ⟨t, ht_inf'⟩ := Finite.exists_infinite_fiber t_of
      have ht_inf : (Set.ofPred (fun k ↦ t_of k = t)).Infinite :=
        (Set.infinite_coe_iff.mp ht_inf').mono fun k hk ↦ by
          simpa [Set.ofPred] using hk
      let σ : ℕ → ℕ := Nat.nth (fun k ↦ t_of k = t)
      have hσ_mono : StrictMono σ := Nat.nth_strictMono ht_inf
      have ht_σ : ∀ k : ℕ, t_of (σ k) = t := fun k ↦ Nat.nth_mem_of_infinite ht_inf k
      let m : ℕ → ℕ := fun k ↦ ρ (τ (τ' (σ k)))
      have hm_mono : StrictMono m := hρ_mono.comp (hτ_mono.comp (hτ'_mono.comp hσ_mono))
      have ht_not_I : t ∉ I := by
        intro htI
        have hd := ht_desc (σ 0)
        rw [ht_σ 0] at hd
        exact hv_nd (τ (τ' (σ 0))) t htI hd
      have hη_star_t_pos : 0 < η_star t :=
        lt_of_le_of_ne (hη_star_nonneg t) (Ne.symm ht_not_I)
      have hx₀_par : x₀ ∈ cs.parabolic I := hrange ▸ ⟨y₀, rfl⟩
      let β := cs.geometricRepresentation x₀ (Finsupp.single t 1)
      obtain ⟨hβ_t, hβ_zero⟩ :=
        geometricRepresentation_parabolic_single_of_notMem cs hx₀_par ht_not_I
      have hβ_pos : β ∈ cs.posGeometricRoots := by
        have hβ_gr : β ∈ cs.geometricRoots :=
          (cs.geometricRepresentation_apply_mem_geometricRoots_iff x₀).mpr
            (cs.single_mem_geometricRoots t)
        rcases cs.pos_or_neg_of_mem_geometricRoots hβ_gr with hp | hn
        · exact cs.mem_posGeometricRoots.mpr ⟨hβ_gr, hp⟩
        · have hle0 : β t ≤ 0 := Finsupp.le_def.mp hn.le t
          linarith
      have hdual_β_neg : ∀ k : ℕ, (cs.dualRepresentation (g (ψ (m k))) sumDual) β < 0 := by
        intro k
        have hinv_β : cs.geometricRepresentation (g (ψ (m k)))⁻¹ β =
            cs.geometricRepresentation (v (τ (τ' (σ k))))⁻¹ (Finsupp.single t 1) := by
          have hg_eq : g (ψ (m k)) = x₀ * v (τ (τ' (σ k))) := by
            simp only [m]
            rw [hg_xv (τ (τ' (σ k))), hx_τ (τ' (σ k))]
          rw [hg_eq, mul_inv_rev, map_mul, mul_apply_eq_comp]
          simp [β]
        have hneg : cs.geometricRepresentation (g (ψ (m k)))⁻¹ β < 0 := by
          rw [hinv_β, cs.geometricRepresentation_single_neg_iff,
            ← isLeftDescent_iff_isRightDescent_inv]
          have hd := ht_desc (σ k)
          rwa [ht_σ k] at hd
        have hneg_pos : -cs.geometricRepresentation (g (ψ (m k)))⁻¹ β ∈ cs.posGeometricRoots := by
          rw [cs.neg_mem_posGeometricRoots_iff, cs.mem_negGeometricRoots]
          exact ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff _).mpr
            (cs.posGeometricRoots_subset_geometricRoots hβ_pos), hneg⟩
        rw [cs.dualRepresentation_apply]
        have h1 := one_le_sumDual_of_mem_posGeometricRoots cs hneg_pos
        rw [map_neg] at h1
        linarith
      have hsum_neg : ∀ k : ℕ, ∑ b : B, β b * (η (m k)) b < 0 := by
        intro k
        have hpos : 0 < ‖φ (ψ (m k))‖ := lt_of_lt_of_le (by positivity) (hψ_norm (m k))
        have hβ_expand : (cs.dualRepresentation (g (ψ (m k))) sumDual) β =
            ∑ b : B, β b * φ (ψ (m k)) b := by
          have h1 : β = ∑ b : B, β b • Finsupp.single b (1 : ℝ) := by
            conv_lhs => rw [← Finsupp.univ_sum_single β]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          conv_lhs => rw [h1]
          simp only [map_sum, map_smul, smul_eq_mul, φ]
        have hlt := hdual_β_neg k
        rw [hβ_expand] at hlt
        have heq : ∑ b : B, β b * (η (m k)) b =
            ‖φ (ψ (m k))‖⁻¹ * ∑ b : B, β b * φ (ψ (m k)) b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [η, Pi.smul_apply, smul_eq_mul]
          ring
        rw [heq]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hpos) hlt
      have hsum_tendsto : Filter.Tendsto (fun k ↦ ∑ b : B, β b * (η (m k)) b) Filter.atTop
          (nhds (∑ b : B, β b * η_star b)) := by
        refine tendsto_finsetSum Finset.univ fun b _ ↦ ?_
        have hcoord : Filter.Tendsto (fun k ↦ (η (m k)) b) Filter.atTop (nhds (η_star b)) :=
          ((continuous_apply b).continuousAt.tendsto.comp hρ_tendsto).comp
            (hτ_mono.comp (hτ'_mono.comp hσ_mono)).tendsto_atTop
        exact tendsto_const_nhds.mul hcoord
      have hsum_le0 : ∑ b : B, β b * η_star b ≤ 0 :=
        le_of_tendsto' hsum_tendsto fun k ↦ (hsum_neg k).le
      have hsum_eq_t : ∑ b : B, β b * η_star b = η_star t := by
        rw [Finset.sum_eq_single t]
        · rw [hβ_t, one_mul]
        · intro b _ hbt
          by_cases hbI : b ∈ I
          · have h0 : η_star b = 0 := hbI
            rw [h0, mul_zero]
          · have h0 : β b = 0 := hβ_zero b (by simp [hbt, hbI])
            rw [h0, zero_mul]
        · intro ht_univ
          exact absurd (Finset.mem_univ t) ht_univ
      linarith

private lemma finite_setOf_abs_dualRepresentation_single_le_of_one_le
    [Finite B] (s : B) (M₀ : ℝ) :
    {w : W | |(cs.dualRepresentation w sumDual) (Finsupp.single s 1)| ≤ M₀ ∧
      ∀ t : B, t ≠ s → 1 ≤ (cs.dualRepresentation w sumDual) (Finsupp.single t 1)}.Finite := by
  let _ : Fintype B := Fintype.ofFinite B
  let cs₀ := M.toCoxeterSystem
  let φ := cs₀.parabolicHom cs (f := id) (fun _ _ ↦ rfl)
  have hgeom : ∀ (z : M.Group) (v : B →₀ ℝ),
      cs.geometricRepresentation (φ z) v = cs₀.geometricRepresentation z v := by
    intro z v
    obtain ⟨ω, -, rfl⟩ := cs₀.exists_isReduced z
    induction ω with
    | nil => simp [φ]
    | cons j l ih =>
      have h1 : φ (cs₀.simple j * cs₀.wordProd l) = cs.simple j * φ (cs₀.wordProd l) := by
        rw [map_mul, cs₀.parabolicHom_simple]
        rfl
      rw [cs₀.wordProd_cons, h1, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
        ih, cs.geometricRepresentation_simple, cs₀.geometricRepresentation_simple]
  have hdual : ∀ (z : M.Group) (b : B),
      (cs.dualRepresentation (φ z) sumDual) (Finsupp.single b 1) =
        (cs₀.dualRepresentation z sumDual) (Finsupp.single b 1) := by
    intro z b
    rw [cs.dualRepresentation_apply, cs₀.dualRepresentation_apply, ← map_inv, hgeom z⁻¹]
  have hfin₀ := finite_group_setOf_abs_dualRepresentation_single_le_of_one_le
    (Fintype.card B) M le_rfl s M₀
  refine (hfin₀.image φ).subset fun w hw ↦ ?_
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced w
  refine ⟨cs₀.wordProd ω, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq] at hw ⊢
    constructor
    · rw [← hdual, cs₀.parabolicHom_wordProd, List.map_id]
      exact hw.1
    · intro t hts
      rw [← hdual, cs₀.parabolicHom_wordProd, List.map_id]
      exact hw.2 t hts
  · rw [cs₀.parabolicHom_wordProd, List.map_id]

/-- **Lemma 4.3**: for a Coxeter system `(W, S)` of finite rank, there exists
a constant `C₀ : ℕ` such that for every `g : W` and every minimal wall `r ∈ cs.minimalWalls g`,
there exists `h : W` with `cs.RightWeakLE h g`, `cs.cayleyGraph.dist h g ≤ C₀`, and
`cs.WallSeparatesVertices r h g`. -/
theorem exists_rightWeakLE_dist_le_wallSeparatesVertices [Finite B] :
    ∃ C₀ : ℕ, ∀ (g : W), ∀ r ∈ cs.minimalWalls g,
      ∃ h : W, cs.RightWeakLE h g ∧ cs.cayleyGraph.dist h g ≤ C₀ ∧
        cs.WallSeparatesVertices r h g := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  let Q := cs.parallelWallBound
  let M₀ := (3 : ℝ) ^ Q
  let K_of : B → Set W := fun s ↦
    {w : W | |(cs.dualRepresentation w sumDual) (Finsupp.single s 1)| ≤ M₀ ∧
      ∀ t : B, t ≠ s → 1 ≤ (cs.dualRepresentation w sumDual) (Finsupp.single t 1)}
  have hK_fin : ∀ s : B, (K_of s).Finite := fun s ↦
    finite_setOf_abs_dualRepresentation_single_le_of_one_le cs s M₀
  let C₀ : ℕ := Finset.univ.sup fun s : B ↦ (hK_fin s).toFinset.sup cs.length
  refine ⟨C₀, fun g r hr ↦ ?_⟩
  let S_hr := {d : ℕ | ∃ h : W, cs.RightWeakLE h g ∧ cs.WallSeparatesVertices r h g ∧
    cs.cayleyGraph.dist h g = d}
  have hne : S_hr.Nonempty := ⟨cs.cayleyGraph.dist 1 g, 1, cs.one_rightWeakLE g, hr.1, rfl⟩
  obtain ⟨h, hh_le, hh_sep, hd_eq⟩ := Nat.sInf_mem hne
  refine ⟨h, hh_le, ?_, hh_sep⟩
  let g' := h⁻¹ * g
  let r' := h⁻¹ * r * h
  have hr'_sep : cs.WallSeparatesVertices r' 1 g' := by
    exact cs.wallSeparatesVertices_iff_inv_conj.mp hh_sep
  have hr'_min : r' ∈ cs.minimalWalls g' := by
    refine ⟨hr'_sep, ?_⟩
    rintro ⟨q', hq'⟩
    apply hr.2
    refine ⟨h * q' * h⁻¹, ?_⟩
    have hq := (cs.wallSeparatesFromWall_mul_left_iff h q' g' r').mpr hq'
    simpa [g', r', mul_assoc] using hq
  have hg'_ne : g' ≠ 1 := by
    rintro hg'1
    rw [hg'1] at hr'_sep
    simp at hr'_sep
  have hdesc_eq : ∀ t : B, cs.IsLeftDescent g' t → r' = cs.simple t := by
    intro t ht
    have hst_le_g' : cs.RightWeakLE (cs.simple t) g' :=
      cs.simple_rightWeakLE_iff_isLeftDescent.mpr ht
    have hhst_le_g : cs.RightWeakLE (h * cs.simple t) g := by
      have h1 := cs.rightWeakLE_iff.mp hh_le
      have h2 := cs.rightWeakLE_iff.mp hst_le_g'
      rw [cs.rightWeakLE_iff]
      have hlen1 : cs.length (h * cs.simple t) = cs.length h + 1 := by
        have h3 : cs.length (h * cs.simple t * (cs.simple t * g')) = cs.length g := by
          have : h * cs.simple t * (cs.simple t * g') = g := by
            simp [g', mul_assoc]
          rw [this]
        have h4 := cs.length_mul_le (h * cs.simple t) (cs.simple t * g')
        have h5 := cs.length_mul_le h (cs.simple t)
        rw [h3] at h4
        rw [cs.inv_simple, cs.length_simple] at h2
        rw [cs.length_simple] at h5
        change cs.length h + cs.length g' = cs.length g at h1
        omega
      have hinv_eq : (h * cs.simple t)⁻¹ * g = cs.simple t * g' := by
        simp [g', mul_assoc, mul_inv_rev]
      rw [hlen1, hinv_eq]
      rw [cs.inv_simple, cs.length_simple] at h2
      change cs.length h + cs.length g' = cs.length g at h1
      omega
    have hdist_lt : cs.cayleyGraph.dist (h * cs.simple t) g < cs.cayleyGraph.dist h g := by
      rw [cs.cayleyGraph_dist_eq_length, cs.cayleyGraph_dist_eq_length]
      have hinv_eq : (h * cs.simple t)⁻¹ * g = cs.simple t * g' := by
        simp [g', mul_assoc, mul_inv_rev]
      rw [hinv_eq]
      have hdesc := cs.isLeftDescent_iff.mp ht
      change cs.length (cs.simple t * g') < cs.length g'
      omega
    have hnot_sep : ¬ cs.WallSeparatesVertices r (h * cs.simple t) g := by
      intro hsep_st
      have hle_sInf : sInf S_hr ≤ cs.cayleyGraph.dist (h * cs.simple t) g :=
        Nat.sInf_le ⟨h * cs.simple t, hhst_le_g, hsep_st, rfl⟩
      rw [← hd_eq] at hle_sInf
      omega
    have hnot_sep' : ¬ cs.WallSeparatesVertices r' (cs.simple t) g' := by
      intro hsep'
      have hsep := (cs.wallSeparatesVertices_mul_left_iff h r' (cs.simple t) g').mpr hsep'
      exact hnot_sep (by simpa [r', g', mul_assoc] using hsep)
    have hsep_st : cs.WallSeparatesVertices r' 1 (cs.simple t) := by
      rw [cs.wallSeparatesVertices_iff] at hr'_sep hnot_sep' ⊢
      refine ⟨hr'_sep.1, ?_⟩
      push Not at hnot_sep'
      have hiff := hnot_sep' hr'_sep.1
      have h1 := hr'_sep.2
      tauto
    rw [cs.wallSeparatesVertices_one_iff, cs.leftInversions_simple,
      Set.mem_singleton_iff] at hsep_st
    exact hsep_st
  obtain ⟨s, hs_desc⟩ := cs.exists_leftDescent_of_ne_one hg'_ne
  have hr'_eq : r' = cs.simple s := hdesc_eq s hs_desc
  have hwdist_le : cs.wallVertexDist g' (cs.simple s) ≤ Q := by
    by_contra hgt
    push Not at hgt
    have hgt_real : cs.parallelWallRealBound < cs.wallDist g' (cs.simple s) := by
      rw [cs.wallDist_def]
      change (Q : ℝ) + (1 / 2 : ℝ) < (cs.wallVertexDist g' (cs.simple s) : ℝ) + (1 / 2 : ℝ)
      have hgt' : (Q : ℝ) < (cs.wallVertexDist g' (cs.simple s) : ℝ) := by exact_mod_cast hgt
      linarith
    obtain ⟨q, hq⟩ :=
      cs.exists_wallSeparatesFromWall_of_wallDist_gt (cs.isReflection_simple s) hgt_real
    rw [← hr'_eq] at hq
    exact hr'_min.2 ⟨q, hq⟩
  have hg'_mem : g' ∈ K_of s := by
    refine ⟨abs_dualRepresentation_single_le_of_wallVertexDist_le cs hwdist_le, fun t hts ↦ ?_⟩
    have hnot_t : ¬ cs.IsLeftDescent g' t := fun ht ↦
      hts (cs.simple_injective ((hdesc_eq t ht).symm.trans hr'_eq))
    have hpos_t : cs.geometricRepresentation g'⁻¹ (Finsupp.single t 1) ∈ cs.posGeometricRoots := by
      rw [cs.geometricRepresentation_single_mem_posGeometricRoots_iff]
      intro hrd
      apply hnot_t
      rw [cs.isLeftDescent_iff, ← cs.length_inv, mul_inv_rev, cs.inv_simple]
      rw [cs.isRightDescent_iff, cs.length_inv] at hrd
      exact hrd
    rw [cs.dualRepresentation_apply]
    exact one_le_sumDual_of_mem_posGeometricRoots cs hpos_t
  have hlen_le_C₀ : cs.length g' ≤ C₀ := by
    have h1 : cs.length g' ≤ (hK_fin s).toFinset.sup cs.length :=
      Finset.le_sup ((hK_fin s).mem_toFinset.mpr hg'_mem)
    exact h1.trans (Finset.le_sup (f := fun s : B ↦ (hK_fin s).toFinset.sup cs.length)
      (Finset.mem_univ s))
  rw [cs.cayleyGraph_dist_eq_length]
  exact hlen_le_C₀

private lemma exists_wallEdge_rightWeakLE_of_mem_leftInversions' {r g : W}
    (hr : r ∈ cs.leftInversions g) :
    ∃ u₀ v₀ : W, s(u₀, v₀) ∈ cs.wallEdges r ∧ cs.RightWeakLE u₀ g := by
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced g
  have hr_seq : r ∈ cs.leftInvSeq ω := by
    rw [hprod, cs.leftInversions_eq_setOf_mem_leftInvSeq hω] at hr
    exact hr
  obtain ⟨j, hj_len, rfl⟩ := List.mem_iff_getElem.mp hr_seq
  have hj : j < ω.length := by rwa [cs.length_leftInvSeq] at hj_len
  let u₀ := cs.wordProd (ω.take j)
  let s₀ := ω[j]
  refine ⟨u₀, u₀ * cs.simple s₀, ?_, ?_⟩
  · rw [cs.pair_mem_wallEdges_iff]
    refine ⟨cs.isReflection_of_mem_leftInvSeq ω (List.getElem_mem hj_len), s₀, rfl, ?_⟩
    exact cs.getElem_leftInvSeq ω j hj
  · rw [cs.rightWeakLE_iff]
    have hsplit : u₀ * cs.wordProd (ω.drop j) = g := by
      rw [hprod, ← cs.wordProd_append, List.take_append_drop]
    have hinv : u₀⁻¹ * g = cs.wordProd (ω.drop j) := by
      rw [← hsplit, inv_mul_cancel_left]
    rw [hinv, (hω.take j).eq, (hω.drop j).eq, hprod, hω.eq, List.length_take, List.length_drop]
    omega

private lemma minimalWall_rightWeakLE_of_mem {g h r : W} (hle : cs.RightWeakLE h g)
    (hr : r ∈ cs.minimalWalls g) (hsep : cs.WallSeparatesVertices r 1 h) :
    r ∈ cs.minimalWalls h := by
  refine ⟨hsep, fun ⟨q, hq⟩ ↦ hr.2 ⟨q, hq.1, hq.2.1, fun e he u hu ↦ ?_⟩⟩
  have hsep_h := (hq.2.2 e he u hu).2
  have hsub := cs.rightWeakLE_iff_leftInversions_subset.mp hle
  have hr_inv : r ∈ cs.leftInversions h := cs.wallSeparatesVertices_one_iff.mp hsep
  obtain ⟨u₀, v₀, he₀, hu₀⟩ := exists_wallEdge_rightWeakLE_of_mem_leftInversions' cs hr_inv
  have hsep₀ := (hq.2.2 s(u₀, v₀) he₀ u₀ (Sym2.mem_mk_left u₀ v₀)).2
  have hsub₀ := cs.rightWeakLE_iff_leftInversions_subset.mp hu₀
  have hqh : q ∈ cs.leftInversions h := by
    by_contra hnh
    exact hnh (hsep₀.mpr (fun h_mem ↦ hnh (hsub₀ h_mem)))
  rw [cs.wallSeparatesVertices_iff]
  exact ⟨hq.1, ⟨fun _ ↦ hsep_h.mp hqh, fun hnu ↦ hsub (hsep_h.mpr hnu)⟩⟩

/-- **Proposition 4.1**: for a Coxeter system `(W, S)` of finite rank,
there exists a uniform constant `C : ℕ` such that `cs.length ((voraciousProjection cs g)⁻¹ * g) ≤ C`
for every `g : W`. -/
theorem exists_bound_length_voraciousProjection_inv_mul [Finite B] :
    ∃ C : ℕ, ∀ g : W, cs.length ((voraciousProjection cs g)⁻¹ * g) ≤ C := by
  obtain ⟨C₀, hC₀⟩ := exists_rightWeakLE_dist_le_wallSeparatesVertices cs
  let N := cs.extremalWalls.ncard
  refine ⟨C₀ * N, fun g ↦ ?_⟩
  let Bad : W → Set W := fun h ↦ {r ∈ cs.minimalWalls g | cs.WallSeparatesVertices r 1 h}
  have hBad_fin : ∀ h : W, (Bad h).Finite := fun h ↦
    (cs.finite_minimalWalls g).subset fun _ hr ↦ hr.1
  have hex_cand : ∀ (k : ℕ) (h : W), cs.RightWeakLE h g → k ≤ N →
      cs.cayleyGraph.dist h g ≤ C₀ * (N - k) → (Bad h).ncard ≤ k →
      ∃ p ∈ voraciousCandidates cs g, cs.cayleyGraph.dist p g ≤ C₀ * N := by
    intro k
    induction k with
    | zero =>
      intro h hh_le _ hh_dist hk0
      have hemp : Bad h = ∅ := by
        rw [Nat.le_zero, Set.ncard_eq_zero (hBad_fin h)] at hk0
        exact hk0
      have hp_mem : h ∈ voraciousCandidates cs g := by
        refine ⟨hh_le, fun r hr hsep ↦ ?_⟩
        have hmem : r ∈ Bad h := ⟨hr, hsep⟩
        rw [hemp] at hmem
        exact Set.notMem_empty r hmem
      exact ⟨h, hp_mem, by simpa using hh_dist⟩
    | succ k ih =>
      intro h hh_le hk_le hh_dist hk_succ
      by_cases hemp : Bad h = ∅
      · have hh_dist' : cs.cayleyGraph.dist h g ≤ C₀ * (N - k) :=
          hh_dist.trans (Nat.mul_le_mul_left C₀ (Nat.sub_le_sub_left (Nat.le_succ k) N))
        exact ih h hh_le (Nat.le_of_succ_le hk_le) hh_dist' (by simp [hemp])
      · obtain ⟨r, hr_min, hr_sep⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        have hr_min_h : r ∈ cs.minimalWalls h :=
          minimalWall_rightWeakLE_of_mem cs hh_le hr_min hr_sep
        obtain ⟨h', hh'_le_h, hdist_h'h, hsep_rh'h⟩ := hC₀ h r hr_min_h
        have hh'_le_g : cs.RightWeakLE h' g := hh'_le_h.trans hh_le
        have hsub_ssub : Bad h' ⊂ Bad h := by
          refine ⟨fun q hq ↦ ⟨hq.1, ?_⟩, fun hsub ↦ ?_⟩
          · have hq2 : cs.WallSeparatesVertices q 1 h' := hq.2
            rw [cs.wallSeparatesVertices_one_iff] at hq2 ⊢
            exact cs.rightWeakLE_iff_leftInversions_subset.mp hh'_le_h hq2
          · have hr_in : r ∈ Bad h' := hsub ⟨hr_min, hr_sep⟩
            have h1 : r ∈ cs.leftInversions h := cs.wallSeparatesVertices_one_iff.mp hr_sep
            have h2 : r ∈ cs.leftInversions h' := cs.wallSeparatesVertices_one_iff.mp hr_in.2
            exact (hsep_rh'h.2.mp h2) h1
        have hk_lt : (Bad h').ncard < (Bad h).ncard :=
          Set.ncard_lt_ncard hsub_ssub (hBad_fin h)
        have hh'_dist : cs.cayleyGraph.dist h' g ≤ C₀ * (N - k) := by
          have htri := cs.connected_cayleyGraph.dist_triangle (u := h') (v := h) (w := g)
          have hsub_eq : N - k = (N - (k + 1)) + 1 := by omega
          rw [hsub_eq, Nat.mul_add, Nat.mul_one]
          omega
        exact ih h' hh'_le_g (Nat.le_of_succ_le hk_le) hh'_dist (by omega)
  have hBad_sub : Bad g ⊆ cs.minimalWalls g := fun _ h_mem ↦ h_mem.1
  have hg_le_N : (Bad g).ncard ≤ N :=
    (Set.ncard_le_ncard hBad_sub (cs.finite_minimalWalls g)).trans (cs.ncard_minimalWalls_le g)
  obtain ⟨p, hp_mem, hp_dist⟩ :=
    hex_cand N g (cs.rightWeakLE_refl g) le_rfl (by simp) hg_le_N
  have hp_le_proj : cs.RightWeakLE p (voraciousProjection cs g) :=
    rightWeakLE_voraciousProjection_of_mem cs hp_mem
  have hproj_le_g : cs.RightWeakLE (voraciousProjection cs g) g :=
    voraciousProjection_rightWeakLE cs g
  have h1 := cs.rightWeakLE_iff.mp hp_mem.1
  have h2 := cs.rightWeakLE_iff.mp hp_le_proj
  have h3 := cs.rightWeakLE_iff.mp hproj_le_g
  rw [cs.cayleyGraph_dist_eq_length] at hp_dist
  omega

end BoundedProjection

end Papers.arxiv_2206_07804
