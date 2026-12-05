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

public import Papers.arxiv_2206_07804.SubgroupTransport

import PaperLib.GroupTheory.Coxeter.MaxDihedralConjugacy
import PaperLib.GroupTheory.Coxeter.ReflectionSubgroupRank
import PaperLib.GroupTheory.Coxeter.RootDepth

/-!
# Dihedral Root Ray Geometry and Reflection Subgroup Conjugacy

This module collects dihedral positive-root ray parameterizations, bilinear-form angle
identification on rank-2 reflection subgroups, and root-ray lifting used in the proof of
Lemma 3.2 of Damian Osajda and Piotr Przytycki, *"Coxeter groups are
biautomatic"* (`arXiv:2206.07804`).
-/

@[expose] public section

namespace Papers.arxiv_2206_07804

section DihedralConjugacy

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma reindex_isReflection {B B' G : Type*} [Group G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (e : B ≃ B') {t : G} :
    (cs.reindex e).IsReflection t ↔ cs.IsReflection t :=
  ⟨fun ⟨w, i, hi⟩ ↦ ⟨w, e.symm i, by simpa using hi⟩,
   fun ⟨w, i, hi⟩ ↦ ⟨w, e i, by simpa using hi⟩⟩

private lemma posGeometricRoots_of_nonneg {B₀ W₀ : Type*} [Group W₀] {M₀ : CoxeterMatrix B₀}
    (cs₀ : CoxeterSystem M₀ W₀) {v : B₀ →₀ ℝ}
    (hmem : v ∈ cs₀.geometricRoots) (hnonneg : ∀ i : B₀, 0 ≤ v i) :
    v ∈ cs₀.posGeometricRoots := by
  have hne0 : v ≠ 0 := by
    intro h0
    have h1 := cs₀.geometricForm_self_of_mem_geometricRoots hmem
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  rw [cs₀.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hmem]
  intro hneg
  have hnonpos := (cs₀.mem_negGeometricRoots.mp hneg).2.le
  apply hne0; ext i; exact le_antisymm (hnonpos i) (hnonneg i)

private lemma pi_div_nat_props {m : ℕ} (hm : 3 ≤ m) :
    0 < Real.pi / (m : ℝ) ∧ Real.pi / (m : ℝ) < Real.pi ∧
      0 < Real.sin (Real.pi / (m : ℝ)) ∧ (m : ℝ) * (Real.pi / (m : ℝ)) = Real.pi := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hθ_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
  have hθ_lt_pi : Real.pi / (m : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
  exact ⟨hθ_pos, hθ_lt_pi, Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi,
    mul_div_cancel₀ _ hm_pos.ne'⟩

/-- Every positive root of a reflection in a finite rank-2 standard parabolic subgroup
`cs.parabolic {i₀, i₁}` of order `2m` (`m = M i₀ i₁ ≥ 3`) lies on the sine ray at some index
`a < m`. -/
lemma dihed_posRoot_has_index
    {i₀ i₁ : B} (hij : i₀ ≠ i₁) (hm : 3 ≤ M i₀ i₁)
    {s : W} (hs_mem : s ∈ cs.parabolic ({i₀, i₁} : Set B))
    {α : cs.posGeometricRoots} (hα : (cs.reflectionOfPosRoot α).1 = s) :
    ∃ a : ℕ, a < M i₀ i₁ ∧
      α.1 = (Real.sin (((a + 1 : ℕ) : ℝ) * (Real.pi / (M i₀ i₁ : ℝ))) /
              Real.sin (Real.pi / (M i₀ i₁ : ℝ))) • Finsupp.single i₀ 1 +
            (Real.sin ((a : ℝ) * (Real.pi / (M i₀ i₁ : ℝ))) /
              Real.sin (Real.pi / (M i₀ i₁ : ℝ))) • Finsupp.single i₁ 1 := by
  classical
  let P := cs.parabolic ({i₀, i₁} : Set B)
  have hP_refl : cs.IsReflectionSubgroup P := cs.isReflectionSubgroup_parabolic _
  have hcan_P : cs.canonicalGenerators P = {cs.simple i₀, cs.simple i₁} := by
    rw [cs.canonicalGenerators_parabolic, Set.image_pair]
  have hs01_ne : cs.simple i₀ ≠ cs.simple i₁ := cs.simple_injective.ne hij
  let e2 : Fin 2 ≃ cs.canonicalGenerators P :=
    { toFun := fun k ↦ if k = 0 then ⟨cs.simple i₀, by rw [hcan_P]; simp⟩
                        else ⟨cs.simple i₁, by rw [hcan_P]; simp⟩
      invFun := fun y ↦ if y.1 = cs.simple i₀ then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [hs01_ne.symm]
      right_inv := fun y ↦ by
        have hy : y.1 ∈ ({cs.simple i₀, cs.simple i₁} : Set W) := hcan_P ▸ y.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with h0 | h1
        · ext; dsimp only; simp only [h0, ↓reduceIte]
        · ext; dsimp only; simp only [h1, hs01_ne.symm, ↓reduceIte]; rfl }
  let k := M i₀ i₁ - 2
  have hk_add : k + 2 = M i₀ i₁ := by omega
  have hM2 : (cs.reflectionSubgroupMatrix P).reindex e2.symm = CoxeterMatrix.I k := by
    ext a b
    have he0 : (e2 0 : W) = cs.simple i₀ := rfl
    have he1 : (e2 1 : W) = cs.simple i₁ := rfl
    fin_cases a <;> fin_cases b <;>
      simp [CoxeterMatrix.reindex, CoxeterMatrix.I, CoxeterSystem.reflectionSubgroupMatrix_apply,
        he0, he1, cs.orderOf_simple_mul_simple, hk_add, M.symmetric i₁ i₀]
  have hc_form : M.geometricForm (Finsupp.single i₀ 1) (Finsupp.single i₁ 1) =
      -Real.cos (Real.pi / ((k + 2 : ℕ) : ℝ)) := by
    rw [hk_add]; simp [CoxeterMatrix.geometricForm_single_single]
  have hs_reflP : ((cs.reflectionSubgroupSystem hP_refl).reindex e2.symm).IsReflection
      ⟨s, hs_mem⟩ :=
    (reindex_isReflection (cs.reflectionSubgroupSystem hP_refl) e2.symm).mpr
      ((cs.reflectionSubgroupSystem_isReflection_iff hP_refl ⟨s, hs_mem⟩).mpr
        (hα ▸ (cs.reflectionOfPosRoot α).2))
  obtain ⟨b, n, hn_le, hα_ray⟩ := (finite_rankTwo_posRoot_ray cs hP_refl e2 hM2
    (γ₀ := ⟨Finsupp.single i₀ 1, cs.single_mem_posGeometricRoots i₀⟩)
    (γ₁ := ⟨Finsupp.single i₁ 1, cs.single_mem_posGeometricRoots i₁⟩)
    (by simp [e2]) (by simp [e2]) hc_form).2 hs_reflP α hα
  set m := M i₀ i₁
  set θ := Real.pi / (m : ℝ)
  set c := Real.cos θ
  obtain ⟨_, _, hsin_pos, hmθ⟩ := pi_div_nat_props hm
  rw [hk_add] at hn_le hα_ray
  rcases fin2_eq b with rfl | rfl
  · refine ⟨n, by omega, ?_⟩
    simpa [θ, c, chebPoly_eq_sin_div rfl hsin_pos.ne'] using hα_ray
  · refine ⟨m - 1 - n, by omega, ?_⟩
    have h1 : Real.sin (((m - 1 - n + 1 : ℕ) : ℝ) * θ) = Real.sin ((n : ℝ) * θ) := by
      have harg : ((m - 1 - n + 1 : ℕ) : ℝ) * θ = Real.pi - (n : ℝ) * θ := by
        have : ((m - 1 - n + 1 : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := by
          have hcast : ((m - 1 - n + 1 + n : ℕ) : ℝ) = (m : ℝ) := by
            exact_mod_cast (show m - 1 - n + 1 + n = m by omega)
          push_cast at hcast ⊢; linarith
        rw [this, sub_mul, hmθ]
      rw [harg, Real.sin_pi_sub]
    have h2 : Real.sin (((m - 1 - n : ℕ) : ℝ) * θ) = Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
      have harg : ((m - 1 - n : ℕ) : ℝ) * θ = Real.pi - ((n + 1 : ℕ) : ℝ) * θ := by
        have : ((m - 1 - n : ℕ) : ℝ) = (m : ℝ) - ((n + 1 : ℕ) : ℝ) := by
          have hcast : ((m - 1 - n + (n + 1) : ℕ) : ℝ) = (m : ℝ) := by
            exact_mod_cast (show m - 1 - n + (n + 1) = m by omega)
          push_cast at hcast ⊢; linarith
        rw [this, sub_mul, hmθ]
      rw [harg, Real.sin_pi_sub]
    have hray1 : α.1 = (Real.sin ((n : ℝ) * θ) / Real.sin θ) • Finsupp.single i₀ 1 +
        (Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Finsupp.single i₁ 1 := by
      simpa [θ, c, chebPoly_eq_sin_div rfl hsin_pos.ne'] using hα_ray
    rw [hray1, h1, h2]

private lemma dihed_ray_geometricForm
    {B₀ : Type*} {M₀ : CoxeterMatrix B₀} {i₀ i₁ : B₀} {m : ℕ} (hm : 3 ≤ m)
    (h01 : M₀.geometricForm (Finsupp.single i₀ 1) (Finsupp.single i₁ 1) =
      -Real.cos (Real.pi / (m : ℝ))) (a b : ℕ) :
    let θ := Real.pi / (m : ℝ)
    M₀.geometricForm
      ((Real.sin (((a + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Finsupp.single i₀ 1 +
        (Real.sin ((a : ℝ) * θ) / Real.sin θ) • Finsupp.single i₁ 1)
      ((Real.sin (((b + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Finsupp.single i₀ 1 +
        (Real.sin ((b : ℝ) * θ) / Real.sin θ) • Finsupp.single i₁ 1) =
      Real.cos (((a : ℝ) - (b : ℝ)) * θ) := by
  intro θ
  obtain ⟨_, _, hsin_pos, _⟩ := pi_div_nat_props hm
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have h00 : M₀.geometricForm (Finsupp.single i₀ 1) (Finsupp.single i₀ 1) = 1 := by
    simp [CoxeterMatrix.geometricForm_single_single]
  have h11 : M₀.geometricForm (Finsupp.single i₁ 1) (Finsupp.single i₁ 1) = 1 := by
    simp [CoxeterMatrix.geometricForm_single_single]
  have h10 : M₀.geometricForm (Finsupp.single i₁ 1) (Finsupp.single i₀ 1) = -Real.cos θ :=
    (M₀.geometricForm_comm _ _).trans h01
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h00, h11, h01, h10]
  have hadd_a : ((a + 1 : ℕ) : ℝ) * θ = (a : ℝ) * θ + θ := by push_cast; ring
  have hadd_b : ((b + 1 : ℕ) : ℝ) * θ = (b : ℝ) * θ + θ := by push_cast; ring
  rw [hadd_a, hadd_b, Real.sin_add, Real.sin_add, sub_mul, Real.cos_sub]
  have hsin_sq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcos_m : Real.cos (Real.pi / (m : ℝ)) = Real.cos θ := rfl
  rw [hcos_m]
  field_simp [hsin_ne]
  rw [mul_comm θ (a : ℝ)]
  linear_combination -(Real.sin ((a : ℝ) * θ) * Real.sin ((b : ℝ) * θ)) * hsin_sq

private lemma sin_last_angle_eq {m : ℕ} (hm : 3 ≤ m) :
    let θ := Real.pi / (m : ℝ)
    Real.sin (((m - 1 + 1 : ℕ) : ℝ) * θ) = 0 ∧
    Real.sin (((m - 1 : ℕ) : ℝ) * θ) = Real.sin θ := by
  intro θ
  obtain ⟨_, _, _, hmθ⟩ := pi_div_nat_props hm
  have h1 : ((m - 1 + 1 : ℕ) : ℝ) * θ = Real.pi := by
    have hcast : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast (show m - 1 + 1 = m by omega)
    rw [hcast, hmθ]
  have h2 : ((m - 1 : ℕ) : ℝ) * θ = Real.pi - θ := by
    have hcast : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast (show m - 1 + 1 = m by omega)
    push_cast at hcast
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by linarith
    rw [this, sub_mul, hmθ, one_mul]
  exact ⟨by rw [h1, Real.sin_pi], by rw [h2, Real.sin_pi_sub]⟩

/-- If two reflections in `cs.parabolic {i₀, i₁}` have positive-root inner product
`-cos(π / M i₀ i₁)`, they are the two simple reflections `{cs.simple i₀, cs.simple i₁}`. -/
lemma dihed_pair_eq_simple_of_geometricForm_eq
    {i₀ i₁ : B} (hij : i₀ ≠ i₁) (hm : 3 ≤ M i₀ i₁)
    {s₁ s₂ : W} (hs₁_mem : s₁ ∈ cs.parabolic ({i₀, i₁} : Set B))
    (hs₂_mem : s₂ ∈ cs.parabolic ({i₀, i₁} : Set B))
    {α₁ α₂ : cs.posGeometricRoots}
    (hα₁ : (cs.reflectionOfPosRoot α₁).1 = s₁)
    (hα₂ : (cs.reflectionOfPosRoot α₂).1 = s₂)
    (hform : M.geometricForm α₁.1 α₂.1 = -Real.cos (Real.pi / (M i₀ i₁ : ℝ))) :
    (s₁ = cs.simple i₀ ∧ s₂ = cs.simple i₁) ∨
    (s₁ = cs.simple i₁ ∧ s₂ = cs.simple i₀) := by
  set m := M i₀ i₁
  set θ := Real.pi / (m : ℝ)
  set c := Real.cos θ
  obtain ⟨hθ_pos, _, hsin_pos, hmθ⟩ := pi_div_nat_props hm
  have hsinθ_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  obtain ⟨a, ha_lt, ha_eq⟩ := dihed_posRoot_has_index cs hij hm hs₁_mem hα₁
  obtain ⟨b, hb_lt, hb_eq⟩ := dihed_posRoot_has_index cs hij hm hs₂_mem hα₂
  have hinner : M.geometricForm α₁.1 α₂.1 = Real.cos (((a : ℝ) - (b : ℝ)) * θ) := by
    rw [ha_eq, hb_eq]
    exact dihed_ray_geometricForm hm (by simp [CoxeterMatrix.geometricForm_single_single, m]) a b
  rw [hinner] at hform
  have hcos_neg : -Real.cos (Real.pi / (m : ℝ)) = Real.cos (((m - 1 : ℕ) : ℝ) * θ) := by
    have harg : ((m - 1 : ℕ) : ℝ) * θ = Real.pi - θ := by
      have hcast : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast (show m - 1 + 1 = m by omega)
      push_cast at hcast
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by linarith
      rw [this, sub_mul, hmθ, one_mul]
    rw [harg, Real.cos_pi_sub]
  rw [hcos_neg] at hform
  have hab_cases : (a = 0 ∧ b = m - 1) ∨ (a = m - 1 ∧ b = 0) := by
    by_contra hno
    have hdiff_le : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ m - 2 := by omega
    have hcos_eq : Real.cos (((a : ℝ) - (b : ℝ)) * θ) =
        Real.cos ((Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) * θ) := by
      rcases le_total (b : ℤ) (a : ℤ) with hle | hle
      · have h1 : (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) = (a : ℝ) - (b : ℝ) := by
          have hz := congrArg (Int.cast (R := ℝ)) (Int.ofNat_natAbs_of_nonneg (sub_nonneg.mpr hle))
          simpa using hz
        rw [h1]
      · have h1 : (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) = -((a : ℝ) - (b : ℝ)) := by
          have hz := congrArg (Int.cast (R := ℝ)) (Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr hle))
          simpa using hz
        rw [h1, neg_mul, Real.cos_neg]
    rw [hcos_eq] at hform
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by
      have h1 : ((m - 1 : ℕ) : ℝ) * θ ≤ (m : ℝ) * θ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hθ_pos.le
      linarith)
      (mul_lt_mul_of_pos_right
        (Nat.cast_lt.mpr (show Int.natAbs ((a : ℤ) - (b : ℤ)) < m - 1 by omega)) hθ_pos)
    linarith
  have eval_zero : ((Real.sin (((0 + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Finsupp.single i₀ 1 +
      (Real.sin (((0 : ℕ) : ℝ) * θ) / Real.sin θ) • Finsupp.single i₁ 1 : B →₀ ℝ) =
      Finsupp.single i₀ 1 := by
    simp [div_self hsinθ_ne]
  have eval_last : ((Real.sin (((m - 1 + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Finsupp.single i₀ 1 +
      (Real.sin (((m - 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Finsupp.single i₁ 1 : B →₀ ℝ) =
      Finsupp.single i₁ 1 := by
    obtain ⟨h1, h2⟩ := sin_last_angle_eq hm
    rw [h1, zero_div, zero_smul, zero_add, h2, div_self hsinθ_ne, one_smul]
  have ha_ray : α₁.1 = (Real.sin (((a + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Finsupp.single i₀ 1 +
      (Real.sin ((a : ℝ) * θ) / Real.sin θ) • Finsupp.single i₁ 1 := ha_eq
  have hb_ray : α₂.1 = (Real.sin (((b + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Finsupp.single i₀ 1 +
      (Real.sin ((b : ℝ) * θ) / Real.sin θ) • Finsupp.single i₁ 1 := hb_eq
  rcases hab_cases with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
  · left
    rw [ha0, eval_zero] at ha_ray; rw [hb0, eval_last] at hb_ray
    exact ⟨by rw [← hα₁, ← cs.reflectionOfPosRoot_single i₀]
              exact congrArg (fun x ↦ (cs.reflectionOfPosRoot x).1) (Subtype.ext ha_ray),
           by rw [← hα₂, ← cs.reflectionOfPosRoot_single i₁]
              exact congrArg (fun x ↦ (cs.reflectionOfPosRoot x).1) (Subtype.ext hb_ray)⟩
  · right
    rw [ha0, eval_last] at ha_ray; rw [hb0, eval_zero] at hb_ray
    exact ⟨by rw [← hα₁, ← cs.reflectionOfPosRoot_single i₁]
              exact congrArg (fun x ↦ (cs.reflectionOfPosRoot x).1) (Subtype.ext ha_ray),
           by rw [← hα₂, ← cs.reflectionOfPosRoot_single i₀]
              exact congrArg (fun x ↦ (cs.reflectionOfPosRoot x).1) (Subtype.ext hb_ray)⟩

/-- If two reflections in `cs.parabolic {i, j}` have `|M.geometricForm α₁ α₂| = cos(π / M i j)`,
then they are simultaneously conjugate in `cs.parabolic {i, j}` to `{cs.simple i, cs.simple j}`. -/
lemma dihed_adj_index_conj_simple
    {i j : B} (hij : i ≠ j) (hm : 3 ≤ M i j)
    {s₁ s₂ : W} (hs₁_mem : s₁ ∈ cs.parabolic ({i, j} : Set B))
    (hs₂_mem : s₂ ∈ cs.parabolic ({i, j} : Set B))
    {α₁ α₂ : cs.posGeometricRoots}
    (hα₁ : (cs.reflectionOfPosRoot α₁).1 = s₁)
    (hα₂ : (cs.reflectionOfPosRoot α₂).1 = s₂)
    (hform_abs : |M.geometricForm α₁.1 α₂.1| = Real.cos (Real.pi / (M i j : ℝ))) :
    ∃ u ∈ cs.parabolic ({i, j} : Set B),
      (u * s₁ * u⁻¹ = cs.simple i ∧ u * s₂ * u⁻¹ = cs.simple j) ∨
      (u * s₁ * u⁻¹ = cs.simple j ∧ u * s₂ * u⁻¹ = cs.simple i) := by
  classical
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  set c := Real.cos θ
  obtain ⟨hθ_pos, hθ_lt_pi, hsin_pos, hmθ⟩ := pi_div_nat_props hm
  have hsinθ_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  let ray : ℕ → B →₀ ℝ := fun n ↦
    (Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • Finsupp.single i 1 +
      (Real.sin ((n : ℝ) * θ) / Real.sin θ) • Finsupp.single j 1
  have hray_zero : ray 0 = Finsupp.single i 1 := by simp [ray, div_self hsinθ_ne]
  have hray_last : ray (m - 1) = Finsupp.single j 1 := by
    obtain ⟨h1, h2⟩ := sin_last_angle_eq hm
    dsimp only [ray]
    rw [h1, h2, div_self hsinθ_ne]
    simp
  have h00 : M.geometricForm (Finsupp.single i 1) (Finsupp.single i 1) = 1 := by
    simp [CoxeterMatrix.geometricForm_single_single]
  have h11 : M.geometricForm (Finsupp.single j 1) (Finsupp.single j 1) = 1 := by
    simp [CoxeterMatrix.geometricForm_single_single]
  have h01 : M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) = -c := by
    simp [CoxeterMatrix.geometricForm_single_single, c, θ, m]
  have h10 : M.geometricForm (Finsupp.single j 1) (Finsupp.single i 1) = -c :=
    (M.geometricForm_comm _ _).trans h01
  have hsi_ray : ∀ {n : ℕ} (hn1 : 1 ≤ n) (hnm : n < m),
      cs.geometricRepresentation (cs.simple i) (ray n) = ray (m - n) := by
    intro n hn1 hnm
    simp only [ray, map_add, map_smul, cs.geometricRepresentation_simple,
      M.geometricReflection_apply, h00, h01]
    have hs1 : Real.sin (((m - n + 1 : ℕ) : ℝ) * θ) = Real.sin (((n - 1 : ℕ) : ℝ) * θ) := by
      have hcast : ((m - n + 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast (show m - n + 1 + (n - 1) = m by omega)
      rw [show ((m - n + 1 : ℕ) : ℝ) * θ = Real.pi - ((n - 1 : ℕ) : ℝ) * θ by
        rw [show ((m - n + 1 : ℕ) : ℝ) = (m : ℝ) - ((n - 1 : ℕ) : ℝ) by linarith, sub_mul, hmθ],
        Real.sin_pi_sub]
    have hs2 : Real.sin (((m - n : ℕ) : ℝ) * θ) = Real.sin ((n : ℝ) * θ) := by
      have hcast : ((m - n : ℕ) : ℝ) + (n : ℝ) = (m : ℝ) := by
        exact_mod_cast (show m - n + n = m by omega)
      rw [show ((m - n : ℕ) : ℝ) * θ = Real.pi - (n : ℝ) * θ by
        rw [show ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) by linarith, sub_mul, hmθ],
        Real.sin_pi_sub]
    have htrig : -(Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ) +
        (Real.sin ((n : ℝ) * θ) / Real.sin θ) * (-(2 * -c)) =
        Real.sin (((n - 1 : ℕ) : ℝ) * θ) / Real.sin θ := by
      have ha1 : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast (show n - 1 + 1 = n by omega)
      have ha2 : ((n - 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ - θ := by
        rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by linarith, sub_mul, one_mul]
      rw [ha1, ha2, Real.sin_add, Real.sin_sub]
      dsimp only [c]
      field_simp [hsin_pos.ne']
      ring
    rw [hs1, hs2, ← htrig]; module
  have hsj_ray : ∀ {n : ℕ} (hnm : n + 1 < m),
      cs.geometricRepresentation (cs.simple j) (ray n) = ray (m - 2 - n) := by
    intro n hnm
    simp only [ray, map_add, map_smul, cs.geometricRepresentation_simple,
      M.geometricReflection_apply, h11, h10]
    have hs1 : Real.sin (((m - 2 - n + 1 : ℕ) : ℝ) * θ) = Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
      have hcast : ((m - 2 - n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast (show m - 2 - n + 1 + (n + 1) = m by omega)
      rw [show ((m - 2 - n + 1 : ℕ) : ℝ) * θ = Real.pi - ((n + 1 : ℕ) : ℝ) * θ by
        rw [show ((m - 2 - n + 1 : ℕ) : ℝ) = (m : ℝ) - ((n + 1 : ℕ) : ℝ) by linarith, sub_mul, hmθ],
        Real.sin_pi_sub]
    have hs2 : Real.sin (((m - 2 - n : ℕ) : ℝ) * θ) = Real.sin (((n + 2 : ℕ) : ℝ) * θ) := by
      have hcast : ((m - 2 - n : ℕ) : ℝ) + ((n + 2 : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast (show m - 2 - n + (n + 2) = m by omega)
      rw [show ((m - 2 - n : ℕ) : ℝ) * θ = Real.pi - ((n + 2 : ℕ) : ℝ) * θ by
        rw [show ((m - 2 - n : ℕ) : ℝ) = (m : ℝ) - ((n + 2 : ℕ) : ℝ) by linarith, sub_mul, hmθ],
        Real.sin_pi_sub]
    have htrig : (Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ) * (-(2 * -c)) +
        -(Real.sin ((n : ℝ) * θ) / Real.sin θ) =
        Real.sin (((n + 2 : ℕ) : ℝ) * θ) / Real.sin θ := by
      have ha1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have ha2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [ha1, ha2, Real.sin_add, Real.sin_sub]
      dsimp only [c]
      field_simp [hsin_pos.ne']
      ring
    rw [hs1, hs2, ← htrig]; module
  have hray_pos_of_rep : ∀ {g : W} {γ : cs.posGeometricRoots} {n : ℕ},
      n < m → cs.geometricRepresentation g γ.1 = ray n → ray n ∈ cs.posGeometricRoots := by
    intro g γ n hn hrep
    have hmem : ray n ∈ cs.geometricRoots := by
      rw [← hrep, cs.geometricRepresentation_apply_mem_geometricRoots_iff]
      exact (cs.mem_posGeometricRoots.mp γ.2).1
    have hne0 : ray n ≠ 0 := by
      intro h0
      have h1 := cs.geometricForm_self_of_mem_geometricRoots hmem
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hnonneg : ∀ k : B, 0 ≤ ray n k := by
      intro k
      have hs1_nn : 0 ≤ Real.sin (((n + 1 : ℕ) : ℝ) * θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
          have : ((n + 1 : ℕ) : ℝ) * θ ≤ (m : ℝ) * θ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hθ_pos.le
          linarith)
      have hs2_nn : 0 ≤ Real.sin ((n : ℝ) * θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
          have : (n : ℝ) * θ ≤ (m : ℝ) * θ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hθ_pos.le
          linarith)
      simp only [ray, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact add_nonneg
        (mul_nonneg (div_nonneg hs1_nn hsin_pos.le)
          (by rw [Finsupp.single_apply]; split_ifs <;> norm_num))
        (mul_nonneg (div_nonneg hs2_nn hsin_pos.le)
          (by rw [Finsupp.single_apply]; split_ifs <;> norm_num))
    rw [cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hmem]
    intro hneg
    have hnonpos := (cs.mem_negGeometricRoots.mp hneg).2.le
    apply hne0; ext k; exact le_antisymm (hnonpos k) (hnonneg k)
  let P := cs.parabolic ({i, j} : Set B)
  have hconj_ray : ∀ (k : B) {γ₁ γ₂ : cs.posGeometricRoots},
      cs.geometricRepresentation (cs.simple k) γ₁.1 = γ₂.1 →
      cs.simple k * (cs.reflectionOfPosRoot γ₁).1 * (cs.simple k)⁻¹ =
        (cs.reflectionOfPosRoot γ₂).1 := by
    intro k γ₁ γ₂ hrep
    exact (reflectionOfPosRoot_conj_apply cs (γ := γ₁) (η := γ₂) (u := cs.simple k)
      (Or.inl hrep.symm)).symm
  have hshift : ∀ (n : ℕ), n + 1 < m →
      ∀ {x y : W} (hx_mem : x ∈ P) (hy_mem : y ∈ P)
        {γx γy : cs.posGeometricRoots},
        (cs.reflectionOfPosRoot γx).1 = x →
        (cs.reflectionOfPosRoot γy).1 = y →
        γx.1 = ray n → γy.1 = ray (n + 1) →
        ∃ u ∈ P,
          (u * x * u⁻¹ = cs.simple i ∧ u * y * u⁻¹ = cs.simple j) ∨
          (u * x * u⁻¹ = cs.simple j ∧ u * y * u⁻¹ = cs.simple i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hnm x y hx_mem hy_mem γx γy hγx hγy hrx hry
      rcases eq_or_ne n 0 with rfl | hn0
      · refine ⟨cs.simple i, cs.simple_mem_parabolic (by simp), Or.inl ⟨?_, ?_⟩⟩
        · have hx0 : x = cs.simple i := by
            rw [← hγx, ← cs.reflectionOfPosRoot_single i]
            exact congrArg (fun z ↦ (cs.reflectionOfPosRoot z).1)
              (Subtype.ext (hrx.trans hray_zero))
          rw [hx0, (cs.isReflection_simple i).inv, cs.simple_mul_simple_self, one_mul]
        · let γm : cs.posGeometricRoots :=
            ⟨Finsupp.single j 1, cs.single_mem_posGeometricRoots j⟩
          have hrep_i : cs.geometricRepresentation (cs.simple i) γy.1 = γm.1 := by
            rw [hry, hsi_ray (n := 1) le_rfl (by omega), hray_last]
          rw [← hγy, hconj_ray i hrep_i, cs.reflectionOfPosRoot_single]
      · rcases eq_or_ne n 1 with rfl | hn1
        · let γm1 : cs.posGeometricRoots :=
            ⟨ray (m - 1), hray_last ▸ cs.single_mem_posGeometricRoots j⟩
          have hrep1 : cs.geometricRepresentation (cs.simple i) γx.1 = γm1.1 := by
            rw [hrx, hsi_ray (n := 1) le_rfl (by omega)]
          have hrep2_vec : cs.geometricRepresentation (cs.simple i) γy.1 = ray (m - 2) := by
            rw [hry, hsi_ray (n := 2) (by omega) (by omega)]
          have hpos2 : ray (m - 2) ∈ cs.posGeometricRoots :=
            hray_pos_of_rep (by omega) hrep2_vec
          let γm2 : cs.posGeometricRoots := ⟨ray (m - 2), hpos2⟩
          have hrep2 : cs.geometricRepresentation (cs.simple i) γy.1 = γm2.1 := hrep2_vec
          let γ0 : cs.posGeometricRoots :=
            ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩
          have hrep2_j : cs.geometricRepresentation (cs.simple j) γm2.1 = γ0.1 := by
            change cs.geometricRepresentation (cs.simple j) (ray (m - 2)) = Finsupp.single i 1
            rw [hsj_ray (n := m - 2) (by omega),
              show m - 2 - (m - 2) = 0 by omega, hray_zero]
          refine ⟨cs.simple j * cs.simple i,
            P.mul_mem (cs.simple_mem_parabolic (by simp)) (cs.simple_mem_parabolic (by simp)),
            Or.inr ⟨?_, ?_⟩⟩
          · have hx_i : cs.simple i * x * (cs.simple i)⁻¹ = cs.simple j := by
              rw [← hγx, hconj_ray i hrep1]
              have : γm1 = ⟨Finsupp.single j 1, cs.single_mem_posGeometricRoots j⟩ :=
                Subtype.ext hray_last
              rw [this, cs.reflectionOfPosRoot_single]
            calc
              (cs.simple j * cs.simple i) * x * (cs.simple j * cs.simple i)⁻¹ =
                  cs.simple j * (cs.simple i * x * (cs.simple i)⁻¹) * (cs.simple j)⁻¹ := by group
              _ = cs.simple j * cs.simple j * (cs.simple j)⁻¹ := by rw [hx_i]
              _ = cs.simple j := by simp [cs.simple_mul_simple_self]
          · calc
              (cs.simple j * cs.simple i) * y * (cs.simple j * cs.simple i)⁻¹ =
                  cs.simple j * (cs.simple i * y * (cs.simple i)⁻¹) * (cs.simple j)⁻¹ := by group
              _ = cs.simple j * (cs.reflectionOfPosRoot γm2).1 * (cs.simple j)⁻¹ := by
                  rw [← hγy, hconj_ray i hrep2]
              _ = cs.simple i := by
                  rw [hconj_ray j hrep2_j, cs.reflectionOfPosRoot_single]
        · have hn_ge2 : 2 ≤ n := by omega
          have hrep1_vec : cs.geometricRepresentation (cs.simple j * cs.simple i) γx.1 =
              ray (n - 2) := by
            rw [map_mul, mul_apply_eq_comp, hrx, hsi_ray (n := n) (by omega) (by omega),
              hsj_ray (n := m - n) (by omega), show m - 2 - (m - n) = n - 2 by omega]
          have hrep2_vec : cs.geometricRepresentation (cs.simple j * cs.simple i) γy.1 =
              ray (n - 1) := by
            rw [map_mul, mul_apply_eq_comp, hry, hsi_ray (n := n + 1) (by omega) (by omega),
              hsj_ray (n := m - (n + 1)) (by omega),
              show m - 2 - (m - (n + 1)) = n - 1 by omega]
          have hpos1 : ray (n - 2) ∈ cs.posGeometricRoots :=
            hray_pos_of_rep (by omega) hrep1_vec
          have hpos2 : ray (n - 1) ∈ cs.posGeometricRoots :=
            hray_pos_of_rep (by omega) hrep2_vec
          let γx' : cs.posGeometricRoots := ⟨ray (n - 2), hpos1⟩
          let γy' : cs.posGeometricRoots := ⟨ray (n - 1), hpos2⟩
          let g0 := cs.simple j * cs.simple i
          have hg0_mem : g0 ∈ P :=
            P.mul_mem (cs.simple_mem_parabolic (by simp)) (cs.simple_mem_parabolic (by simp))
          have hconj_g0 : ∀ (γ₁ γ₂ : cs.posGeometricRoots),
              cs.geometricRepresentation g0 γ₁.1 = γ₂.1 →
              g0 * (cs.reflectionOfPosRoot γ₁).1 * g0⁻¹ = (cs.reflectionOfPosRoot γ₂).1 := by
            intro γ₁ γ₂ hrep
            exact (reflectionOfPosRoot_conj_apply cs (γ := γ₁) (η := γ₂) (u := g0)
              (Or.inl hrep.symm)).symm
          obtain ⟨u', hu'P, hu'_conj⟩ := ih (n - 2) (by omega) (by omega)
            (x := g0 * x * g0⁻¹) (y := g0 * y * g0⁻¹)
            (P.mul_mem (P.mul_mem hg0_mem hx_mem) (P.inv_mem hg0_mem))
            (P.mul_mem (P.mul_mem hg0_mem hy_mem) (P.inv_mem hg0_mem))
            (γx := γx') (γy := γy')
            (by rw [← hγx]; exact (hconj_g0 γx γx' hrep1_vec).symm)
            (by rw [← hγy]; exact (hconj_g0 γy γy' hrep2_vec).symm)
            rfl (by simp [γy', show n - 2 + 1 = n - 1 by omega])
          refine ⟨u' * g0, P.mul_mem hu'P hg0_mem, ?_⟩
          simpa [mul_assoc, mul_inv_rev] using hu'_conj
  obtain ⟨a, ha_lt, ha_eq⟩ := dihed_posRoot_has_index cs hij hm hs₁_mem hα₁
  obtain ⟨b, hb_lt, hb_eq⟩ := dihed_posRoot_has_index cs hij hm hs₂_mem hα₂
  have hinner : M.geometricForm α₁.1 α₂.1 = Real.cos (((a : ℝ) - (b : ℝ)) * θ) := by
    rw [ha_eq, hb_eq]
    exact dihed_ray_geometricForm hm (by simp [CoxeterMatrix.geometricForm_single_single, m]) a b
  have hcos_pos : 0 < c := by
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ_pos], ?_⟩
    exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by exact_mod_cast (show 2 < m by omega))
  rw [hinner] at hform_abs
  set d := Int.natAbs ((a : ℤ) - (b : ℤ))
  have hd_lt : d < m := by omega
  have hcos_d : |Real.cos ((d : ℝ) * θ)| = c := by
    have hcos_eq : Real.cos (((a : ℝ) - (b : ℝ)) * θ) = Real.cos ((d : ℝ) * θ) := by
      rcases le_total (b : ℤ) (a : ℤ) with hle | hle
      · have h1 : (d : ℝ) = (a : ℝ) - (b : ℝ) := by
          have hz : ((d : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) :=
            Int.ofNat_natAbs_of_nonneg (sub_nonneg.mpr hle)
          exact_mod_cast hz
        rw [h1]
      · have h1 : (d : ℝ) = -((a : ℝ) - (b : ℝ)) := by
          have hz : ((d : ℕ) : ℤ) = -((a : ℤ) - (b : ℤ)) :=
            Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr hle)
          exact_mod_cast hz
        rw [h1, neg_mul, Real.cos_neg]
    rwa [← hcos_eq]
  have hd_cases : d = 1 ∨ d = m - 1 := by
    by_contra hno
    rcases eq_or_ne d 0 with hd0 | hd_ne0
    · simp [hd0, c] at hcos_d
      have : c < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_lt_pi.le hθ_pos
      linarith
    · by_cases hle_half : (d : ℝ) * θ ≤ Real.pi / 2
      · have hpos_d : 0 ≤ Real.cos ((d : ℝ) * θ) :=
          Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ (d : ℝ) * θ by positivity], hle_half⟩
        rw [abs_of_nonneg hpos_d] at hcos_d
        have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (x := θ) (y := (d : ℝ) * θ)
          hθ_pos.le (by linarith [Real.pi_pos])
          (by simpa [one_mul] using
            mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (show 1 < d by omega)) hθ_pos)
        linarith
      · push Not at hle_half
        have hneg_d : Real.cos ((d : ℝ) * θ) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hle_half.le
            (by have : (d : ℝ) * θ ≤ (m : ℝ) * θ :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hθ_pos.le
                linarith)
        rw [abs_of_nonpos hneg_d, ← Real.cos_pi_sub] at hcos_d
        have harg : Real.pi - (d : ℝ) * θ = ((m - d : ℕ) : ℝ) * θ := by
          have hcast : ((m - d + d : ℕ) : ℝ) = (m : ℝ) := by
            exact_mod_cast (show m - d + d = m by omega)
          push_cast at hcast
          have : ((m - d : ℕ) : ℝ) = (m : ℝ) - (d : ℝ) := by linarith
          rw [this, sub_mul, hmθ]
        rw [harg] at hcos_d
        have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (x := θ) (y := ((m - d : ℕ) : ℝ) * θ)
          hθ_pos.le
          (by have : ((m - d : ℕ) : ℝ) * θ ≤ (m : ℝ) * θ :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hθ_pos.le
              linarith)
          (by simpa [one_mul] using
            mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (show 1 < m - d by omega)) hθ_pos)
        linarith
  rcases hd_cases with hd1 | hdm
  · rcases le_total b a with hba | hab
    · have ha_eq_b1 : a = b + 1 := by omega
      obtain ⟨u, huP, hu_conj⟩ := hshift b (by omega) hs₂_mem hs₁_mem hα₂ hα₁ hb_eq
        (ha_eq_b1 ▸ ha_eq)
      exact ⟨u, huP, hu_conj.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
    · have hb_eq_a1 : b = a + 1 := by omega
      exact hshift a (by omega) hs₁_mem hs₂_mem hα₁ hα₂ ha_eq (hb_eq_a1 ▸ hb_eq)
  · refine ⟨1, P.one_mem, ?_⟩
    have ha_ray : α₁.1 = ray a := ha_eq
    have hb_ray : α₂.1 = ray b := hb_eq
    have hab : (a = 0 ∧ b = m - 1) ∨ (a = m - 1 ∧ b = 0) := by omega
    rcases hab with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
    · left
      rw [ha0, hray_zero] at ha_ray; rw [hb0, hray_last] at hb_ray
      exact ⟨by simp only [one_mul, inv_one, mul_one, ← hα₁, ← cs.reflectionOfPosRoot_single i]
                exact congrArg (fun x ↦ (cs.reflectionOfPosRoot x).1) (Subtype.ext ha_ray),
             by simp only [one_mul, inv_one, mul_one, ← hα₂, ← cs.reflectionOfPosRoot_single j]
                exact congrArg (fun x ↦ (cs.reflectionOfPosRoot x).1) (Subtype.ext hb_ray)⟩
    · right
      rw [ha0, hray_last] at ha_ray; rw [hb0, hray_zero] at hb_ray
      exact ⟨by simp only [one_mul, inv_one, mul_one, ← hα₁, ← cs.reflectionOfPosRoot_single j]
                exact congrArg (fun x ↦ (cs.reflectionOfPosRoot x).1) (Subtype.ext ha_ray),
             by simp only [one_mul, inv_one, mul_one, ← hα₂, ← cs.reflectionOfPosRoot_single i]
                exact congrArg (fun x ↦ (cs.reflectionOfPosRoot x).1) (Subtype.ext hb_ray)⟩

private lemma even_length_mul_iff_of_isReflection
    {w t : W} (ht : cs.IsReflection t) :
    Even (cs.length (w * t)) ↔ ¬ Even (cs.length w) := by
  obtain ⟨u, i, rfl⟩ := ht
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
  clear hω
  induction ω generalizing w with
  | nil =>
    simp only [CoxeterSystem.wordProd_nil, one_mul, inv_one, mul_one]
    rw [← cs.length_inv (w * cs.simple i), mul_inv_rev, (cs.isReflection_simple i).inv,
      cs.even_length_simple_mul_iff, cs.length_inv, Nat.not_even_iff_odd]
  | cons a l ihl =>
    rw [cs.wordProd_cons, mul_inv_rev]
    have hinv : (cs.simple a)⁻¹ = cs.simple a := (cs.isReflection_simple a).inv
    rw [hinv]
    have hassoc : w * (cs.simple a * cs.wordProd l * cs.simple i *
        ((cs.wordProd l)⁻¹ * cs.simple a)) =
        ((w * cs.simple a) * (cs.wordProd l * cs.simple i * (cs.wordProd l)⁻¹)) * cs.simple a := by
      group
    rw [hassoc, ← cs.length_inv (_ * cs.simple a), mul_inv_rev, hinv,
      cs.even_length_simple_mul_iff, cs.length_inv, ← Nat.not_even_iff_odd,
      ihl (w := w * cs.simple a),
      ← cs.length_inv (w * cs.simple a), mul_inv_rev, hinv,
      cs.even_length_simple_mul_iff, cs.length_inv, ← Nat.not_even_iff_odd]
    tauto

/-- Cardinality of a finite dihedral subgroup generated by two reflections `x, y` with
`orderOf (x * y) ≠ 0` is `2 * orderOf (x * y)`. -/
lemma natCard_dihedral_closure_eq_two_mul_orderOf
    {x y : W} (hx : cs.IsReflection x) (hy : cs.IsReflection y)
    (hm_ne0 : orderOf (x * y) ≠ 0) :
    Nat.card (Subgroup.closure ({x, y} : Set W)) = 2 * orderOf (x * y) := by
  classical
  set m := orderOf (x * y)
  have hpow_m : (x * y) ^ m = 1 := pow_orderOf_eq_one (x * y)
  let H := Subgroup.closure ({x, y} : Set W)
  have hxH : x ∈ H := Subgroup.subset_closure (by simp)
  have hyH : y ∈ H := Subgroup.subset_closure (by simp)
  have hxyH : x * y ∈ H := H.mul_mem hxH hyH
  have heven_pow : ∀ k : ℕ, Even (cs.length ((x * y) ^ k)) := by
    intro k; induction k with
    | zero => simp [cs.length_one]
    | succ k ihk =>
      rw [pow_succ, ← mul_assoc]
      have h1 := even_length_mul_iff_of_isReflection cs (w := (x * y) ^ k) hx
      have h2 := even_length_mul_iff_of_isReflection cs (w := (x * y) ^ k * x) hy
      tauto
  have hodd_pow_x : ∀ k : ℕ, Odd (cs.length ((x * y) ^ k * x)) := by
    intro k; rw [← Nat.not_even_iff_odd]
    have h1 := even_length_mul_iff_of_isReflection cs (w := (x * y) ^ k) hx
    have h2 := heven_pow k; tauto
  have hpow_lt : ∀ {u v : ℕ}, u < v → v < m → (x * y) ^ u = (x * y) ^ v → False := by
    intro u v huv hv huv_eq
    have h1 : (x * y) ^ (v - u) = 1 := by
      apply mul_left_cancel (a := (x * y) ^ u)
      rw [← pow_add, show u + (v - u) = v by omega, huv_eq, mul_one]
    have hle := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
    change m ≤ v - u at hle; omega
  have hpow_inj : ∀ {a b : ℕ}, a < m → b < m → (x * y) ^ a = (x * y) ^ b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact False.elim (hpow_lt hlt hb hab)
    · rfl
    · exact False.elim (hpow_lt hgt ha hab.symm)
  let f : Fin m ⊕ Fin m → H := fun s ↦ match s with
    | Sum.inl k => ⟨(x * y) ^ (k : ℕ), H.pow_mem hxyH _⟩
    | Sum.inr k => ⟨(x * y) ^ (k : ℕ) * x, H.mul_mem (H.pow_mem hxyH _) hxH⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) hab
      · congr 1; ext
        exact hpow_inj a.2 b.2 (congrArg Subtype.val hab)
      · exfalso
        have hlen := congrArg (fun z : H ↦ cs.length z.1) hab
        have he := heven_pow a.1
        have ho := hodd_pow_x b.1
        rw [hlen] at he
        exact Nat.not_even_iff_odd.mpr ho he
      · exfalso
        have hlen := congrArg (fun z : H ↦ cs.length z.1) hab
        have ho := hodd_pow_x a.1
        have he := heven_pow b.1
        rw [hlen] at ho
        exact Nat.not_even_iff_odd.mpr ho he
      · congr 1; ext
        have h1 : (x * y) ^ (a : ℕ) * x = (x * y) ^ (b : ℕ) * x := congrArg Subtype.val hab
        exact hpow_inj a.2 b.2 (mul_right_cancel h1)
    · rintro ⟨z, hz⟩
      let S_fin : Set W := (fun k : Fin m ↦ (x * y) ^ (k : ℕ)) '' Set.univ ∪
        (fun k : Fin m ↦ (x * y) ^ (k : ℕ) * x) '' Set.univ
      have hmod_pow : ∀ l : ℕ, (x * y) ^ l = (x * y) ^ (l % m) := by
        intro l
        have hdiv := Nat.div_add_mod l m
        calc
          (x * y) ^ l = (x * y) ^ (m * (l / m) + l % m) := by rw [hdiv]
          _ = ((x * y) ^ m) ^ (l / m) * (x * y) ^ (l % m) := by rw [pow_add, pow_mul]
          _ = (x * y) ^ (l % m) := by rw [hpow_m, one_pow, one_mul]
      have hzS : z ∈ S_fin := by
        refine Subgroup.closure_induction (p := fun w _ ↦ w ∈ S_fin)
          (fun w hw ↦ by
            rcases hw with hw1 | hw2
            · right; refine ⟨⟨0, by omega⟩, Set.mem_univ _, ?_⟩; simp [hw1]
            · right; refine ⟨⟨m - 1, by omega⟩, Set.mem_univ _, ?_⟩
              have h1 : (x * y) ^ (m - 1) * (x * y) = 1 := by
                rw [← pow_succ, show m - 1 + 1 = m by omega, hpow_m]
              calc
                (x * y) ^ (m - 1) * x = (x * y) ^ (m - 1) * x * 1 := (mul_one _).symm
                _ = (x * y) ^ (m - 1) * x * (y * y) := by rw [hy.mul_self]
                _ = ((x * y) ^ (m - 1) * (x * y)) * y := by group
                _ = y := by rw [h1, one_mul]
                _ = w := hw2.symm)
          (Or.inl ⟨⟨0, by omega⟩, Set.mem_univ _, by simp⟩)
          (fun a b _ _ ha hb ↦ ?_)
          (fun a _ ha ↦ ?_) hz
        · have hrot_mul : ∀ (k : ℕ) (w : W), w ∈ S_fin → (x * y) ^ k * w ∈ S_fin := by
            intro k w hw
            rcases hw with ⟨⟨r, hr⟩, _, rfl⟩ | ⟨⟨r, hr⟩, _, rfl⟩
            · left; exact ⟨⟨(k + r) % m, Nat.mod_lt _ (by omega)⟩, Set.mem_univ _, by
                dsimp only; rw [← hmod_pow (k + r), pow_add]⟩
            · right; exact ⟨⟨(k + r) % m, Nat.mod_lt _ (by omega)⟩, Set.mem_univ _, by
                dsimp only; rw [← hmod_pow (k + r), pow_add, mul_assoc]⟩
          have hx_mul : ∀ (w : W), w ∈ S_fin → x * w ∈ S_fin := by
            intro w hw
            have hconj_r : ∀ l : ℕ, x * (x * y) ^ l = (x * y)⁻¹ ^ l * x := by
              intro l; induction l with
              | zero => simp
              | succ l ihl =>
                rw [pow_succ', ← mul_assoc]
                have hstep : x * (x * y) = (x * y)⁻¹ * x := by
                  rw [mul_inv_rev, hx.inv, hy.inv, ← mul_assoc, hx.mul_self, one_mul, mul_assoc,
                    hx.mul_self, mul_one]
                rw [hstep, mul_assoc, ihl, ← mul_assoc, ← pow_succ']
            have hpow_mr : ∀ r : ℕ, r < m → ((x * y) ^ r)⁻¹ = (x * y) ^ (m - r) := by
              intro r hr
              apply mul_left_cancel (a := (x * y) ^ r)
              rw [mul_inv_cancel, ← pow_add, show r + (m - r) = m by omega, hpow_m]
            rcases hw with ⟨⟨r, hr⟩, _, rfl⟩ | ⟨⟨r, hr⟩, _, rfl⟩
            · right; refine ⟨⟨(m - r) % m, Nat.mod_lt _ (by omega)⟩, Set.mem_univ _, ?_⟩
              dsimp only; rw [← hmod_pow (m - r), ← hpow_mr r hr, ← inv_pow, hconj_r r]
            · left; refine ⟨⟨(m - r) % m, Nat.mod_lt _ (by omega)⟩, Set.mem_univ _, ?_⟩
              dsimp only; rw [← hmod_pow (m - r), ← hpow_mr r hr, ← inv_pow,
                ← mul_assoc, hconj_r r, mul_assoc, hx.mul_self, mul_one]
          rcases ha with ⟨⟨k, _⟩, _, rfl⟩ | ⟨⟨k, _⟩, _, rfl⟩
          · exact hrot_mul k b hb
          · rw [mul_assoc]; exact hrot_mul k (x * b) (hx_mul b hb)
        · rcases ha with ⟨⟨k, hk⟩, _, rfl⟩ | ⟨⟨k, hk⟩, _, rfl⟩
          · left; refine ⟨⟨(m - k) % m, Nat.mod_lt _ (by omega)⟩, Set.mem_univ _, ?_⟩
            dsimp only
            have hpow_mk : ((x * y) ^ k)⁻¹ = (x * y) ^ (m - k) := by
              apply mul_left_cancel (a := (x * y) ^ k)
              rw [mul_inv_cancel, ← pow_add, show k + (m - k) = m by omega, hpow_m]
            rw [← hmod_pow (m - k), hpow_mk]
          · right; refine ⟨⟨k, hk⟩, Set.mem_univ _, ?_⟩
            dsimp only
            rw [mul_inv_rev, hx.inv]
            have hconj_r : ∀ l : ℕ, x * ((x * y) ^ l)⁻¹ = (x * y) ^ l * x := by
              intro l; induction l with
              | zero => simp
              | succ l ihl =>
                rw [pow_succ, mul_inv_rev, ← mul_assoc]
                have hstep : x * (x * y)⁻¹ = (x * y) * x := by
                  rw [mul_inv_rev, hx.inv, hy.inv, mul_assoc]
                rw [hstep, mul_assoc, ihl, ← mul_assoc, ← pow_succ', pow_succ]
            exact (hconj_r k).symm
      rcases hzS with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
      · exact ⟨Sum.inl k, Subtype.ext rfl⟩
      · exact ⟨Sum.inr k, Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_sum, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  omega

/-- Alternating reflection word `x, yxy, xyxyx, ...` (for `b = 0`) and `y, xyx, yxyxy, ...`
(for `b = 1`). -/
private def dihedAltConj {G : Type*} [Mul G] (x y : G) : Fin 2 → ℕ → G
  | b, 0 => if b = 0 then x else y
  | b, n + 1 => if b = 0 then x * dihedAltConj x y 1 n * x else y * dihedAltConj x y 0 n * y

private lemma map_dihedAltConj {G H : Type*} [MulOneClass G] [MulOneClass H]
    (φ : G →* H) (x y : G) :
    ∀ (b : Fin 2) (n : ℕ), φ (dihedAltConj x y b n) = dihedAltConj (φ x) (φ y) b n
  | b, 0 => by rcases fin2_eq b with rfl | rfl <;> simp [dihedAltConj]
  | b, n + 1 => by
    rcases fin2_eq b with rfl | rfl <;>
      simp [dihedAltConj, map_dihedAltConj φ x y _ n]

private lemma sin_orderOf_mul_ne_zero_false
    {t₁ t₂ : W} (hne : t₁ ≠ t₂)
    {β₁ β₂ : cs.posGeometricRoots}
    (hβ₁ : (cs.reflectionOfPosRoot β₁).1 = t₁)
    (hβ₂ : (cs.reflectionOfPosRoot β₂).1 = t₂)
    {c φ : ℝ}
    (hform_c : M.geometricForm β₁.1 β₂.1 = -c)
    (hsinφ_pos : 0 < Real.sin φ)
    (hcheb_sin : ∀ j : ℕ, chebPoly c j = Real.sin ((j : ℝ) * φ) / Real.sin φ)
    (hsin_m_ne : Real.sin ((orderOf (t₁ * t₂) : ℝ) * φ) ≠ 0) : False := by
  set m := orderOf (t₁ * t₂)
  have hord_comm : orderOf (t₂ * t₁) = orderOf (t₁ * t₂) := by
    apply Nat.dvd_antisymm
    · refine orderOf_dvd_of_pow_eq_one ?_
      have hconj : t₂ * (t₁ * t₂) * t₂⁻¹ = t₂ * t₁ := by group
      rw [← hconj, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
    · refine orderOf_dvd_of_pow_eq_one ?_
      have hconj : t₁ * (t₂ * t₁) * t₁⁻¹ = t₁ * t₂ := by group
      rw [← hconj, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
  have hpow_m : (t₂ * t₁) ^ m = 1 := by
    have h := pow_orderOf_eq_one (t₂ * t₁)
    rwa [hord_comm] at h
  have hfix : cs.geometricRepresentation ((t₂ * t₁) ^ m) β₂.1 = β₂.1 := by
    rw [hpow_m, map_one, one_apply_eq_self]
  have hall_pow : ∀ l : ℕ, dihedRay c β₁.1 β₂.1 1 (2 * l) =
      cs.geometricRepresentation ((t₂ * t₁) ^ l) β₂.1 := by
    intro l; induction l with
    | zero => simp
    | succ l ihl =>
      rw [show 2 * (l + 1) = (2 * l + 1) + 1 by omega,
        ← (geometricRepresentation_dihedRay_succ cs hform_c (2 * l + 1)).2,
        ← (geometricRepresentation_dihedRay_succ cs hform_c (2 * l)).1,
        hβ₁, hβ₂, ihl, pow_succ', map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp]
  have heq_m : dihedRay c β₁.1 β₂.1 1 (2 * m) = β₂.1 := (hall_pow m).trans hfix
  by_cases hsin2m : Real.sin (((2 * m : ℕ) : ℝ) * φ) = 0
  · have hcos_m0 : Real.cos ((m : ℝ) * φ) = 0 := by
      have h2m : ((2 * m : ℕ) : ℝ) * φ = 2 * ((m : ℝ) * φ) := by push_cast; ring
      rw [h2m, Real.sin_two_mul] at hsin2m
      exact (mul_eq_zero.mp hsin2m).resolve_left
        (mul_ne_zero two_ne_zero (by simpa [m] using hsin_m_ne))
    have hsin2m1 : Real.sin (((2 * m + 1 : ℕ) : ℝ) * φ) = -Real.sin φ := by
      have harg : ((2 * m + 1 : ℕ) : ℝ) * φ = 2 * ((m : ℝ) * φ) + φ := by push_cast; ring
      rw [harg, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul, hcos_m0]; ring
    simp only [dihedRay_one, hcheb_sin, hsin2m,
      zero_div, zero_smul, zero_add, hsin2m1, neg_div, div_self hsinφ_pos.ne'] at heq_m
    have h1 := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β₂.2).1
    have h0 : β₂.1 = 0 := by
      ext i; have hi := congrArg (fun x : B →₀ ℝ ↦ x i) heq_m
      simp only [neg_one_smul, Finsupp.neg_apply, Finsupp.zero_apply] at hi ⊢; linarith
    rw [h0, map_zero] at h1; exact zero_ne_one h1
  · have hlin : (Real.sin (((2 * m : ℕ) : ℝ) * φ) / Real.sin φ) • β₁.1 +
        (Real.sin (((2 * m + 1 : ℕ) : ℝ) * φ) / Real.sin φ - 1) • β₂.1 = 0 := by
      ext i
      have hi := congrArg (fun x : B →₀ ℝ ↦ x i) heq_m
      simp only [dihedRay_one, hcheb_sin,
        Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at hi ⊢
      have hsub : (Real.sin (((2 * m : ℕ) : ℝ) * φ) / Real.sin φ) * β₁.1 i +
          (Real.sin (((2 * m + 1 : ℕ) : ℝ) * φ) / Real.sin φ - 1) * β₂.1 i =
          (Real.sin (((2 * m : ℕ) : ℝ) * φ) / Real.sin φ * β₁.1 i +
            Real.sin (((2 * m + 1 : ℕ) : ℝ) * φ) / Real.sin φ * β₂.1 i) - β₂.1 i := by ring
      rw [hsub, hi]; ring
    set u := Real.sin (((2 * m : ℕ) : ℝ) * φ) / Real.sin φ
    set v := Real.sin (((2 * m + 1 : ℕ) : ℝ) * φ) / Real.sin φ - 1
    have hu_ne : u ≠ 0 := div_ne_zero hsin2m hsinφ_pos.ne'
    have hcol : β₁.1 = (-(v / u)) • β₂.1 := by
      ext i
      have hi := congrArg (fun x : B →₀ ℝ ↦ x i) hlin
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at hi ⊢
      have hmul : u * β₁.1 i = -(v * β₂.1 i) := by linarith
      calc
        β₁.1 i = u⁻¹ * (u * β₁.1 i) := by rw [inv_mul_cancel_left₀ hu_ne]
        _ = u⁻¹ * (-(v * β₂.1 i)) := by rw [hmul]
        _ = -(v / u) * β₂.1 i := by ring
    have hsq1 := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β₁.2).1
    rw [hcol, map_smul, map_smul, LinearMap.smul_apply,
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β₂.2).1,
      smul_eq_mul, smul_eq_mul, mul_one] at hsq1
    rcases mul_self_eq_one_iff.mp hsq1 with h1 | h1
    · have hβ_eq : β₁.1 = β₂.1 := by rw [hcol, h1, one_smul]
      exact hne (by
        rw [← hβ₁, ← hβ₂]
        exact congrArg (fun x : cs.posGeometricRoots ↦ (cs.reflectionOfPosRoot x).1)
          (Subtype.ext hβ_eq))
    · have hneg_eq : β₁.1 = -β₂.1 := by
        ext i; have hi := congrArg (fun x : B →₀ ℝ ↦ x i) hcol
        simp only [h1, Finsupp.smul_apply, Finsupp.neg_apply, smul_eq_mul] at hi ⊢; linarith
      exact lt_asymm (neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp β₂.2).2)
        (by rw [← hneg_eq]; exact (cs.mem_posGeometricRoots.mp β₁.2).2)

private lemma orderOf_mul_arccos_eq_pi
    {t₁ t₂ : W} (ht₁_refl : cs.IsReflection t₁) (ht₂_refl : cs.IsReflection t₂)
    (hne : t₁ ≠ t₂) (hm : 3 ≤ orderOf (t₁ * t₂))
    {H : Subgroup W} (hH_eq : H = Subgroup.closure ({t₁, t₂} : Set W))
    (hH_refl : cs.IsReflectionSubgroup H)
    (h1_canH : t₁ ∈ cs.canonicalGenerators H) (h2_canH : t₂ ∈ cs.canonicalGenerators H)
    (hcan_H : cs.canonicalGenerators H = {t₁, t₂})
    {β₁ β₂ : cs.posGeometricRoots}
    (hβ₁ : (cs.reflectionOfPosRoot β₁).1 = t₁)
    (hβ₂ : (cs.reflectionOfPosRoot β₂).1 = t₂)
    {c φ : ℝ}
    (hform_c : M.geometricForm β₁.1 β₂.1 = -c)
    (hcos_φ : Real.cos φ = c) (hφ_pos : 0 < φ) (hφ_le_half : φ ≤ Real.pi / 2)
    (hsinφ_pos : 0 < Real.sin φ)
    (hcheb_sin : ∀ j : ℕ, chebPoly c j = Real.sin ((j : ℝ) * φ) / Real.sin φ) :
    (orderOf (t₁ * t₂) : ℝ) * φ = Real.pi := by
  classical
  set m := orderOf (t₁ * t₂)
  by_contra hne_pi
  rcases lt_or_gt_of_ne hne_pi with hlt | hgt
  · exact sin_orderOf_mul_ne_zero_false cs hne hβ₁ hβ₂ hform_c hsinφ_pos hcheb_sin
      (by simpa [m] using (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hφ_pos) hlt).ne')
  · have hex : ∃ n : ℕ, 1 ≤ n ∧ Real.pi < (n : ℝ) * φ := ⟨m, by omega, hgt⟩
    let n₀ := Nat.find hex
    have hn₀_spec : 1 ≤ n₀ ∧ Real.pi < (n₀ : ℝ) * φ := Nat.find_spec hex
    have hn₀_le_m : n₀ ≤ m := Nat.find_min' hex ⟨by omega, hgt⟩
    have hn₀_gt1 : 1 < n₀ := by
      by_contra h1; have : n₀ = 1 := by omega
      rw [this, Nat.cast_one, one_mul] at hn₀_spec; linarith [Real.pi_pos]
    have hn₀_prev : ((n₀ - 1 : ℕ) : ℝ) * φ ≤ Real.pi := by
      by_contra h1; push Not at h1
      have := Nat.find_min' hex ⟨by omega, h1⟩; omega
    have hn₀_lt_2pi : (n₀ : ℝ) * φ < 2 * Real.pi := by
      have hcast : ((n₀ - 1 + 1 : ℕ) : ℝ) = (n₀ : ℝ) := by
        exact_mod_cast (show n₀ - 1 + 1 = n₀ by omega)
      push_cast at hcast
      have : (n₀ : ℝ) * φ = ((n₀ - 1 : ℕ) : ℝ) * φ + φ := by
        have : (n₀ : ℝ) = ((n₀ - 1 : ℕ) : ℝ) + 1 := by linarith
        rw [this, add_mul, one_mul]
      linarith [Real.pi_pos]
    have hsin_neg_pi : ∀ x : ℝ, Real.pi < x → x < 2 * Real.pi → Real.sin x < 0 := by
      intro x hx1 hx2
      have h1 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hx1) (by linarith)
      rw [Real.sin_sub_pi] at h1; linarith
    have hsin_neg : Real.sin ((n₀ : ℝ) * φ) < 0 :=
      hsin_neg_pi _ hn₀_spec.2 hn₀_lt_2pi
    have hsin_prev_nn : 0 ≤ Real.sin (((n₀ - 1 : ℕ) : ℝ) * φ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hn₀_prev
    have hcheb_n0_neg : chebPoly c n₀ < 0 := by
      rw [hcheb_sin]; exact div_neg_of_neg_of_pos hsin_neg hsinφ_pos
    have hcheb_prev_nn : 0 ≤ chebPoly c (n₀ - 1) := by
      rw [hcheb_sin]; exact div_nonneg hsin_prev_nn hsinφ_pos.le
    let e2 : Fin 2 ≃ cs.canonicalGenerators H :=
      { toFun := fun i ↦ if i = 0 then ⟨t₁, h1_canH⟩ else ⟨t₂, h2_canH⟩
        invFun := fun y ↦ if y.1 = t₁ then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
        right_inv := fun y ↦ by
          have hy : y.1 ∈ ({t₁, t₂} : Set W) := hcan_H ▸ y.2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with h1 | h2
          · ext; dsimp only; simp only [h1, ↓reduceIte]
          · ext; dsimp only; simp only [h2, hne.symm, ↓reduceIte]; rfl }
    let k := m - 2
    have hk_add : k + 2 = m := by omega
    have hord_comm : orderOf (t₂ * t₁) = orderOf (t₁ * t₂) := by
      apply Nat.dvd_antisymm
      · refine orderOf_dvd_of_pow_eq_one ?_
        have hconj : t₂ * (t₁ * t₂) * t₂⁻¹ = t₂ * t₁ := by group
        rw [← hconj, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
      · refine orderOf_dvd_of_pow_eq_one ?_
        have hconj : t₁ * (t₂ * t₁) * t₁⁻¹ = t₁ * t₂ := by group
        rw [← hconj, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
    have hM2 : (cs.reflectionSubgroupMatrix H).reindex e2.symm = CoxeterMatrix.I k := by
      ext a b
      have he0 : (e2 0 : W) = t₁ := rfl
      have he1 : (e2 1 : W) = t₂ := rfl
      fin_cases a <;> fin_cases b <;>
        simp [CoxeterMatrix.reindex, CoxeterMatrix.I, CoxeterSystem.reflectionSubgroupMatrix_apply,
          he0, he1, hk_add, m, hord_comm]
    let csH2 := (cs.reflectionSubgroupSystem hH_refl).reindex e2.symm
    let r : Fin 2 → ℕ → H := fun b n ↦
      csH2.wordProd (CoxeterSystem.dihedralAltWord b (2 * n + 1))
    have hray_pos : ∀ n : ℕ, n ≤ n₀ - 2 → ∀ b : Fin 2,
        ∃ hp : dihedRay c β₁.1 β₂.1 b n ∈ cs.posGeometricRoots,
          (cs.reflectionOfPosRoot ⟨dihedRay c β₁.1 β₂.1 b n, hp⟩).1 = (r b n).1 := by
      intro n
      induction n with
      | zero =>
        intro _ b
        rcases fin2_eq b with rfl | rfl
        · have h1 : dihedRay c β₁.1 β₂.1 0 0 = β₁.1 := by simp
          have hp0 : dihedRay c β₁.1 β₂.1 0 0 ∈ cs.posGeometricRoots := by rw [h1]; exact β₁.2
          refine ⟨hp0, ?_⟩
          rw [show (⟨_, hp0⟩ : cs.posGeometricRoots) = β₁ from Subtype.ext h1, hβ₁]
          simp [r, CoxeterSystem.alternatingWord, csH2, cs.reflectionSubgroupSystem_simple, e2]
        · have h1 : dihedRay c β₁.1 β₂.1 1 0 = β₂.1 := by simp
          have hp1 : dihedRay c β₁.1 β₂.1 1 0 ∈ cs.posGeometricRoots := by rw [h1]; exact β₂.2
          refine ⟨hp1, ?_⟩
          rw [show (⟨_, hp1⟩ : cs.posGeometricRoots) = β₂ from Subtype.ext h1, hβ₂]
          simp [r, CoxeterSystem.alternatingWord, csH2, cs.reflectionSubgroupSystem_simple, e2]
      | succ n ih =>
        intro hle b
        have ha_nn : 0 ≤ chebPoly c (n + 1) := by
          rw [hcheb_sin]
          refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_) hsinφ_pos.le
          have : ((n + 1 : ℕ) : ℝ) ≤ ((n₀ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith
        have hb_nn : 0 ≤ chebPoly c (n + 2) := by
          rw [hcheb_sin]
          refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_) hsinφ_pos.le
          have : ((n + 2 : ℕ) : ℝ) ≤ ((n₀ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith
        rcases fin2_eq b with rfl | rfl
        · obtain ⟨hp1, hr1⟩ := ih (by omega) 1
          have hstep := (geometricRepresentation_dihedRay_succ cs hform_c n).1
          have hmem_r : dihedRay c β₁.1 β₂.1 0 (n + 1) ∈ cs.geometricRoots := by
            rw [← hstep, cs.geometricRepresentation_apply_mem_geometricRoots_iff]
            exact (cs.mem_posGeometricRoots.mp hp1).1
          have hp : dihedRay c β₁.1 β₂.1 0 (n + 1) ∈ cs.posGeometricRoots := by
            refine posGeometricRoots_of_nonneg cs hmem_r (fun i ↦ ?_)
            simp only [dihedRay_zero, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
            exact add_nonneg (mul_nonneg hb_nn ((cs.mem_posGeometricRoots.mp β₁.2).2.le i))
              (mul_nonneg ha_nn ((cs.mem_posGeometricRoots.mp β₂.2).2.le i))
          refine ⟨hp, ?_⟩
          rw [reflectionOfPosRoot_conj_apply cs (γ := ⟨_, hp1⟩) (Or.inl hstep.symm), hr1,
            hβ₁, ht₁_refl.inv]
          have hword : r 0 (n + 1) = csH2.simple 0 * r 1 n * csH2.simple 0 := by
            dsimp only [r]
            simp only [CoxeterSystem.dihedralAltWord_zero, CoxeterSystem.dihedralAltWord_one]
            rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by omega,
              CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ,
              List.concat_eq_append, csH2.wordProd_cons, csH2.wordProd_append]
            simp [show Even (2 * n + 2) from ⟨n + 1, by omega⟩, csH2.wordProd_cons, mul_assoc]
          rw [hword]; simp [csH2, cs.reflectionSubgroupSystem_simple, e2, mul_assoc]
        · obtain ⟨hp0, hr0⟩ := ih (by omega) 0
          have hstep := (geometricRepresentation_dihedRay_succ cs hform_c n).2
          have hmem_r : dihedRay c β₁.1 β₂.1 1 (n + 1) ∈ cs.geometricRoots := by
            rw [← hstep, cs.geometricRepresentation_apply_mem_geometricRoots_iff]
            exact (cs.mem_posGeometricRoots.mp hp0).1
          have hp : dihedRay c β₁.1 β₂.1 1 (n + 1) ∈ cs.posGeometricRoots := by
            refine posGeometricRoots_of_nonneg cs hmem_r (fun i ↦ ?_)
            simp only [dihedRay_one, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
            exact add_nonneg (mul_nonneg ha_nn ((cs.mem_posGeometricRoots.mp β₁.2).2.le i))
              (mul_nonneg hb_nn ((cs.mem_posGeometricRoots.mp β₂.2).2.le i))
          refine ⟨hp, ?_⟩
          rw [reflectionOfPosRoot_conj_apply cs (γ := ⟨_, hp0⟩) (Or.inl hstep.symm), hr0,
            hβ₂, ht₂_refl.inv]
          have hword : r 1 (n + 1) = csH2.simple 1 * r 0 n * csH2.simple 1 := by
            dsimp only [r]
            simp only [CoxeterSystem.dihedralAltWord_zero, CoxeterSystem.dihedralAltWord_one]
            rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by omega,
              CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ,
              List.concat_eq_append, csH2.wordProd_cons, csH2.wordProd_append]
            simp [show Even (2 * n + 2) from ⟨n + 1, by omega⟩, csH2.wordProd_cons, mul_assoc]
          rw [hword]; simp [csH2, cs.reflectionSubgroupSystem_simple, e2, mul_assoc]
    obtain ⟨hp_n02, hr_n02⟩ := hray_pos (n₀ - 2) le_rfl 1
    have hstep_last := (geometricRepresentation_dihedRay_succ cs hform_c (n₀ - 2)).1
    have hcast_n0 : n₀ - 2 + 1 = n₀ - 1 := by omega
    rw [hcast_n0, hβ₁] at hstep_last
    have hmem_last : dihedRay c β₁.1 β₂.1 0 (n₀ - 1) ∈ cs.geometricRoots := by
      rw [← hstep_last, cs.geometricRepresentation_apply_mem_geometricRoots_iff]
      exact (cs.mem_posGeometricRoots.mp hp_n02).1
    have hword_last : r 0 (n₀ - 1) = csH2.simple 0 * r 1 (n₀ - 2) * csH2.simple 0 := by
      dsimp only [r]
      simp only [CoxeterSystem.dihedralAltWord_zero, CoxeterSystem.dihedralAltWord_one]
      have h21 : 2 * (n₀ - 1) + 1 = 2 * (n₀ - 2) + 3 := by omega
      rw [h21, show 2 * (n₀ - 2) + 3 = (2 * (n₀ - 2) + 1 + 1) + 1 by omega,
        CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ,
        List.concat_eq_append, csH2.wordProd_cons, csH2.wordProd_append]
      simp [show Even (2 * (n₀ - 2) + 2) from ⟨n₀ - 1, by omega⟩, csH2.wordProd_cons, mul_assoc]
    have hm_ge_2pi : 2 * Real.pi ≤ (m : ℝ) * φ := by
      by_contra hm_lt_2pi; push Not at hm_lt_2pi
      exact sin_orderOf_mul_ne_zero_false cs hne hβ₁ hβ₂ hform_c hsinφ_pos hcheb_sin
        (by simpa [m] using (hsin_neg_pi _ hgt hm_lt_2pi).ne)
    have hlen_cast : ∀ (M' : CoxeterMatrix (Fin 2)) (cs' : CoxeterSystem M' H)
        (hM' : M' = CoxeterMatrix.I k) (b : Fin 2) (l : ℕ), l ≤ k + 2 →
        cs'.length (cs'.wordProd (CoxeterSystem.dihedralAltWord b l)) = l := by
      rintro _ cs' rfl b l hl; exact cs'.length_wordProd_dihedralAltWord b hl
    rcases eq_or_lt_of_le hn₀_prev with heq_pi | hlt_pi
    · have hcheb_zero : chebPoly c (n₀ - 1) = 0 := by
        rw [hcheb_sin, heq_pi, Real.sin_pi, zero_div]
      have hray_eq : dihedRay c β₁.1 β₂.1 0 (n₀ - 1) = chebPoly c n₀ • β₁.1 := by
        have hcast : n₀ - 1 + 1 = n₀ := by omega
        simp [hcast, hcheb_zero]
      have hsq_n0 : chebPoly c n₀ * chebPoly c n₀ = 1 := by
        have h1 := cs.geometricForm_self_of_mem_geometricRoots hmem_last
        rw [hray_eq, map_smul, map_smul, LinearMap.smul_apply,
          cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β₁.2).1,
          smul_eq_mul, smul_eq_mul, mul_one] at h1
        exact h1
      have hcheb_neg1 : chebPoly c n₀ = -1 := by
        rcases mul_self_eq_one_iff.mp hsq_n0 with h1 | h1
        · linarith
        · exact h1
      have hneg_eq : dihedRay c β₁.1 β₂.1 0 (n₀ - 1) = -β₁.1 := by
        rw [hray_eq, hcheb_neg1, neg_one_smul]
      have hconj_eq : t₁ * (r 1 (n₀ - 2)).1 * t₁⁻¹ = t₁ := by
        have h1 := reflectionOfPosRoot_conj_apply cs (γ := ⟨_, hp_n02⟩) (η := β₁)
          (Or.inr (by rw [hstep_last, hneg_eq, neg_neg]))
        rw [hr_n02, hβ₁] at h1
        exact h1.symm
      have hr_eq_t1 : (r 1 (n₀ - 2)).1 = t₁ := by
        calc
          (r 1 (n₀ - 2)).1 = t₁⁻¹ * (t₁ * (r 1 (n₀ - 2)).1 * t₁⁻¹) * t₁ := by group
          _ = t₁⁻¹ * t₁ * t₁ := by rw [hconj_eq]
          _ = t₁ := by group
      have h2n0_le_m : 2 * (n₀ - 1) ≤ m := by
        have h1 : ((2 * (n₀ - 1) : ℕ) : ℝ) * φ ≤ (m : ℝ) * φ := by push_cast; linarith
        exact Nat.cast_le.mp ((mul_le_mul_iff_of_pos_right hφ_pos).mp h1)
      have hprod_one : csH2.simple 0 * r 1 (n₀ - 2) = 1 := by
        apply Subtype.ext
        have hs0 : (csH2.simple 0 : H).1 = t₁ := by simp [csH2, e2]
        rw [Subgroup.coe_mul, hs0, hr_eq_t1, ht₁_refl.mul_self, Subgroup.coe_one]
      have hlen_gt0 : 0 < csH2.length (csH2.simple 0 * r 1 (n₀ - 2)) := by
        have hword2 : csH2.simple 0 * r 1 (n₀ - 2) =
            csH2.wordProd (CoxeterSystem.dihedralAltWord 1 (2 * (n₀ - 2) + 2)) := by
          dsimp only [r]
          simp only [CoxeterSystem.dihedralAltWord_one]
          conv_rhs =>
            rw [show 2 * (n₀ - 2) + 2 = (2 * (n₀ - 2) + 1) + 1 by omega,
              CoxeterSystem.alternatingWord_succ']
          rw [CoxeterSystem.wordProd_cons]
          have hnot_even : ¬ Even (2 * (n₀ - 2) + 1) := by rintro ⟨t, ht⟩; omega
          simp only [hnot_even, ↓reduceIte]
        rw [hword2, hlen_cast _ csH2 hM2 1 (2 * (n₀ - 2) + 2) (by rw [hk_add]; omega)]
        omega
      rw [hprod_one, csH2.length_one] at hlen_gt0; omega
    · have hlen_le_m : 2 * (n₀ - 1) + 1 ≤ k + 2 := by
        have hrem_gt : Real.pi < ((m - (n₀ - 1) : ℕ) : ℝ) * φ := by
          have hcast : ((m - (n₀ - 1) : ℕ) : ℝ) + ((n₀ - 1 : ℕ) : ℝ) = (m : ℝ) := by
            exact_mod_cast (show m - (n₀ - 1) + (n₀ - 1) = m by omega)
          rw [show ((m - (n₀ - 1) : ℕ) : ℝ) = (m : ℝ) - ((n₀ - 1 : ℕ) : ℝ) by linarith, sub_mul]
          linarith
        have hn_le_rem : n₀ ≤ m - (n₀ - 1) := Nat.find_min' hex ⟨by omega, hrem_gt⟩
        rw [hk_add]; omega
      have hlen_r0 : csH2.length (r 0 (n₀ - 1)) = 2 * (n₀ - 1) + 1 :=
        hlen_cast _ csH2 hM2 0 (2 * (n₀ - 1) + 1) hlen_le_m
      have hmul_r0 : csH2.simple 0 * r 0 (n₀ - 1) =
          csH2.wordProd (CoxeterSystem.dihedralAltWord 0 (2 * (n₀ - 2) + 2)) := by
        dsimp only [r]
        simp only [CoxeterSystem.dihedralAltWord_zero]
        conv_lhs =>
          rw [show 2 * (n₀ - 1) + 1 = (2 * (n₀ - 2) + 2) + 1 by omega,
            CoxeterSystem.alternatingWord_succ']
        rw [CoxeterSystem.wordProd_cons]
        simp only [show Even (2 * (n₀ - 2) + 2) from ⟨n₀ - 1, by omega⟩, ↓reduceIte,
          ← mul_assoc, CoxeterSystem.simple_mul_simple_self, one_mul]
      have hlen_mul : csH2.length (csH2.simple 0 * r 0 (n₀ - 1)) = 2 * (n₀ - 2) + 2 := by
        rw [hmul_r0]
        exact hlen_cast _ csH2 hM2 0 (2 * (n₀ - 2) + 2) (by omega)
      have hlen_sub_lt : (cs.reflectionSubgroupSystem hH_refl).length
          ((cs.reflectionSubgroupSystem hH_refl).simple ⟨t₁, h1_canH⟩ * r 0 (n₀ - 1)) <
          (cs.reflectionSubgroupSystem hH_refl).length (r 0 (n₀ - 1)) := by
        have heq_len : ∀ z : H, (cs.reflectionSubgroupSystem hH_refl).length z = csH2.length z := by
          intro z; apply le_antisymm
          · obtain ⟨ω, hω, hz⟩ := csH2.exists_isReduced z; subst hz
            have hprod : (cs.reflectionSubgroupSystem hH_refl).wordProd (ω.map e2) =
                csH2.wordProd ω := by
              clear hω; induction ω with
              | nil => simp
              | cons b l ih => simp [csH2, CoxeterSystem.wordProd_cons, ih]
            rw [hω.eq, ← List.length_map e2, ← hprod]
            exact (cs.reflectionSubgroupSystem hH_refl).length_wordProd_le _
          · obtain ⟨ω, hω, hz⟩ := (cs.reflectionSubgroupSystem hH_refl).exists_isReduced z; subst hz
            have hprod : csH2.wordProd (ω.map e2.symm) =
                (cs.reflectionSubgroupSystem hH_refl).wordProd ω := by
              clear hω; induction ω with
              | nil => simp
              | cons b l ih => simp [csH2, CoxeterSystem.wordProd_cons, ih]
            rw [hω.eq, ← List.length_map e2.symm, ← hprod]; exact csH2.length_wordProd_le _
        rw [heq_len, heq_len, hlen_r0]
        have hs0 : (cs.reflectionSubgroupSystem hH_refl).simple ⟨t₁, h1_canH⟩ = csH2.simple 0 := by
          simp [csH2, e2]
        rw [hs0, hlen_mul]; omega
      have ht1_inv_r : t₁ ∈ cs.leftInversions (r 0 (n₀ - 1)).1 := by
        have hsub_lt : (cs.subLeftInversions H (t₁ * (r 0 (n₀ - 1)).1)).ncard <
            (cs.subLeftInversions H (r 0 (n₀ - 1)).1).ncard := by
          have hs0_val : ((cs.reflectionSubgroupSystem hH_refl).simple ⟨t₁, h1_canH⟩ *
              r 0 (n₀ - 1)).1 = t₁ * (r 0 (n₀ - 1)).1 := by
            rw [Subgroup.coe_mul, cs.reflectionSubgroupSystem_simple]
          simpa only [cs.reflectionSubgroupSystem_length, hs0_val] using hlen_sub_lt
        by_contra hnot_mem
        have hnot_sub : t₁ ∉ cs.subLeftInversions H (r 0 (n₀ - 1)).1 := fun h ↦
          hnot_mem (cs.mem_subLeftInversions.mp h).1
        have hmul_sub : cs.subLeftInversions H (t₁ * (r 0 (n₀ - 1)).1) =
            symmDiff {t₁}
              ((fun x ↦ t₁ * x * t₁⁻¹) '' cs.subLeftInversions H (r 0 (n₀ - 1)).1) := by
          rw [cs.subLeftInversions_mul (cs.mem_canonicalGenerators.mp h1_canH).2.1,
            (cs.mem_canonicalGenerators.mp h1_canH).2.2]
        have hnot_img : t₁ ∉ (fun x ↦ t₁ * x * t₁⁻¹) ''
            cs.subLeftInversions H (r 0 (n₀ - 1)).1 := by
          rintro ⟨x, hx, hconj⟩
          dsimp only at hconj
          apply hnot_sub
          have hx_eq : x = t₁ := by
            calc
              x = t₁⁻¹ * (t₁ * x * t₁⁻¹) * t₁ := by group
              _ = t₁⁻¹ * t₁ * t₁ := by rw [hconj]
              _ = t₁ := by group
          rwa [← hx_eq]
        have hsymm : symmDiff ({t₁} : Set W)
            ((fun x ↦ t₁ * x * t₁⁻¹) '' cs.subLeftInversions H (r 0 (n₀ - 1)).1) =
            insert t₁ ((fun x ↦ t₁ * x * t₁⁻¹) '' cs.subLeftInversions H (r 0 (n₀ - 1)).1) := by
          ext z
          simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_insert_iff]
          constructor
          · rintro (⟨rfl, _⟩ | ⟨hz, _⟩)
            · exact Or.inl rfl
            · exact Or.inr hz
          · rintro (rfl | hz)
            · exact Or.inl ⟨rfl, hnot_img⟩
            · exact Or.inr ⟨hz, fun h ↦ hnot_img (h ▸ hz)⟩
        have hconj_inj : Function.Injective (fun x : W ↦ t₁ * x * t₁⁻¹) := fun a b hab ↦ by
          dsimp only at hab
          calc
            a = t₁⁻¹ * (t₁ * a * t₁⁻¹) * t₁ := by group
            _ = t₁⁻¹ * (t₁ * b * t₁⁻¹) * t₁ := by rw [hab]
            _ = b := by group
        have hcard_eq : (cs.subLeftInversions H (t₁ * (r 0 (n₀ - 1)).1)).ncard =
            (cs.subLeftInversions H (r 0 (n₀ - 1)).1).ncard + 1 := by
          rw [hmul_sub, hsymm, Set.ncard_insert_of_notMem hnot_img
            ((cs.finite_subLeftInversions H _).image _),
            Set.ncard_image_of_injective _ hconj_inj]
        omega
      have hr_eq_conj : (r 0 (n₀ - 1)).1 = t₁ * (r 1 (n₀ - 2)).1 * t₁ := by
        have := congrArg Subtype.val hword_last
        simpa [csH2, cs.reflectionSubgroupSystem_simple, e2, mul_assoc] using this
      have hc_nn : 0 ≤ c :=
        hcos_φ ▸ Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hφ_le_half
      have hform_neg : M.geometricForm (dihedRay c β₁.1 β₂.1 0 (n₀ - 1)) β₁.1 < 0 := by
        have h00 := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β₁.2).1
        have h10 : M.geometricForm β₂.1 β₁.1 = -c := (M.geometricForm_comm _ _).trans hform_c
        have hcast : n₀ - 1 + 1 = n₀ := by omega
        simp only [dihedRay_zero, hcast, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, h00, h10]
        nlinarith
      have hform_pos_of_refl : ∀ γ_r : cs.posGeometricRoots,
          (cs.reflectionOfPosRoot γ_r).1 = (r 0 (n₀ - 1)).1 →
          0 < M.geometricForm γ_r.1 β₁.1 := by
        intro γ_r hr_last_refl
        have hβ1_inv : β₁.1 ∈ cs.rootInversions (cs.reflectionOfPosRoot γ_r).1 := by
          rw [← cs.mem_leftInversions_reflectionOfPosRoot_iff, hβ₁, hr_last_refl]
          exact ht1_inv_r
        have hact_neg : cs.geometricRepresentation (cs.reflectionOfPosRoot γ_r).1 β₁.1 < 0 := by
          have h1 := (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hβ1_inv).2).2
          rwa [(cs.reflectionOfPosRoot γ_r).2.inv] at h1
        rw [cs.geometricRepresentation_reflectionOfPosRoot_apply] at hact_neg
        by_contra hle0; push Not at hle0
        have hsub_ge : β₁.1 ≤ β₁.1 - (2 * M.geometricForm γ_r.1 β₁.1) • γ_r.1 := by
          intro i
          simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
          have : (2 * M.geometricForm γ_r.1 β₁.1) * γ_r.1 i ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith)
              ((cs.mem_posGeometricRoots.mp γ_r.2).2.le i)
          linarith
        exact lt_asymm (cs.mem_posGeometricRoots.mp β₁.2).2 (lt_of_le_of_lt hsub_ge hact_neg)
      rcases cs.pos_or_neg_of_mem_geometricRoots hmem_last with hpos_last | hneg_last
      · have hpos_mem : dihedRay c β₁.1 β₂.1 0 (n₀ - 1) ∈ cs.posGeometricRoots :=
          cs.mem_posGeometricRoots.mpr ⟨hmem_last, hpos_last⟩
        let γ_r : cs.posGeometricRoots := ⟨dihedRay c β₁.1 β₂.1 0 (n₀ - 1), hpos_mem⟩
        have hr_last_refl : (cs.reflectionOfPosRoot γ_r).1 = (r 0 (n₀ - 1)).1 := by
          have h1 := reflectionOfPosRoot_conj_apply cs (γ := ⟨_, hp_n02⟩) (η := γ_r)
            (Or.inl hstep_last.symm)
          rw [hr_n02, ht₁_refl.inv] at h1
          rw [h1, hr_eq_conj]
        have := hform_pos_of_refl γ_r hr_last_refl
        linarith
      · have hneg_mem : dihedRay c β₁.1 β₂.1 0 (n₀ - 1) ∈ cs.negGeometricRoots :=
          cs.mem_negGeometricRoots.mpr ⟨hmem_last, hneg_last⟩
        have hinv_t1 : (r 1 (n₀ - 2)).1 ∈ cs.leftInversions t₁ := by
          rw [← hr_n02, cs.mem_leftInversions_reflectionOfPosRoot_iff, cs.mem_rootInversions]
          refine ⟨hp_n02, ?_⟩
          rwa [ht₁_refl.inv, hstep_last]
        have hsub_t1 : (r 1 (n₀ - 2)).1 ∈ cs.subLeftInversions H t₁ :=
          cs.mem_subLeftInversions.mpr ⟨hinv_t1, (r 1 (n₀ - 2)).2⟩
        rw [(cs.mem_canonicalGenerators.mp h1_canH).2.2, Set.mem_singleton_iff] at hsub_t1
        have hprod_one : csH2.simple 0 * r 1 (n₀ - 2) = 1 := by
          apply Subtype.ext
          have hs0 : (csH2.simple 0 : H).1 = t₁ := by simp [csH2, e2]
          rw [Subgroup.coe_mul, hs0, hsub_t1, ht₁_refl.mul_self, Subgroup.coe_one]
        have hlen_gt0 : 0 < csH2.length (csH2.simple 0 * r 1 (n₀ - 2)) := by
          have hword2 : csH2.simple 0 * r 1 (n₀ - 2) =
              csH2.wordProd (CoxeterSystem.dihedralAltWord 1 (2 * (n₀ - 2) + 2)) := by
            dsimp only [r]
            simp only [CoxeterSystem.dihedralAltWord_one]
            conv_rhs =>
              rw [show 2 * (n₀ - 2) + 2 = (2 * (n₀ - 2) + 1) + 1 by omega,
                CoxeterSystem.alternatingWord_succ']
            rw [CoxeterSystem.wordProd_cons]
            have hnot_even : ¬ Even (2 * (n₀ - 2) + 1) := by rintro ⟨t, ht⟩; omega
            simp only [hnot_even, ↓reduceIte]
          rw [hword2, hlen_cast _ csH2 hM2 1 (2 * (n₀ - 2) + 2) (by omega)]
          omega
        rw [hprod_one, csH2.length_one] at hlen_gt0; omega

/-- Two distinct canonical generators `t₁, t₂` of a reflection subgroup `W₀` with
`3 ≤ orderOf (t₁ * t₂)` have positive-root bilinear form `-cos(π / orderOf (t₁ * t₂))`. -/
lemma geometricForm_canonicalGenerators_eq_neg_cos
    {W₀ : Subgroup W} (_hW₀ : cs.IsReflectionSubgroup W₀)
    {t₁ t₂ : W} (ht₁ : t₁ ∈ cs.canonicalGenerators W₀) (ht₂ : t₂ ∈ cs.canonicalGenerators W₀)
    (hne : t₁ ≠ t₂) (hm : 3 ≤ orderOf (t₁ * t₂)) :
    let β₁ := cs.reflectionOfPosRoot.symm ⟨t₁, (cs.mem_canonicalGenerators.mp ht₁).1⟩
    let β₂ := cs.reflectionOfPosRoot.symm ⟨t₂, (cs.mem_canonicalGenerators.mp ht₂).1⟩
    M.geometricForm β₁.1 β₂.1 = -Real.cos (Real.pi / (orderOf (t₁ * t₂) : ℝ)) := by
  classical
  intro β₁ β₂
  have hβ₁ : (cs.reflectionOfPosRoot β₁).1 = t₁ := by simp [β₁]
  have hβ₂ : (cs.reflectionOfPosRoot β₂).1 = t₂ := by simp [β₂]
  have ht₁_refl : cs.IsReflection t₁ := (cs.mem_canonicalGenerators.mp ht₁).1
  have ht₂_refl : cs.IsReflection t₂ := (cs.mem_canonicalGenerators.mp ht₂).1
  let H := Subgroup.closure ({t₁, t₂} : Set W)
  have hH_refl : cs.IsReflectionSubgroup H :=
    cs.isReflectionSubgroup_iff_exists_subset.mpr
      ⟨{t₁, t₂}, by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx1 | hx2
        exacts [hx1 ▸ ht₁_refl, hx2 ▸ ht₂_refl], rfl⟩
  have hHW₀ : H ≤ W₀ := by
    rw [Subgroup.closure_le]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hw1 | hw2
    exacts [hw1 ▸ (cs.mem_canonicalGenerators.mp ht₁).2.1,
      hw2 ▸ (cs.mem_canonicalGenerators.mp ht₂).2.1]
  have hcanH_of : ∀ t ∈ cs.canonicalGenerators W₀, t ∈ H → t ∈ cs.canonicalGenerators H := by
    intro t ht htH
    have htR := (cs.mem_canonicalGenerators.mp ht).1
    refine cs.mem_canonicalGenerators.mpr ⟨htR, htH, ?_⟩
    ext z; simp only [cs.mem_subLeftInversions, Set.mem_singleton_iff]
    refine ⟨fun ⟨hz, hzH⟩ ↦ ?_, fun hzt ↦ ⟨?_, hzt ▸ htH⟩⟩
    · have hsubW₀ : z ∈ cs.subLeftInversions W₀ t := cs.mem_subLeftInversions.mpr ⟨hz, hHW₀ hzH⟩
      rwa [(cs.mem_canonicalGenerators.mp ht).2.2] at hsubW₀
    · rw [hzt, cs.mem_leftInversions]
      exact ⟨htR, by rw [htR.mul_self, cs.length_one]; exact htR.odd_length.pos⟩
  have h1_canH : t₁ ∈ cs.canonicalGenerators H :=
    hcanH_of t₁ ht₁ (Subgroup.subset_closure (by simp))
  have h2_canH : t₂ ∈ cs.canonicalGenerators H :=
    hcanH_of t₂ ht₂ (Subgroup.subset_closure (by simp))
  have hcan_H : cs.canonicalGenerators H = {t₁, t₂} := by
    ext x
    simp only [cs.mem_canonicalGenerators, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxR, hxH, hxsub⟩ ↦ ?_, ?_⟩
    · by_contra hnot
      have hgen_refl : ∀ z ∈ ({t₁, t₂} : Set W), cs.IsReflection z := by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz1 | hz2; exacts [hz1 ▸ ht₁_refl, hz2 ▸ ht₂_refl]
      have hnc : (cs.canonicalGenerators H).ncard ≤ 2 :=
        (cs.ncard_canonicalGenerators_le_ncard hgen_refl (Set.toFinite _)).trans
          ((Set.ncard_insert_le t₁ {t₂}).trans (by rw [Set.ncard_singleton]))
      have hsub3 : ({x, t₁, t₂} : Set W) ⊆ cs.canonicalGenerators H := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz0 | hz1 | hz2
        · exact hz0 ▸ cs.mem_canonicalGenerators.mpr ⟨hxR, hxH, hxsub⟩
        · exact hz1 ▸ h1_canH
        · exact hz2 ▸ h2_canH
      have hfin_can := cs.finite_canonicalGenerators_of_finite hgen_refl (Set.toFinite _)
      have hcard3 : ({x, t₁, t₂} : Set W).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simpa using hnot), Set.ncard_pair hne]
      have := Set.ncard_le_ncard hsub3 hfin_can; omega
    · rintro (hx1 | hx2)
      · exact hx1 ▸ cs.mem_canonicalGenerators.mp h1_canH
      · exact hx2 ▸ cs.mem_canonicalGenerators.mp h2_canH
  set m := orderOf (t₁ * t₂)
  have hm_ne0 : m ≠ 0 := by omega
  have hH_fin : (H : Set W).Finite := by
    have hcard := natCard_dihedral_closure_eq_two_mul_orderOf cs ht₁_refl ht₂_refl hm_ne0
    have hpos : 0 < Nat.card H := by dsimp only [H]; rw [hcard]; omega
    exact Nat.finite_of_card_ne_zero hpos.ne'
  have hform_lt1 : |M.geometricForm β₁.1 β₂.1| < 1 := by
    rw [← cs.wallsIntersect_iff_abs_geometricForm_lt_one β₁ β₂
      (fun h ↦ hne (by rw [← hβ₁, ← hβ₂, h])), hβ₁, hβ₂,
      cs.wallsIntersect_iff_finite_closure ht₁_refl ht₂_refl hne]; exact hH_fin
  have hform_nonpos : M.geometricForm β₁.1 β₂.1 ≤ 0 :=
    cs.geometricForm_le_zero_of_mem_canonicalSimpleRoots
      ((cs.mem_canonicalSimpleRoots_iff β₁).mpr (hβ₁.symm ▸ ht₁))
      ((cs.mem_canonicalSimpleRoots_iff β₂).mpr (hβ₂.symm ▸ ht₂))
      (fun h ↦ hne (by rw [← hβ₁, ← hβ₂, Subtype.ext h]))
  set c := -M.geometricForm β₁.1 β₂.1
  have hc_nonneg : 0 ≤ c := by linarith
  have hc_lt1 : c < 1 := by have := abs_lt.mp hform_lt1; linarith
  set φ := Real.arccos c
  have hcos_φ : Real.cos φ = c := Real.cos_arccos (by linarith) hc_lt1.le
  have hφ_pos : 0 < φ := Real.arccos_pos.mpr hc_lt1
  have hφ_le_half : φ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hc_nonneg
  have hsinφ_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos])
  have hform_c : M.geometricForm β₁.1 β₂.1 = -c := by simp [c]
  have hcheb_sin : ∀ j : ℕ, chebPoly c j = Real.sin ((j : ℝ) * φ) / Real.sin φ :=
    chebPoly_eq_sin_div hcos_φ hsinφ_pos.ne'
  have hmφ_eq : (m : ℝ) * φ = Real.pi :=
    orderOf_mul_arccos_eq_pi cs ht₁_refl ht₂_refl hne hm rfl hH_refl h1_canH h2_canH
      hcan_H hβ₁ hβ₂ hform_c hcos_φ hφ_pos hφ_le_half hsinφ_pos hcheb_sin
  have hφ_eq : φ = Real.pi / (m : ℝ) := by rw [eq_div_iff (by positivity), mul_comm]; exact hmφ_eq
  rw [← hφ_eq, hcos_φ]; simp [c]

private lemma dihedRay_reflectionOfPosRoot_eq_dihedAltConj
    {B₀ W₀ : Type*} [Group W₀] {M₀ : CoxeterMatrix B₀} (cs₀ : CoxeterSystem M₀ W₀)
    {c : ℝ} {m : ℕ} (hcheb_nn : ∀ n : ℕ, n ≤ m → 0 ≤ chebPoly c n)
    {x₀ y₀ : W₀} {u₀ v₀ : cs₀.posGeometricRoots}
    (hu₀ : (cs₀.reflectionOfPosRoot u₀).1 = x₀)
    (hv₀ : (cs₀.reflectionOfPosRoot v₀).1 = y₀)
    (hform₀ : M₀.geometricForm u₀.1 v₀.1 = -c)
    (n : ℕ) (hn : n < m) (b : Fin 2) :
    ∃ hp : dihedRay c u₀.1 v₀.1 b n ∈ cs₀.posGeometricRoots,
      (cs₀.reflectionOfPosRoot ⟨dihedRay c u₀.1 v₀.1 b n, hp⟩).1 = dihedAltConj x₀ y₀ b n := by
  induction n generalizing b with
  | zero =>
    rcases fin2_eq b with rfl | rfl
    · have h1 : dihedRay c u₀.1 v₀.1 0 0 = u₀.1 := by simp
      have hp : dihedRay c u₀.1 v₀.1 0 0 ∈ cs₀.posGeometricRoots := by rw [h1]; exact u₀.2
      refine ⟨hp, ?_⟩
      rw [show (⟨_, hp⟩ : cs₀.posGeometricRoots) = u₀ from Subtype.ext h1, hu₀]
      simp [dihedAltConj]
    · have h1 : dihedRay c u₀.1 v₀.1 1 0 = v₀.1 := by simp
      have hp : dihedRay c u₀.1 v₀.1 1 0 ∈ cs₀.posGeometricRoots := by rw [h1]; exact v₀.2
      refine ⟨hp, ?_⟩
      rw [show (⟨_, hp⟩ : cs₀.posGeometricRoots) = v₀ from Subtype.ext h1, hv₀]
      simp [dihedAltConj]
  | succ n ih =>
    have ha_nn := hcheb_nn (n + 1) (by omega)
    have hb_nn := hcheb_nn (n + 2) (by omega)
    rcases fin2_eq b with rfl | rfl
    · obtain ⟨hp1, hr1⟩ := ih (by omega) 1
      have hstep := (geometricRepresentation_dihedRay_succ cs₀ hform₀ n).1
      have hmem_r : dihedRay c u₀.1 v₀.1 0 (n + 1) ∈ cs₀.geometricRoots := by
        rw [← hstep, cs₀.geometricRepresentation_apply_mem_geometricRoots_iff]
        exact (cs₀.mem_posGeometricRoots.mp hp1).1
      have hp : dihedRay c u₀.1 v₀.1 0 (n + 1) ∈ cs₀.posGeometricRoots := by
        refine posGeometricRoots_of_nonneg cs₀ hmem_r (fun k ↦ ?_)
        simp only [dihedRay_zero, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg hb_nn ((cs₀.mem_posGeometricRoots.mp u₀.2).2.le k))
          (mul_nonneg ha_nn ((cs₀.mem_posGeometricRoots.mp v₀.2).2.le k))
      refine ⟨hp, ?_⟩
      have hx₀_refl : cs₀.IsReflection x₀ := hu₀ ▸ (cs₀.reflectionOfPosRoot u₀).2
      rw [reflectionOfPosRoot_conj_apply cs₀ (γ := ⟨_, hp1⟩) (Or.inl hstep.symm), hr1,
        hu₀, hx₀_refl.inv]
      simp [dihedAltConj]
    · obtain ⟨hp0, hr0⟩ := ih (by omega) 0
      have hstep := (geometricRepresentation_dihedRay_succ cs₀ hform₀ n).2
      have hmem_r : dihedRay c u₀.1 v₀.1 1 (n + 1) ∈ cs₀.geometricRoots := by
        rw [← hstep, cs₀.geometricRepresentation_apply_mem_geometricRoots_iff]
        exact (cs₀.mem_posGeometricRoots.mp hp0).1
      have hp : dihedRay c u₀.1 v₀.1 1 (n + 1) ∈ cs₀.posGeometricRoots := by
        refine posGeometricRoots_of_nonneg cs₀ hmem_r (fun k ↦ ?_)
        simp only [dihedRay_one, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha_nn ((cs₀.mem_posGeometricRoots.mp u₀.2).2.le k))
          (mul_nonneg hb_nn ((cs₀.mem_posGeometricRoots.mp v₀.2).2.le k))
      refine ⟨hp, ?_⟩
      have hy₀_refl : cs₀.IsReflection y₀ := hv₀ ▸ (cs₀.reflectionOfPosRoot v₀).2
      rw [reflectionOfPosRoot_conj_apply cs₀ (γ := ⟨_, hp0⟩) (Or.inl hstep.symm), hr0,
        hv₀, hy₀_refl.inv]
      simp [dihedAltConj]

/-- Lifting a dihedral root ray from a finite rank-2 standard parabolic subgroup of `cs₃` to a
rank-2 reflection subgroup of `cs` with the same angle `π / M₃ i j` preserves positive roots
and intertwines `reflectionOfPosRoot` via any homomorphism sending `cs₃.simple i ↦ t_i`,
`cs₃.simple j ↦ t_j`. -/
lemma dihed_ray_lift_posRoot {B₃ W₃ : Type*} [Group W₃] {M₃ : CoxeterMatrix B₃}
    (cs₃ : CoxeterSystem M₃ W₃) {i j : B₃} (_hij : i ≠ j) (hm : 3 ≤ M₃ i j)
    {s : W₃} (_hs_mem : s ∈ cs₃.parabolic ({i, j} : Set B₃))
    {α : cs₃.posGeometricRoots} (hα : (cs₃.reflectionOfPosRoot α).1 = s)
    {a : ℕ} (ha_lt : a < M₃ i j)
    (ha_eq : α.1 = (Real.sin (((a + 1 : ℕ) : ℝ) * (Real.pi / (M₃ i j : ℝ))) /
              Real.sin (Real.pi / (M₃ i j : ℝ))) • Finsupp.single i 1 +
            (Real.sin ((a : ℝ) * (Real.pi / (M₃ i j : ℝ))) /
              Real.sin (Real.pi / (M₃ i j : ℝ))) • Finsupp.single j 1)
    {t_i t_j : W} {β_i β_j : cs.posGeometricRoots}
    (hβ_i : (cs.reflectionOfPosRoot β_i).1 = t_i)
    (hβ_j : (cs.reflectionOfPosRoot β_j).1 = t_j)
    (hform_tij : M.geometricForm β_i.1 β_j.1 = -Real.cos (Real.pi / (M₃ i j : ℝ)))
    (φ : W₃ →* W) (hφ_i : φ (cs₃.simple i) = t_i) (hφ_j : φ (cs₃.simple j) = t_j) :
    let θ := Real.pi / (M₃ i j : ℝ)
    let γ_vec : B →₀ ℝ :=
      (Real.sin (((a + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • β_i.1 +
        (Real.sin ((a : ℝ) * θ) / Real.sin θ) • β_j.1
    ∃ hγ_root : γ_vec ∈ cs.posGeometricRoots,
      (cs.reflectionOfPosRoot ⟨γ_vec, hγ_root⟩).1 = φ s := by
  intro θ γ_vec
  set m := M₃ i j
  set c := Real.cos θ
  obtain ⟨hθ_pos, _, hsin_pos, hmθ⟩ := pi_div_nat_props hm
  have hcheb_nn : ∀ n : ℕ, n ≤ m → 0 ≤ chebPoly c n := by
    intro n hn
    rw [chebPoly_eq_sin_div rfl hsin_pos.ne']
    refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_) hsin_pos.le
    calc
      (n : ℝ) * θ ≤ (m : ℝ) * θ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hθ_pos.le
      _ = Real.pi := hmθ
  let u₀ : cs₃.posGeometricRoots := ⟨Finsupp.single i 1, cs₃.single_mem_posGeometricRoots i⟩
  let v₀ : cs₃.posGeometricRoots := ⟨Finsupp.single j 1, cs₃.single_mem_posGeometricRoots j⟩
  have hform_3 : M₃.geometricForm u₀.1 v₀.1 = -c := by
    simp [u₀, v₀, CoxeterMatrix.geometricForm_single_single, c, θ]
  obtain ⟨hp3, hr3⟩ := dihedRay_reflectionOfPosRoot_eq_dihedAltConj cs₃ hcheb_nn
    (cs₃.reflectionOfPosRoot_single i) (cs₃.reflectionOfPosRoot_single j) hform_3 a ha_lt 0
  obtain ⟨hpW, hrW⟩ := dihedRay_reflectionOfPosRoot_eq_dihedAltConj cs hcheb_nn
    hβ_i hβ_j hform_tij a ha_lt 0
  have hray3_eq : dihedRay c (Finsupp.single i 1) (Finsupp.single j 1) 0 a = α.1 := by
    rw [ha_eq]
    simp [chebPoly_eq_sin_div (show Real.cos θ = c from rfl) hsin_pos.ne', θ, m]
  have hrayW_eq : dihedRay c β_i.1 β_j.1 0 a = γ_vec := by
    simp [chebPoly_eq_sin_div (show Real.cos θ = c from rfl) hsin_pos.ne', γ_vec]
  have hγ_root : γ_vec ∈ cs.posGeometricRoots := by rw [← hrayW_eq]; exact hpW
  refine ⟨hγ_root, ?_⟩
  have hsubW : (⟨γ_vec, hγ_root⟩ : cs.posGeometricRoots) =
      ⟨dihedRay c β_i.1 β_j.1 0 a, hpW⟩ := Subtype.ext hrayW_eq.symm
  have hsub3 : (⟨dihedRay c (Finsupp.single i 1) (Finsupp.single j 1) 0 a, hp3⟩ :
      cs₃.posGeometricRoots) = α := Subtype.ext hray3_eq
  rw [hsubW, hrW, ← hφ_i, ← hφ_j, ← map_dihedAltConj, ← hr3, hsub3, hα]

end DihedralConjugacy

end Papers.arxiv_2206_07804
