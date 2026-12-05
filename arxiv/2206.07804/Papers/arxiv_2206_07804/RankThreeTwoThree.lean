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

public import Papers.arxiv_2206_07804.Defs

import PaperLib.GroupTheory.Coxeter.MaxDihedralConjugacy
import Papers.arxiv_2206_07804.RankThreeCoxeter
import Papers.arxiv_2206_07804.ReflectionSeparation
import Papers.arxiv_2206_07804.SubgroupTransport

/-!
# Rank-3 `(2, 3, ≥ 6)` Case of the Key Separation Lemma

This module provides shared rank-3 geometric/combinatorial helpers and the `(m_{sr} = 2, m_{sq} = 3,
m_{qr} ≥ 6)` case (`key_lemma_rankThree_two_three`) of Lemma 3.2 of Damian
Osajda and Piotr Przytycki, *"Coxeter groups are biautomatic"* (`arXiv:2206.07804`).
-/

@[expose] public section

namespace Papers.arxiv_2206_07804

section RankThreeTwoThree

lemma geometricForm_three_vec {M₃ : CoxeterMatrix (Fin 3)}
    (c₀₁ c₂₀ c₂₁ : ℝ)
    (hc₀₁ : M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 1 1) = -c₀₁)
    (hc₂₀ : M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 0 1) = -c₂₀)
    (hc₂₁ : M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 1 1) = -c₂₁)
    (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    M₃.geometricForm
      (a₀ • Finsupp.single 0 1 + a₁ • Finsupp.single 1 1 + a₂ • Finsupp.single 2 1)
      (b₀ • Finsupp.single 0 1 + b₁ • Finsupp.single 1 1 + b₂ • Finsupp.single 2 1) =
    a₀ * b₀ + a₁ * b₁ + a₂ * b₂ -
      c₀₁ * (a₀ * b₁ + a₁ * b₀) - c₂₀ * (a₀ * b₂ + a₂ * b₀) - c₂₁ * (a₁ * b₂ + a₂ * b₁) := by
  have h00 : M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 0 1) = 1 := by
    simp [CoxeterMatrix.geometricForm_single_single]
  have h11 : M₃.geometricForm (Finsupp.single 1 1) (Finsupp.single 1 1) = 1 := by
    simp [CoxeterMatrix.geometricForm_single_single]
  have h22 : M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 2 1) = 1 := by
    simp [CoxeterMatrix.geometricForm_single_single]
  have hc₁₀ : M₃.geometricForm (Finsupp.single 1 1) (Finsupp.single 0 1) = -c₀₁ :=
    (M₃.geometricForm_comm _ _).trans hc₀₁
  have hc₀₂ : M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 2 1) = -c₂₀ :=
    (M₃.geometricForm_comm _ _).trans hc₂₀
  have hc₁₂ : M₃.geometricForm (Finsupp.single 1 1) (Finsupp.single 2 1) = -c₂₁ :=
    (M₃.geometricForm_comm _ _).trans hc₂₁
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h00, h11, h22, hc₀₁, hc₁₀, hc₂₀, hc₀₂, hc₂₁, hc₁₂]
  ring

lemma not_wallSeparatesFromWall_of_wallsIntersect {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃) {u g r : W₃}
    (hint : cs₃.WallsIntersect u r) : ¬ cs₃.WallSeparatesFromWall u g r := by
  intro hsep
  obtain ⟨_, _, _, ⟨e₁, he₁, hnot⟩, ⟨e₂, he₂, hmem⟩⟩ :=
    cs₃.wallsIntersect_iff.mp (cs₃.wallsIntersect_symm.mp hint)
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      have h1 := hsep.2.2 s(a₁, b₁) he₁ a₁ (Sym2.mem_mk_left a₁ b₁)
      have h2 := hsep.2.2 s(a₂, b₂) he₂ a₂ (Sym2.mem_mk_left a₂ b₂)
      simp only [cs₃.wallSeparatesVertices_iff, hsep.1, true_and] at h1 h2
      have hn1 := hnot a₁ (Sym2.mem_mk_left a₁ b₁)
      have hm2 := hmem a₂ (Sym2.mem_mk_left a₂ b₂)
      tauto

lemma mem_leftInversions_of_wallSeparatesFromWall_simple {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃) {t z' : W₃} (i : Fin 3)
    (hsep : cs₃.WallSeparatesFromWall t z' (cs₃.simple i)) :
    t ∈ cs₃.leftInversions z' := by
  have he₀ : s(1, cs₃.simple i) ∈ cs₃.wallEdges (cs₃.simple i) :=
    cs₃.pair_mem_wallEdges_iff.mpr ⟨cs₃.isReflection_simple i, i, by simp, by simp⟩
  have h1 := hsep.2.2 s(1, cs₃.simple i) he₀ 1 (Sym2.mem_mk_left _ _)
  simp only [cs₃.wallSeparatesVertices_iff, hsep.1, true_and,
    cs₃.leftInversions_one, Set.mem_empty_iff_false, not_false_eq_true, iff_true] at h1
  exact h1

lemma exists_simple_mul_of_ne_one {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃) {x : W₃} (hx : x ≠ 1) :
    ∃ i : Fin 3, cs₃.simple i ∈ cs₃.leftInversions x ∧
      cs₃.length (cs₃.simple i * x) + 1 = cs₃.length x := by
  obtain ⟨ω, hω, rfl⟩ := cs₃.exists_isReduced x
  cases ω with
  | nil => simp at hx
  | cons i l =>
    have hlen_l := cs₃.length_wordProd_le l
    have hlen_il : cs₃.length (cs₃.wordProd (i :: l)) = l.length + 1 := by
      rw [hω.eq, List.length_cons]
    have hprod : cs₃.simple i * cs₃.wordProd (i :: l) = cs₃.wordProd l := by
      rw [cs₃.wordProd_cons, ← mul_assoc, cs₃.simple_mul_simple_self, one_mul]
    have hle2 : cs₃.length (cs₃.wordProd (i :: l)) ≤ 1 + cs₃.length (cs₃.wordProd l) := by
      have h := cs₃.length_mul_le (cs₃.simple i) (cs₃.wordProd l)
      rw [← cs₃.wordProd_cons, cs₃.length_simple] at h
      exact h
    have hlen : cs₃.length (cs₃.simple i * cs₃.wordProd (i :: l)) + 1 =
        cs₃.length (cs₃.wordProd (i :: l)) := by
      rw [hprod]; omega
    refine ⟨i, ?_, hlen⟩
    rw [cs₃.mem_leftInversions]
    exact ⟨cs₃.isReflection_simple i, by omega⟩

lemma posRoot_of_three_vec {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃) {a₀ a₁ a₂ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hmem : a₀ • Finsupp.single (0 : Fin 3) (1 : ℝ) + a₁ • Finsupp.single 1 1 +
      a₂ • Finsupp.single 2 1 ∈ cs₃.geometricRoots) :
    a₀ • Finsupp.single (0 : Fin 3) (1 : ℝ) + a₁ • Finsupp.single 1 1 +
      a₂ • Finsupp.single 2 1 ∈ cs₃.posGeometricRoots := by
  set v : Fin 3 →₀ ℝ := a₀ • Finsupp.single 0 1 + a₁ • Finsupp.single 1 1 + a₂ • Finsupp.single 2 1
  rw [cs₃.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hmem]
  intro hneg
  have hle := (cs₃.mem_negGeometricRoots.mp hneg).2.le
  have hv0 : v = 0 := by
    ext k; fin_cases k
    · exact le_antisymm (hle 0) (by simp [v, ha₀])
    · exact le_antisymm (hle 1) (by simp [v, ha₁])
    · exact le_antisymm (hle 2) (by simp [v, ha₂])
  have h1 := cs₃.geometricForm_self_of_mem_geometricRoots hmem
  rw [hv0, map_zero] at h1
  exact zero_ne_one h1

lemma simple_apply_three_vec {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    (c₀₁ c₂₀ c₂₁ : ℝ)
    (hc₀₁ : M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 1 1) = -c₀₁)
    (hc₂₀ : M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 0 1) = -c₂₀)
    (hc₂₁ : M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 1 1) = -c₂₁)
    (i : Fin 3) (a₀ a₁ a₂ : ℝ) :
    cs₃.geometricRepresentation (cs₃.simple i)
      (a₀ • Finsupp.single 0 1 + a₁ • Finsupp.single 1 1 + a₂ • Finsupp.single 2 1) =
    if i = 0 then
      (-a₀ + 2 * c₀₁ * a₁ + 2 * c₂₀ * a₂) • Finsupp.single 0 1 +
        a₁ • Finsupp.single 1 1 + a₂ • Finsupp.single 2 1
    else if i = 1 then
      a₀ • Finsupp.single 0 1 +
        (2 * c₀₁ * a₀ - a₁ + 2 * c₂₁ * a₂) • Finsupp.single 1 1 +
        a₂ • Finsupp.single 2 1
    else
      a₀ • Finsupp.single 0 1 + a₁ • Finsupp.single 1 1 +
        (2 * c₂₀ * a₀ + 2 * c₂₁ * a₁ - a₂) • Finsupp.single 2 1 := by
  have h00 : M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 0 1) = 1 := by
    simp [CoxeterMatrix.geometricForm_single_single]
  have h11 : M₃.geometricForm (Finsupp.single 1 1) (Finsupp.single 1 1) = 1 := by
    simp [CoxeterMatrix.geometricForm_single_single]
  have h22 : M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 2 1) = 1 := by
    simp [CoxeterMatrix.geometricForm_single_single]
  have hc₁₀ : M₃.geometricForm (Finsupp.single 1 1) (Finsupp.single 0 1) = -c₀₁ :=
    (M₃.geometricForm_comm _ _).trans hc₀₁
  have hc₀₂ : M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 2 1) = -c₂₀ :=
    (M₃.geometricForm_comm _ _).trans hc₂₀
  have hc₁₂ : M₃.geometricForm (Finsupp.single 1 1) (Finsupp.single 2 1) = -c₂₁ :=
    (M₃.geometricForm_comm _ _).trans hc₂₁
  rw [cs₃.geometricRepresentation_simple, M₃.geometricReflection_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq,
      map_add, map_smul, smul_eq_mul,
      h00, h11, h22, hc₀₁, hc₁₀, hc₂₀, hc₀₂, hc₂₁, hc₁₂] <;>
    module

private lemma chebPoly_ge_two_of_le {m k : ℕ} (hm : 7 ≤ m) (hk1 : 3 ≤ k) (hk2 : k + 3 ≤ m) :
    2 ≤ chebPoly (Real.cos (Real.pi / (m : ℝ))) k := by
  set θ := Real.pi / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hm_pos
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by
      rw [div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos])
  rw [chebPoly_eq_sin_div rfl hsin_pos.ne', le_div_iff₀ hsin_pos]
  have h3_eq : chebPoly (Real.cos θ) 3 = 4 * (Real.cos θ) ^ 2 - 1 := by
    rw [chebPoly_succ_succ, chebPoly_succ_succ, chebPoly_one, chebPoly_zero]; ring
  have hcos_ge : Real.sqrt 3 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_six]
    refine Real.cos_le_cos_of_nonneg_of_le_pi hθ_pos.le (by linarith [Real.pi_pos]) ?_
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have h3_ge2 : 2 ≤ chebPoly (Real.cos θ) 3 := by
    rw [h3_eq]
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ (Real.cos θ) ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hsin3_ge : 2 * Real.sin θ ≤ Real.sin (3 * θ) := by
    have h := (le_div_iff₀ hsin_pos).mp (chebPoly_eq_sin_div rfl hsin_pos.ne' 3 ▸ h3_ge2)
    simpa [Nat.cast_ofNat] using h
  have hk_ge3 : 3 * θ ≤ (k : ℝ) * θ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) hθ_pos.le
  have hk_le : (k : ℝ) * θ ≤ Real.pi - 3 * θ := by
    have hk_le' : ((k + 3 : ℕ) : ℝ) * θ ≤ (m : ℝ) * θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk2) hθ_pos.le
    have hmθ : (m : ℝ) * θ = Real.pi := mul_div_cancel₀ _ hm_pos.ne'
    push_cast at hk_le'
    linarith
  have hsin_le : Real.sin (3 * θ) ≤ Real.sin ((k : ℝ) * θ) := by
    by_cases hhalf : (k : ℝ) * θ ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hk_ge3
    · push Not at hhalf
      rw [← Real.sin_pi_sub ((k : ℝ) * θ)]
      refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  linarith

private lemma reindex_isReflection {B B' G : Type*} [Group G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (e : B ≃ B') {t : G} :
    (cs.reindex e).IsReflection t ↔ cs.IsReflection t :=
  ⟨fun ⟨w, i, hi⟩ ↦ ⟨w, e.symm i, by simpa using hi⟩,
   fun ⟨w, i, hi⟩ ↦ ⟨w, e i, by simpa using hi⟩⟩

private lemma refl_ne_of_three_vec {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} {u v : W₃}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hu : ∃ (wu : W₃) (iu : Fin 3), u = wu * cs₃.simple iu * wu⁻¹ ∧
      cs₃.geometricRepresentation wu (Finsupp.single iu 1) =
        a₀ • Finsupp.single 0 1 + a₁ • Finsupp.single 1 1 + a₂ • Finsupp.single 2 1)
    (hv : ∃ (wv : W₃) (iv : Fin 3), v = wv * cs₃.simple iv * wv⁻¹ ∧
      cs₃.geometricRepresentation wv (Finsupp.single iv 1) =
        b₀ • Finsupp.single 0 1 + b₁ • Finsupp.single 1 1 + b₂ • Finsupp.single 2 1)
    (hne : a₀ ≠ b₀ ∨ a₁ ≠ b₁ ∨ a₂ ≠ b₂) : u ≠ v := by
  intro huv
  obtain ⟨wu, iu, hu_eq, hrep_u⟩ := hu
  obtain ⟨wv, iv, hv_eq, hrep_v⟩ := hv
  set αu := a₀ • Finsupp.single (0 : Fin 3) (1 : ℝ) +
    a₁ • Finsupp.single 1 1 + a₂ • Finsupp.single 2 1
  set αv := b₀ • Finsupp.single (0 : Fin 3) (1 : ℝ) +
    b₁ • Finsupp.single 1 1 + b₂ • Finsupp.single 2 1
  have hαu_root : αu ∈ cs₃.geometricRoots := by
    rw [← hrep_u]; exact cs₃.mem_geometricRoots.mpr ⟨wu, iu, rfl⟩
  have hαv_root : αv ∈ cs₃.geometricRoots := by
    rw [← hrep_v]; exact cs₃.mem_geometricRoots.mpr ⟨wv, iv, rfl⟩
  have hαu_pos : αu ∈ cs₃.posGeometricRoots :=
    posRoot_of_three_vec cs₃ ha₀ ha₁ ha₂ hαu_root
  have hαv_pos : αv ∈ cs₃.posGeometricRoots :=
    posRoot_of_three_vec cs₃ hb₀ hb₁ hb₂ hαv_root
  have hαu_refl : (cs₃.reflectionOfPosRoot ⟨αu, hαu_pos⟩).1 = u := by
    rw [cs₃.reflectionOfPosRoot_coe_of_eq hrep_u, hu_eq]
  have hαv_refl : (cs₃.reflectionOfPosRoot ⟨αv, hαv_pos⟩).1 = v := by
    rw [cs₃.reflectionOfPosRoot_coe_of_eq hrep_v, hv_eq]
  have heq_root := cs₃.reflectionOfPosRoot.injective
    (Subtype.ext (hαu_refl.trans (huv.trans hαv_refl.symm)))
  rcases hne with h0 | h1 | h2
  · have h := congrArg (fun x : cs₃.posGeometricRoots ↦ x.1 0) heq_root
    simp only [αu, αv, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul] at h
    norm_num at h; exact h0 h
  · have h := congrArg (fun x : cs₃.posGeometricRoots ↦ x.1 1) heq_root
    simp only [αu, αv, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul] at h
    norm_num at h; exact h1 h
  · have h := congrArg (fun x : cs₃.posGeometricRoots ↦ x.1 2) heq_root
    simp only [αu, αv, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul] at h
    norm_num at h; exact h2 h

lemma posRoot_closure_two_cases {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    (hm01 : 3 ≤ M₃ 0 1)
    {x : W₃} (hx : x ∈ Subgroup.closure ({cs₃.simple 0, cs₃.simple 1} : Set W₃))
    {β : cs₃.posGeometricRoots}
    (hβ : (cs₃.reflectionOfPosRoot β).1 = x * cs₃.simple 0 * x⁻¹ ∨
          (cs₃.reflectionOfPosRoot β).1 = x * cs₃.simple 1 * x⁻¹)
    (hne0 : (cs₃.reflectionOfPosRoot β).1 ≠ cs₃.simple 0)
    (hne1 : (cs₃.reflectionOfPosRoot β).1 ≠ cs₃.simple 1) :
    let c₀₁ := Real.cos (Real.pi / (M₃ 0 1 : ℝ))
    β.1 2 = 0 ∧
    (β.1 = (2 * c₀₁) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 ∨
     β.1 = (1 : ℝ) • Finsupp.single 0 1 + (2 * c₀₁) • Finsupp.single 1 1 ∨
     β.1 = (4 * c₀₁ ^ 2 - 1) • Finsupp.single 0 1 + (2 * c₀₁) • Finsupp.single 1 1 ∨
     β.1 = (2 * c₀₁) • Finsupp.single 0 1 + (4 * c₀₁ ^ 2 - 1) • Finsupp.single 1 1 ∨
     (2 ≤ β.1 0 ∧ 2 ≤ β.1 1)) := by
  classical
  intro c₀₁
  let P := cs₃.parabolic ({0, 1} : Set (Fin 3))
  have hP_eq : P = Subgroup.closure ({cs₃.simple 0, cs₃.simple 1} : Set W₃) := by
    apply le_antisymm
    · rintro y hy
      obtain ⟨ω, hω, rfl⟩ := cs₃.exists_wordProd_eq_of_mem_parabolic hy
      clear hy
      induction ω with
      | nil => exact Subgroup.one_mem _
      | cons k l ih =>
        rw [cs₃.wordProd_cons]
        refine Subgroup.mul_mem _ ?_ (ih fun b hb ↦ hω b (by simp [hb]))
        rcases hω k (by simp) with rfl | rfl <;> exact Subgroup.subset_closure (by simp)
    · rw [Subgroup.closure_le]
      rintro y (rfl | rfl)
      · exact cs₃.simple_mem_parabolic (by simp)
      · exact cs₃.simple_mem_parabolic (by simp)
  have hxP : x ∈ P := hP_eq ▸ hx
  let w₀' := (cs₃.reflectionOfPosRoot β).1
  have hw₀'_mem : w₀' ∈ P := by
    rcases hβ with h0 | h1
    · rw [show w₀' = x * cs₃.simple 0 * x⁻¹ from h0]
      exact P.mul_mem (P.mul_mem hxP (cs₃.simple_mem_parabolic (by simp))) (P.inv_mem hxP)
    · rw [show w₀' = x * cs₃.simple 1 * x⁻¹ from h1]
      exact P.mul_mem (P.mul_mem hxP (cs₃.simple_mem_parabolic (by simp))) (P.inv_mem hxP)
  have hP_refl : cs₃.IsReflectionSubgroup P :=
    cs₃.isReflectionSubgroup_parabolic ({0, 1} : Set (Fin 3))
  have hcan_P : cs₃.canonicalGenerators P = {cs₃.simple 0, cs₃.simple 1} := by
    rw [cs₃.canonicalGenerators_parabolic, Set.image_pair]
  have hs01_ne : cs₃.simple 0 ≠ cs₃.simple 1 := fun h ↦
    absurd (cs₃.simple_injective h) (by decide)
  let e2 : Fin 2 ≃ cs₃.canonicalGenerators P :=
    { toFun := fun i ↦ if i = 0 then ⟨cs₃.simple 0, by rw [hcan_P]; simp⟩
                        else ⟨cs₃.simple 1, by rw [hcan_P]; simp⟩
      invFun := fun y ↦ if y.1 = cs₃.simple 0 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hs01_ne.symm]
      right_inv := fun y ↦ by
        have hy : y.1 ∈ ({cs₃.simple 0, cs₃.simple 1} : Set W₃) := hcan_P ▸ y.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with h0 | h1
        · ext; dsimp only; simp only [h0, ↓reduceIte]
        · ext; dsimp only; simp only [h1, hs01_ne.symm, ↓reduceIte]; rfl }
  let k := M₃ 0 1 - 2
  have hk_add : k + 2 = M₃ 0 1 := by omega
  have hM2 : (cs₃.reflectionSubgroupMatrix P).reindex e2.symm = CoxeterMatrix.I k := by
    ext i j
    have he0 : (e2 0 : W₃) = cs₃.simple 0 := rfl
    have he1 : (e2 1 : W₃) = cs₃.simple 1 := rfl
    fin_cases i <;> fin_cases j <;>
      simp [CoxeterMatrix.reindex, CoxeterMatrix.I, CoxeterSystem.reflectionSubgroupMatrix_apply,
        he0, he1, cs₃.orderOf_simple_mul_simple, hk_add, M₃.symmetric 1 0]
  have hc₀₁_form : M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 1 1) =
      -Real.cos (Real.pi / ((k + 2 : ℕ) : ℝ)) := by
    rw [hk_add]; simp [CoxeterMatrix.geometricForm_single_single]
  have hw₀'_reflP : ((cs₃.reflectionSubgroupSystem hP_refl).reindex e2.symm).IsReflection
      ⟨w₀', hw₀'_mem⟩ :=
    (reindex_isReflection (cs₃.reflectionSubgroupSystem hP_refl) e2.symm).mpr
      ((cs₃.reflectionSubgroupSystem_isReflection_iff hP_refl ⟨w₀', hw₀'_mem⟩).mpr
        (cs₃.reflectionOfPosRoot β).2)
  obtain ⟨d, m, hm_le, hβ_eq⟩ := (finite_rankTwo_posRoot_ray cs₃ hP_refl e2 hM2
    (γ₀ := ⟨Finsupp.single 0 1, cs₃.single_mem_posGeometricRoots 0⟩)
    (γ₁ := ⟨Finsupp.single 1 1, cs₃.single_mem_posGeometricRoots 1⟩)
    (by simp [e2]) (by simp [e2]) hc₀₁_form).2 hw₀'_reflP β rfl
  rw [hk_add] at hm_le hβ_eq
  have hm_ne0 : m ≠ 0 := by
    rintro rfl
    rcases fin2_eq d with rfl | rfl
    · apply hne0
      have h1 : β.1 = Finsupp.single 0 1 := by simpa using hβ_eq
      rw [← cs₃.reflectionOfPosRoot_single 0]
      exact congrArg (fun x ↦ (cs₃.reflectionOfPosRoot x).1) (Subtype.ext h1)
    · apply hne1
      have h1 : β.1 = Finsupp.single 1 1 := by simpa using hβ_eq
      rw [← cs₃.reflectionOfPosRoot_single 1]
      exact congrArg (fun x ↦ (cs₃.reflectionOfPosRoot x).1) (Subtype.ext h1)
  have h2_eq : β.1 2 = 0 := by
    rw [hβ_eq]; rcases fin2_eq d with rfl | rfl <;> simp
  refine ⟨h2_eq, ?_⟩
  rcases eq_or_ne m 1 with rfl | hm_ne1
  · rcases fin2_eq d with rfl | rfl
    · left; rw [hβ_eq]; ext i; fin_cases i <;> simp [chebPoly_succ_succ, c₀₁]
    · right; left; rw [hβ_eq]; ext i; fin_cases i <;> simp [chebPoly_succ_succ, c₀₁]
  · rcases eq_or_ne m 2 with rfl | hm_ne2
    · rcases fin2_eq d with rfl | rfl
      · right; right; left; rw [hβ_eq]; ext i; fin_cases i <;>
          simp [chebPoly_succ_succ, c₀₁]; ring
      · right; right; right; left; rw [hβ_eq]; ext i; fin_cases i <;>
          simp [chebPoly_succ_succ, c₀₁]; ring
    · right; right; right; right
      have hm_le' : 2 * m + 1 ≤ M₃ 0 1 := hm_le
      have hm_ge3 : 3 ≤ m := by omega
      have hM_ge7 : 7 ≤ M₃ 0 1 := by omega
      have h1 := chebPoly_ge_two_of_le hM_ge7 hm_ge3 (by omega)
      have h2 := chebPoly_ge_two_of_le hM_ge7 (by omega : 3 ≤ m + 1) (by omega)
      rw [hβ_eq]
      rcases fin2_eq d with rfl | rfl <;> simp [h1, h2]

private lemma three_simple_forms {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (_cs₃ : CoxeterSystem M₃ W₃)
    (hm21_eq2 : M₃ 2 1 = 2) (hm20_eq3 : M₃ 2 0 = 3) :
    M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 1 1) =
      -Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ∧
    M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 0 1) = -(1 / 2 : ℝ) ∧
    M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 1 1) = -(0 : ℝ) := by
  refine ⟨by simp [CoxeterMatrix.geometricForm_single_single], ?_, ?_⟩
  · simp [CoxeterMatrix.geometricForm_single_single, hm20_eq3, Real.cos_pi_div_three]
  · simp [CoxeterMatrix.geometricForm_single_single, hm21_eq2, Real.cos_pi_div_two]

private lemma cos_pi_div_ge6_bounds {m : ℕ} (hm : 6 ≤ m) :
    Real.sqrt 3 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) ∧
      Real.cos (Real.pi / (m : ℝ)) < 1 ∧
      1 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) ∧
      1 < 2 * Real.cos (Real.pi / (m : ℝ)) ∧
      3 / 4 ≤ Real.cos (Real.pi / (m : ℝ)) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi_le : Real.pi / (m : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
  have hge6 : Real.sqrt 3 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hm_ge6)
  have hlt : Real.cos (Real.pi / (m : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi_le (div_pos Real.pi_pos hm_pos)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine ⟨hge6, hlt, ?_, ?_, ?_⟩
  · nlinarith only [hge6, hsq3, Real.sqrt_nonneg 3]
  · nlinarith only [hge6, hsq3, Real.sqrt_nonneg 3]
  · nlinarith only [hge6, hsq3, Real.sqrt_nonneg 3]

private lemma key_lemma_rankThree_two_three_step5_eq_s {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    (hm21_eq2 : M₃ 2 1 = 2) (hm20_eq3 : M₃ 2 0 = 3) (hm01_ge6 : 6 ≤ M₃ 0 1)
    {z' t_base w₀' : W₃}
    (ht_in_z : t_base ∈ cs₃.leftInversions z')
    (ht_base : cs₃.WallSeparatesFromWall t_base z' (cs₃.simple 0) ∨
      cs₃.WallSeparatesFromWall t_base z' (cs₃.simple 1))
    (hs_in_z : cs₃.simple 2 ∈ cs₃.leftInversions z')
    (hu₂_in : cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 2 ∈ cs₃.leftInversions z')
    (hu₃_in : cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * (cs₃.simple 2 * cs₃.simple 0)⁻¹ ∈
      cs₃.leftInversions z')
    (hv₄_in : cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0 *
      (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1)⁻¹ ∈ cs₃.leftInversions z')
    (ht_ne_s : t_base ≠ cs₃.simple 2)
    (ht_ne_sqs : t_base ≠ cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 2)
    (ht_ne_u₃ : t_base ≠
      cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * (cs₃.simple 2 * cs₃.simple 0)⁻¹)
    (ht_ne_v₄ : t_base ≠ cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0 *
      (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1)⁻¹)
    (hz'_eq5 : z' = cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0 * cs₃.simple 2)
    (hlen_5 : cs₃.length (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0 *
      cs₃.simple 2) = 5)
    (hlen_sqrq : cs₃.length (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0) = 4)
    (hu₂_rep : cs₃.geometricRepresentation (cs₃.simple 2) (Finsupp.single 0 1) =
      (1 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
        (1 : ℝ) • Finsupp.single 2 1)
    (hrep_u₃ : cs₃.geometricRepresentation (cs₃.simple 2 * cs₃.simple 0) (Finsupp.single 1 1) =
      (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 +
        (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 2 1)
    (hrep_v₄ : cs₃.geometricRepresentation (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1)
        (Finsupp.single 0 1) =
      (4 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2 - 1) • Finsupp.single 0 1 +
        (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 1 1 +
        (4 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2 - 1) • Finsupp.single 2 1)
    (hrep_v₅ : cs₃.geometricRepresentation
        (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0) (Finsupp.single 2 1) =
      (4 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2) • Finsupp.single 0 1 +
        (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 1 1 +
        (4 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2 - 1) • Finsupp.single 2 1)
    (sep_of_vec : ∀ (u_elt : W₃) (a₀ a₁ a₂ : ℝ),
      0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ →
      (∃ (w_conj : W₃) (idx : Fin 3),
        u_elt = w_conj * cs₃.simple idx * w_conj⁻¹ ∧
        cs₃.geometricRepresentation w_conj (Finsupp.single idx 1) =
          a₀ • Finsupp.single 0 1 + a₁ • Finsupp.single 1 1 + a₂ • Finsupp.single 2 1) →
      u_elt ∈ cs₃.leftInversions z' →
      a₀ * (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) + a₁ * 1 -
        Real.cos (Real.pi / (M₃ 0 1 : ℝ)) *
          (a₀ * 1 + a₁ * (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)))) -
        (1 / 2) * (a₂ * (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)))) ≤ -1 →
      ∃ u' : W₃, cs₃.WallSeparatesFromWall u' z' w₀') :
    ∃ u' : W₃, cs₃.WallSeparatesFromWall u' z' w₀' := by
  set q := cs₃.simple 0
  set r := cs₃.simple 1
  set s := cs₃.simple 2
  set e₀ : Fin 3 →₀ ℝ := Finsupp.single 0 1
  set e₁ : Fin 3 →₀ ℝ := Finsupp.single 1 1
  set e₂ : Fin 3 →₀ ℝ := Finsupp.single 2 1
  set c₀₁ := Real.cos (Real.pi / (M₃ 0 1 : ℝ))
  obtain ⟨hc₀₁_form, hc₂₀_form, hc₂₁_form⟩ := three_simple_forms cs₃ hm21_eq2 hm20_eq3
  obtain ⟨_, _, hc₀₁_ge, _, hc₀₁_sq⟩ := cos_pi_div_ge6_bounds hm01_ge6
  have hc₀₁_nonneg : 0 ≤ c₀₁ := by linarith only [hc₀₁_ge]
  have hc₀₁_sq_ge : 0 ≤ 4 * c₀₁ ^ 2 - 1 := by linarith only [hc₀₁_sq]
  have hc₀₁_4sq_nn : 0 ≤ 4 * c₀₁ ^ 2 := by linarith only [hc₀₁_sq]
  have h2c_nn : 0 ≤ 2 * c₀₁ := by linarith only [hc₀₁_ge]
  set u₃ := s * q * r * (s * q)⁻¹
  set v₄ := s * q * r * q * (s * q * r)⁻¹
  set v₅ := s * q * r * q * s * (s * q * r * q)⁻¹
  have hv₅_in : v₅ ∈ cs₃.leftInversions z' := by
    rw [hz'_eq5, cs₃.mem_leftInversions]
    refine ⟨⟨s * q * r * q, 2, rfl⟩, ?_⟩
    have hprod : v₅ * (s * q * r * q * s) = s * q * r * q := by
      dsimp only [v₅]
      calc
        s * q * r * q * s * (s * q * r * q)⁻¹ * (s * q * r * q * s) =
            s * q * r * q * (s * s) := by group
        _ = s * q * r * q := by rw [cs₃.simple_mul_simple_self 2, mul_one]
    rw [hprod, hlen_5, hlen_sqrq]; omega
  have hv₅_int_q : cs₃.WallsIntersect v₅ q := by
    set α_v5 := (4 * c₀₁ ^ 2) • e₀ + (2 * c₀₁) • e₁ + (4 * c₀₁ ^ 2 - 1) • e₂
    have hα_root : α_v5 ∈ cs₃.geometricRoots := by
      rw [← hrep_v₅]; exact cs₃.mem_geometricRoots.mpr ⟨s * q * r * q, 2, rfl⟩
    have hα_pos : α_v5 ∈ cs₃.posGeometricRoots :=
      posRoot_of_three_vec cs₃ hc₀₁_4sq_nn h2c_nn hc₀₁_sq_ge hα_root
    have hα_refl : (cs₃.reflectionOfPosRoot ⟨α_v5, hα_pos⟩).1 = v₅ := by
      rw [cs₃.reflectionOfPosRoot_coe_of_eq hrep_v₅]
    have he₀_val : (⟨e₀, cs₃.single_mem_posGeometricRoots 0⟩ : cs₃.posGeometricRoots).1 =
        (1 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
          (0 : ℝ) • Finsupp.single 2 1 := by simp [e₀]
    rw [← hα_refl, show q = cs₃.simple 0 from rfl, ← cs₃.reflectionOfPosRoot_single 0,
      cs₃.wallsIntersect_iff_abs_geometricForm_lt_one ⟨α_v5, hα_pos⟩
        ⟨e₀, cs₃.single_mem_posGeometricRoots 0⟩ (fun heq ↦ by
          have h1' := congrArg (fun v : cs₃.posGeometricRoots ↦ v.1 1) heq
          simp [α_v5, e₀, e₁, e₂] at h1'; linarith only [h1', hc₀₁_ge]),
      he₀_val, geometricForm_three_vec c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
    have hid1 : (4 * c₀₁ ^ 2) * 1 + (2 * c₀₁) * 0 + (4 * c₀₁ ^ 2 - 1) * 0 -
        c₀₁ * ((4 * c₀₁ ^ 2) * 0 + (2 * c₀₁) * 1) -
        1 / 2 * ((4 * c₀₁ ^ 2) * 0 + (4 * c₀₁ ^ 2 - 1) * 1) -
        0 * ((2 * c₀₁) * 0 + (4 * c₀₁ ^ 2 - 1) * 0) = 1 / 2 := by ring
    rw [hid1]; norm_num
  by_cases htv5 : t_base = v₅
  · have hnot_int_r : ¬ cs₃.WallsIntersect v₅ r := by
      rcases ht_base with h0 | h1
      · exfalso
        exact not_wallSeparatesFromWall_of_wallsIntersect cs₃ (htv5 ▸ hv₅_int_q) h0
      · exact fun hint ↦ not_wallSeparatesFromWall_of_wallsIntersect cs₃ (htv5 ▸ hint) h1
    set α_v5 := (4 * c₀₁ ^ 2) • e₀ + (2 * c₀₁) • e₁ + (4 * c₀₁ ^ 2 - 1) • e₂
    have hα_root : α_v5 ∈ cs₃.geometricRoots := by
      rw [← hrep_v₅]; exact cs₃.mem_geometricRoots.mpr ⟨s * q * r * q, 2, rfl⟩
    have hα_pos : α_v5 ∈ cs₃.posGeometricRoots :=
      posRoot_of_three_vec cs₃ hc₀₁_4sq_nn h2c_nn hc₀₁_sq_ge hα_root
    have hα_refl : (cs₃.reflectionOfPosRoot ⟨α_v5, hα_pos⟩).1 = v₅ := by
      rw [cs₃.reflectionOfPosRoot_coe_of_eq hrep_v₅]
    have he₁_val : (⟨e₁, cs₃.single_mem_posGeometricRoots 1⟩ : cs₃.posGeometricRoots).1 =
        (0 : ℝ) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 +
          (0 : ℝ) • Finsupp.single 2 1 := by simp [e₁]
    rw [← hα_refl, show r = cs₃.simple 1 from rfl, ← cs₃.reflectionOfPosRoot_single 1,
      cs₃.wallsIntersect_iff_abs_geometricForm_lt_one ⟨α_v5, hα_pos⟩
        ⟨e₁, cs₃.single_mem_posGeometricRoots 1⟩ (fun heq ↦ by
          have h1' := congrArg (fun v : cs₃.posGeometricRoots ↦ v.1 0) heq
          simp [α_v5, e₀, e₁, e₂] at h1'; dsimp only [c₀₁] at h1'; linarith),
      he₁_val, geometricForm_three_vec c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form] at hnot_int_r
    push Not at hnot_int_r
    have hval : (4 * c₀₁ ^ 2) * 0 + (2 * c₀₁) * 1 + (4 * c₀₁ ^ 2 - 1) * 0 -
        c₀₁ * ((4 * c₀₁ ^ 2) * 1 + (2 * c₀₁) * 0) -
        1 / 2 * ((4 * c₀₁ ^ 2) * 0 + (4 * c₀₁ ^ 2 - 1) * 0) -
        0 * ((2 * c₀₁) * 0 + (4 * c₀₁ ^ 2 - 1) * 1) =
        -(2 * c₀₁ * (2 * c₀₁ ^ 2 - 1)) := by ring
    have hpos_prod : 0 < 2 * c₀₁ * (2 * c₀₁ ^ 2 - 1) :=
      mul_pos (by linarith only [hc₀₁_ge]) (by linarith only [hc₀₁_sq])
    rw [hval, abs_neg, abs_of_pos hpos_prod] at hnot_int_r
    refine sep_of_vec v₄ (4 * c₀₁ ^ 2 - 1) (2 * c₀₁) (4 * c₀₁ ^ 2 - 1)
      hc₀₁_sq_ge h2c_nn hc₀₁_sq_ge ⟨s * q * r, 0, rfl, hrep_v₄⟩ hv₄_in ?_
    have hpair_v4 :
        (4 * c₀₁ ^ 2 - 1) * (2 * c₀₁) + (2 * c₀₁) * 1 -
          c₀₁ * ((4 * c₀₁ ^ 2 - 1) * 1 + (2 * c₀₁) * (2 * c₀₁)) -
          (1 / 2) * ((4 * c₀₁ ^ 2 - 1) * (2 * c₀₁)) =
        -(2 * c₀₁ * (2 * c₀₁ ^ 2 - 1)) := by ring
    linarith only [hpair_v4, hnot_int_r]
  · exfalso
    have hsub : ({s, s * q * s, u₃, v₄, v₅} : Set W₃) ⊆ cs₃.leftInversions z' := by
      rintro w (rfl | rfl | rfl | rfl | rfl)
      · exact hs_in_z
      · exact hu₂_in
      · exact hu₃_in
      · exact hv₄_in
      · exact hv₅_in
    have hs_witness : ∃ (wu : W₃) (iu : Fin 3), s = wu * cs₃.simple iu * wu⁻¹ ∧
        cs₃.geometricRepresentation wu (Finsupp.single iu 1) =
          (0 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
            (1 : ℝ) • Finsupp.single 2 1 :=
      ⟨1, 2, by simp [s], by simp⟩
    have hu2_witness : ∃ (wu : W₃) (iu : Fin 3), s * q * s = wu * cs₃.simple iu * wu⁻¹ ∧
        cs₃.geometricRepresentation wu (Finsupp.single iu 1) =
          (1 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
            (1 : ℝ) • Finsupp.single 2 1 :=
      ⟨s, 0, by simp [s, q, mul_assoc], hu₂_rep⟩
    have hu3_witness : ∃ (wu : W₃) (iu : Fin 3), u₃ = wu * cs₃.simple iu * wu⁻¹ ∧
        cs₃.geometricRepresentation wu (Finsupp.single iu 1) =
          (2 * c₀₁) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 +
            (2 * c₀₁) • Finsupp.single 2 1 :=
      ⟨s * q, 1, rfl, hrep_u₃⟩
    have hv4_witness : ∃ (wu : W₃) (iu : Fin 3), v₄ = wu * cs₃.simple iu * wu⁻¹ ∧
        cs₃.geometricRepresentation wu (Finsupp.single iu 1) =
          (4 * c₀₁ ^ 2 - 1) • Finsupp.single 0 1 + (2 * c₀₁) • Finsupp.single 1 1 +
            (4 * c₀₁ ^ 2 - 1) • Finsupp.single 2 1 :=
      ⟨s * q * r, 0, rfl, hrep_v₄⟩
    have hv5_witness : ∃ (wu : W₃) (iu : Fin 3), v₅ = wu * cs₃.simple iu * wu⁻¹ ∧
        cs₃.geometricRepresentation wu (Finsupp.single iu 1) =
          (4 * c₀₁ ^ 2) • Finsupp.single 0 1 + (2 * c₀₁) • Finsupp.single 1 1 +
            (4 * c₀₁ ^ 2 - 1) • Finsupp.single 2 1 :=
      ⟨s * q * r * q, 2, rfl, hrep_v₅⟩
    have hne_s_v5 : s ≠ v₅ := refl_ne_of_three_vec cs₃
      le_rfl le_rfl zero_le_one hc₀₁_4sq_nn h2c_nn hc₀₁_sq_ge
      hs_witness hv5_witness (Or.inl (by linarith only [hc₀₁_sq]))
    have hne_u2_v5 : s * q * s ≠ v₅ := refl_ne_of_three_vec cs₃
      zero_le_one le_rfl zero_le_one hc₀₁_4sq_nn h2c_nn hc₀₁_sq_ge
      hu2_witness hv5_witness (Or.inl (by linarith only [hc₀₁_sq]))
    have hne_u3_v5 : u₃ ≠ v₅ := refl_ne_of_three_vec cs₃
      h2c_nn zero_le_one h2c_nn hc₀₁_4sq_nn h2c_nn hc₀₁_sq_ge
      hu3_witness hv5_witness (Or.inr (Or.inl (by dsimp only [c₀₁]; linarith)))
    have hne_v4_v5 : v₄ ≠ v₅ := refl_ne_of_three_vec cs₃
      hc₀₁_sq_ge h2c_nn hc₀₁_sq_ge hc₀₁_4sq_nn h2c_nn hc₀₁_sq_ge
      hv4_witness hv5_witness (Or.inl (by norm_num))
    have hne_s_u2 : s ≠ s * q * s := refl_ne_of_three_vec cs₃
      le_rfl le_rfl zero_le_one zero_le_one le_rfl zero_le_one
      hs_witness hu2_witness (Or.inl zero_ne_one)
    have hne_s_u₃ : s ≠ u₃ := refl_ne_of_three_vec cs₃
      le_rfl le_rfl zero_le_one h2c_nn zero_le_one h2c_nn
      hs_witness hu3_witness (Or.inr (Or.inl zero_ne_one))
    have hne_s_v4 : s ≠ v₄ := refl_ne_of_three_vec cs₃
      le_rfl le_rfl zero_le_one hc₀₁_sq_ge h2c_nn hc₀₁_sq_ge
      hs_witness hv4_witness (Or.inr (Or.inl (by linarith only [hc₀₁_ge])))
    have hne_u2_u₃ : s * q * s ≠ u₃ := refl_ne_of_three_vec cs₃
      zero_le_one le_rfl zero_le_one h2c_nn zero_le_one h2c_nn
      hu2_witness hu3_witness (Or.inr (Or.inl zero_ne_one))
    have hne_u2_v4 : s * q * s ≠ v₄ := refl_ne_of_three_vec cs₃
      zero_le_one le_rfl zero_le_one hc₀₁_sq_ge h2c_nn hc₀₁_sq_ge
      hu2_witness hv4_witness (Or.inr (Or.inl (by linarith only [hc₀₁_ge])))
    have hne_u3_v4 : u₃ ≠ v₄ := refl_ne_of_three_vec cs₃
      h2c_nn zero_le_one h2c_nn hc₀₁_sq_ge h2c_nn hc₀₁_sq_ge
      hu3_witness hv4_witness (Or.inr (Or.inl (by dsimp only [c₀₁]; linarith)))
    have hcard5 : ({s, s * q * s, u₃, v₄, v₅} : Set W₃).ncard = 5 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
        Set.ncard_insert_of_notMem, Set.ncard_pair hne_v4_v5]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h)
        · exact hne_u3_v4 h
        · exact hne_u3_v5 h
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h | h)
        · exact hne_u2_u₃ h
        · exact hne_u2_v4 h
        · exact hne_u2_v5 h
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h | h | h)
        · exact hne_s_u2 h
        · exact hne_s_u₃ h
        · exact hne_s_v4 h
        · exact hne_s_v5 h
    have heq_set := Set.eq_of_subset_of_ncard_le hsub (by
      rw [cs₃.ncard_leftInversions, hz'_eq5, hlen_5, hcard5]) (cs₃.finite_leftInversions z')
    rw [← heq_set] at ht_in_z
    rcases ht_in_z with rfl | rfl | rfl | rfl | rfl
    · exact ht_ne_s rfl
    · exact ht_ne_sqs rfl
    · exact ht_ne_u₃ rfl
    · exact ht_ne_v₄ rfl
    · exact htv5 rfl

private lemma key_lemma_rankThree_two_three_step5 {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    (hm21_eq2 : M₃ 2 1 = 2) (hm20_eq3 : M₃ 2 0 = 3) (hm01_ge6 : 6 ≤ M₃ 0 1)
    {z' t_base w₀' z₄ : W₃}
    (ht_in_z : t_base ∈ cs₃.leftInversions z')
    (hz0 : cs₃.simple 0 ∉ cs₃.leftInversions z')
    (ht_base : cs₃.WallSeparatesFromWall t_base z' (cs₃.simple 0) ∨
      cs₃.WallSeparatesFromWall t_base z' (cs₃.simple 1))
    (hs_in_z : cs₃.simple 2 ∈ cs₃.leftInversions z')
    (hu₂_in : cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 2 ∈ cs₃.leftInversions z')
    (hu₃_in : cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * (cs₃.simple 2 * cs₃.simple 0)⁻¹ ∈
      cs₃.leftInversions z')
    (hv₄_in : cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0 *
      (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1)⁻¹ ∈ cs₃.leftInversions z')
    (ht_ne_s : t_base ≠ cs₃.simple 2)
    (ht_ne_sqs : t_base ≠ cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 2)
    (ht_ne_u₃ : t_base ≠
      cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * (cs₃.simple 2 * cs₃.simple 0)⁻¹)
    (ht_ne_v₄ : t_base ≠ cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0 *
      (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1)⁻¹)
    (hz₄_eq : z' = cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0 * z₄)
    (hlen₄ : cs₃.length z' = 4 + cs₃.length z₄)
    (hlen_sqrq : cs₃.length (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0) = 4)
    (hlen_i₄ : cs₃.length (cs₃.simple 2 * z₄) + 1 = cs₃.length z₄)
    (hsr_comm : cs₃.simple 2 * cs₃.simple 1 = cs₃.simple 1 * cs₃.simple 2)
    (hsqs : cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 2 =
      cs₃.simple 0 * cs₃.simple 2 * cs₃.simple 0)
    (hu₂_rep : cs₃.geometricRepresentation (cs₃.simple 2) (Finsupp.single 0 1) =
      (1 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
        (1 : ℝ) • Finsupp.single 2 1)
    (hrep_u₃ : cs₃.geometricRepresentation (cs₃.simple 2 * cs₃.simple 0) (Finsupp.single 1 1) =
      (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 +
        (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 2 1)
    (hrep_v₄ : cs₃.geometricRepresentation (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1)
        (Finsupp.single 0 1) =
      (4 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2 - 1) • Finsupp.single 0 1 +
        (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 1 1 +
        (4 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2 - 1) • Finsupp.single 2 1)
    (hrep_v₅ : cs₃.geometricRepresentation
        (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0) (Finsupp.single 2 1) =
      (4 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2) • Finsupp.single 0 1 +
        (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 1 1 +
        (4 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2 - 1) • Finsupp.single 2 1)
    (sep_of_vec : ∀ (u_elt : W₃) (a₀ a₁ a₂ : ℝ),
      0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ →
      (∃ (w_conj : W₃) (idx : Fin 3),
        u_elt = w_conj * cs₃.simple idx * w_conj⁻¹ ∧
        cs₃.geometricRepresentation w_conj (Finsupp.single idx 1) =
          a₀ • Finsupp.single 0 1 + a₁ • Finsupp.single 1 1 + a₂ • Finsupp.single 2 1) →
      u_elt ∈ cs₃.leftInversions z' →
      a₀ * (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) + a₁ * 1 -
        Real.cos (Real.pi / (M₃ 0 1 : ℝ)) *
          (a₀ * 1 + a₁ * (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)))) -
        (1 / 2) * (a₂ * (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)))) ≤ -1 →
      ∃ u' : W₃, cs₃.WallSeparatesFromWall u' z' w₀')
    (use_u₄ : cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0 * cs₃.simple 1 *
        (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0)⁻¹ ∈ cs₃.leftInversions z' →
      ∃ u' : W₃, cs₃.WallSeparatesFromWall u' z' w₀') :
    ∃ u' : W₃, cs₃.WallSeparatesFromWall u' z' w₀' := by
  let q := cs₃.simple 0
  let r := cs₃.simple 1
  let s := cs₃.simple 2
  have hs_inv : s⁻¹ = s := (cs₃.isReflection_simple 2).inv
  have hr_inv : r⁻¹ = r := (cs₃.isReflection_simple 1).inv
  have hq_inv : q⁻¹ = q := (cs₃.isReflection_simple 0).inv
  have hs_mul_self : s * s = 1 := cs₃.simple_mul_simple_self 2
  have hmem_inv_of_len_add : ∀ (a b : W₃) (idx : Fin 3),
      cs₃.length (a * cs₃.simple idx * b) = cs₃.length a + 1 + cs₃.length b →
      a * cs₃.simple idx * a⁻¹ ∈ cs₃.leftInversions (a * cs₃.simple idx * b) := by
    intro a b idx hlen
    rw [cs₃.mem_leftInversions]
    refine ⟨⟨a, idx, rfl⟩, ?_⟩
    have hprod : (a * cs₃.simple idx * a⁻¹) * (a * cs₃.simple idx * b) = a * b := by
      calc
        (a * cs₃.simple idx * a⁻¹) * (a * cs₃.simple idx * b) =
            a * cs₃.simple idx * (a⁻¹ * a) * cs₃.simple idx * b := by group
        _ = a * (cs₃.simple idx * cs₃.simple idx) * b := by group
        _ = a * b := by rw [cs₃.simple_mul_simple_self, mul_one]
    rw [hprod]; have := cs₃.length_mul_le a b; omega
  by_cases hz₄_eq_s : z₄ = s
  · have hz'_eq5 : z' = s * q * r * q * s := by rw [hz₄_eq, hz₄_eq_s]
    have hlen_5 : cs₃.length (s * q * r * q * s) = 5 := by
      rw [← hz'_eq5, hlen₄, hz₄_eq_s, show s = cs₃.simple 2 from rfl, cs₃.length_simple]
    exact key_lemma_rankThree_two_three_step5_eq_s cs₃ hm21_eq2 hm20_eq3 hm01_ge6
      ht_in_z ht_base hs_in_z hu₂_in hu₃_in hv₄_in ht_ne_s ht_ne_sqs ht_ne_u₃ ht_ne_v₄
      hz'_eq5 hlen_5 hlen_sqrq hu₂_rep hrep_u₃ hrep_v₄ hrep_v₅ sep_of_vec
  · set z₅ := s * z₄
    have hz₅_ne1 : z₅ ≠ 1 := fun h ↦ hz₄_eq_s (by
      calc
        z₄ = (s * s) * z₄ := by rw [hs_mul_self, one_mul]
        _ = s * z₅ := by simp only [z₅, mul_assoc]
        _ = s * 1 := by rw [h]
        _ = s := mul_one s)
    have hz'_eq5 : z' = (s * q * r * q) * (s * z₅) := by
      calc
        z' = (s * q * r * q) * z₄ := hz₄_eq
        _ = (s * q * r * q) * ((s * s) * z₄) := by rw [hs_mul_self, one_mul]
        _ = (s * q * r * q) * (s * z₅) := by simp only [z₅, mul_assoc]
    obtain ⟨i₅, hi₅_in, hlen_i₅⟩ := exists_simple_mul_of_ne_one cs₃ hz₅_ne1
    rcases fin3_eq i₅ with rfl | rfl | rfl
    · exfalso; apply hz0; rw [cs₃.mem_leftInversions]
      refine ⟨cs₃.isReflection_simple 0, ?_⟩
      have hstep : q * z' = (s * q * r * q * s) * (q * z₅) := by
        calc
          q * z' = q * ((s * q * r * q) * (s * z₅)) := by rw [hz'_eq5]
          _ = (q * s * q) * r * q * s * z₅ := by group
          _ = (s * q * s) * r * q * s * z₅ := by rw [hsqs]
          _ = s * q * (s * r) * q * s * z₅ := by group
          _ = s * q * (r * s) * q * s * z₅ := by rw [hsr_comm]
          _ = s * q * r * (s * q * s) * z₅ := by group
          _ = s * q * r * (q * s * q) * z₅ := by rw [hsqs]
          _ = (s * q * r * q * s) * (q * z₅) := by group
      have hle := cs₃.length_mul_le (s * q * r * q * s) (q * z₅)
      have hle5 := cs₃.length_mul_le (s * q * r * q) s
      rw [hlen_sqrq, show cs₃.length s = 1 from cs₃.length_simple 2] at hle5
      change cs₃.length (q * z₅) + 1 = cs₃.length z₅ at hlen_i₅
      rw [hstep]; omega
    · refine use_u₄ ?_
      have hinv : (s * q * r * q * r * s)⁻¹ * z' = r * z₅ := by
        calc
          (s * q * r * q * r * s)⁻¹ * z' =
              s⁻¹ * r⁻¹ * q⁻¹ * r⁻¹ * q⁻¹ * s⁻¹ * ((s * q * r * q) * (s * z₅)) := by
            rw [hz'_eq5]; group
          _ = s * r * q * r * q * s * (s * q * r * q * (s * z₅)) := by
            rw [hs_inv, hr_inv, hq_inv]
          _ = s * r * q * r * q * (s * s) * q * r * q * (s * z₅) := by group
          _ = s * r * q * r * (q * q) * r * q * (s * z₅) := by rw [hs_mul_self]; group
          _ = s * r * q * (r * r) * q * (s * z₅) := by
            rw [cs₃.simple_mul_simple_self 0]; group
          _ = s * r * (q * q) * (s * z₅) := by
            rw [cs₃.simple_mul_simple_self 1]; group
          _ = (s * r) * (s * z₅) := by rw [cs₃.simple_mul_simple_self 0, mul_one]
          _ = (r * s) * (s * z₅) := by rw [hsr_comm]
          _ = r * (s * s) * z₅ := by group
          _ = r * z₅ := by rw [hs_mul_self, mul_one]
      have hz'_prod6 : z' = (s * q * r * q * r * s) * (r * z₅) := by
        rw [← hinv]; group
      change cs₃.length (r * z₅) + 1 = cs₃.length z₅ at hlen_i₅
      have hlen_6 : cs₃.length (s * q * r * q * r * s) = 6 := by
        have hle_up := cs₃.length_mul_le (s * q * r * q * r) s
        have hle5 := cs₃.length_mul_le (s * q * r * q) r
        rw [hlen_sqrq, show cs₃.length r = 1 from cs₃.length_simple 1] at hle5
        rw [show cs₃.length s = 1 from cs₃.length_simple 2] at hle_up
        have hle_lo := cs₃.length_mul_le (s * q * r * q * r * s) (r * z₅)
        rw [← hz'_prod6] at hle_lo
        omega
      have hrw : cs₃.RightWeakLE (s * q * r * q * r * s) z' := by
        rw [cs₃.rightWeakLE_iff, hinv, hlen_6]; omega
      apply cs₃.rightWeakLE_iff_leftInversions_subset.mp hrw
      have hlen_sqrqr : cs₃.length (s * q * r * q * r) = 5 := by
        have hle_up := cs₃.length_mul_le (s * q * r * q) r
        rw [hlen_sqrq, show cs₃.length r = 1 from cs₃.length_simple 1] at hle_up
        have hle_lo := cs₃.length_mul_le (s * q * r * q * r) s
        rw [hlen_6, show cs₃.length s = 1 from cs₃.length_simple 2] at hle_lo
        omega
      have hrw5 : cs₃.RightWeakLE (s * q * r * q * r) (s * q * r * q * r * s) := by
        rw [cs₃.rightWeakLE_iff]
        have hinv5 : (s * q * r * q * r)⁻¹ * (s * q * r * q * r * s) = s := by group
        rw [hinv5, show cs₃.length s = 1 from cs₃.length_simple 2, hlen_6, hlen_sqrqr]
      apply cs₃.rightWeakLE_iff_leftInversions_subset.mp hrw5
      have hmem := hmem_inv_of_len_add (s * q * r * q) 1 1
        (by rw [mul_one]; exact hlen_sqrqr.trans (by rw [hlen_sqrq, cs₃.length_one]))
      rw [mul_one] at hmem
      exact hmem
    · exfalso
      have hle := cs₃.length_mul_le (s * q * r * q) (s * z₅)
      rw [hlen_sqrq] at hle
      change cs₃.length (s * z₅) + 1 = cs₃.length z₅ at hlen_i₅
      rw [hz'_eq5] at hlen₄; omega

private lemma key_lemma_rankThree_two_three_reps {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    (hm21_eq2 : M₃ 2 1 = 2) (hm20_eq3 : M₃ 2 0 = 3) :
    let q := cs₃.simple 0
    let r := cs₃.simple 1
    let s := cs₃.simple 2
    let e₀ : Fin 3 →₀ ℝ := Finsupp.single 0 1
    let e₁ : Fin 3 →₀ ℝ := Finsupp.single 1 1
    let e₂ : Fin 3 →₀ ℝ := Finsupp.single 2 1
    let c₀₁ := Real.cos (Real.pi / (M₃ 0 1 : ℝ))
    cs₃.geometricRepresentation s (Finsupp.single 0 1) =
      (1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (1 : ℝ) • e₂ ∧
    cs₃.geometricRepresentation (s * q) (Finsupp.single 1 1) =
      (2 * c₀₁) • e₀ + (1 : ℝ) • e₁ + (2 * c₀₁) • e₂ ∧
    cs₃.geometricRepresentation (s * q * r) (Finsupp.single 0 1) =
      (4 * c₀₁ ^ 2 - 1) • e₀ + (2 * c₀₁) • e₁ + (4 * c₀₁ ^ 2 - 1) • e₂ ∧
    cs₃.geometricRepresentation (s * q * r * q) (Finsupp.single 1 1) =
      (8 * c₀₁ ^ 3 - 4 * c₀₁) • e₀ + (4 * c₀₁ ^ 2 - 1) • e₁ +
        (8 * c₀₁ ^ 3 - 4 * c₀₁) • e₂ ∧
    cs₃.geometricRepresentation (s * q * r * q) (Finsupp.single 2 1) =
      (4 * c₀₁ ^ 2) • e₀ + (2 * c₀₁) • e₁ + (4 * c₀₁ ^ 2 - 1) • e₂ := by
  intro q r s e₀ e₁ e₂ c₀₁
  obtain ⟨hc₀₁_form, hc₂₀_form, hc₂₁_form⟩ := three_simple_forms cs₃ hm21_eq2 hm20_eq3
  have hu₂_rep : cs₃.geometricRepresentation s (Finsupp.single 0 1) =
      (1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (1 : ℝ) • e₂ := by
    have h0eq : (Finsupp.single (0 : Fin 3) (1 : ℝ)) =
        (1 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
          (0 : ℝ) • Finsupp.single 2 1 := by simp
    rw [h0eq, show s = cs₃.simple 2 from rfl,
      simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
    simp [e₀, e₁, e₂]
  have hrep_u₃ : cs₃.geometricRepresentation (s * q) (Finsupp.single 1 1) =
      (2 * c₀₁) • e₀ + (1 : ℝ) • e₁ + (2 * c₀₁) • e₂ := by
    rw [map_mul, mul_apply_eq_comp,
      show (Finsupp.single (1 : Fin 3) (1 : ℝ)) =
        (0 : ℝ) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 +
          (0 : ℝ) • Finsupp.single 2 1 by simp,
      show q = cs₃.simple 0 from rfl,
      simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
    simp only [↓reduceIte, mul_one, mul_zero, add_zero]
    rw [show s = cs₃.simple 2 from rfl,
      simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
    simp [e₀, e₁, e₂]
  have hrep_v₄ : cs₃.geometricRepresentation (s * q * r) (Finsupp.single 0 1) =
      (4 * c₀₁ ^ 2 - 1) • e₀ + (2 * c₀₁) • e₁ + (4 * c₀₁ ^ 2 - 1) • e₂ := by
    rw [map_mul, mul_apply_eq_comp,
      show (Finsupp.single (0 : Fin 3) (1 : ℝ)) =
        (1 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
          (0 : ℝ) • Finsupp.single 2 1 by simp,
      show r = cs₃.simple 1 from rfl,
      simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
    simp only [Fin.reduceEq, ↓reduceIte, mul_one, sub_zero, mul_zero, add_zero]
    have hsq_e₀ : cs₃.geometricRepresentation (s * q) e₀ =
        (-1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (-1 : ℝ) • e₂ := by
      rw [map_mul, mul_apply_eq_comp,
        show e₀ = (1 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
          (0 : ℝ) • Finsupp.single 2 1 by simp [e₀],
        show q = cs₃.simple 0 from rfl,
        simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
      simp only [↓reduceIte, mul_zero, add_zero]
      rw [show s = cs₃.simple 2 from rfl,
        simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
      simp [e₁, e₂]
    have hsq_e₂ : cs₃.geometricRepresentation (s * q) e₂ =
        (1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (0 : ℝ) • e₂ := by
      rw [map_mul, mul_apply_eq_comp,
        show e₂ = (0 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
          (1 : ℝ) • Finsupp.single 2 1 by simp [e₂],
        show q = cs₃.simple 0 from rfl,
        simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
      simp only [↓reduceIte, neg_zero, mul_zero, add_zero, mul_one]
      rw [show s = cs₃.simple 2 from rfl,
        simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
      simp [e₀, e₁]
    change cs₃.geometricRepresentation (s * q)
      ((1 : ℝ) • e₀ + (2 * c₀₁) • e₁ + (0 : ℝ) • e₂) = _
    rw [map_add, map_add, map_smul, map_smul, map_smul, hsq_e₀, hsq_e₂]
    have hrep_u₃' : cs₃.geometricRepresentation (s * q) e₁ =
        (2 * c₀₁) • e₀ + (1 : ℝ) • e₁ + (2 * c₀₁) • e₂ := hrep_u₃
    rw [hrep_u₃']; module
  have hrep_u₄ : cs₃.geometricRepresentation (s * q * r * q) (Finsupp.single 1 1) =
      (8 * c₀₁ ^ 3 - 4 * c₀₁) • e₀ + (4 * c₀₁ ^ 2 - 1) • e₁ +
        (8 * c₀₁ ^ 3 - 4 * c₀₁) • e₂ := by
    rw [map_mul, mul_apply_eq_comp,
      show (Finsupp.single (1 : Fin 3) (1 : ℝ)) =
        (0 : ℝ) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 +
          (0 : ℝ) • Finsupp.single 2 1 by simp,
      show q = cs₃.simple 0 from rfl,
      simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
    simp only [↓reduceIte, mul_one, mul_zero, add_zero]
    have hvec : (-0 + 2 * c₀₁) • Finsupp.single (0 : Fin 3) 1 +
        (1 : ℝ) • Finsupp.single 1 1 + (0 : ℝ) • Finsupp.single 2 1 =
        (2 * c₀₁) • e₀ + (1 : ℝ) • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
    rw [hvec]
    have hrep_u₃' : cs₃.geometricRepresentation (s * q * r) e₁ =
        -((2 * c₀₁) • e₀ + (1 : ℝ) • e₁ + (2 * c₀₁) • e₂) := by
      rw [map_mul, mul_apply_eq_comp,
        show e₁ = (0 : ℝ) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 +
          (0 : ℝ) • Finsupp.single 2 1 by simp [e₁],
        show r = cs₃.simple 1 from rfl,
        simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
      have hneg1 : (0 : ℝ) • Finsupp.single (0 : Fin 3) 1 + ((0 : ℝ) - 1) • Finsupp.single 1 1 +
          (0 : ℝ) • Finsupp.single 2 1 = -(Finsupp.single (1 : Fin 3) (1 : ℝ)) := by
        simp only [zero_smul, zero_add, add_zero]
        exact (congrArg (fun x : ℝ ↦ x • Finsupp.single (1 : Fin 3) (1 : ℝ))
          (by norm_num : (0 : ℝ) - 1 = -1)).trans (neg_one_smul ℝ _)
      rw [hneg1, map_neg, hrep_u₃]; simp [e₁]
    rw [map_add, map_smul, map_smul, hrep_v₄, hrep_u₃']; module
  have hrep_v₅ : cs₃.geometricRepresentation (s * q * r * q) (Finsupp.single 2 1) =
      (4 * c₀₁ ^ 2) • e₀ + (2 * c₀₁) • e₁ + (4 * c₀₁ ^ 2 - 1) • e₂ := by
    rw [map_mul, mul_apply_eq_comp,
      show (Finsupp.single (2 : Fin 3) (1 : ℝ)) =
        (0 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
          (1 : ℝ) • Finsupp.single 2 1 by simp,
      show q = cs₃.simple 0 from rfl,
      simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
    simp only [↓reduceIte, neg_zero, mul_zero, add_zero, mul_one]
    have hsqr_e₂ : cs₃.geometricRepresentation (s * q * r) e₂ =
        (1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (0 : ℝ) • e₂ := by
      rw [map_mul, mul_apply_eq_comp,
        show e₂ = (0 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
          (1 : ℝ) • Finsupp.single 2 1 by simp [e₂],
        show r = cs₃.simple 1 from rfl,
        simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero]
      rw [map_mul, mul_apply_eq_comp,
        show q = cs₃.simple 0 from rfl,
        simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
      simp only [↓reduceIte, neg_zero, add_zero, mul_one]
      rw [show s = cs₃.simple 2 from rfl,
        simple_apply_three_vec cs₃ c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
      simp [e₀, e₁]
    have hvec : ((0 : ℝ) + 2 * (1 / 2)) • Finsupp.single (0 : Fin 3) 1 +
        (0 : ℝ) • Finsupp.single 1 1 + (1 : ℝ) • Finsupp.single 2 1 =
        (1 : ℝ) • e₀ + (1 : ℝ) • e₂ := by
      dsimp only [e₀, e₂]; simp only [zero_smul, add_zero]
      exact congrArg (fun x : ℝ ↦ x • Finsupp.single (0 : Fin 3) (1 : ℝ) +
        (1 : ℝ) • Finsupp.single 2 1) (by norm_num : (0 : ℝ) + 2 * (1 / 2) = 1)
    rw [hvec, map_add, map_smul, map_smul, hrep_v₄, hsqr_e₂]; module
  exact ⟨hu₂_rep, hrep_u₃, hrep_v₄, hrep_u₄, hrep_v₅⟩

private lemma key_lemma_rankThree_two_three_step34 {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    (hm01_ge6 : 6 ≤ M₃ 0 1)
    {z' t_base z₂ : W₃}
    (hz0 : cs₃.simple 0 ∉ cs₃.leftInversions z')
    (ht_in_z : t_base ∈ cs₃.leftInversions z')
    (ht_ne_s : t_base ≠ cs₃.simple 2)
    (ht_ne_sqs : t_base ≠ cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 2)
    (ht_ne_u₃ : t_base ≠
      cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * (cs₃.simple 2 * cs₃.simple 0)⁻¹)
    (ht_ne_v₄ : t_base ≠ cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0 *
      (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1)⁻¹)
    (hs_in_z : cs₃.simple 2 ∈ cs₃.leftInversions z')
    (hz₂_eq : z' = (cs₃.simple 2 * cs₃.simple 0) * z₂)
    (hlen₂ : cs₃.length z' = 2 + cs₃.length z₂)
    (hlen_sq : cs₃.length (cs₃.simple 2 * cs₃.simple 0) = 2)
    (hu₂_in : cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 2 ∈ cs₃.leftInversions z')
    (hsr_comm : cs₃.simple 2 * cs₃.simple 1 = cs₃.simple 1 * cs₃.simple 2)
    (hsqs : cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 2 =
      cs₃.simple 0 * cs₃.simple 2 * cs₃.simple 0)
    (hu₂_rep : cs₃.geometricRepresentation (cs₃.simple 2) (Finsupp.single 0 1) =
      (1 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
        (1 : ℝ) • Finsupp.single 2 1)
    (hrep_u₃ : cs₃.geometricRepresentation (cs₃.simple 2 * cs₃.simple 0) (Finsupp.single 1 1) =
      (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 +
        (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 2 1)
    (hrep_v₄ : cs₃.geometricRepresentation (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1)
        (Finsupp.single 0 1) =
      (4 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2 - 1) • Finsupp.single 0 1 +
        (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 1 1 +
        (4 * Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2 - 1) • Finsupp.single 2 1) :
    let q := cs₃.simple 0
    let r := cs₃.simple 1
    let s := cs₃.simple 2
    cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * (cs₃.simple 2 * cs₃.simple 0)⁻¹ ∈
      cs₃.leftInversions z' ∧
    cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0 *
      (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1)⁻¹ ∈ cs₃.leftInversions z' ∧
    ∃ z₄ : W₃, z' = s * q * r * q * z₄ ∧
      cs₃.length z' = 4 + cs₃.length z₄ ∧
      cs₃.length (s * q * r * q) = 4 ∧
      ∃ i₄ : Fin 3, cs₃.simple i₄ ∈ cs₃.leftInversions z₄ ∧
        cs₃.length (cs₃.simple i₄ * z₄) + 1 = cs₃.length z₄ := by
  intro q r s
  let c₀₁ := Real.cos (Real.pi / (M₃ 0 1 : ℝ))
  let u₃ := s * q * r * (s * q)⁻¹
  let v₄ := s * q * r * q * (s * q * r)⁻¹
  have hc₀₁_ge6 : Real.sqrt 3 / 2 ≤ c₀₁ := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm01_ge6))
  have hc₀₁_ge : 1 / 2 ≤ c₀₁ := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith only [hc₀₁_ge6, hsq3, Real.sqrt_nonneg 3]
  have hc₀₁_gt_half : 1 < 2 * c₀₁ := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith only [hc₀₁_ge6, hsq3, Real.sqrt_nonneg 3]
  have hc₀₁_sq : 3 / 4 ≤ c₀₁ ^ 2 := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith only [hc₀₁_ge6, hsq3, Real.sqrt_nonneg 3]
  have hs_witness : ∃ (wu : W₃) (iu : Fin 3), s = wu * cs₃.simple iu * wu⁻¹ ∧
      cs₃.geometricRepresentation wu (Finsupp.single iu 1) =
        (0 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
          (1 : ℝ) • Finsupp.single 2 1 :=
    ⟨1, 2, by simp [s], by simp⟩
  have hu2_witness : ∃ (wu : W₃) (iu : Fin 3), s * q * s = wu * cs₃.simple iu * wu⁻¹ ∧
      cs₃.geometricRepresentation wu (Finsupp.single iu 1) =
        (1 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
          (1 : ℝ) • Finsupp.single 2 1 :=
    ⟨s, 0, by simp [s, q, mul_assoc], hu₂_rep⟩
  have hu3_witness : ∃ (wu : W₃) (iu : Fin 3), u₃ = wu * cs₃.simple iu * wu⁻¹ ∧
      cs₃.geometricRepresentation wu (Finsupp.single iu 1) =
        (2 * c₀₁) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 +
          (2 * c₀₁) • Finsupp.single 2 1 :=
    ⟨s * q, 1, rfl, hrep_u₃⟩
  have hv4_witness : ∃ (wu : W₃) (iu : Fin 3), v₄ = wu * cs₃.simple iu * wu⁻¹ ∧
      cs₃.geometricRepresentation wu (Finsupp.single iu 1) =
        (4 * c₀₁ ^ 2 - 1) • Finsupp.single 0 1 + (2 * c₀₁) • Finsupp.single 1 1 +
          (4 * c₀₁ ^ 2 - 1) • Finsupp.single 2 1 :=
    ⟨s * q * r, 0, rfl, hrep_v₄⟩
  have hne_s_u2 : s ≠ s * q * s := refl_ne_of_three_vec cs₃
    le_rfl le_rfl zero_le_one zero_le_one le_rfl zero_le_one
    hs_witness hu2_witness (Or.inl zero_ne_one)
  have hmem_inv_of_len_add : ∀ (a b : W₃) (idx : Fin 3),
      cs₃.length (a * cs₃.simple idx * b) = cs₃.length a + 1 + cs₃.length b →
      a * cs₃.simple idx * a⁻¹ ∈ cs₃.leftInversions (a * cs₃.simple idx * b) := by
    intro a b idx hlen_ab
    rw [cs₃.mem_leftInversions]
    refine ⟨(cs₃.isReflection_simple idx).conj a, ?_⟩
    have hmul : (a * cs₃.simple idx * a⁻¹) * (a * cs₃.simple idx * b) = a * b := by
      simp only [mul_assoc, ← mul_assoc a⁻¹ a, inv_mul_cancel, one_mul,
        ← mul_assoc (cs₃.simple idx), cs₃.simple_mul_simple_self]
    have hle := cs₃.length_mul_le a b
    rw [hmul]; omega
  have hz_sqr : ∃ z₃ : W₃, z' = (s * q * r) * z₃ ∧ cs₃.length z' = 3 + cs₃.length z₃ := by
    have hz₂_ne1 : z₂ ≠ 1 := by
      rintro rfl; rw [mul_one] at hz₂_eq
      have hsub : ({s, s * q * s} : Set W₃) ⊆ cs₃.leftInversions (s * q) := by
        rintro w (rfl | rfl)
        · exact hz₂_eq ▸ hs_in_z
        · exact hz₂_eq ▸ hu₂_in
      have heq_set := Set.eq_of_subset_of_ncard_le hsub (by
        rw [cs₃.ncard_leftInversions, hlen_sq, Set.ncard_pair hne_s_u2])
        (cs₃.finite_leftInversions _)
      rw [hz₂_eq, ← heq_set] at ht_in_z
      rcases ht_in_z with rfl | rfl
      · exact ht_ne_s rfl
      · exact ht_ne_sqs rfl
    obtain ⟨i₂, hi₂_in, hlen_i₂⟩ := exists_simple_mul_of_ne_one cs₃ hz₂_ne1
    rcases fin3_eq i₂ with rfl | rfl | rfl
    · exfalso
      have hle := cs₃.length_mul_le (cs₃.simple 2) (cs₃.simple 0 * z₂)
      rw [cs₃.length_simple] at hle
      change cs₃.length (cs₃.simple 0 * z₂) + 1 = cs₃.length z₂ at hlen_i₂
      rw [hz₂_eq, mul_assoc] at hlen₂; omega
    · refine ⟨r * z₂, ?_, ?_⟩
      · calc
          z' = cs₃.simple 2 * cs₃.simple 0 * z₂ := hz₂_eq
          _ = s * q * (r * (r * z₂)) := by
            simp only [s, q, r, mul_assoc, ← mul_assoc (cs₃.simple 1),
              cs₃.simple_mul_simple_self, one_mul]
          _ = s * q * r * (r * z₂) := by group
      · change cs₃.length (r * z₂) + 1 = cs₃.length z₂ at hlen_i₂; omega
    · exfalso; apply hz0; rw [cs₃.mem_leftInversions]
      refine ⟨cs₃.isReflection_simple 0, ?_⟩
      have hstep : q * z' = (s * q) * (s * z₂) := by
        calc
          q * z' = q * (s * q * z₂) := by rw [hz₂_eq]
          _ = (q * s * q) * z₂ := by group
          _ = (s * q * s) * z₂ := by rw [hsqs]
          _ = (s * q) * (s * z₂) := by group
      have hle := cs₃.length_mul_le (s * q) (s * z₂)
      rw [hlen_sq] at hle
      change cs₃.length (s * z₂) + 1 = cs₃.length z₂ at hlen_i₂
      rw [hstep]; omega
  obtain ⟨z₃, hz₃_eq, hlen₃⟩ := hz_sqr
  have hlen_sqr : cs₃.length (s * q * r) = 3 := by
    have hle_up := cs₃.length_mul_le (s * q) r
    rw [hlen_sq, show cs₃.length r = 1 from cs₃.length_simple 1] at hle_up
    have hle_lo := cs₃.length_mul_le (s * q * r) z₃
    rw [← hz₃_eq] at hle_lo
    omega
  have hu₃_in : u₃ ∈ cs₃.leftInversions z' := by
    have hrw : cs₃.RightWeakLE (s * q * r) z' := by
      rw [cs₃.rightWeakLE_iff, hz₃_eq]
      have hinv : (s * q * r)⁻¹ * (s * q * r * z₃) = z₃ := by group
      rw [hinv, hlen_sqr, ← hz₃_eq, hlen₃]
    apply cs₃.rightWeakLE_iff_leftInversions_subset.mp hrw
    have hmem := hmem_inv_of_len_add (s * q) 1 1
      (by rw [mul_one]; exact hlen_sqr.trans (by rw [hlen_sq, cs₃.length_one]))
    rw [mul_one] at hmem
    exact hmem
  have hne_s_u₃ : s ≠ u₃ := refl_ne_of_three_vec cs₃
    le_rfl le_rfl zero_le_one (by linarith) zero_le_one (by linarith)
    hs_witness hu3_witness (Or.inr (Or.inl zero_ne_one))
  have hne_u2_u₃ : s * q * s ≠ u₃ := refl_ne_of_three_vec cs₃
    zero_le_one le_rfl zero_le_one (by linarith) zero_le_one (by linarith)
    hu2_witness hu3_witness (Or.inr (Or.inl zero_ne_one))
  have hne_s_v4 : s ≠ v₄ := refl_ne_of_three_vec cs₃
    le_rfl le_rfl zero_le_one (by nlinarith) (by linarith) (by nlinarith)
    hs_witness hv4_witness (Or.inr (Or.inl (by linarith)))
  have hne_u2_v4 : s * q * s ≠ v₄ := refl_ne_of_three_vec cs₃
    zero_le_one le_rfl zero_le_one (by nlinarith) (by linarith) (by nlinarith)
    hu2_witness hv4_witness (Or.inr (Or.inl (by linarith)))
  have hne_u3_v4 : u₃ ≠ v₄ := refl_ne_of_three_vec cs₃
    (by linarith) zero_le_one (by linarith) (by nlinarith) (by linarith) (by nlinarith)
    hu3_witness hv4_witness (Or.inr (Or.inl (by linarith)))
  have hz_sqrq : ∃ z₄ : W₃, z' = (s * q * r * q) * z₄ ∧
      cs₃.length z' = 4 + cs₃.length z₄ := by
    have hz₃_ne1 : z₃ ≠ 1 := by
      rintro rfl; rw [mul_one] at hz₃_eq
      have hsub : ({s, s * q * s, u₃} : Set W₃) ⊆ cs₃.leftInversions (s * q * r) := by
        rintro w (rfl | rfl | rfl)
        · exact hz₃_eq ▸ hs_in_z
        · exact hz₃_eq ▸ hu₂_in
        · exact hz₃_eq ▸ hu₃_in
      have hcard3 : ({s, s * q * s, u₃} : Set W₃).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hne_s_u2, hne_s_u₃]),
          Set.ncard_pair hne_u2_u₃]
      have heq_set := Set.eq_of_subset_of_ncard_le hsub (by
        rw [cs₃.ncard_leftInversions, hlen_sqr, hcard3])
        (cs₃.finite_leftInversions _)
      rw [hz₃_eq, ← heq_set] at ht_in_z
      rcases ht_in_z with rfl | rfl | rfl
      · exact ht_ne_s rfl
      · exact ht_ne_sqs rfl
      · exact ht_ne_u₃ rfl
    obtain ⟨i₃, hi₃_in, hlen_i₃⟩ := exists_simple_mul_of_ne_one cs₃ hz₃_ne1
    rcases fin3_eq i₃ with rfl | rfl | rfl
    · refine ⟨q * z₃, ?_, ?_⟩
      · rw [hz₃_eq]; dsimp only [q]
        calc
          cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * z₃ =
              cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 *
                ((cs₃.simple 0 * cs₃.simple 0) * z₃) := by
            rw [cs₃.simple_mul_simple_self 0, one_mul]
          _ = cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0 *
                (cs₃.simple 0 * z₃) := by group
      · change cs₃.length (q * z₃) + 1 = cs₃.length z₃ at hlen_i₃; omega
    · exfalso
      have hle := cs₃.length_mul_le (cs₃.simple 2 * cs₃.simple 0) (cs₃.simple 1 * z₃)
      rw [hlen_sq] at hle
      change cs₃.length (cs₃.simple 1 * z₃) + 1 = cs₃.length z₃ at hlen_i₃
      rw [hz₃_eq, mul_assoc] at hlen₃
      dsimp only [s, q, r] at hlen₃
      omega
    · exfalso; apply hz0; rw [cs₃.mem_leftInversions]
      refine ⟨cs₃.isReflection_simple 0, ?_⟩
      have hstep : q * z' = (s * q * r) * (s * z₃) := by
        calc
          q * z' = q * (s * q * r * z₃) := by rw [hz₃_eq]
          _ = (q * s * q) * r * z₃ := by group
          _ = (s * q * s) * r * z₃ := by rw [hsqs]
          _ = (s * q) * (s * r) * z₃ := by group
          _ = (s * q) * (r * s) * z₃ := by rw [hsr_comm]
          _ = (s * q * r) * (s * z₃) := by group
      have hle := cs₃.length_mul_le (s * q * r) (s * z₃)
      rw [hlen_sqr] at hle
      change cs₃.length (s * z₃) + 1 = cs₃.length z₃ at hlen_i₃
      rw [hstep]; omega
  obtain ⟨z₄, hz₄_eq, hlen₄⟩ := hz_sqrq
  have hlen_sqrq : cs₃.length (s * q * r * q) = 4 := by
    have hle_up := cs₃.length_mul_le (s * q * r) q
    rw [hlen_sqr, show cs₃.length q = 1 from cs₃.length_simple 0] at hle_up
    have hle_lo := cs₃.length_mul_le (s * q * r * q) z₄
    rw [← hz₄_eq] at hle_lo
    omega
  have hv₄_in : v₄ ∈ cs₃.leftInversions z' := by
    have hrw : cs₃.RightWeakLE (s * q * r * q) z' := by
      rw [cs₃.rightWeakLE_iff, hz₄_eq]
      have hinv : (s * q * r * q)⁻¹ * (s * q * r * q * z₄) = z₄ := by group
      rw [hinv, hlen_sqrq, ← hz₄_eq, hlen₄]
    apply cs₃.rightWeakLE_iff_leftInversions_subset.mp hrw
    have hmem := hmem_inv_of_len_add (s * q * r) 1 0
      (by rw [mul_one]; exact hlen_sqrq.trans (by rw [hlen_sqr, cs₃.length_one]))
    rw [mul_one] at hmem
    exact hmem
  have hz₄_ne1 : z₄ ≠ 1 := by
    rintro rfl; rw [mul_one] at hz₄_eq
    have hsub : ({s, s * q * s, u₃, v₄} : Set W₃) ⊆
        cs₃.leftInversions (s * q * r * q) := by
      rintro w (rfl | rfl | rfl | rfl)
      · exact hz₄_eq ▸ hs_in_z
      · exact hz₄_eq ▸ hu₂_in
      · exact hz₄_eq ▸ hu₃_in
      · exact hz₄_eq ▸ hv₄_in
    have hcard4 : ({s, s * q * s, u₃, v₄} : Set W₃).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne_s_u2, hne_s_u₃, hne_s_v4]),
        Set.ncard_insert_of_notMem (by simp [hne_u2_u₃, hne_u2_v4]),
        Set.ncard_pair hne_u3_v4]
    have heq_set := Set.eq_of_subset_of_ncard_le hsub (by
      rw [cs₃.ncard_leftInversions, hlen_sqrq, hcard4])
      (cs₃.finite_leftInversions _)
    rw [hz₄_eq, ← heq_set] at ht_in_z
    rcases ht_in_z with rfl | rfl | rfl | rfl
    · exact ht_ne_s rfl
    · exact ht_ne_sqs rfl
    · exact ht_ne_u₃ rfl
    · exact ht_ne_v₄ rfl
  obtain ⟨i₄, hi₄_in, hlen_i₄⟩ := exists_simple_mul_of_ne_one cs₃ hz₄_ne1
  exact ⟨hu₃_in, hv₄_in, z₄, hz₄_eq, hlen₄, hlen_sqrq, i₄, hi₄_in, hlen_i₄⟩

lemma key_lemma_rankThree_two_three {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    (hm21_eq2 : M₃ 2 1 = 2) (hm20_eq3 : M₃ 2 0 = 3) (hm01_ge6 : 6 ≤ M₃ 0 1)
    {z' : W₃} (hz0 : cs₃.simple 0 ∉ cs₃.leftInversions z')
    (_hz1 : cs₃.simple 1 ∉ cs₃.leftInversions z')
    {t_base : W₃} (ht_base : cs₃.WallSeparatesFromWall t_base z' (cs₃.simple 0) ∨
      cs₃.WallSeparatesFromWall t_base z' (cs₃.simple 1))
    (ht_in_z : t_base ∈ cs₃.leftInversions z')
    (ht_ne_s : t_base ≠ cs₃.simple 2)
    (hs_in_z : cs₃.simple 2 ∈ cs₃.leftInversions z')
    {z₂ : W₃} (hz₂_eq : z' = (cs₃.simple 2 * cs₃.simple 0) * z₂)
    (hlen₂ : cs₃.length z' = 2 + cs₃.length z₂)
    (hlen_sq : cs₃.length (cs₃.simple 2 * cs₃.simple 0) = 2)
    (hu₂_in : cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 2 ∈ cs₃.leftInversions z')
    {w₀' : W₃} (hw₀' : cs₃.IsReflection w₀')
    (hβ01 : (cs₃.reflectionOfPosRoot.symm ⟨w₀', hw₀'⟩).1 =
      (2 * Real.cos (Real.pi / (M₃ 0 1 : ℝ))) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1) :
    ∃ u' : W₃, cs₃.WallSeparatesFromWall u' z' w₀' := by
  let q := cs₃.simple 0
  let r := cs₃.simple 1
  let s := cs₃.simple 2
  let e₀ : Fin 3 →₀ ℝ := Finsupp.single 0 1
  let e₁ : Fin 3 →₀ ℝ := Finsupp.single 1 1
  let e₂ : Fin 3 →₀ ℝ := Finsupp.single 2 1
  let c₀₁ := Real.cos (Real.pi / (M₃ 0 1 : ℝ))
  have hc₀₁_form : M₃.geometricForm e₀ e₁ = -c₀₁ := by
    simp [e₀, e₁, CoxeterMatrix.geometricForm_single_single, c₀₁]
  have hc₂₀_form : M₃.geometricForm e₂ e₀ = -(1 / 2 : ℝ) := by
    simp [e₂, e₀, CoxeterMatrix.geometricForm_single_single, hm20_eq3, Real.cos_pi_div_three]
  have hc₂₁_form : M₃.geometricForm e₂ e₁ = -(0 : ℝ) := by
    simp [e₂, e₁, CoxeterMatrix.geometricForm_single_single, hm21_eq2, Real.cos_pi_div_two]
  have hpi_le : Real.pi / (M₃ 0 1 : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    have : (6 : ℝ) ≤ (M₃ 0 1 : ℝ) := by exact_mod_cast hm01_ge6
    nlinarith [Real.pi_pos]
  have hc₀₁_ge6 : Real.sqrt 3 / 2 ≤ c₀₁ := by
    rw [← Real.cos_pi_div_six]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm01_ge6)
  have hc₀₁_lt : c₀₁ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi_le (div_pos Real.pi_pos (by positivity))
  have hc₀₁_ge : 1 / 2 ≤ c₀₁ := by
    have : 1 / 2 ≤ Real.sqrt 3 / 2 := by
      have h1 : (1 : ℝ) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    linarith
  have hc₀₁_sq : 3 / 4 ≤ c₀₁ ^ 2 := by
    have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ c₀₁ ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h1; norm_num at h1; exact h1
  let β : cs₃.posGeometricRoots := cs₃.reflectionOfPosRoot.symm ⟨w₀', hw₀'⟩
  have hβ_refl : (cs₃.reflectionOfPosRoot β).1 = w₀' := by simp [β]
  have hβ_vec : β.1 = (2 * c₀₁) • e₀ + (1 : ℝ) • e₁ + (0 : ℝ) • e₂ := by
    simp [β, hβ01, e₀, e₁, e₂, c₀₁]
  have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (cs₃.simple_mul_simple_self 2)
  have hr_inv : r⁻¹ = r := inv_eq_of_mul_eq_one_right (cs₃.simple_mul_simple_self 1)
  have hq_inv : q⁻¹ = q := inv_eq_of_mul_eq_one_right (cs₃.simple_mul_simple_self 0)
  have hsr_comm : s * r = r * s := by
    have hord := cs₃.orderOf_simple_mul_simple 2 1
    rw [hm21_eq2] at hord
    have hsq : (s * r) ^ 2 = 1 := by
      have h := pow_orderOf_eq_one (s * r)
      rwa [show orderOf (s * r) = 2 from hord] at h
    have hsr_inv : (s * r) * (s * r) = 1 := by simpa [sq] using hsq
    calc
      s * r = (s * r)⁻¹ := eq_inv_of_mul_eq_one_left hsr_inv
      _ = r⁻¹ * s⁻¹ := mul_inv_rev s r
      _ = r * s := by rw [hr_inv, hs_inv]
  have hsqs : s * q * s = q * s * q := by
    have hord := cs₃.orderOf_simple_mul_simple 2 0
    rw [hm20_eq3] at hord
    have hcub : (s * q) ^ 3 = 1 := by
      have h := pow_orderOf_eq_one (s * q)
      rwa [show orderOf (s * q) = 3 from hord] at h
    have hcub' : s * q * (s * q) * (s * q) = 1 := by
      simpa [pow_succ, pow_zero, mul_assoc] using hcub
    have hsq_inv : (s * q * s) * (q * s * q) = 1 := by
      calc
        (s * q * s) * (q * s * q) = s * q * (s * q) * (s * q) := by group
        _ = 1 := hcub'
    calc
      s * q * s = (q * s * q)⁻¹ := eq_inv_of_mul_eq_one_left hsq_inv
      _ = q⁻¹ * s⁻¹ * q⁻¹ := by group
      _ = q * s * q := by rw [hq_inv, hs_inv]
  obtain ⟨hu₂_rep, hrep_u₃, hrep_v₄, hrep_u₄, hrep_v₅⟩ :=
    key_lemma_rankThree_two_three_reps cs₃ hm21_eq2 hm20_eq3
  have sep_of_vec : ∀ (u_elt : W₃) (a₀ a₁ a₂ : ℝ),
      0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ →
      (∃ (w_conj : W₃) (idx : Fin 3),
        u_elt = w_conj * cs₃.simple idx * w_conj⁻¹ ∧
        cs₃.geometricRepresentation w_conj (Finsupp.single idx 1) =
          a₀ • e₀ + a₁ • e₁ + a₂ • e₂) →
      u_elt ∈ cs₃.leftInversions z' →
      a₀ * (2 * c₀₁) + a₁ * 1 - c₀₁ * (a₀ * 1 + a₁ * (2 * c₀₁)) -
        (1 / 2) * (a₂ * (2 * c₀₁)) ≤ -1 →
      ∃ u' : W₃, cs₃.WallSeparatesFromWall u' z' w₀' := by
    intro u_elt a₀ a₁ a₂ ha₀ ha₁ ha₂ ⟨w_conj, idx, hu_eq, hrep⟩ hu_in hpair
    set α_vec := a₀ • e₀ + a₁ • e₁ + a₂ • e₂
    have hα_root : α_vec ∈ cs₃.geometricRoots := by
      rw [← hrep]; exact cs₃.mem_geometricRoots.mpr ⟨w_conj, idx, rfl⟩
    have hα_pos : α_vec ∈ cs₃.posGeometricRoots :=
      posRoot_of_three_vec cs₃ ha₀ ha₁ ha₂ hα_root
    have hα_refl : (cs₃.reflectionOfPosRoot ⟨α_vec, hα_pos⟩).1 = u_elt := by
      rw [cs₃.reflectionOfPosRoot_coe_of_eq hrep, hu_eq]
    have hform_le : M₃.geometricForm α_vec β.1 ≤ -1 := by
      rw [hβ_vec, geometricForm_three_vec c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]
      linarith
    have hne_αβ : (⟨α_vec, hα_pos⟩ : cs₃.posGeometricRoots) ≠ β := by
      intro heq
      have h1 : M₃.geometricForm α_vec β.1 = 1 := by
        rw [show α_vec = β.1 from congrArg Subtype.val heq]
        exact cs₃.geometricForm_self_of_mem_geometricRoots (cs₃.mem_posGeometricRoots.mp β.2).1
      linarith
    refine ⟨u_elt, ?_⟩
    rw [← hα_refl, ← hβ_refl]
    exact wallSeparatesFromWall_of_geometricForm_le_neg_one cs₃ hne_αβ hform_le (hα_refl ▸ hu_in)
  have hnot_tbase : ∀ (a₀ a₁ a₂ : ℝ) (u_elt : W₃),
      0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ →
      (∃ (w_conj : W₃) (idx : Fin 3),
        u_elt = w_conj * cs₃.simple idx * w_conj⁻¹ ∧
        cs₃.geometricRepresentation w_conj (Finsupp.single idx 1) =
          a₀ • e₀ + a₁ • e₁ + a₂ • e₂) →
      |a₀ - c₀₁ * a₁ - (1 / 2) * a₂| < 1 →
      |a₁ - c₀₁ * a₀| < 1 →
      t_base ≠ u_elt := by
    intro a₀ a₁ a₂ u_elt ha₀ ha₁ ha₂ ⟨w_conj, idx, hu_eq, hrep⟩ hb0 hb1 htu
    set α_u := a₀ • e₀ + a₁ • e₁ + a₂ • e₂
    have hα_root : α_u ∈ cs₃.geometricRoots := by
      rw [← hrep]; exact cs₃.mem_geometricRoots.mpr ⟨w_conj, idx, rfl⟩
    have hα_pos : α_u ∈ cs₃.posGeometricRoots :=
      posRoot_of_three_vec cs₃ ha₀ ha₁ ha₂ hα_root
    have hα_refl : (cs₃.reflectionOfPosRoot ⟨α_u, hα_pos⟩).1 = u_elt := by
      rw [cs₃.reflectionOfPosRoot_coe_of_eq hrep, hu_eq]
    have hform_e₀ : M₃.geometricForm α_u e₀ = a₀ - c₀₁ * a₁ - (1 / 2) * a₂ := by
      have he0' : e₀ = (1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (0 : ℝ) • e₂ := by simp
      have htmp : M₃.geometricForm (a₀ • e₀ + a₁ • e₁ + a₂ • e₂)
          ((1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (0 : ℝ) • e₂) =
          a₀ - c₀₁ * a₁ - (1 / 2) * a₂ := by
        rw [geometricForm_three_vec c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]; ring
      change M₃.geometricForm (a₀ • e₀ + a₁ • e₁ + a₂ • e₂) e₀ = _
      nth_rw 2 [he0']; exact htmp
    have hform_e₁ : M₃.geometricForm α_u e₁ = a₁ - c₀₁ * a₀ := by
      have he1' : e₁ = (0 : ℝ) • e₀ + (1 : ℝ) • e₁ + (0 : ℝ) • e₂ := by simp
      have htmp : M₃.geometricForm (a₀ • e₀ + a₁ • e₁ + a₂ • e₂)
          ((0 : ℝ) • e₀ + (1 : ℝ) • e₁ + (0 : ℝ) • e₂) =
          a₁ - c₀₁ * a₀ := by
        rw [geometricForm_three_vec c₀₁ (1 / 2) 0 hc₀₁_form hc₂₀_form hc₂₁_form]; ring
      change M₃.geometricForm (a₀ • e₀ + a₁ • e₁ + a₂ • e₂) e₁ = _
      nth_rw 2 [he1']; exact htmp
    rcases ht_base with h0 | h1
    · apply not_wallSeparatesFromWall_of_wallsIntersect cs₃ (u := t_base) (r := q) _ h0
      rw [htu, ← hα_refl, show q = cs₃.simple 0 from rfl, ← cs₃.reflectionOfPosRoot_single 0,
        cs₃.wallsIntersect_iff_abs_geometricForm_lt_one ⟨α_u, hα_pos⟩
          ⟨e₀, cs₃.single_mem_posGeometricRoots 0⟩ (fun heq ↦ by
            have h1 := congrArg (fun v : cs₃.posGeometricRoots ↦ M₃.geometricForm v.1 e₀) heq
            dsimp only at h1
            have hself : M₃.geometricForm e₀ e₀ = 1 := by
              simp [e₀, CoxeterMatrix.geometricForm_single_single]
            rw [hself, hform_e₀] at h1
            rw [h1, abs_one] at hb0; exact lt_irrefl 1 hb0)]
      dsimp only; rw [hform_e₀]; exact hb0
    · apply not_wallSeparatesFromWall_of_wallsIntersect cs₃ (u := t_base) (r := r) _ h1
      rw [htu, ← hα_refl, show r = cs₃.simple 1 from rfl, ← cs₃.reflectionOfPosRoot_single 1,
        cs₃.wallsIntersect_iff_abs_geometricForm_lt_one ⟨α_u, hα_pos⟩
          ⟨e₁, cs₃.single_mem_posGeometricRoots 1⟩ (fun heq ↦ by
            have h1 := congrArg (fun v : cs₃.posGeometricRoots ↦ M₃.geometricForm v.1 e₁) heq
            dsimp only at h1
            have hself : M₃.geometricForm e₁ e₁ = 1 := by
              simp [e₁, CoxeterMatrix.geometricForm_single_single]
            rw [hself, hform_e₁] at h1
            rw [h1, abs_one] at hb1; exact lt_irrefl 1 hb1)]
      dsimp only; rw [hform_e₁]; exact hb1
  have ht_ne_sqs : t_base ≠ s * q * s := by
    refine hnot_tbase 1 0 1 (s * q * s) zero_le_one le_rfl zero_le_one
      ⟨s, 0, by simp [s, q], hu₂_rep⟩ (by norm_num) ?_
    rw [zero_sub, mul_one, abs_neg, abs_of_pos (by linarith)]
    exact hc₀₁_lt
  set u₃ := (s * q) * r * (s * q)⁻¹
  set v₄ := (s * q * r) * q * (s * q * r)⁻¹
  set u₄ := (s * q * r * q) * r * (s * q * r * q)⁻¹
  have ht_ne_u₃ : t_base ≠ u₃ := by
    refine hnot_tbase (2 * c₀₁) 1 (2 * c₀₁) u₃
      (by linarith) zero_le_one (by linarith) ⟨s * q, 1, rfl, hrep_u₃⟩
      (by ring_nf; norm_num) ?_
    rw [abs_lt]; constructor <;> nlinarith only [hc₀₁_ge, hc₀₁_lt]
  have ht_ne_v₄ : t_base ≠ v₄ := by
    refine hnot_tbase (4 * c₀₁ ^ 2 - 1) (2 * c₀₁) (4 * c₀₁ ^ 2 - 1) v₄
      (by nlinarith) (by linarith) (by nlinarith) ⟨s * q * r, 0, rfl, hrep_v₄⟩
      (by ring_nf; norm_num) ?_
    have h1 : 2 * c₀₁ - c₀₁ * (4 * c₀₁ ^ 2 - 1) = c₀₁ * (3 - 4 * c₀₁ ^ 2) := by ring
    rw [h1, abs_lt]; constructor <;> nlinarith only [hc₀₁_sq, hc₀₁_lt, hc₀₁_ge]
  obtain ⟨hu₃_in, hv₄_in, z₄, hz₄_eq, hlen₄, hlen_sqrq, i₄, hi₄_in, hlen_i₄⟩ :=
    key_lemma_rankThree_two_three_step34 cs₃ hm01_ge6 hz0 ht_in_z ht_ne_s ht_ne_sqs
      ht_ne_u₃ ht_ne_v₄ hs_in_z hz₂_eq hlen₂ hlen_sq hu₂_in hsr_comm hsqs hu₂_rep hrep_u₃ hrep_v₄
  have hmem_inv_of_len_add : ∀ (a b : W₃) (idx : Fin 3),
      cs₃.length (a * cs₃.simple idx * b) = cs₃.length a + 1 + cs₃.length b →
      a * cs₃.simple idx * a⁻¹ ∈ cs₃.leftInversions (a * cs₃.simple idx * b) := by
    intro a b idx hlen_ab
    rw [cs₃.mem_leftInversions]
    refine ⟨(cs₃.isReflection_simple idx).conj a, ?_⟩
    have hmul : (a * cs₃.simple idx * a⁻¹) * (a * cs₃.simple idx * b) = a * b := by
      simp only [mul_assoc, ← mul_assoc a⁻¹ a, inv_mul_cancel, one_mul,
        ← mul_assoc (cs₃.simple idx), cs₃.simple_mul_simple_self]
    have hle := cs₃.length_mul_le a b
    rw [hmul]; omega
  have use_u₄ : u₄ ∈ cs₃.leftInversions z' →
      ∃ u' : W₃, cs₃.WallSeparatesFromWall u' z' w₀' := by
    intro hu₄_in
    refine sep_of_vec u₄
      (8 * c₀₁ ^ 3 - 4 * c₀₁) (4 * c₀₁ ^ 2 - 1) (8 * c₀₁ ^ 3 - 4 * c₀₁)
      (by nlinarith only [hc₀₁_sq, hc₀₁_ge]) (by nlinarith only [hc₀₁_sq])
      (by nlinarith only [hc₀₁_sq, hc₀₁_ge])
      ⟨s * q * r * q, 1, rfl, hrep_u₄⟩ hu₄_in ?_
    have hid :
        (8 * c₀₁ ^ 3 - 4 * c₀₁) * (2 * c₀₁) + (4 * c₀₁ ^ 2 - 1) * 1 -
          c₀₁ * ((8 * c₀₁ ^ 3 - 4 * c₀₁) * 1 + (4 * c₀₁ ^ 2 - 1) * (2 * c₀₁)) -
          (1 / 2) * ((8 * c₀₁ ^ 3 - 4 * c₀₁) * (2 * c₀₁)) =
        -1 - 2 * c₀₁ ^ 2 * (4 * c₀₁ ^ 2 - 3) := by ring
    rw [hid]
    have h1 : 0 ≤ 2 * c₀₁ ^ 2 * (4 * c₀₁ ^ 2 - 3) :=
      mul_nonneg (by positivity) (by linarith only [hc₀₁_sq])
    linarith
  rcases fin3_eq i₄ with rfl | rfl | rfl
  · exfalso
    have hle := cs₃.length_mul_le (cs₃.simple 2 * cs₃.simple 0 * cs₃.simple 1)
      (cs₃.simple 0 * z₄)
    have hlen_sqr : cs₃.length (s * q * r) = 3 := by
      have hle_up := cs₃.length_mul_le (s * q) r
      rw [hlen_sq, show cs₃.length r = 1 from cs₃.length_simple 1] at hle_up
      have hle_lo := cs₃.length_mul_le (s * q * r) (q * z₄)
      have hz'_eq3 : z' = (s * q * r) * (q * z₄) := by simp only [hz₄_eq, s, q, r, mul_assoc]
      rw [← hz'_eq3] at hle_lo; change cs₃.length (q * z₄) + 1 = cs₃.length z₄ at hlen_i₄
      omega
    rw [hlen_sqr] at hle
    change cs₃.length (cs₃.simple 0 * z₄) + 1 = cs₃.length z₄ at hlen_i₄
    rw [hz₄_eq, mul_assoc] at hlen₄; omega
  · refine use_u₄ ?_
    have hinv : (s * q * r * q * r)⁻¹ * z' = r * z₄ := by
      have hz₄' : z' = s * q * r * q * z₄ := hz₄_eq
      calc
        (s * q * r * q * r)⁻¹ * z' =
            r⁻¹ * q⁻¹ * r⁻¹ * q⁻¹ * s⁻¹ * (s * q * r * q * z₄) := by
          rw [hz₄', mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev]; simp only [mul_assoc]
        _ = r * q * r * q * s * (s * q * r * q * z₄) := by rw [hs_inv, hr_inv, hq_inv]
        _ = r * q * r * q * (s * s) * q * r * q * z₄ := by simp only [mul_assoc]
        _ = r * q * r * (q * q) * r * q * z₄ := by
          rw [cs₃.simple_mul_simple_self 2, mul_one]; simp only [mul_assoc]
        _ = r * q * (r * r) * q * z₄ := by
          rw [cs₃.simple_mul_simple_self 0, mul_one]; simp only [mul_assoc]
        _ = r * (q * q) * z₄ := by
          rw [cs₃.simple_mul_simple_self 1, mul_one]; simp only [mul_assoc]
        _ = r * z₄ := by rw [cs₃.simple_mul_simple_self 0, mul_one]
    have hz'_prod5 : z' = (s * q * r * q * r) * (r * z₄) := by rw [← hinv]; group
    change cs₃.length (r * z₄) + 1 = cs₃.length z₄ at hlen_i₄
    have hlen_sqrqr : cs₃.length (s * q * r * q * r) = 5 := by
      have hle_up := cs₃.length_mul_le (s * q * r * q) r
      rw [hlen_sqrq, show cs₃.length r = 1 from cs₃.length_simple 1] at hle_up
      have hle_lo := cs₃.length_mul_le (s * q * r * q * r) (r * z₄)
      rw [← hz'_prod5] at hle_lo; omega
    have hrw : cs₃.RightWeakLE (s * q * r * q * r) z' := by
      rw [cs₃.rightWeakLE_iff, hinv, hlen_sqrqr]; omega
    apply cs₃.rightWeakLE_iff_leftInversions_subset.mp hrw
    have hmem := hmem_inv_of_len_add (s * q * r * q) 1 1
      (by rw [mul_one]; exact hlen_sqrqr.trans (by rw [hlen_sqrq, cs₃.length_one]))
    rw [mul_one] at hmem; exact hmem
  · exact key_lemma_rankThree_two_three_step5 cs₃ hm21_eq2 hm20_eq3 hm01_ge6
      ht_in_z hz0 ht_base hs_in_z hu₂_in hu₃_in hv₄_in
      ht_ne_s ht_ne_sqs ht_ne_u₃ ht_ne_v₄ hz₄_eq hlen₄ hlen_sqrq hlen_i₄
      hsr_comm hsqs hu₂_rep hrep_u₃ hrep_v₄ hrep_v₅ sep_of_vec use_u₄

end RankThreeTwoThree

end Papers.arxiv_2206_07804
