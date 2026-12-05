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
import Papers.arxiv_2206_07804.RankThreeTwoThree
import Papers.arxiv_2206_07804.ReflectionSeparation
import Papers.arxiv_2206_07804.SubgroupTransport

/-!
# Oriented Rank-3 Case of the Key Separation Lemma

This module establishes the oriented rank-3 case (`key_lemma_rankThree_oriented`) of Lemma 3.2
of Damian Osajda and Piotr Przytycki, *"Coxeter groups are biautomatic"*
(`arXiv:2206.07804`), handling all four Coxeter parameter regimes (`m_{sq} ≥ 3`,
`m_{sq} = 2 ∧ m_{sr} = ∞`, `m_{sq} = 2 ∧ m_{sr} ≥ 4`, and `m_{sq} = 2 ∧ m_{sr} = 3`).
-/

public section

namespace Papers.arxiv_2206_07804

section RankThreeSeparation

private lemma separate_of_root_le_neg_one_aux {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    {z' w₀' : W₃} {β : cs₃.posGeometricRoots}
    (hβ_refl : (cs₃.reflectionOfPosRoot β).1 = w₀')
    (hβ_vec : β.1 = β.1 0 • Finsupp.single 0 1 + β.1 1 • Finsupp.single 1 1 +
      (0 : ℝ) • Finsupp.single 2 1)
    {c₀₁ c₂₀ c₂₁ : ℝ}
    (hc₀₁_form : M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 1 1) = -c₀₁)
    (hc₂₀_form : M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 0 1) = -c₂₀)
    (hc₂₁_form : M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 1 1) = -c₂₁)
    (u_elt : W₃) (a₀ a₁ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hw : ∃ (w_conj : W₃) (idx : Fin 3),
      u_elt = w_conj * cs₃.simple idx * w_conj⁻¹ ∧
      cs₃.geometricRepresentation w_conj (Finsupp.single idx 1) =
        a₀ • Finsupp.single 0 1 + a₁ • Finsupp.single 1 1 + a₂ • Finsupp.single 2 1)
    (hu_in : u_elt ∈ cs₃.leftInversions z')
    (hpair : a₀ * β.1 0 + a₁ * β.1 1 -
      c₀₁ * (a₀ * β.1 1 + a₁ * β.1 0) - c₂₀ * (a₂ * β.1 0) -
      c₂₁ * (a₂ * β.1 1) ≤ -1) :
    ∃ u' : W₃, cs₃.WallSeparatesFromWall u' z' w₀' := by
  obtain ⟨w_conj, idx, hu_eq, hrep⟩ := hw
  set α_vec : Fin 3 →₀ ℝ :=
    a₀ • Finsupp.single 0 1 + a₁ • Finsupp.single 1 1 + a₂ • Finsupp.single 2 1
  have hα_root : α_vec ∈ cs₃.geometricRoots := by
    rw [← hrep]; exact cs₃.mem_geometricRoots.mpr ⟨w_conj, idx, rfl⟩
  have hα_pos : α_vec ∈ cs₃.posGeometricRoots :=
    posRoot_of_three_vec cs₃ ha₀ ha₁ ha₂ hα_root
  have hα_refl : (cs₃.reflectionOfPosRoot ⟨α_vec, hα_pos⟩).1 = u_elt := by
    rw [cs₃.reflectionOfPosRoot_coe_of_eq hrep, hu_eq]
  have hform_le : M₃.geometricForm α_vec β.1 ≤ -1 := by
    rw [hβ_vec, geometricForm_three_vec c₀₁ c₂₀ c₂₁ hc₀₁_form hc₂₀_form hc₂₁_form]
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

private lemma half_le_sq_of_sqrt2_div_two_le {x : ℝ} (hx : Real.sqrt 2 / 2 ≤ x) :
    (1 / 2 : ℝ) ≤ x ^ 2 := by
  have h0 : 0 ≤ Real.sqrt 2 / 2 := div_nonneg (Real.sqrt_nonneg 2) zero_le_two
  have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 hx 2
  have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith only [hsq, hval]

private lemma three_quarters_le_sq_of_sqrt3_div_two_le {x : ℝ} (hx : Real.sqrt 3 / 2 ≤ x) :
    (3 / 4 : ℝ) ≤ x ^ 2 := by
  have h0 : 0 ≤ Real.sqrt 3 / 2 := div_nonneg (Real.sqrt_nonneg 3) zero_le_two
  have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 hx 2
  have hval : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith only [hsq, hval]

private lemma half_le_mul_of_sqrt2_div_two_le {x y : ℝ}
    (hx : Real.sqrt 2 / 2 ≤ x) (hy : Real.sqrt 2 / 2 ≤ y) :
    (1 / 2 : ℝ) ≤ x * y := by
  have h0 : 0 ≤ Real.sqrt 2 / 2 := div_nonneg (Real.sqrt_nonneg 2) zero_le_two
  have hmul : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) ≤ x * y :=
    mul_le_mul hx hy h0 (le_trans h0 hx)
  have hval : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith only [hmul, hval]

private lemma key_lemma_rankThree_oriented_m21_eq2 {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    (hinf : Infinite W₃) (hm01 : 3 ≤ M₃ 0 1) (hm20_ne2 : M₃ 2 0 ≠ 2) (hm21_eq2 : M₃ 2 1 = 2)
    {z' : W₃} (hz0 : cs₃.simple 0 ∉ cs₃.leftInversions z')
    (hz1 : cs₃.simple 1 ∉ cs₃.leftInversions z')
    (hsep_base : ∃ t : W₃,
      cs₃.WallSeparatesFromWall t z' (cs₃.simple 0) ∨
      cs₃.WallSeparatesFromWall t z' (cs₃.simple 1))
    {w₀' : W₃} (hw₀' : cs₃.IsReflection w₀')
    (hne0 : w₀' ≠ cs₃.simple 0) (hne1 : w₀' ≠ cs₃.simple 1)
    (hconj : ∃ x ∈ Subgroup.closure ({cs₃.simple 0, cs₃.simple 1} : Set W₃),
      w₀' = x * cs₃.simple 0 * x⁻¹ ∨ w₀' = x * cs₃.simple 1 * x⁻¹) :
    ∃ u' : W₃, cs₃.WallSeparatesFromWall u' z' w₀' := by
  set q := cs₃.simple 0
  set r := cs₃.simple 1
  set s := cs₃.simple 2
  set e₀ : Fin 3 →₀ ℝ := Finsupp.single 0 1
  set e₁ : Fin 3 →₀ ℝ := Finsupp.single 1 1
  set e₂ : Fin 3 →₀ ℝ := Finsupp.single 2 1
  set c₀₁ := Real.cos (Real.pi / (M₃ 0 1 : ℝ))
  set c₂₀ := if M₃ 2 0 = 0 then (1 : ℝ) else Real.cos (Real.pi / (M₃ 2 0 : ℝ))
  set c₂₁ := Real.cos (Real.pi / (M₃ 2 1 : ℝ))
  have hc₀₁_form : M₃.geometricForm e₀ e₁ = -c₀₁ := by
    simp [e₀, e₁, CoxeterMatrix.geometricForm_single_single, c₀₁]
  have hc₂₀_form : M₃.geometricForm e₂ e₀ = -c₂₀ := by
    by_cases h0 : M₃ 2 0 = 0 <;>
      simp [e₂, e₀, CoxeterMatrix.geometricForm_single_single, c₂₀, h0]
  have hc₂₁_form : M₃.geometricForm e₂ e₁ = -c₂₁ := by
    simp [e₂, e₁, CoxeterMatrix.geometricForm_single_single, c₂₁]
  have hcos_ge_angle : ∀ (k m : ℕ), 3 ≤ k → k ≤ m →
      Real.cos (Real.pi / (k : ℝ)) ≤ Real.cos (Real.pi / (m : ℝ)) := by
    intro k m hk hkm
    have hpi : Real.pi / (k : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hpi ?_
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hkm)
  have hcos_ge_half : ∀ m : ℕ, 3 ≤ m → 1 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) := by
    intro m hm; rw [← Real.cos_pi_div_three]; exact hcos_ge_angle 3 m le_rfl hm
  have hcos_lt_one : ∀ m : ℕ, 3 ≤ m → Real.cos (Real.pi / (m : ℝ)) < 1 := by
    intro m hm; rw [← Real.cos_zero]
    have hpi : Real.pi / (m : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith [Real.pi_pos]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi (div_pos Real.pi_pos (by positivity))
  have hc₀₁_ge : 1 / 2 ≤ c₀₁ := hcos_ge_half (M₃ 0 1) hm01
  have hc₀₁_lt : c₀₁ < 1 := hcos_lt_one (M₃ 0 1) hm01
  obtain ⟨hm20_cases, hm21_2_3, hsum_ge1⟩ := rankThree_infinite_params cs₃ hinf hm01 hm20_ne2
  have hc₂₀_ge : 1 / 2 ≤ c₂₀ := by
    rcases hm20_cases with h0 | h3
    · simp [c₂₀, h0]; norm_num
    · simp only [c₂₀, show M₃ 2 0 ≠ 0 by omega, ↓reduceIte]; exact hcos_ge_half (M₃ 2 0) h3
  obtain ⟨t_base, ht_base⟩ := hsep_base
  have ht_in_z : t_base ∈ cs₃.leftInversions z' := by
    rcases ht_base with h0 | h1
    · exact mem_leftInversions_of_wallSeparatesFromWall_simple cs₃ 0 h0
    · exact mem_leftInversions_of_wallSeparatesFromWall_simple cs₃ 1 h1
  have hz'_ne1 : z' ≠ 1 := fun h ↦ by simp [h] at ht_in_z
  have hs_in_z : s ∈ cs₃.leftInversions z' := by
    obtain ⟨i, hi_in, _⟩ := exists_simple_mul_of_ne_one cs₃ hz'_ne1
    rcases fin3_eq i with rfl | rfl | rfl
    · exact absurd hi_in hz0
    · exact absurd hi_in hz1
    · exact hi_in
  let β : cs₃.posGeometricRoots := cs₃.reflectionOfPosRoot.symm ⟨w₀', hw₀'⟩
  have hβ_refl : (cs₃.reflectionOfPosRoot β).1 = w₀' := by simp [β]
  obtain ⟨x, hx, hconj_x⟩ := hconj
  obtain ⟨hβ2_eq, hβ_shapes⟩ := posRoot_closure_two_cases cs₃ hm01 hx (hβ_refl ▸ hconj_x)
    (hβ_refl ▸ hne0) (hβ_refl ▸ hne1)
  have hβ_vec : β.1 = β.1 0 • e₀ + β.1 1 • e₁ + (0 : ℝ) • e₂ := by
    ext i; fin_cases i <;> simp [e₀, e₁, e₂, hβ2_eq]
  have hβ01_ge1 : 1 ≤ β.1 0 ∧ 1 ≤ β.1 1 := by
    rcases hβ_shapes with h | h | h | h | ⟨h0, h1⟩
    · rw [h]; simp; linarith
    · rw [h]; simp; linarith
    · have hm01_ge4 : 4 ≤ M₃ 0 1 := by
        by_contra hlt4
        have hm01_eq3 : M₃ 0 1 = 3 := by omega
        have hc₀₁_half : c₀₁ = 1 / 2 := by simp [c₀₁, hm01_eq3, Real.cos_pi_div_three]
        have hβ_eq1 : β = ⟨Finsupp.single 1 1, cs₃.single_mem_posGeometricRoots 1⟩ :=
          Subtype.ext (by
            ext i; fin_cases i <;>
              simp [h, show Real.cos (Real.pi / ↑(M₃.M 0 1)) = 1 / 2 from hc₀₁_half];
              norm_num)
        apply hne1
        rw [← hβ_refl, hβ_eq1, cs₃.reflectionOfPosRoot_single 1]
      have hc₀₁_ge4 : Real.sqrt 2 / 2 ≤ c₀₁ := by
        rw [← Real.cos_pi_div_four]; exact hcos_ge_angle 4 (M₃ 0 1) (by omega) hm01_ge4
      have hc₀₁_sq4 : 1 / 2 ≤ c₀₁ ^ 2 := half_le_sq_of_sqrt2_div_two_le hc₀₁_ge4
      rw [h]; simp; constructor <;> linarith
    · have hm01_ge4 : 4 ≤ M₃ 0 1 := by
        by_contra hlt4
        have hm01_eq3 : M₃ 0 1 = 3 := by omega
        have hc₀₁_half : c₀₁ = 1 / 2 := by simp [c₀₁, hm01_eq3, Real.cos_pi_div_three]
        have hβ_eq0 : β = ⟨Finsupp.single 0 1, cs₃.single_mem_posGeometricRoots 0⟩ :=
          Subtype.ext (by
            ext i; fin_cases i <;>
              simp [h, show Real.cos (Real.pi / ↑(M₃.M 0 1)) = 1 / 2 from hc₀₁_half];
              norm_num)
        apply hne0
        rw [← hβ_refl, hβ_eq0, cs₃.reflectionOfPosRoot_single 0]
      have hc₀₁_ge4 : Real.sqrt 2 / 2 ≤ c₀₁ := by
        rw [← Real.cos_pi_div_four]; exact hcos_ge_angle 4 (M₃ 0 1) (by omega) hm01_ge4
      have hc₀₁_sq4 : 1 / 2 ≤ c₀₁ ^ 2 := half_le_sq_of_sqrt2_div_two_le hc₀₁_ge4
      rw [h]; simp; constructor <;> linarith
    · exact ⟨by linarith, by linarith⟩
  let separate_of_root_le_neg_one := separate_of_root_le_neg_one_aux cs₃ (z' := z') (w₀' := w₀')
    hβ_refl hβ_vec hc₀₁_form hc₂₀_form hc₂₁_form
  have hc₂₁_zero : c₂₁ = 0 := by simp [c₂₁, hm21_eq2, Real.cos_pi_div_two]
  by_cases hm20_zero : M₃ 2 0 = 0
  · have hc₂₀_one : c₂₀ = 1 := by simp [c₂₀, hm20_zero]
    refine separate_of_root_le_neg_one s 0 0 1 le_rfl le_rfl zero_le_one
      ⟨1, 2, by simp [s], by simp⟩ hs_in_z ?_
    rw [hc₂₀_one, hc₂₁_zero]; linarith [hβ01_ge1.1]
  · have hm20_ge3 : 3 ≤ M₃ 2 0 := by omega
    have hs_int_q : cs₃.WallsIntersect s q := by
      rw [show s = (cs₃.reflectionOfPosRoot ⟨e₂, cs₃.single_mem_posGeometricRoots 2⟩).1 by
            simp [s, e₂],
          show q = (cs₃.reflectionOfPosRoot ⟨e₀, cs₃.single_mem_posGeometricRoots 0⟩).1 by
            simp [q, e₀],
          cs₃.wallsIntersect_iff_abs_geometricForm_lt_one
            ⟨e₂, cs₃.single_mem_posGeometricRoots 2⟩ ⟨e₀, cs₃.single_mem_posGeometricRoots 0⟩
            (fun h ↦ by
              have := congrArg (fun v : cs₃.posGeometricRoots ↦ v.1 2) h; simp [e₂, e₀] at this)]
      rw [hc₂₀_form, abs_neg, abs_of_pos (by linarith)]
      simp only [c₂₀, hm20_zero, ↓reduceIte]
      exact hcos_lt_one _ hm20_ge3
    have hs_int_r : cs₃.WallsIntersect s r := by
      rw [show s = (cs₃.reflectionOfPosRoot ⟨e₂, cs₃.single_mem_posGeometricRoots 2⟩).1 by
            simp [s, e₂],
          show r = (cs₃.reflectionOfPosRoot ⟨e₁, cs₃.single_mem_posGeometricRoots 1⟩).1 by
            simp [r, e₁],
          cs₃.wallsIntersect_iff_abs_geometricForm_lt_one
            ⟨e₂, cs₃.single_mem_posGeometricRoots 2⟩ ⟨e₁, cs₃.single_mem_posGeometricRoots 1⟩
            (fun h ↦ by
              have := congrArg (fun v : cs₃.posGeometricRoots ↦ v.1 2) h; simp [e₂, e₁] at this)]
      rw [hc₂₁_form, hc₂₁_zero, neg_zero, abs_zero]; exact zero_lt_one
    have ht_ne_s : t_base ≠ s := by
      rintro rfl; rcases ht_base with h0 | h1
      · exact not_wallSeparatesFromWall_of_wallsIntersect cs₃ hs_int_q h0
      · exact not_wallSeparatesFromWall_of_wallsIntersect cs₃ hs_int_r h1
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
    have hz_sq : ∃ z₂ : W₃, z' = (s * q) * z₂ ∧ cs₃.length z' = 2 + cs₃.length z₂ := by
      obtain ⟨z₁, hz₁_eq, hlen1⟩ : ∃ z₁ : W₃, z' = s * z₁ ∧ cs₃.length z' = 1 + cs₃.length z₁ := by
        refine ⟨s * z', ?_, ?_⟩
        · simp only [s, ← mul_assoc, cs₃.simple_mul_simple_self, one_mul]
        · have hlt := (cs₃.mem_leftInversions.mp hs_in_z).2
          have hge := cs₃.length_mul_le s (s * z')
          rw [show s * (s * z') = z' by
            simp only [s, ← mul_assoc, cs₃.simple_mul_simple_self, one_mul],
            show cs₃.length s = 1 from cs₃.length_simple 2] at hge
          omega
      have hz₁_ne1 : z₁ ≠ 1 := by
        rintro rfl; rw [mul_one] at hz₁_eq; subst hz₁_eq
        rw [show s = cs₃.simple 2 from rfl, cs₃.leftInversions_simple,
          Set.mem_singleton_iff] at ht_in_z
        exact ht_ne_s ht_in_z
      obtain ⟨i₁, hi₁_in, hlen_i₁⟩ := exists_simple_mul_of_ne_one cs₃ hz₁_ne1
      rcases fin3_eq i₁ with rfl | rfl | rfl
      · refine ⟨q * z₁, ?_, ?_⟩
        · rw [hz₁_eq]; simp only [q, mul_assoc, ← mul_assoc (cs₃.simple 0),
            cs₃.simple_mul_simple_self, one_mul]
        · change cs₃.length (q * z₁) + 1 = cs₃.length z₁ at hlen_i₁; omega
      · exfalso; apply hz1; rw [cs₃.mem_leftInversions]
        refine ⟨cs₃.isReflection_simple 1, ?_⟩
        have hstep : r * z' = s * (r * z₁) := by
          rw [hz₁_eq, ← mul_assoc, ← hsr_comm, mul_assoc]
        have hle := cs₃.length_mul_le s (r * z₁)
        rw [show cs₃.length s = 1 from cs₃.length_simple 2] at hle
        change cs₃.length (r * z₁) + 1 = cs₃.length z₁ at hlen_i₁
        rw [hstep]; omega
      · exfalso
        have hlt := (cs₃.mem_leftInversions.mp hi₁_in).2
        have h1 : s * z₁ = z' := hz₁_eq.symm
        rw [h1] at hlt; omega
    obtain ⟨z₂, hz₂_eq, hlen₂⟩ := hz_sq
    have hlen_sq : cs₃.length (s * q) = 2 := by
      have hle := cs₃.length_mul_le s q
      rw [show cs₃.length s = 1 from cs₃.length_simple 2,
        show cs₃.length q = 1 from cs₃.length_simple 0] at hle
      have hsq_ne1 : s * q ≠ 1 := fun h ↦ by
        have h1 : s = q := (mul_eq_one_iff_eq_inv.mp h).trans hq_inv
        exact absurd (cs₃.simple_injective h1) (by decide)
      have hlen_pos : 0 < cs₃.length (s * q) :=
        Nat.pos_of_ne_zero fun h0 ↦ hsq_ne1 (cs₃.length_eq_zero_iff.mp h0)
      have heven : Even (cs₃.length (s * q)) := by
        rw [show s = cs₃.simple 2 from rfl, cs₃.even_length_simple_mul_iff,
          show q = cs₃.simple 0 from rfl, ← mul_one (cs₃.simple 0),
          cs₃.odd_length_simple_mul_iff, cs₃.length_one]
        exact Even.zero
      obtain ⟨k, hk⟩ := heven; omega
    have hu₂_in : s * q * s ∈ cs₃.leftInversions z' := by
      have hrw : cs₃.RightWeakLE (s * q) z' := by
        rw [cs₃.rightWeakLE_iff, hz₂_eq]
        have hinv : (s * q)⁻¹ * (s * q * z₂) = z₂ := by group
        rw [hinv, hlen_sq, ← hz₂_eq, hlen₂]
      apply cs₃.rightWeakLE_iff_leftInversions_subset.mp hrw
      rw [cs₃.mem_leftInversions]
      refine ⟨by simpa [s, q] using (cs₃.isReflection_simple 0).conj s, ?_⟩
      have hmul : (s * q * s) * (s * q) = s := by
        calc
          (s * q * s) * (s * q) = s * q * (s * s) * q := by group
          _ = s * (q * q) := by rw [cs₃.simple_mul_simple_self 2]; group
          _ = s := by rw [cs₃.simple_mul_simple_self 0, mul_one]
      rw [hmul, show cs₃.length s = 1 from cs₃.length_simple 2, hlen_sq]; omega
    have hu₂_rep : cs₃.geometricRepresentation s (Finsupp.single 0 1) =
        (1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (2 * c₂₀) • e₂ := by
      have h0eq : (Finsupp.single (0 : Fin 3) (1 : ℝ)) =
          (1 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
            (0 : ℝ) • Finsupp.single 2 1 := by simp
      rw [h0eq, show s = cs₃.simple 2 from rfl,
        simple_apply_three_vec cs₃ c₀₁ c₂₀ c₂₁ hc₀₁_form hc₂₀_form hc₂₁_form]
      simp [e₀, e₁, e₂]
    rcases hβ_shapes with hshape1 | hshape2 | hshape3 | hshape4 | ⟨hshape5_0, _⟩
    · have hβ0 : β.1 0 = 2 * c₀₁ := by rw [hshape1]; simp [c₀₁]
      have hβ1 : β.1 1 = 1 := by rw [hshape1]; simp
      by_cases hm20_ge4 : 4 ≤ M₃ 2 0
      · have hc₂₀_ge4 : Real.sqrt 2 / 2 ≤ c₂₀ := by
          simp only [c₂₀, hm20_zero, ↓reduceIte, ← Real.cos_pi_div_four]
          exact hcos_ge_angle 4 (M₃ 2 0) (by omega) hm20_ge4
        by_cases hm01_ge4 : 4 ≤ M₃ 0 1
        · have hc₀₁_ge4 : Real.sqrt 2 / 2 ≤ c₀₁ := by
            rw [← Real.cos_pi_div_four]; exact hcos_ge_angle 4 (M₃ 0 1) (by omega) hm01_ge4
          refine separate_of_root_le_neg_one s 0 0 1 le_rfl le_rfl zero_le_one
            ⟨1, 2, by simp [s], by simp⟩ hs_in_z ?_
          rw [hβ0, hβ1, hc₂₁_zero]
          have hprod : 1 / 2 ≤ c₂₀ * c₀₁ :=
            half_le_mul_of_sqrt2_div_two_le hc₂₀_ge4 hc₀₁_ge4
          linarith
        · have hm01_eq3 : M₃ 0 1 = 3 := by omega
          have hm20_ge6 : 6 ≤ M₃ 2 0 := by
            by_contra hlt6
            have hfin := rankThree_finite_of_two_three_small cs₃ (a := M₃ 2 0) (b := M₃ 0 1)
              hm20_ge3 hm01 (Or.inr ⟨hm01_eq3, by
                have : M₃ 2 0 = 4 ∨ M₃ 2 0 = 5 := by omega
                rcases this with h | h <;> simp [h]⟩) rfl rfl hm21_eq2
            exact not_finite W₃
          have hc₂₀_ge6 : Real.sqrt 3 / 2 ≤ c₂₀ := by
            simp only [c₂₀, hm20_zero, ↓reduceIte, ← Real.cos_pi_div_six]
            exact hcos_ge_angle 6 (M₃ 2 0) (by omega) hm20_ge6
          have hc₀₁_half : c₀₁ = 1 / 2 := by simp [c₀₁, hm01_eq3, Real.cos_pi_div_three]
          refine separate_of_root_le_neg_one (s * q * s) 1 0 (2 * c₂₀)
            zero_le_one le_rfl (by linarith) ⟨s, 0, by simp [s, q], hu₂_rep⟩ hu₂_in ?_
          rw [hβ0, hβ1, hc₂₁_zero, hc₀₁_half]
          have hsq : 3 / 4 ≤ c₂₀ ^ 2 := three_quarters_le_sq_of_sqrt3_div_two_le hc₂₀_ge6
          linarith
      · have hm20_eq3 : M₃ 2 0 = 3 := by omega
        have hm01_ge6 : 6 ≤ M₃ 0 1 := by
          rcases hm21_2_3 hm21_eq2 hm20_eq3 with h0 | h6
          · omega
          · exact h6
        exact key_lemma_rankThree_two_three cs₃ hm21_eq2 hm20_eq3 hm01_ge6 hz0 hz1
          ht_base ht_in_z ht_ne_s hs_in_z hz₂_eq hlen₂ hlen_sq hu₂_in hw₀' hshape1
    · have hβ0 : β.1 0 = 1 := by rw [hshape2]; simp
      have hβ1 : β.1 1 = 2 * c₀₁ := by rw [hshape2]; simp [c₀₁]
      refine separate_of_root_le_neg_one (s * q * s) 1 0 (2 * c₂₀)
        zero_le_one le_rfl (by linarith) ⟨s, 0, by simp [s, q], hu₂_rep⟩ hu₂_in ?_
      rw [hβ0, hβ1, hc₂₁_zero]
      have hsq1 := hsum_ge1 hm21_eq2
      nlinarith only [hsq1]
    · have hβ0 : β.1 0 = 4 * c₀₁ ^ 2 - 1 := by rw [hshape3]; simp [c₀₁]
      have hβ1 : β.1 1 = 2 * c₀₁ := by rw [hshape3]; simp [c₀₁]
      by_cases hm20_ge4 : 4 ≤ M₃ 2 0
      · have hc₂₀_ge4 : Real.sqrt 2 / 2 ≤ c₂₀ := by
          simp only [c₂₀, hm20_zero, ↓reduceIte, ← Real.cos_pi_div_four]
          exact hcos_ge_angle 4 (M₃ 2 0) (by omega) hm20_ge4
        have h2c20_sq : 1 ≤ 2 * c₂₀ ^ 2 := by
          have h1 := half_le_sq_of_sqrt2_div_two_le hc₂₀_ge4; linarith only [h1]
        have hm01_ge4 : 4 ≤ M₃ 0 1 := by
          by_contra hlt4
          have hm01_eq3 : M₃ 0 1 = 3 := by omega
          have hc₀₁_half : c₀₁ = 1 / 2 := by simp [c₀₁, hm01_eq3, Real.cos_pi_div_three]
          have hzero : β.1 0 = 0 := by rw [hβ0, hc₀₁_half]; norm_num
          linarith [hβ01_ge1.1]
        have hc₀₁_ge4 : Real.sqrt 2 / 2 ≤ c₀₁ := by
          rw [← Real.cos_pi_div_four]; exact hcos_ge_angle 4 (M₃ 0 1) (by omega) hm01_ge4
        have h2c01_sq : 1 ≤ 2 * c₀₁ ^ 2 := by
          have h1 := half_le_sq_of_sqrt2_div_two_le hc₀₁_ge4; linarith only [h1]
        refine separate_of_root_le_neg_one (s * q * s) 1 0 (2 * c₂₀)
          zero_le_one le_rfl (by linarith) ⟨s, 0, by simp [s, q], hu₂_rep⟩ hu₂_in ?_
        rw [hβ0, hβ1, hc₂₁_zero]
        have hid :
            1 * (4 * c₀₁ ^ 2 - 1) + 0 * (2 * c₀₁) -
              c₀₁ * (1 * (2 * c₀₁) + 0 * (4 * c₀₁ ^ 2 - 1)) -
              c₂₀ * (2 * c₂₀ * (4 * c₀₁ ^ 2 - 1)) -
              0 * (2 * c₂₀ * (2 * c₀₁)) =
            -1 - (2 * c₂₀ ^ 2 - 1) * (4 * c₀₁ ^ 2 - 1) - (2 * c₀₁ ^ 2 - 1) := by ring
        rw [hid]
        have hprod_nn : 0 ≤ (2 * c₂₀ ^ 2 - 1) * (4 * c₀₁ ^ 2 - 1) :=
          mul_nonneg (by linarith) (by linarith)
        linarith only [hprod_nn, h2c01_sq]
      · have hm20_eq3 : M₃ 2 0 = 3 := by omega
        have hc₂₀_half : c₂₀ = 1 / 2 := by simp [c₂₀, hm20_eq3, Real.cos_pi_div_three]
        have hm01_ge6 : 6 ≤ M₃ 0 1 := by
          rcases hm21_2_3 hm21_eq2 hm20_eq3 with h0 | h6
          · omega
          · exact h6
        have hc₀₁_ge6 : Real.sqrt 3 / 2 ≤ c₀₁ := by
          rw [← Real.cos_pi_div_six]; exact hcos_ge_angle 6 (M₃ 0 1) (by omega) hm01_ge6
        have hc₀₁_sq : 3 / 4 ≤ c₀₁ ^ 2 := three_quarters_le_sq_of_sqrt3_div_two_le hc₀₁_ge6
        refine separate_of_root_le_neg_one s 0 0 1 le_rfl le_rfl zero_le_one
          ⟨1, 2, by simp [s], by simp⟩ hs_in_z ?_
        rw [hβ0, hβ1, hc₂₀_half, hc₂₁_zero]; linarith
    · have hβ0 : β.1 0 = 2 * c₀₁ := by rw [hshape4]; simp [c₀₁]
      have hβ1 : β.1 1 = 4 * c₀₁ ^ 2 - 1 := by rw [hshape4]; simp [c₀₁]
      by_cases hm20_ge4 : 4 ≤ M₃ 2 0
      · have hc₂₀_ge4 : Real.sqrt 2 / 2 ≤ c₂₀ := by
          simp only [c₂₀, hm20_zero, ↓reduceIte, ← Real.cos_pi_div_four]
          exact hcos_ge_angle 4 (M₃ 2 0) (by omega) hm20_ge4
        have hm01_ge4 : 4 ≤ M₃ 0 1 := by
          by_contra hlt4
          have hm01_eq3 : M₃ 0 1 = 3 := by omega
          have hc₀₁_half : c₀₁ = 1 / 2 := by simp [c₀₁, hm01_eq3, Real.cos_pi_div_three]
          have hzero : β.1 1 = 0 := by rw [hβ1, hc₀₁_half]; norm_num
          linarith [hβ01_ge1.2]
        have hc₀₁_ge4 : Real.sqrt 2 / 2 ≤ c₀₁ := by
          rw [← Real.cos_pi_div_four]; exact hcos_ge_angle 4 (M₃ 0 1) (by omega) hm01_ge4
        refine separate_of_root_le_neg_one s 0 0 1 le_rfl le_rfl zero_le_one
          ⟨1, 2, by simp [s], by simp⟩ hs_in_z ?_
        rw [hβ0, hβ1, hc₂₁_zero]
        have hprod : 1 / 2 ≤ c₂₀ * c₀₁ :=
          half_le_mul_of_sqrt2_div_two_le hc₂₀_ge4 hc₀₁_ge4
        linarith
      · have hm20_eq3 : M₃ 2 0 = 3 := by omega
        have hc₂₀_half : c₂₀ = 1 / 2 := by simp [c₂₀, hm20_eq3, Real.cos_pi_div_three]
        have hm01_ge6 : 6 ≤ M₃ 0 1 := by
          rcases hm21_2_3 hm21_eq2 hm20_eq3 with h0 | h6
          · omega
          · exact h6
        have hc₀₁_ge6 : Real.sqrt 3 / 2 ≤ c₀₁ := by
          rw [← Real.cos_pi_div_six]; exact hcos_ge_angle 6 (M₃ 0 1) (by omega) hm01_ge6
        have hc₀₁_sq : 3 / 4 ≤ c₀₁ ^ 2 := three_quarters_le_sq_of_sqrt3_div_two_le hc₀₁_ge6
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
        have hrep_u₃ : cs₃.geometricRepresentation (s * q) (Finsupp.single 1 1) =
            (2 * c₀₁) • e₀ + (1 : ℝ) • e₁ + (2 * c₀₁) • e₂ := by
          rw [map_mul, mul_apply_eq_comp,
            show (Finsupp.single (1 : Fin 3) (1 : ℝ)) =
              (0 : ℝ) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 +
                (0 : ℝ) • Finsupp.single 2 1 by simp,
            show q = cs₃.simple 0 from rfl,
            simple_apply_three_vec cs₃ c₀₁ c₂₀ c₂₁ hc₀₁_form hc₂₀_form hc₂₁_form]
          simp only [↓reduceIte, mul_one, mul_zero, add_zero]
          rw [show s = cs₃.simple 2 from rfl,
            simple_apply_three_vec cs₃ c₀₁ c₂₀ c₂₁ hc₀₁_form hc₂₀_form hc₂₁_form]
          simp [e₀, e₁, e₂, hc₂₀_half, hc₂₁_zero]
        have hz₂_ne1 : z₂ ≠ 1 := by
          rintro rfl; rw [mul_one] at hz₂_eq
          have hsub : ({s, s * q * s} : Set W₃) ⊆ cs₃.leftInversions (s * q) := by
            rintro w (rfl | rfl)
            · rw [← hz₂_eq]; exact hs_in_z
            · rw [hz₂_eq] at hu₂_in; exact hu₂_in
          have hne_s_u2 : s ≠ s * q * s := fun h ↦ by
            have h1 := congrArg (s * ·) h
            simp only [← mul_assoc, s, cs₃.simple_mul_simple_self, one_mul] at h1
            have h2 := congrArg (· * s) h1
            simp only [mul_assoc, s, cs₃.simple_mul_simple_self, mul_one, one_mul] at h2
            exact absurd (cs₃.simple_injective h2) (by decide)
          have heq_set := Set.eq_of_subset_of_ncard_le hsub (by
            rw [cs₃.ncard_leftInversions, hlen_sq, Set.ncard_pair hne_s_u2])
            (cs₃.finite_leftInversions (s * q))
          rw [hz₂_eq, ← heq_set] at ht_in_z
          rcases ht_in_z with rfl | rfl
          · exact ht_ne_s rfl
          · rcases ht_base with h0 | h1
            · apply not_wallSeparatesFromWall_of_wallsIntersect cs₃ (u := s * q * s) (r := q) _ h0
              set α₂ := (1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (2 * c₂₀) • e₂
              have hα_root : α₂ ∈ cs₃.geometricRoots := by
                rw [← hu₂_rep]; exact cs₃.mem_geometricRoots.mpr ⟨s, 0, rfl⟩
              have hα_pos : α₂ ∈ cs₃.posGeometricRoots :=
                posRoot_of_three_vec cs₃ zero_le_one le_rfl (by linarith) hα_root
              have hα_refl : (cs₃.reflectionOfPosRoot ⟨α₂, hα_pos⟩).1 = s * q * s := by
                rw [cs₃.reflectionOfPosRoot_coe_of_eq hu₂_rep]; simp [s, q]
              have he₀_lin : e₀ = (1 : ℝ) • Finsupp.single 0 1 + (0 : ℝ) • Finsupp.single 1 1 +
                  (0 : ℝ) • Finsupp.single 2 1 := by simp [e₀]
              rw [← hα_refl, show q = cs₃.simple 0 from rfl, ← cs₃.reflectionOfPosRoot_single 0,
                cs₃.wallsIntersect_iff_abs_geometricForm_lt_one ⟨α₂, hα_pos⟩
                  ⟨e₀, cs₃.single_mem_posGeometricRoots 0⟩ (fun heq ↦ by
                    have h1' := congrArg (fun v : cs₃.posGeometricRoots ↦ v.1 2) heq
                    simp [α₂, e₀, e₂, hc₂₀_half] at h1')]
              dsimp only
              rw [he₀_lin,
                geometricForm_three_vec c₀₁ c₂₀ c₂₁ hc₀₁_form hc₂₀_form hc₂₁_form, hc₂₀_half]
              norm_num
            · apply not_wallSeparatesFromWall_of_wallsIntersect cs₃ (u := s * q * s) (r := r) _ h1
              set α₂ := (1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (2 * c₂₀) • e₂
              have hα_root : α₂ ∈ cs₃.geometricRoots := by
                rw [← hu₂_rep]; exact cs₃.mem_geometricRoots.mpr ⟨s, 0, rfl⟩
              have hα_pos : α₂ ∈ cs₃.posGeometricRoots :=
                posRoot_of_three_vec cs₃ zero_le_one le_rfl (by linarith) hα_root
              have hα_refl : (cs₃.reflectionOfPosRoot ⟨α₂, hα_pos⟩).1 = s * q * s := by
                rw [cs₃.reflectionOfPosRoot_coe_of_eq hu₂_rep]; simp [s, q]
              have he₁_lin : e₁ = (0 : ℝ) • Finsupp.single 0 1 + (1 : ℝ) • Finsupp.single 1 1 +
                  (0 : ℝ) • Finsupp.single 2 1 := by simp [e₁]
              rw [← hα_refl, show r = cs₃.simple 1 from rfl, ← cs₃.reflectionOfPosRoot_single 1,
                cs₃.wallsIntersect_iff_abs_geometricForm_lt_one ⟨α₂, hα_pos⟩
                  ⟨e₁, cs₃.single_mem_posGeometricRoots 1⟩ (fun heq ↦ by
                    have h1' := congrArg (fun v : cs₃.posGeometricRoots ↦ v.1 0) heq
                    simp [α₂, e₁, e₀, e₂] at h1')]
              dsimp only
              rw [he₁_lin,
                geometricForm_three_vec c₀₁ c₂₀ c₂₁ hc₀₁_form hc₂₀_form hc₂₁_form, hc₂₁_zero]
              simpa [abs_neg, abs_of_pos (by linarith : 0 < c₀₁)] using hc₀₁_lt
        obtain ⟨i₂, hi₂_in, hlen_i₂⟩ := exists_simple_mul_of_ne_one cs₃ hz₂_ne1
        have hu₃_in : (s * q) * r * (s * q)⁻¹ ∈ cs₃.leftInversions z' := by
          rcases fin3_eq i₂ with rfl | rfl | rfl
          · exfalso
            have hle := cs₃.length_mul_le s (q * z₂)
            rw [cs₃.length_simple] at hle
            change cs₃.length (q * z₂) + 1 = cs₃.length z₂ at hlen_i₂
            rw [hz₂_eq, mul_assoc] at hlen₂; omega
          · have hlen_sqr : cs₃.length (s * q * r) = 3 := by
              have hle := cs₃.length_mul_le (s * q) r
              rw [hlen_sq, show cs₃.length r = 1 from cs₃.length_simple 1] at hle
              have hodd : Odd (cs₃.length (s * q * r)) := by
                simp only [mul_assoc]
                rw [show s = cs₃.simple 2 from rfl, cs₃.odd_length_simple_mul_iff,
                  show q = cs₃.simple 0 from rfl, cs₃.even_length_simple_mul_iff,
                  cs₃.length_simple]
                exact odd_one
              have hle2 := cs₃.length_mul_le (s * q) r
              rw [hlen_sq, show cs₃.length r = 1 from cs₃.length_simple 1] at hle2
              have hne1_sqr : cs₃.length (s * q * r) ≠ 1 := fun h1 ↦ by
                obtain ⟨i, hi⟩ := cs₃.length_eq_one_iff.mp h1
                have hsq_eq : s * q = cs₃.simple i * r := by
                  calc
                    s * q = (s * q * r) * r := by
                      rw [mul_assoc, cs₃.simple_mul_simple_self 1, mul_one]
                    _ = cs₃.simple i * r := by rw [hi]
                rcases fin3_eq i with rfl | rfl | rfl
                · have h1' : q * s * q = r := by
                    calc
                      q * s * q = q * (s * q) := by group
                      _ = q * (q * r) := by rw [hsq_eq]
                      _ = r := by rw [← mul_assoc, cs₃.simple_mul_simple_self 0, one_mul]
                  rw [← hsqs] at h1'
                  have h2' : r = q := by
                    have h3 : r * s = q * s := by
                      calc
                        r * s = s * r := hsr_comm.symm
                        _ = s * (s * q * s) := by rw [← h1']
                        _ = (s * s) * (q * s) := by group
                        _ = q * s := by rw [cs₃.simple_mul_simple_self 2, one_mul]
                    exact mul_right_cancel h3
                  exact absurd (cs₃.simple_injective h2') (by decide)
                · rw [cs₃.simple_mul_simple_self 1] at hsq_eq
                  rw [hsq_eq, cs₃.length_one] at hlen_sq; omega
                · have hqr : q = r := mul_left_cancel (a := s) hsq_eq
                  exact absurd (cs₃.simple_injective hqr) (by decide)
              obtain ⟨k, hk⟩ := hodd
              dsimp only [s, q, r] at hk hle2 hne1_sqr ⊢
              omega
            have hrw : cs₃.RightWeakLE (s * q * r) z' := by
              rw [cs₃.rightWeakLE_iff]
              have hinv : (s * q * r)⁻¹ * z' = r * z₂ := by
                calc
                  (s * q * r)⁻¹ * z' = r⁻¹ * q⁻¹ * s⁻¹ * (s * q * z₂) := by
                    rw [hz₂_eq]; group
                  _ = r * q * s * (s * q * z₂) := by rw [hr_inv, hq_inv, hs_inv]
                  _ = r * q * (s * s) * q * z₂ := by group
                  _ = r * (q * q) * z₂ := by rw [cs₃.simple_mul_simple_self 2]; group
                  _ = r * z₂ := by rw [cs₃.simple_mul_simple_self 0, mul_one]
              change cs₃.length (r * z₂) + 1 = cs₃.length z₂ at hlen_i₂
              rw [hinv, hlen_sqr]; omega
            apply cs₃.rightWeakLE_iff_leftInversions_subset.mp hrw
            rw [cs₃.mem_leftInversions]
            refine ⟨by simpa [r] using (cs₃.isReflection_simple 1).conj (s * q), ?_⟩
            have hmul : ((s * q) * r * (s * q)⁻¹) * (s * q * r) = s * q := by
              calc
                ((s * q) * r * (s * q)⁻¹) * (s * q * r) =
                    (s * q) * (r * r) := by group
                _ = s * q := by rw [cs₃.simple_mul_simple_self 1, mul_one]
            rw [hmul, hlen_sq, hlen_sqr]; omega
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
        have h_ineq :
            (2 * c₀₁) * β.1 0 + 1 * β.1 1 -
              c₀₁ * ((2 * c₀₁) * β.1 1 + 1 * β.1 0) - c₂₀ * ((2 * c₀₁) * β.1 0) -
              c₂₁ * ((2 * c₀₁) * β.1 1) ≤ -1 := by
          rw [hβ0, hβ1, hc₂₀_half, hc₂₁_zero]
          have hid :
              (2 * c₀₁) * (2 * c₀₁) + 1 * (4 * c₀₁ ^ 2 - 1) -
                c₀₁ * ((2 * c₀₁) * (4 * c₀₁ ^ 2 - 1) + 1 * (2 * c₀₁)) -
                1 / 2 * ((2 * c₀₁) * (2 * c₀₁)) -
                0 * ((2 * c₀₁) * (4 * c₀₁ ^ 2 - 1)) =
              -1 - 2 * c₀₁ ^ 2 * (4 * c₀₁ ^ 2 - 3) := by ring
          rw [hid]
          have h1 : 0 ≤ 2 * c₀₁ ^ 2 * (4 * c₀₁ ^ 2 - 3) :=
            mul_nonneg (by positivity) (by linarith)
          linarith
        have hc₀₁_nn : 0 ≤ 2 * c₀₁ :=
          mul_nonneg zero_le_two (le_trans (by norm_num) hc₀₁_ge)
        exact separate_of_root_le_neg_one ((s * q) * r * (s * q)⁻¹)
          (2 * c₀₁) 1 (2 * c₀₁) hc₀₁_nn zero_le_one hc₀₁_nn
          ⟨s * q, 1, rfl, hrep_u₃⟩ hu₃_in h_ineq
    · have h1 : (1 : ℝ) ≤ c₂₀ * β.1 0 :=
        le_trans (by norm_num)
          (mul_le_mul hc₂₀_ge hshape5_0 (by norm_num) (le_trans (by norm_num) hc₂₀_ge))
      have h2 : c₂₁ * β.1 1 = 0 := by rw [hc₂₁_zero, zero_mul]
      have h_ineq :
          0 * β.1 0 + 0 * β.1 1 -
            c₀₁ * (0 * β.1 1 + 0 * β.1 0) - c₂₀ * (1 * β.1 0) -
            c₂₁ * (1 * β.1 1) ≤ -1 := by
        calc
          0 * β.1 0 + 0 * β.1 1 - c₀₁ * (0 * β.1 1 + 0 * β.1 0) -
              c₂₀ * (1 * β.1 0) - c₂₁ * (1 * β.1 1)
            = -(c₂₀ * β.1 0) := by
                simp only [zero_mul, mul_zero, add_zero, sub_zero, zero_sub, one_mul, h2]
          _ ≤ -1 := neg_le_neg h1
      exact separate_of_root_le_neg_one s 0 0 1 le_rfl le_rfl zero_le_one
        ⟨1, 2, by simp [s], by simp⟩ hs_in_z h_ineq

/-- Oriented rank-3 case of Lemma 3.2: `q = cs₃.simple 0`, `r = cs₃.simple 1`,
`s = cs₃.simple 2` with `3 ≤ M₃ 0 1`, `M₃ 2 0 ≠ 2`, `q, r ∉ cs₃.leftInversions z'`. -/
lemma key_lemma_rankThree_oriented {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    (hinf : Infinite W₃) (hm01 : 3 ≤ M₃ 0 1) (hm20_ne2 : M₃ 2 0 ≠ 2)
    {z' : W₃} (hz0 : cs₃.simple 0 ∉ cs₃.leftInversions z')
    (hz1 : cs₃.simple 1 ∉ cs₃.leftInversions z')
    (hsep_base : ∃ t : W₃,
      cs₃.WallSeparatesFromWall t z' (cs₃.simple 0) ∨
      cs₃.WallSeparatesFromWall t z' (cs₃.simple 1))
    {w₀' : W₃} (hw₀' : cs₃.IsReflection w₀')
    (hne0 : w₀' ≠ cs₃.simple 0) (hne1 : w₀' ≠ cs₃.simple 1)
    (hconj : ∃ x ∈ Subgroup.closure ({cs₃.simple 0, cs₃.simple 1} : Set W₃),
      w₀' = x * cs₃.simple 0 * x⁻¹ ∨ w₀' = x * cs₃.simple 1 * x⁻¹) :
    ∃ u' : W₃, cs₃.WallSeparatesFromWall u' z' w₀' := by
  by_cases hm21_eq2 : M₃ 2 1 = 2
  · exact key_lemma_rankThree_oriented_m21_eq2 cs₃ hinf hm01 hm20_ne2 hm21_eq2 hz0 hz1 hsep_base
      hw₀' hne0 hne1 hconj
  · set q := cs₃.simple 0
    set r := cs₃.simple 1
    set s := cs₃.simple 2
    set e₀ : Fin 3 →₀ ℝ := Finsupp.single 0 1
    set e₁ : Fin 3 →₀ ℝ := Finsupp.single 1 1
    set e₂ : Fin 3 →₀ ℝ := Finsupp.single 2 1
    set c₀₁ := Real.cos (Real.pi / (M₃ 0 1 : ℝ))
    set c₂₀ := if M₃ 2 0 = 0 then (1 : ℝ) else Real.cos (Real.pi / (M₃ 2 0 : ℝ))
    set c₂₁ := Real.cos (Real.pi / (M₃ 2 1 : ℝ))
    have hc₀₁_form : M₃.geometricForm e₀ e₁ = -c₀₁ := by
      simp [e₀, e₁, CoxeterMatrix.geometricForm_single_single, c₀₁]
    have hc₂₀_form : M₃.geometricForm e₂ e₀ = -c₂₀ := by
      by_cases h0 : M₃ 2 0 = 0 <;>
        simp [e₂, e₀, CoxeterMatrix.geometricForm_single_single, c₂₀, h0]
    have hc₂₁_form : M₃.geometricForm e₂ e₁ = -c₂₁ := by
      simp [e₂, e₁, CoxeterMatrix.geometricForm_single_single, c₂₁]
    have hcos_ge_angle : ∀ (k m : ℕ), 3 ≤ k → k ≤ m →
        Real.cos (Real.pi / (k : ℝ)) ≤ Real.cos (Real.pi / (m : ℝ)) := by
      intro k m hk hkm
      have hpi : Real.pi / (k : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ (by positivity)]
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [Real.pi_pos]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hpi ?_
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hkm)
    have hcos_ge_half : ∀ m : ℕ, 3 ≤ m → 1 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) := by
      intro m hm; rw [← Real.cos_pi_div_three]; exact hcos_ge_angle 3 m le_rfl hm
    have hc₀₁_ge : 1 / 2 ≤ c₀₁ := hcos_ge_half (M₃ 0 1) hm01
    obtain ⟨hm20_cases, _, _⟩ := rankThree_infinite_params cs₃ hinf hm01 hm20_ne2
    have hc₂₀_ge : 1 / 2 ≤ c₂₀ := by
      rcases hm20_cases with h0 | h3
      · simp [c₂₀, h0]; norm_num
      · simp only [c₂₀, show M₃ 2 0 ≠ 0 by omega, ↓reduceIte]; exact hcos_ge_half (M₃ 2 0) h3
    obtain ⟨t_base, ht_base⟩ := hsep_base
    have ht_in_z : t_base ∈ cs₃.leftInversions z' := by
      rcases ht_base with h0 | h1
      · exact mem_leftInversions_of_wallSeparatesFromWall_simple cs₃ 0 h0
      · exact mem_leftInversions_of_wallSeparatesFromWall_simple cs₃ 1 h1
    have hz'_ne1 : z' ≠ 1 := fun h ↦ by simp [h] at ht_in_z
    have hs_in_z : s ∈ cs₃.leftInversions z' := by
      obtain ⟨i, hi_in, _⟩ := exists_simple_mul_of_ne_one cs₃ hz'_ne1
      rcases fin3_eq i with rfl | rfl | rfl
      · exact absurd hi_in hz0
      · exact absurd hi_in hz1
      · exact hi_in
    let β : cs₃.posGeometricRoots := cs₃.reflectionOfPosRoot.symm ⟨w₀', hw₀'⟩
    have hβ_refl : (cs₃.reflectionOfPosRoot β).1 = w₀' := by simp [β]
    obtain ⟨x, hx, hconj_x⟩ := hconj
    obtain ⟨hβ2_eq, hβ_shapes⟩ := posRoot_closure_two_cases cs₃ hm01 hx (hβ_refl ▸ hconj_x)
      (hβ_refl ▸ hne0) (hβ_refl ▸ hne1)
    have hβ_vec : β.1 = β.1 0 • e₀ + β.1 1 • e₁ + (0 : ℝ) • e₂ := by
      ext i; fin_cases i <;> simp [e₀, e₁, e₂, hβ2_eq]
    have hβ01_ge1 : 1 ≤ β.1 0 ∧ 1 ≤ β.1 1 := by
      rcases hβ_shapes with h | h | h | h | ⟨h0, h1⟩
      · rw [h]; simp; linarith
      · rw [h]; simp; linarith
      · have hm01_ge4 : 4 ≤ M₃ 0 1 := by
          by_contra hlt4
          have hm01_eq3 : M₃ 0 1 = 3 := by omega
          have hc₀₁_half : c₀₁ = 1 / 2 := by simp [c₀₁, hm01_eq3, Real.cos_pi_div_three]
          have hβ_eq1 : β = ⟨Finsupp.single 1 1, cs₃.single_mem_posGeometricRoots 1⟩ :=
            Subtype.ext (by
              ext i; fin_cases i <;>
                simp [h, show Real.cos (Real.pi / ↑(M₃.M 0 1)) = 1 / 2 from hc₀₁_half];
                norm_num)
          apply hne1
          rw [← hβ_refl, hβ_eq1, cs₃.reflectionOfPosRoot_single 1]
        have hc₀₁_ge4 : Real.sqrt 2 / 2 ≤ c₀₁ := by
          rw [← Real.cos_pi_div_four]; exact hcos_ge_angle 4 (M₃ 0 1) (by omega) hm01_ge4
        have hc₀₁_sq4 : 1 / 2 ≤ c₀₁ ^ 2 := half_le_sq_of_sqrt2_div_two_le hc₀₁_ge4
        rw [h]; simp; constructor <;> linarith
      · have hm01_ge4 : 4 ≤ M₃ 0 1 := by
          by_contra hlt4
          have hm01_eq3 : M₃ 0 1 = 3 := by omega
          have hc₀₁_half : c₀₁ = 1 / 2 := by simp [c₀₁, hm01_eq3, Real.cos_pi_div_three]
          have hβ_eq0 : β = ⟨Finsupp.single 0 1, cs₃.single_mem_posGeometricRoots 0⟩ :=
            Subtype.ext (by
              ext i; fin_cases i <;>
                simp [h, show Real.cos (Real.pi / ↑(M₃.M 0 1)) = 1 / 2 from hc₀₁_half];
                norm_num)
          apply hne0
          rw [← hβ_refl, hβ_eq0, cs₃.reflectionOfPosRoot_single 0]
        have hc₀₁_ge4 : Real.sqrt 2 / 2 ≤ c₀₁ := by
          rw [← Real.cos_pi_div_four]; exact hcos_ge_angle 4 (M₃ 0 1) (by omega) hm01_ge4
        have hc₀₁_sq4 : 1 / 2 ≤ c₀₁ ^ 2 := half_le_sq_of_sqrt2_div_two_le hc₀₁_ge4
        rw [h]; simp; constructor <;> linarith
      · exact ⟨by linarith, by linarith⟩
    have hm21_ne1 : M₃ 2 1 ≠ 1 := M₃.off_diagonal 2 1 (by decide)
    have hc₂₁_ge : 1 / 2 ≤ c₂₁ := by
      rcases (show M₃ 2 1 = 0 ∨ 3 ≤ M₃ 2 1 by omega) with h0 | h3
      · simp [c₂₁, h0]; norm_num
      · exact hcos_ge_half (M₃ 2 1) h3
    have h1 : (1 / 2 : ℝ) * 1 ≤ c₂₀ * β.1 0 :=
      mul_le_mul hc₂₀_ge hβ01_ge1.1 zero_le_one (le_trans (by norm_num) hc₂₀_ge)
    have h2 : (1 / 2 : ℝ) * 1 ≤ c₂₁ * β.1 1 :=
      mul_le_mul hc₂₁_ge hβ01_ge1.2 zero_le_one (le_trans (by norm_num) hc₂₁_ge)
    have h_ineq :
        0 * β.1 0 + 0 * β.1 1 -
          c₀₁ * (0 * β.1 1 + 0 * β.1 0) - c₂₀ * (1 * β.1 0) -
          c₂₁ * (1 * β.1 1) ≤ -1 := by
      have h0 : 0 * β.1 0 + 0 * β.1 1 - c₀₁ * (0 * β.1 1 + 0 * β.1 0) -
          c₂₀ * (1 * β.1 0) - c₂₁ * (1 * β.1 1) =
          -(c₂₀ * β.1 0 + c₂₁ * β.1 1) := by ring
      rw [h0]
      linarith only [h1, h2]
    exact separate_of_root_le_neg_one_aux cs₃ (z' := z') (w₀' := w₀')
      hβ_refl hβ_vec hc₀₁_form hc₂₀_form hc₂₁_form s 0 0 1 le_rfl le_rfl zero_le_one
      ⟨1, 2, by simp [s], by simp⟩ hs_in_z h_ineq

end RankThreeSeparation

end Papers.arxiv_2206_07804
