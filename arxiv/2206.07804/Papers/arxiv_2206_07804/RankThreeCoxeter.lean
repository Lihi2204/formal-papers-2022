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

import PaperLib.GroupTheory.Coxeter.SmallRootFiniteness

/-!
# Rank-3 Coxeter Group Finiteness Classification for `(2, 3, 3/4/5)`

This module establishes the finiteness of rank-3 Coxeter groups of spherical types
`A₃ = (2, 3, 3)`, `B₃ = (2, 3, 4)`, and `H₃ = (2, 3, 5)` via positive-definiteness of the Tits
bilinear form and finiteness of depth-0 small roots (`CoxeterSystem.finite_smallRoots`), together
with the resulting parameter constraints for infinite rank-3 Coxeter groups used in Lemma 3.2 of
Damian Osajda and Piotr Przytycki, *"Coxeter groups are biautomatic"*
(`arXiv:2206.07804`).
-/

@[expose] public section

namespace Papers.arxiv_2206_07804

section RankThreeCoxeter

/-- A rank-3 Coxeter group with Coxeter entries `(M₃ 2 1, M₃ 2 0, M₃ 0 1) = (2, 3, 3/4/5)` or
`(2, 3/4/5, 3)` has positive-definite Tits form and is finite. -/
lemma rankThree_finite_of_two_three_small {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hcase : (a = 3 ∧ b ∈ ({3, 4, 5} : Set ℕ)) ∨ (b = 3 ∧ a ∈ ({3, 4, 5} : Set ℕ)))
    (ha_eq : M₃ 2 0 = a) (hb_eq : M₃ 0 1 = b) (hc_eq : M₃ 2 1 = 2) :
    Finite W₃ := by
  set c₂₀ := Real.cos (Real.pi / (a : ℝ))
  set c₀₁ := Real.cos (Real.pi / (b : ℝ))
  have hc₂₀_pos : 0 < c₂₀ := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < Real.pi / (a : ℝ) := div_pos Real.pi_pos (by positivity)
      linarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      nlinarith [Real.pi_pos]
  have hc₀₁_pos : 0 < c₀₁ := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < Real.pi / (b : ℝ) := div_pos Real.pi_pos (by positivity)
      linarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      nlinarith [Real.pi_pos]
  have hsum_lt : c₂₀ ^ 2 + c₀₁ ^ 2 < 1 := by
    have hcos3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have hcos4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hcos5 : Real.cos (Real.pi / 5) < Real.sqrt 3 / 2 := by
      have hlt : Real.pi / 6 < Real.pi / 5 := by nlinarith [Real.pi_pos]
      have hcos_lt : Real.cos (Real.pi / 5) < Real.cos (Real.pi / 6) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]) hlt
      rwa [Real.cos_pi_div_six] at hcos_lt
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rcases hcase with ⟨rfl, hb_mem⟩ | ⟨rfl, ha_mem⟩
    · simp only [c₂₀, Nat.cast_ofNat, hcos3]
      rcases hb_mem with rfl | rfl | rfl
      · simp only [c₀₁, Nat.cast_ofNat, hcos3]; norm_num
      · simp only [c₀₁, Nat.cast_ofNat, hcos4, hsq2]; norm_num
      · simp only [c₀₁, Nat.cast_ofNat]
        have hc5_pos : 0 < Real.cos (Real.pi / 5) := by simpa [c₀₁] using hc₀₁_pos
        have hsq : Real.cos (Real.pi / 5) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
          nlinarith
        linarith
    · simp only [c₀₁, Nat.cast_ofNat, hcos3]
      rcases ha_mem with rfl | rfl | rfl
      · simp only [c₂₀, Nat.cast_ofNat, hcos3]; norm_num
      · simp only [c₂₀, Nat.cast_ofNat, hcos4, hsq2]; norm_num
      · simp only [c₂₀, Nat.cast_ofNat]
        have hc5_pos : 0 < Real.cos (Real.pi / 5) := by simpa [c₂₀] using hc₂₀_pos
        have hsq : Real.cos (Real.pi / 5) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
          nlinarith
        linarith
  set δ := 1 - (c₂₀ ^ 2 + c₀₁ ^ 2)
  have hδ : 0 < δ := by linarith
  have hform_vec : ∀ v : Fin 3 →₀ ℝ,
      M₃.geometricForm v v =
        (v 0 - c₂₀ * v 2 - c₀₁ * v 1) ^ 2 +
        δ * (v 1 ^ 2 + v 2 ^ 2) + (c₂₀ * v 1 - c₀₁ * v 2) ^ 2 := by
    intro v
    have hv_eq : v = v 0 • Finsupp.single 0 1 + v 1 • Finsupp.single 1 1 +
        v 2 • Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp
    have h00 : M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 0 1) = 1 := by
      simp [CoxeterMatrix.geometricForm_single_single]
    have h11 : M₃.geometricForm (Finsupp.single 1 1) (Finsupp.single 1 1) = 1 := by
      simp [CoxeterMatrix.geometricForm_single_single]
    have h22 : M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 2 1) = 1 := by
      simp [CoxeterMatrix.geometricForm_single_single]
    have h01 : M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 1 1) = -c₀₁ := by
      simp [CoxeterMatrix.geometricForm_single_single, hb_eq, c₀₁]
    have h20 : M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 0 1) = -c₂₀ := by
      simp [CoxeterMatrix.geometricForm_single_single, ha_eq, c₂₀]
    have h21 : M₃.geometricForm (Finsupp.single 2 1) (Finsupp.single 1 1) = 0 := by
      simp [CoxeterMatrix.geometricForm_single_single, hc_eq, Real.cos_pi_div_two]
    have h10 : M₃.geometricForm (Finsupp.single 1 1) (Finsupp.single 0 1) = -c₀₁ :=
      (M₃.geometricForm_comm _ _).trans h01
    have h02 : M₃.geometricForm (Finsupp.single 0 1) (Finsupp.single 2 1) = -c₂₀ :=
      (M₃.geometricForm_comm _ _).trans h20
    have h12 : M₃.geometricForm (Finsupp.single 1 1) (Finsupp.single 2 1) = 0 :=
      (M₃.geometricForm_comm _ _).trans h21
    conv_lhs => rw [hv_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h00, h11, h22, h01, h10, h20, h02, h21, h12]
    dsimp only [δ]
    ring
  have hpos_fin : cs₃.posGeometricRoots.Finite := by
    have hbound : ∀ v ∈ cs₃.geometricRoots,
        (v 1) ^ 2 ≤ 1 / δ ∧ (v 2) ^ 2 ≤ 1 / δ ∧ (v 0) ^ 2 ≤ 9 / δ := by
      intro v hv
      have h1 : M₃.geometricForm v v = 1 := cs₃.geometricForm_self_of_mem_geometricRoots hv
      rw [hform_vec] at h1
      have hsq1 : 0 ≤ (v 0 - c₂₀ * v 2 - c₀₁ * v 1) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (c₂₀ * v 1 - c₀₁ * v 2) ^ 2 := sq_nonneg _
      have hv12 : v 1 ^ 2 + v 2 ^ 2 ≤ 1 / δ := by
        rw [le_div_iff₀ hδ]; nlinarith
      have hv1 : v 1 ^ 2 ≤ 1 / δ := by nlinarith [sq_nonneg (v 2)]
      have hv2 : v 2 ^ 2 ≤ 1 / δ := by nlinarith [sq_nonneg (v 1)]
      have hdiff_sq : (v 0 - c₂₀ * v 2 - c₀₁ * v 1) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      have hc20_le : c₂₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg c₀₁]
      have hc01_le : c₀₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg c₂₀]
      have hv0 : v 0 ^ 2 ≤ 9 / δ := by
        have hlin : v 0 ^ 2 ≤ 3 * ((v 0 - c₂₀ * v 2 - c₀₁ * v 1) ^ 2 +
            (c₂₀ * v 2) ^ 2 + (c₀₁ * v 1) ^ 2) := by
          nlinarith [sq_nonneg (v 0 - c₂₀ * v 2 - c₀₁ * v 1 - c₂₀ * v 2),
            sq_nonneg (v 0 - c₂₀ * v 2 - c₀₁ * v 1 - c₀₁ * v 1),
            sq_nonneg (c₂₀ * v 2 - c₀₁ * v 1)]
        have hδ_le : δ ≤ 1 := by dsimp only [δ]; nlinarith
        have h1_le : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ_le
        have hterm2 : (c₂₀ * v 2) ^ 2 ≤ 1 / δ := by
          rw [mul_pow]; nlinarith [sq_nonneg c₂₀, sq_nonneg (v 2)]
        have hterm1 : (c₀₁ * v 1) ^ 2 ≤ 1 / δ := by
          rw [mul_pow]; nlinarith [sq_nonneg c₀₁, sq_nonneg (v 1)]
        have h9 : 3 * (1 / δ + 1 / δ + 1 / δ) = 9 / δ := by ring
        linarith
      exact ⟨hv1, hv2, hv0⟩
    by_contra hpos_inf
    have hnot_sub : ¬ cs₃.posGeometricRoots ⊆ cs₃.smallRoots 0 := fun hsub ↦
      hpos_inf ((cs₃.finite_smallRoots 0).subset hsub)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨α, hα_pos, hα_not_small⟩ := hnot_sub
    rw [cs₃.mem_smallRoots, cs₃.domDepth_def, Nat.le_zero,
      Set.ncard_eq_zero (cs₃.finite_setOf_strictDominates hα_pos),
      Set.eq_empty_iff_forall_notMem, not_and_or] at hα_not_small
    have hex := hα_not_small.resolve_left (not_not.mpr hα_pos)
    push Not at hex
    obtain ⟨β, hβ_pos, hdom⟩ := hex
    have hge1 : 1 ≤ M₃.geometricForm β α :=
      (cs₃.dominates_or_dominates_iff_one_le_geometricForm
        (cs₃.mem_posGeometricRoots.mp hβ_pos).1
        (cs₃.mem_posGeometricRoots.mp hα_pos).1).mp (Or.inl hdom.1)
    let c_inf := -M₃.geometricForm β α
    have hc_inf : c_inf ≤ -1 := by linarith
    have hmem_ray : ∀ n : ℕ, ∀ b : Fin 2, dihedRay c_inf β α b n ∈ cs₃.geometricRoots := by
      intro n
      induction n with
      | zero =>
        intro b; rcases fin2_eq b with rfl | rfl
        · simpa using (cs₃.mem_posGeometricRoots.mp hβ_pos).1
        · simpa using (cs₃.mem_posGeometricRoots.mp hα_pos).1
      | succ n ih =>
        intro b; rcases fin2_eq b with rfl | rfl
        · have h1 := (geometricRepresentation_dihedRay_succ cs₃ (γ₀ := ⟨β, hβ_pos⟩)
            (γ₁ := ⟨α, hα_pos⟩) (c := c_inf) (by simp [c_inf]) n).1
          rw [← h1]
          exact (cs₃.geometricRepresentation_apply_mem_geometricRoots_iff _).mpr (ih 1)
        · have h1 := (geometricRepresentation_dihedRay_succ cs₃ (γ₀ := ⟨β, hβ_pos⟩)
            (γ₁ := ⟨α, hα_pos⟩) (c := c_inf) (by simp [c_inf]) n).2
          rw [← h1]
          exact (cs₃.geometricRepresentation_apply_mem_geometricRoots_iff _).mpr (ih 0)
    have hcheb_grow : ∀ m : ℕ,
        (m + 1 : ℝ) ≤ (-1 : ℝ) ^ m * chebPoly c_inf (m + 1) ∧
        1 ≤ (-1 : ℝ) ^ (m + 1) * chebPoly c_inf (m + 2) -
          (-1 : ℝ) ^ m * chebPoly c_inf (m + 1) := by
      intro m
      induction m with
      | zero =>
        have ha0 : (-1 : ℝ) ^ 0 * chebPoly c_inf 1 = 1 := by simp
        have ha1 : (-1 : ℝ) ^ 1 * chebPoly c_inf 2 = -2 * c_inf := by
          rw [chebPoly_succ_succ c_inf 0]; simp
        rw [ha0, ha1]
        exact ⟨by norm_num, by linarith⟩
      | succ m ih =>
        obtain ⟨ih_le, ih_diff⟩ := ih
        have hstep1 : ((m + 1 : ℕ) + 1 : ℝ) ≤ (-1 : ℝ) ^ (m + 1) * chebPoly c_inf (m + 2) := by
          push_cast; linarith
        have hch : chebPoly c_inf (m + 3) =
            2 * c_inf * chebPoly c_inf (m + 2) - chebPoly c_inf (m + 1) :=
          chebPoly_succ_succ c_inf (m + 1)
        have hpow1 : (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) := by ring
        have hpow0 : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by ring
        have hid : (-1 : ℝ) ^ (m + 2) * chebPoly c_inf (m + 3) -
            (-1 : ℝ) ^ (m + 1) * chebPoly c_inf (m + 2) =
            (-2 * c_inf - 2) * ((-1 : ℝ) ^ (m + 1) * chebPoly c_inf (m + 2)) +
            ((-1 : ℝ) ^ (m + 1) * chebPoly c_inf (m + 2) -
              (-1 : ℝ) ^ m * chebPoly c_inf (m + 1)) := by
          rw [hch]
          calc
            (-1 : ℝ) ^ (m + 2) * (2 * c_inf * chebPoly c_inf (m + 2) - chebPoly c_inf (m + 1)) -
                (-1 : ℝ) ^ (m + 1) * chebPoly c_inf (m + 2)
                = (-((-1 : ℝ) ^ (m + 1))) * (2 * c_inf * chebPoly c_inf (m + 2)) -
                  ((-1 : ℝ) ^ m) * chebPoly c_inf (m + 1) -
                  (-1 : ℝ) ^ (m + 1) * chebPoly c_inf (m + 2) := by
                    rw [mul_sub, hpow1]; ring
            _ = (-2 * c_inf - 2) * ((-1 : ℝ) ^ (m + 1) * chebPoly c_inf (m + 2)) +
                  ((-1 : ℝ) ^ (m + 1) * chebPoly c_inf (m + 2) -
                    (-1 : ℝ) ^ m * chebPoly c_inf (m + 1)) := by ring
        refine ⟨hstep1, ?_⟩
        rw [hid]
        have hnn : 0 ≤ (-2 * c_inf - 2) * ((-1 : ℝ) ^ (m + 1) * chebPoly c_inf (m + 2)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
    have hne_ba : β ≠ α := hdom.2
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, β i₀ ≠ α i₀ := by
      by_contra hno; push Not at hno; exact hne_ba (Finsupp.ext hno)
    have hβi_nn : 0 ≤ β i₀ := (cs₃.mem_posGeometricRoots.mp hβ_pos).2.le i₀
    have hαi_nn : 0 ≤ α i₀ := (cs₃.mem_posGeometricRoots.mp hα_pos).2.le i₀
    obtain ⟨N, hN⟩ := exists_nat_gt ((10 / δ + 1) / |β i₀ - α i₀|)
    let b₀ : Fin 2 := if α i₀ < β i₀ then 0 else 1
    have hv_mem := hmem_ray (2 * N) b₀
    obtain ⟨hv1, hv2, hv0⟩ := hbound _ hv_mem
    have hcoord_sq : (dihedRay c_inf β α b₀ (2 * N) i₀) ^ 2 ≤ 9 / δ := by
      fin_cases i₀
      · exact hv0
      · exact hv1.trans (div_le_div_of_nonneg_right (by norm_num) hδ.le)
      · exact hv2.trans (div_le_div_of_nonneg_right (by norm_num) hδ.le)
    have hdiff_pos : 0 < |β i₀ - α i₀| := abs_pos.mpr (sub_ne_zero.mpr hi₀)
    have ha_ge := (hcheb_grow (2 * N)).1
    have hev : (-1 : ℝ) ^ (2 * N) = 1 := by simp [pow_mul]
    rw [hev, one_mul] at ha_ge
    have hsum_nn : 0 ≤ chebPoly c_inf (2 * N + 1) + chebPoly c_inf (2 * N) := by
      cases N with
      | zero => simp
      | succ N' =>
        have hdiff := (hcheb_grow (2 * N' + 1)).2
        have hodd : (-1 : ℝ) ^ (2 * N' + 1) = -1 := by simp [pow_add, pow_mul]
        have hev2 : (-1 : ℝ) ^ (2 * N' + 1 + 1) = 1 := by simp [pow_add, pow_mul]
        have h2N1 : 2 * N' + 1 + 2 = 2 * (N' + 1) + 1 := by omega
        have h2N0 : 2 * N' + 1 + 1 = 2 * (N' + 1) := by omega
        rw [hodd, hev2, h2N1, h2N0] at hdiff
        linarith only [hdiff]
    have hcoord_large : 2 * (N : ℝ) * |β i₀ - α i₀| ≤ |dihedRay c_inf β α b₀ (2 * N) i₀| := by
      dsimp only [b₀]
      split_ifs with hlt
      · simp only [dihedRay_def, ↓reduceIte, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have habs_diff : |β i₀ - α i₀| = β i₀ - α i₀ := abs_of_pos (sub_pos.mpr hlt)
        rw [habs_diff]
        have h1 : (((2 * N : ℕ) : ℝ) + 1) * (β i₀ - α i₀) ≤
            chebPoly c_inf (2 * N + 1) * (β i₀ - α i₀) :=
          mul_le_mul_of_nonneg_right ha_ge (sub_nonneg.mpr hlt.le)
        have h2 : 0 ≤ (chebPoly c_inf (2 * N + 1) + chebPoly c_inf (2 * N)) * α i₀ :=
          mul_nonneg hsum_nn hαi_nn
        push_cast at h1
        have hid : chebPoly c_inf (2 * N + 1) * β i₀ + chebPoly c_inf (2 * N) * α i₀ =
            chebPoly c_inf (2 * N + 1) * (β i₀ - α i₀) +
              (chebPoly c_inf (2 * N + 1) + chebPoly c_inf (2 * N)) * α i₀ := by ring
        rw [hid]
        have hval : 2 * (N : ℝ) * (β i₀ - α i₀) ≤
            chebPoly c_inf (2 * N + 1) * (β i₀ - α i₀) +
              (chebPoly c_inf (2 * N + 1) + chebPoly c_inf (2 * N)) * α i₀ := by
          nlinarith only [h1, h2, hlt]
        exact hval.trans (le_abs_self _)
      · have hgt : β i₀ < α i₀ := lt_of_le_of_ne (not_lt.mp hlt) hi₀
        simp only [dihedRay_def, one_ne_zero, ↓reduceIte, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul]
        have habs_diff : |β i₀ - α i₀| = α i₀ - β i₀ :=
          (abs_of_neg (sub_neg.mpr hgt)).trans (neg_sub _ _)
        rw [habs_diff]
        have h1 : (((2 * N : ℕ) : ℝ) + 1) * (α i₀ - β i₀) ≤
            chebPoly c_inf (2 * N + 1) * (α i₀ - β i₀) :=
          mul_le_mul_of_nonneg_right ha_ge (sub_nonneg.mpr hgt.le)
        have h2 : 0 ≤ (chebPoly c_inf (2 * N + 1) + chebPoly c_inf (2 * N)) * β i₀ :=
          mul_nonneg hsum_nn hβi_nn
        push_cast at h1
        have hid : chebPoly c_inf (2 * N) * β i₀ + chebPoly c_inf (2 * N + 1) * α i₀ =
            chebPoly c_inf (2 * N + 1) * (α i₀ - β i₀) +
              (chebPoly c_inf (2 * N + 1) + chebPoly c_inf (2 * N)) * β i₀ := by ring
        rw [hid]
        have hval : 2 * (N : ℝ) * (α i₀ - β i₀) ≤
            chebPoly c_inf (2 * N + 1) * (α i₀ - β i₀) +
              (chebPoly c_inf (2 * N + 1) + chebPoly c_inf (2 * N)) * β i₀ := by
          nlinarith only [h1, h2, hgt]
        exact hval.trans (le_abs_self _)
    generalize dihedRay c_inf β α b₀ (2 * N) i₀ = x at hcoord_sq hcoord_large
    have hgt_bound : 10 / δ < |x| := by
      have hmul : 10 / δ + 1 < (N : ℝ) * |β i₀ - α i₀| :=
        (div_lt_iff₀ hdiff_pos).mp hN
      have hassoc : 2 * (N : ℝ) * |β i₀ - α i₀| = 2 * ((N : ℝ) * |β i₀ - α i₀|) := by ring
      have hpos_d : 0 < 10 / δ := div_pos (by norm_num) hδ
      linarith only [hcoord_large, hmul, hassoc, hpos_d]
    have hsq_gt : 9 / δ < x ^ 2 := by
      have hδ_le : δ ≤ 1 := by dsimp only [δ]; nlinarith only [hc₂₀_pos, hc₀₁_pos, hsum_lt]
      have h1_le : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ_le
      have h10_ge : (10 : ℝ) ≤ 10 / δ := by
        rw [show (10 : ℝ) / δ = 10 * (1 / δ) by ring]; linarith only [h1_le]
      have h1 : 1 ≤ |x| := by linarith only [hgt_bound, h10_ge]
      have hsq : |x| ≤ |x| ^ 2 := by nlinarith only [h1]
      rw [sq_abs] at hsq
      have h1_lt : 1 / δ > 0 := div_pos one_pos hδ
      have h9_eq : (10 : ℝ) / δ - 9 / δ = 1 / δ := by ring
      linarith only [hgt_bound, hsq, h1_lt, h9_eq]
    linarith only [hcoord_sq, hsq_gt]
  have _ : Finite cs₃.posGeometricRoots := hpos_fin
  have hinj : Function.Injective (fun w : W₃ ↦ ({α : cs₃.posGeometricRoots |
      α.1 ∈ cs₃.rootInversions w} : Set cs₃.posGeometricRoots)) := by
    intro w₁ w₂ heq
    have heq' : {α : cs₃.posGeometricRoots | α.1 ∈ cs₃.rootInversions w₁} =
        {α : cs₃.posGeometricRoots | α.1 ∈ cs₃.rootInversions w₂} := heq
    have hinv_eq : cs₃.leftInversions w₁ = cs₃.leftInversions w₂ := by
      ext t
      constructor
      · intro ht
        let α := cs₃.reflectionOfPosRoot.symm ⟨t, cs₃.isReflection_of_mem_leftInversions ht⟩
        have hα : (cs₃.reflectionOfPosRoot α).1 = t := by simp [α]
        have hmem1 : α ∈ ({α : cs₃.posGeometricRoots | α.1 ∈ cs₃.rootInversions w₁} :
            Set cs₃.posGeometricRoots) :=
          (cs₃.mem_leftInversions_reflectionOfPosRoot_iff w₁ α).mp (hα ▸ ht)
        have hmem2 : α ∈ ({α : cs₃.posGeometricRoots | α.1 ∈ cs₃.rootInversions w₂} :
            Set cs₃.posGeometricRoots) := heq' ▸ hmem1
        rw [← hα, cs₃.mem_leftInversions_reflectionOfPosRoot_iff]
        exact hmem2
      · intro ht
        let α := cs₃.reflectionOfPosRoot.symm ⟨t, cs₃.isReflection_of_mem_leftInversions ht⟩
        have hα : (cs₃.reflectionOfPosRoot α).1 = t := by simp [α]
        have hmem2 : α ∈ ({α : cs₃.posGeometricRoots | α.1 ∈ cs₃.rootInversions w₂} :
            Set cs₃.posGeometricRoots) :=
          (cs₃.mem_leftInversions_reflectionOfPosRoot_iff w₂ α).mp (hα ▸ ht)
        have hmem1 : α ∈ ({α : cs₃.posGeometricRoots | α.1 ∈ cs₃.rootInversions w₁} :
            Set cs₃.posGeometricRoots) := heq'.symm ▸ hmem2
        rw [← hα, cs₃.mem_leftInversions_reflectionOfPosRoot_iff]
        exact hmem1
    exact cs₃.leftInversions_injective hinv_eq
  exact Finite.of_injective _ hinj

/-- Parameter constraints on the off-diagonal entries of an infinite rank-3 Coxeter system `cs₃`
with `3 ≤ M₃ 0 1` and `M₃ 2 0 ≠ 2`. -/
lemma rankThree_infinite_params {W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix (Fin 3)} (cs₃ : CoxeterSystem M₃ W₃)
    (hinf : Infinite W₃) (hm01_ge3 : 3 ≤ M₃ 0 1) (hm20_ne2 : M₃ 2 0 ≠ 2) :
    (M₃ 2 0 = 0 ∨ 3 ≤ M₃ 2 0) ∧
    (M₃ 2 1 = 2 → M₃ 2 0 = 3 → M₃ 0 1 = 0 ∨ 6 ≤ M₃ 0 1) ∧
    (M₃ 2 1 = 2 →
      1 ≤ (if M₃ 2 0 = 0 then (1 : ℝ) else Real.cos (Real.pi / (M₃ 2 0 : ℝ))) ^ 2 +
        (Real.cos (Real.pi / (M₃ 0 1 : ℝ))) ^ 2) := by
  have hm20_ne1 : M₃ 2 0 ≠ 1 := M₃.off_diagonal 2 0 (by decide)
  have hm20 : M₃ 2 0 = 0 ∨ 3 ≤ M₃ 2 0 := by omega
  have hnot_small : M₃ 2 1 = 2 →
      ¬ ((M₃ 2 0 = 3 ∧ M₃ 0 1 ∈ ({3, 4, 5} : Set ℕ)) ∨
         (M₃ 0 1 = 3 ∧ M₃ 2 0 ∈ ({3, 4, 5} : Set ℕ))) := by
    intro hm21 hcase
    have hfin := rankThree_finite_of_two_three_small cs₃ (a := M₃ 2 0) (b := M₃ 0 1)
      (by rcases hm20 with h0 | h3
          · rcases hcase with ⟨h3', _⟩ | ⟨_, hmem⟩
            · omega
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega
          · exact h3)
      hm01_ge3 hcase rfl rfl hm21
    exact not_finite W₃
  refine ⟨hm20, fun hm21 hm20_3 ↦ ?_, fun hm21 ↦ ?_⟩
  · have hm01_ne1 : M₃ 0 1 ≠ 1 := M₃.off_diagonal 0 1 (by decide)
    have hns := hnot_small hm21
    by_contra hno
    push Not at hno
    apply hns
    left
    refine ⟨hm20_3, ?_⟩
    have : M₃ 0 1 = 3 ∨ M₃ 0 1 = 4 ∨ M₃ 0 1 = 5 := by omega
    rcases this with h | h | h <;> simp [h]
  · rcases hm20 with h0 | h3
    · simp only [h0, ↓reduceIte, one_pow]
      nlinarith [sq_nonneg (Real.cos (Real.pi / (M₃ 0 1 : ℝ)))]
    · simp only [show M₃ 2 0 ≠ 0 by omega, ↓reduceIte]
      have hns := hnot_small hm21
      have hcos3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
      have hcos4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
      have hcos6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
      have hcos_ge6 : ∀ m : ℕ, 6 ≤ m → Real.sqrt 3 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) := by
        intro m hm
        rw [← hcos6]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]) ?_
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm)
      have hcos_ge4 : ∀ m : ℕ, 4 ≤ m → Real.sqrt 2 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) := by
        intro m hm
        rw [← hcos4]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]) ?_
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm)
      by_cases hm20_eq3 : M₃ 2 0 = 3
      · have hm01_ge6 : 6 ≤ M₃ 0 1 := by
          by_contra hlt6
          apply hns
          left; refine ⟨hm20_eq3, ?_⟩
          have : M₃ 0 1 = 3 ∨ M₃ 0 1 = 4 ∨ M₃ 0 1 = 5 := by omega
          rcases this with h | h | h <;> simp [h]
        have hc1 : Real.cos (Real.pi / (M₃ 2 0 : ℝ)) = 1 / 2 := by
          simp [hm20_eq3, hcos3]
        have hc2 := hcos_ge6 (M₃ 0 1) hm01_ge6
        rw [hc1]
        have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg 3]
        rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
        linarith
      · have hm20_ge4 : 4 ≤ M₃ 2 0 := by omega
        by_cases hm01_eq3 : M₃ 0 1 = 3
        · have hm20_ge6 : 6 ≤ M₃ 2 0 := by
            by_contra hlt6
            apply hns
            right; refine ⟨hm01_eq3, ?_⟩
            have : M₃ 2 0 = 3 ∨ M₃ 2 0 = 4 ∨ M₃ 2 0 = 5 := by omega
            rcases this with h | h | h <;> simp [h]
          have hc1 := hcos_ge6 (M₃ 2 0) hm20_ge6
          have hc2 : Real.cos (Real.pi / (M₃ 0 1 : ℝ)) = 1 / 2 := by
            simp [hm01_eq3, hcos3]
          rw [hc2]
          have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ Real.cos (Real.pi / (M₃ 2 0 : ℝ)) ^ 2 := by
            nlinarith [Real.sqrt_nonneg 3]
          rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
          linarith
        · have hm01_ge4 : 4 ≤ M₃ 0 1 := by omega
          have hc1 := hcos_ge4 (M₃ 2 0) hm20_ge4
          have hc2 := hcos_ge4 (M₃ 0 1) hm01_ge4
          have hsq1 : (Real.sqrt 2 / 2) ^ 2 ≤ Real.cos (Real.pi / (M₃ 2 0 : ℝ)) ^ 2 := by
            nlinarith [Real.sqrt_nonneg 2]
          have hsq2 : (Real.sqrt 2 / 2) ^ 2 ≤ Real.cos (Real.pi / (M₃ 0 1 : ℝ)) ^ 2 := by
            nlinarith [Real.sqrt_nonneg 2]
          rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq1 hsq2
          linarith

end RankThreeCoxeter

end Papers.arxiv_2206_07804
