module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of Certain Regular Spherical Configurations", arXiv:2210.04295,
   https://arxiv.org/abs/2210.04295, DOI: https://doi.org/10.1016/j.jat.2023.105930. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04295.E8Lattice

/-!
# Dot-Product Spectrum, Lemma 7.1, and Table 1 Indexes for $E_8$

Dot-product spectrum on $\overline{\omega}_{2160}$, Lemma 7.1 (`E_8`) lower bound and equality
characterization (`Finset.card` and `Set.ncard` forms), Table 1 Gegenbauer indexes
$\{1,2,3,4,5,6,7,9,10\} \subseteq \mathcal{I}_7(\overline{\omega}_{240})$, and sum-of-squares
bounds for `e8DualDotNodes`.

## Source correspondence

* `main.tex` (`arXiv:2210.04295v1`):
  - `main.tex:301`: Table 1 strength $7$ and non-trivial index $10$ for $\overline{\omega}_{240}$.
  - `main.tex:692-721`: Lemma 7.1 (`E_8`) and \eqref{sumsq} verification ($5/4 < 15/8$).
-/

public section
noncomputable section
open Finset Polynomial Quadrature
open scoped RealInnerProductSpace
namespace Papers.arxiv_2210_04295

/-! ### 1. Dot-Product Spectrum of $\overline{\omega}_{2160}$ -/

private def e8DualX1 : UnitSphere 7 :=
  e8DualType1Point ⟨⟨{0, 1, 2, 3}, by decide⟩, fun _ ↦ false⟩
private def e8DualX2 : UnitSphere 7 := e8DualType2Point (0, false)
private def e8DualX3 : UnitSphere 7 :=
  e8DualType3Point (0, ⟨fun i ↦ decide (i = 0), by decide⟩)
/-- The dual configuration $\overline{\omega}_{2160}$ is non-empty. -/
theorem e8DualSet_nonempty : e8DualSet.Nonempty :=
  Finset.card_pos.mp (by rw [card_e8DualSet]; decide)
private lemma exists_signedPerm_e8Dual_aux {x : UnitSphere 7} :
    ((∃ S : Finset (Fin 8), S.card = 4 ∧ (∀ i ∈ S, |x.1 i| = 1 / 2) ∧ (∀ i ∉ S, x.1 i = 0)) ∨
     (∃ i : Fin 8, |x.1 i| = 1 ∧ ∀ k : Fin 8, k ≠ i → x.1 k = 0) ∨
     ((∃ i : Fin 8, |x.1 i| = 3 / 4 ∧ ∀ k : Fin 8, k ≠ i → |x.1 k| = 1 / 4) ∧
      Odd (univ.filter fun i : Fin 8 ↦ x.1 i < 0).card)) →
    ∃ σ ε, Even (univ.filter fun i ↦ ε i = true).card ∧
      (signedPermSphere σ ε x = e8DualX1 ∨ signedPermSphere σ ε x = e8DualX2 ∨
        signedPermSphere σ ε x = e8DualX3) := by
  rintro (⟨S, hS, hin, hout⟩ | ⟨i₀, hi₀, hzero⟩ | ⟨⟨i₀, hi₀, hother⟩, hodd⟩)
  · have hSc : Fintype.card ↥((S : Set (Fin 8))ᶜ) = 4 := by
      have := Fintype.card_subtype_compl (fun k : Fin 8 ↦ k ∈ S)
      have hc : Fintype.card {k : Fin 8 // k ∈ S} = 4 := by simpa using hS
      rw [Fintype.card_fin] at this; change Fintype.card {k : Fin 8 // k ∉ S} = 4; omega
    let eS := (Fintype.equivFinOfCardEq (α := S) (by simpa using hS)).symm
    let eSc := (Fintype.equivFinOfCardEq (α := ↥((S : Set (Fin 8))ᶜ)) hSc).symm
    let σ : Equiv.Perm (Fin 8) :=
      ((finSumFinEquiv (m := 4) (n := 4)).symm.trans (Equiv.sumCongr eS eSc)).trans
        (Equiv.Set.sumCompl (S : Set (Fin 8)))
    have hσ (k : Fin 8) : σ k ∈ S ↔ k.1 < 4 := by
      by_cases hk : k.1 < 4
      · have hsym : (finSumFinEquiv (m := 4) (n := 4)).symm k = Sum.inl ⟨k.1, hk⟩ :=
          (finSumFinEquiv (m := 4) (n := 4)).symm_apply_eq.mpr
            (Fin.ext (by simp [finSumFinEquiv]))
        have hmem : σ k = (eS ⟨k.1, hk⟩).1 := by
          simp only [σ, Equiv.trans_apply, hsym, Equiv.sumCongr_apply, Sum.map_inl]; rfl
        exact ⟨fun _ ↦ hk, fun _ ↦ hmem ▸ (eS ⟨k.1, hk⟩).2⟩
      · have hsym : (finSumFinEquiv (m := 4) (n := 4)).symm k = Sum.inr ⟨k.1 - 4, by omega⟩ :=
          (finSumFinEquiv (m := 4) (n := 4)).symm_apply_eq.mpr
            (Fin.ext (by simp [finSumFinEquiv]; omega))
        have hmem : σ k = (eSc ⟨k.1 - 4, by omega⟩).1 := by
          simp only [σ, Equiv.trans_apply, hsym, Equiv.sumCongr_apply, Sum.map_inr]; rfl
        exact ⟨fun h ↦ absurd (hmem ▸ h) (eSc ⟨k.1 - 4, by omega⟩).2, fun h ↦ absurd h hk⟩
    let A := univ.filter fun k : Fin 8 ↦ k.1 < 4 ∧ x.1 (σ k) < 0
    let B := if Odd A.card then insert (4 : Fin 8) A else A
    let ε : Fin 8 → Bool := fun k ↦ decide (k ∈ B)
    refine ⟨σ, ε, even_insert_parity (by simp [A]), Or.inl ?_⟩
    ext k; simp only [signedPermSphere_apply, e8DualX1, e8DualType1Point_apply]
    have h03 (k : Fin 8) : k ∈ ({0, 1, 2, 3} : Finset (Fin 8)) ↔ k.1 < 4 := by
      fin_cases k <;> decide
    by_cases hk : k ∈ ({0, 1, 2, 3} : Finset (Fin 8))
    · have hk4 : k.1 < 4 := (h03 k).mp hk
      have hne4 : k ≠ 4 := fun h ↦ by subst h; simp at hk
      have hεk : ε k = decide (x.1 (σ k) < 0) := by
        dsimp [ε, B]; split_ifs <;> simp [A, hk4, hne4]
      simp only [hk, ↓reduceDIte, hεk, Bool.false_eq_true, ↓reduceIte]
      rw [abs_eq_sgn_mul, hin (σ k) ((hσ k).mpr hk4)]
    · have hk4 : ¬ k.1 < 4 := fun h ↦ hk ((h03 k).mpr h)
      simp only [hk, ↓reduceDIte, hout (σ k) (fun h ↦ hk4 ((hσ k).mp h)), mul_zero]
  · let σ := Equiv.swap (0 : Fin 8) i₀
    let ε : Fin 8 → Bool := fun k ↦ if k = 0 ∨ k = 1 then decide (x.1 i₀ < 0) else false
    have hε : Even (univ.filter fun k ↦ ε k = true).card := by
      cases h : decide (x.1 i₀ < 0) <;> simp only [ε, h] <;> decide
    refine ⟨σ, ε, hε, Or.inr (Or.inl ?_)⟩
    ext k; simp only [signedPermSphere_apply, e8DualX2, e8DualType2Point_apply]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [σ, Equiv.swap_apply_left, ε, true_or, ↓reduceIte, Bool.false_eq_true]
      rw [abs_eq_sgn_mul, hi₀]
    · have hne : σ k ≠ i₀ := fun h ↦ hk0 (σ.injective (h.trans (by simp [σ])))
      simp [hk0, hzero (σ k) hne]
  · let σ := Equiv.swap (0 : Fin 8) i₀
    let B := univ.filter fun k : Fin 8 ↦ x.1 (σ k) < 0
    let ε : Fin 8 → Bool := fun k ↦ decide (k ∈ symmDiff B {0})
    have hε : Even (univ.filter fun k ↦ ε k = true).card := by
      have hB : Odd B.card := by rwa [card_filter_perm σ fun i ↦ x.1 i < 0]
      rw [show (univ.filter fun k : Fin 8 ↦ ε k = true) = symmDiff B {0} by ext k; simp [ε]]
      exact parity_symmDiff (Or.inr ⟨hB, by simp⟩)
    refine ⟨σ, ε, hε, Or.inr (Or.inr ?_)⟩
    ext k; simp only [signedPermSphere_apply, e8DualX3, e8DualType3Point_apply]
    by_cases hk0 : k = 0
    · subst hk0; by_cases hneg : x.1 i₀ < 0
      · have hε0 : ε 0 = false := by
          simp [ε, mem_symmDiff, B, σ, Equiv.swap_apply_left, hneg]
        simp only [σ, Equiv.swap_apply_left, hε0, Bool.false_eq_true, decide_true, ↓reduceIte,
          one_mul]
        linarith [abs_of_neg hneg, hi₀]
      · have hε0 : ε 0 = true := by
          simp [ε, mem_symmDiff, B, σ, Equiv.swap_apply_left, not_lt.mp hneg]
        simp only [σ, Equiv.swap_apply_left, hε0, decide_true, ↓reduceIte]
        linarith [abs_of_nonneg (not_lt.mp hneg), hi₀]
    · have hne : σ k ≠ i₀ := fun h ↦ hk0 (σ.injective (h.trans (by simp [σ])))
      have hεk : ε k = decide (x.1 (σ k) < 0) := by
        simp [ε, mem_symmDiff, mem_singleton, B, hk0]
      simp only [hεk, hk0, ↓reduceIte]; rw [abs_eq_sgn_mul, hother (σ k) hne]; norm_num
private lemma mem_dot_t1 {x : UnitSphere 7} {i j : Fin 8} (hij : i < j) (a b : Bool) {t : ℝ}
    (ht : ⟪x.1, (e8Type1Point (⟨(i, j), hij⟩, a, b)).1⟫ = t) :
    t ∈ dotProductSetFinset x e8Set := by
  rw [mem_dotProductSetFinset_iff, e8Set_def, e8Type1Set_def]
  exact ⟨e8Type1Point (⟨(i, j), hij⟩, a, b),
    mem_union_left _ (mem_image_of_mem _ (mem_univ _)), ht⟩
private lemma mem_dot_t2 {x : UnitSphere 7} (f : EvenBoolVec8) {t : ℝ}
    (ht : ⟪x.1, (e8Type2Point f).1⟫ = t) : t ∈ dotProductSetFinset x e8Set := by
  rw [mem_dotProductSetFinset_iff, e8Set_def, e8Type2Set_def]
  exact ⟨e8Type2Point f, mem_union_right _ (mem_image_of_mem _ (mem_univ _)), ht⟩
private lemma mem_five_of_four_sqrt2 {t : ℝ} {m : ℤ}
    (hm : m = -4 ∨ m = -2 ∨ m = 0 ∨ m = 2 ∨ m = 4) (ht : t = (m : ℝ) / (4 * Real.sqrt 2)) :
    t ∈ ({-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2),
      1 / Real.sqrt 2} : Set ℝ) := by
  subst ht; rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
  · left; ring
  · right; left; ring
  · right; right; left; ring
  · right; right; right; left; ring
  · right; right; right; right; ring
private lemma dotProductSetFinset_e8DualX1 :
    dotProductSetFinset e8DualX1 e8Set =
      {-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2), 1 / Real.sqrt 2} := by
  ext t; rw [mem_dotProductSetFinset_iff]
  have ix1 (v : EuclideanSpace ℝ (Fin 8)) :
      ⟪e8DualX1.1, v⟫ = (∑ k ∈ ({0, 1, 2, 3} : Finset (Fin 8)), v k) / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_eight]
    simp [RCLike.inner_apply, e8DualX1, e8DualType1Point_apply]; ring
  constructor
  · rintro ⟨y, hy, rfl⟩; rw [ix1]
    rw [e8Set_def, mem_union, e8Type1Set_def, e8Type2Set_def, mem_image, mem_image] at hy
    rcases hy with ⟨⟨⟨⟨i, j⟩, hij⟩, a, b⟩, -, rfl⟩ | ⟨f, -, rfl⟩
    · let c₁ : ℤ := if i ∈ ({0, 1, 2, 3} : Finset (Fin 8)) then (if a then -1 else 1) else 0
      let c₂ : ℤ := if j ∈ ({0, 1, 2, 3} : Finset (Fin 8)) then (if b then -1 else 1) else 0
      refine mem_five_of_four_sqrt2 (m := 2 * (c₁ + c₂)) (by
        by_cases hi : i ∈ ({0, 1, 2, 3} : Finset (Fin 8)) <;>
          by_cases hj : j ∈ ({0, 1, 2, 3} : Finset (Fin 8)) <;>
          cases a <;> cases b <;> simp [c₁, c₂, hi, hj]) ?_
      simp_rw [e8Type1Point_split hij, sum_add_distrib, sum_ite_eq']
      push_cast [c₁, c₂]; split_ifs <;> simp <;> ring
    · let A := ({0, 1, 2, 3} : Finset (Fin 8)).filter fun i ↦ f.1 i = true
      have hAc : A.card ≤ 4 := (card_filter_le _ _).trans (by decide)
      refine mem_five_of_four_sqrt2 (m := 4 - 2 * (A.card : ℤ)) (by omega) ?_
      simp_rw [e8Type2Point_apply, ← sum_mul,
        fun k : Fin 8 ↦ show (if f.1 k then (-1 : ℝ) else 1) =
          1 - 2 * if f.1 k = true then (1 : ℝ) else 0 by cases f.1 k <;> norm_num,
        sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_boole]
      rw [show (({0, 1, 2, 3} : Finset (Fin 8)).card : ℝ) = 4 by norm_num]; push_cast; ring
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (0 : Fin 8) < 1)
        true true (by rw [ix1]; simp [e8Type1Point_apply, sum_insert]; ring)))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (0 : Fin 8) < 4)
        true false (by rw [ix1]; simp [e8Type1Point_apply, sum_insert]; ring)))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (0 : Fin 8) < 1)
        false true (by rw [ix1]; simp [e8Type1Point_apply, sum_insert])))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (0 : Fin 8) < 4)
        false false (by rw [ix1]; simp [e8Type1Point_apply, sum_insert]; ring)))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (0 : Fin 8) < 1)
        false false (by rw [ix1]; simp [e8Type1Point_apply, sum_insert])))
private lemma dotProductSetFinset_e8DualX2 :
    dotProductSetFinset e8DualX2 e8Set =
      {-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2), 1 / Real.sqrt 2} := by
  ext t; rw [mem_dotProductSetFinset_iff]
  have ix2 (v : EuclideanSpace ℝ (Fin 8)) : ⟪e8DualX2.1, v⟫ = v 0 := by
    rw [PiLp.inner_apply]; simp [e8DualX2, e8DualType2Point_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; rw [ix2]
    rw [e8Set_def, mem_union, e8Type1Set_def, e8Type2Set_def, mem_image, mem_image] at hy
    rcases hy with ⟨⟨⟨⟨i, j⟩, hij⟩, a, b⟩, -, rfl⟩ | ⟨f, -, rfl⟩
    · have hj0 : (0 : Fin 8) ≠ j := (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)).symm
      let c : ℤ := if (0 : Fin 8) = i then (if a then -4 else 4) else 0
      refine mem_five_of_four_sqrt2 (m := c)
        (by by_cases hi : (0 : Fin 8) = i <;> cases a <;> simp [c, hi]) ?_
      rw [e8Type1Point_apply]; dsimp [c]
      by_cases hi : (0 : Fin 8) = i <;> cases a <;> simp [hi, hj0] <;> ring
    · refine mem_five_of_four_sqrt2 (m := if f.1 0 then -2 else 2) (by cases f.1 0 <;> simp) ?_
      rw [e8Type2Point_apply]; cases f.1 0 <;> simp <;> ring
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (0 : Fin 8) < 1)
        true false (by rw [ix2, e8Type1Point_apply]; simp; ring)))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp
        (mem_dot_t2 ⟨fun i ↦ decide (i = 0 ∨ i = 1), by decide⟩
          (by rw [ix2, e8Type2Point_apply]; simp; ring)))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (1 : Fin 8) < 2)
        false false (by rw [ix2, e8Type1Point_apply]; simp)))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp
        (mem_dot_t2 ⟨fun _ ↦ false, by decide⟩ (by rw [ix2, e8Type2Point_apply]; simp)))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (0 : Fin 8) < 1)
        false false (by rw [ix2, e8Type1Point_apply]; simp)))
private lemma dotProductSetFinset_e8DualX3 :
    dotProductSetFinset e8DualX3 e8Set =
      {-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2), 1 / Real.sqrt 2} := by
  ext t; rw [mem_dotProductSetFinset_iff]
  have ix3 (v : EuclideanSpace ℝ (Fin 8)) :
      ⟪e8DualX3.1, v⟫ = -v 0 + (∑ i : Fin 8, v i) / 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_eight, Fin.sum_univ_eight]
    simp [RCLike.inner_apply, e8DualX3, e8DualType3Point_apply]; ring
  constructor
  · rintro ⟨y, hy, rfl⟩; rw [ix3]
    rw [e8Set_def, mem_union, e8Type1Set_def, e8Type2Set_def, mem_image, mem_image] at hy
    rcases hy with ⟨⟨⟨⟨i, j⟩, hij⟩, a, b⟩, -, rfl⟩ | ⟨f, -, rfl⟩
    · let sa : ℤ := if a then -1 else 1; let sb : ℤ := if b then -1 else 1
      let m : ℤ := (if (0 : Fin 8) = i then -4 * sa else 0) + sa + sb
      have hj0 : (0 : Fin 8) ≠ j := (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)).symm
      refine mem_five_of_four_sqrt2 (m := m)
        (by by_cases hi : (0 : Fin 8) = i <;> cases a <;> cases b <;> simp [m, sa, sb, hi]) ?_
      rw [e8Type1Point_sum hij, e8Type1Point_apply]; dsimp [m, sa, sb]
      by_cases hi : (0 : Fin 8) = i <;> cases a <;> cases b <;> simp [hi, hj0] <;> ring
    · rcases f.2 with ⟨k, hk⟩
      have hcard : (univ.filter fun i : Fin 8 ↦ f.1 i = true).card = 2 * k := by omega
      have hle : k ≤ 4 := by
        have := card_filter_le (univ : Finset (Fin 8)) (fun i ↦ f.1 i = true)
        simp at this; omega
      let m : ℤ := (if f.1 0 then 6 else 2) - 2 * (k : ℤ)
      have hm : m = -4 ∨ m = -2 ∨ m = 0 ∨ m = 2 ∨ m = 4 := by
        cases h0 : f.1 0
        · have hk3 : k ≤ 3 := by
            have hsub : (univ.filter fun i : Fin 8 ↦ f.1 i = true) ⊆ univ.erase 0 := fun i hi ↦
              mem_erase.mpr ⟨fun h ↦ by subst h; simp [h0] at hi, Finset.mem_univ _⟩
            have := card_le_card hsub; simp at this; omega
          dsimp [m]; simp only [h0, Bool.false_eq_true, ↓reduceIte]; omega
        · have hpos : 1 ≤ k := by
            have h0mem : (0 : Fin 8) ∈ univ.filter (fun i : Fin 8 ↦ f.1 i = true) :=
              mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 8), h0⟩
            have := card_pos.mpr ⟨0, h0mem⟩; omega
          dsimp [m]; simp only [h0, ↓reduceIte]; omega
      refine mem_five_of_four_sqrt2 hm ?_
      rw [e8Type2Point_sum, e8Type2Point_apply, hcard]; dsimp [m]; cases f.1 0 <;> simp <;> ring
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (0 : Fin 8) < 1)
        false true (by rw [ix3]; simp [e8Type1Point_apply, Fin.sum_univ_eight]; ring)))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (0 : Fin 8) < 1)
        false false (by rw [ix3]; simp [e8Type1Point_apply, Fin.sum_univ_eight]; ring)))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (1 : Fin 8) < 2)
        false true (by rw [ix3]; simp [e8Type1Point_apply, Fin.sum_univ_eight])))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (0 : Fin 8) < 1)
        true true (by rw [ix3]; simp [e8Type1Point_apply, Fin.sum_univ_eight]; ring)))
    · exact ((mem_dotProductSetFinset_iff _ _ _).mp (mem_dot_t1 (by decide : (0 : Fin 8) < 1)
        true false (by rw [ix3]; simp [e8Type1Point_apply, Fin.sum_univ_eight])))
private lemma dotProductSetFinset_e8Set_of_mem_e8Dual_aux {x : UnitSphere 7}
    (hx : (∃ S : Finset (Fin 8), S.card = 4 ∧ (∀ i ∈ S, |x.1 i| = 1 / 2) ∧
        (∀ i ∉ S, x.1 i = 0)) ∨
      (∃ i : Fin 8, |x.1 i| = 1 ∧ ∀ k : Fin 8, k ≠ i → x.1 k = 0) ∨
      ((∃ i : Fin 8, |x.1 i| = 3 / 4 ∧ ∀ k : Fin 8, k ≠ i → |x.1 k| = 1 / 4) ∧
       Odd (univ.filter fun i : Fin 8 ↦ x.1 i < 0).card)) :
    dotProductSetFinset x e8Set =
      {-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2), 1 / Real.sqrt 2} := by
  rcases exists_signedPerm_e8Dual_aux hx with ⟨σ, ε, hε, h | h | h⟩ <;>
    rw [← dotProductSetFinset_signedPerm hε x, h]
  · exact dotProductSetFinset_e8DualX1
  · exact dotProductSetFinset_e8DualX2
  · exact dotProductSetFinset_e8DualX3
/-- Dot-product spectrum $D(x, \overline{\omega}_{240}) = \{-1/\sqrt{2}, -1/(2\sqrt{2}), 0,
1/(2\sqrt{2}), 1/\sqrt{2}\}$ for every $x \in \overline{\omega}_{2160}$. -/
theorem dotProductSetFinset_e8Set_of_mem_e8DualSet {x : UnitSphere 7} :
    x ∈ e8DualSet → dotProductSetFinset x e8Set =
      {-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2), 1 / Real.sqrt 2} := by
  rw [mem_e8DualSet_iff]; exact dotProductSetFinset_e8Set_of_mem_e8Dual_aux

/-! ### 2. Lemma 7.1 (`E_8`): Minimum Dot-Product Cardinality and Equality Locus -/

private lemma mem_dot_e8Type1_abs_lt (x : UnitSphere 7) {i j : Fin 8} (hlt : i < j)
    (s₁ s₂ : Bool) :
    ((if s₁ then -|x.1 i| else |x.1 i|) + (if s₂ then -|x.1 j| else |x.1 j|)) / Real.sqrt 2 ∈
      dotProductSetFinset x e8Set := by
  let a := xor s₁ (decide (x.1 i < 0)); let b := xor s₂ (decide (x.1 j < 0))
  have hmul (r : ℝ) (s : Bool) :
      (if xor s (decide (r < 0)) then (-1 : ℝ) else 1) * r = if s then -|r| else |r| := by
    by_cases hr : r < 0 <;> cases s <;> simp [hr, abs_of_neg, abs_of_nonneg (not_lt.mp hr)]
  refine mem_dot_t1 hlt a b ?_
  have hterm (k : Fin 8) :
      (e8Type1Point (⟨(i, j), hlt⟩, a, b)).1 k * x.1 k =
        (if k = i then (if s₁ then -|x.1 i| else |x.1 i|) / Real.sqrt 2 else 0) +
        (if k = j then (if s₂ then -|x.1 j| else |x.1 j|) / Real.sqrt 2 else 0) := by
    rw [e8Type1Point_split hlt]; by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, hlt.ne, add_zero, div_mul_eq_mul_div]; rw [hmul]
    · by_cases hkj : k = j
      · subst hkj; simp only [hki, ↓reduceIte, zero_add, div_mul_eq_mul_div]; rw [hmul]
      · simp only [hki, hkj, ↓reduceIte, add_zero, zero_mul]
  rw [PiLp.inner_apply]; simp_rw [RCLike.inner_apply, conj_trivial, hterm, sum_add_distrib,
    sum_ite_eq']; simp only [mem_univ, ↓reduceIte]; ring
private lemma mem_dot1_eq {x : UnitSphere 7} {i j : Fin 8} (hij : i ≠ j) (s₁ s₂ : Bool) {r : ℝ}
    (hr : (if s₁ then -|x.1 i| else |x.1 i|) + (if s₂ then -|x.1 j| else |x.1 j|) = r) :
    r / Real.sqrt 2 ∈ dotProductSetFinset x e8Set := by
  rw [← hr]; rcases lt_or_gt_of_ne hij with h | h
  · exact mem_dot_e8Type1_abs_lt x h s₁ s₂
  · rw [add_comm]; exact mem_dot_e8Type1_abs_lt x h s₂ s₁
private lemma mem_dot1_pair {x : UnitSphere 7} {i j : Fin 8} (hij : i ≠ j) {u v : ℝ}
    (hi : |x.1 i| = u) (hj : |x.1 j| = v) :
    (-(u + v)) / Real.sqrt 2 ∈ dotProductSetFinset x e8Set ∧
    (-(u - v)) / Real.sqrt 2 ∈ dotProductSetFinset x e8Set ∧
    (u - v) / Real.sqrt 2 ∈ dotProductSetFinset x e8Set ∧
    (u + v) / Real.sqrt 2 ∈ dotProductSetFinset x e8Set :=
  ⟨mem_dot1_eq hij true true (by simp only [hi, hj, ↓reduceIte]; ring),
   mem_dot1_eq hij true false (by simp only [hi, hj, ↓reduceIte, Bool.false_eq_true]; ring),
   mem_dot1_eq hij false true (by simp only [hi, hj, ↓reduceIte, Bool.false_eq_true]; ring),
   mem_dot1_eq hij false false (by simp only [hi, hj, ↓reduceIte, Bool.false_eq_true])⟩
private lemma six_lt_false {x : UnitSphere 7}
    (h5 : (e8Set.image fun y : UnitSphere 7 ↦ ⟪x.1, y.1⟫).card ≤ 5) {a b c d e f : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (ha : a ∈ dotProductSetFinset x e8Set) (hb : b ∈ dotProductSetFinset x e8Set)
    (hc : c ∈ dotProductSetFinset x e8Set) (hd : d ∈ dotProductSetFinset x e8Set)
    (he : e ∈ dotProductSetFinset x e8Set) (hf : f ∈ dotProductSetFinset x e8Set) : False := by
  rw [mem_dotProductSetFinset_iff] at ha hb hc hd he hf
  have hsub : ({a, b, c, d, e, f} : Finset ℝ) ⊆
      e8Set.image fun y : UnitSphere 7 ↦ ⟪x.1, y.1⟫ := fun t ht ↦ by
    rcases (by simpa only [mem_insert, mem_singleton] using ht :
        t = a ∨ t = b ∨ t = c ∨ t = d ∨ t = e ∨ t = f) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
      [obtain ⟨y, hy, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb; obtain ⟨y, hy, rfl⟩ := hc;
       obtain ⟨y, hy, rfl⟩ := hd; obtain ⟨y, hy, rfl⟩ := he; obtain ⟨y, hy, rfl⟩ := hf] <;>
      exact mem_image_of_mem _ hy
  have hc6 : ({a, b, c, d, e, f} : Finset ℝ).card = 6 := by
    rw [card_insert_of_notMem
        (by simp only [mem_insert, mem_singleton]; rintro (h | h | h | h | h) <;> linarith),
      card_insert_of_notMem
        (by simp only [mem_insert, mem_singleton]; rintro (h | h | h | h) <;> linarith),
      card_insert_of_notMem
        (by simp only [mem_insert, mem_singleton]; rintro (h | h | h) <;> linarith),
      card_insert_of_notMem
        (by simp only [mem_insert, mem_singleton]; rintro (h | h) <;> linarith),
      card_insert_of_notMem (by simp only [mem_singleton]; linarith), card_singleton]
  linarith [card_le_card hsub]
private lemma six_div_false {x : UnitSphere 7}
    (h5 : (e8Set.image fun y : UnitSphere 7 ↦ ⟪x.1, y.1⟫).card ≤ 5) (a b c d e f : ℝ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (ha : a / Real.sqrt 2 ∈ dotProductSetFinset x e8Set)
    (hb : b / Real.sqrt 2 ∈ dotProductSetFinset x e8Set)
    (hc : c / Real.sqrt 2 ∈ dotProductSetFinset x e8Set)
    (hd : d / Real.sqrt 2 ∈ dotProductSetFinset x e8Set)
    (he : e / Real.sqrt 2 ∈ dotProductSetFinset x e8Set)
    (hf : f / Real.sqrt 2 ∈ dotProductSetFinset x e8Set) : False := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact six_lt_false h5 (div_lt_div_of_pos_right hab hs) (div_lt_div_of_pos_right hbc hs)
    (div_lt_div_of_pos_right hcd hs) (div_lt_div_of_pos_right hde hs)
    (div_lt_div_of_pos_right hef hs) ha hb hc hd he hf
private lemma inner_e8Type2_eq_sum_abs {x : UnitSphere 7} {f : EvenBoolVec8}
    (hf : ∀ i : Fin 8, x.1 i ≠ 0 → f.1 i = decide (x.1 i < 0)) :
    ⟪x.1, (e8Type2Point f).1⟫ = (∑ i : Fin 8, |x.1 i|) / (2 * Real.sqrt 2) := by
  have hterm (i : Fin 8) : (e8Type2Point f).1 i * x.1 i = |x.1 i| / (2 * Real.sqrt 2) := by
    rw [e8Type2Point_apply]; by_cases hi : x.1 i = 0
    · simp [hi]
    · rw [hf i hi, show (if decide (x.1 i < 0) = true then (-1 : ℝ) else 1) *
          (1 / (2 * Real.sqrt 2)) * x.1 i = ((if decide (x.1 i < 0) = true then (-1 : ℝ) else 1) *
            x.1 i) / (2 * Real.sqrt 2) by ring, abs_eq_sgn_mul]
  rw [PiLp.inner_apply]; simp_rw [RCLike.inner_apply, conj_trivial, hterm, ← sum_div]
private lemma mem_dot_e8Type2_flip {x : UnitSphere 7}
    (hx : ∀ i, |x.1 i| = 1 / (2 * Real.sqrt 2))
    (hodd : Odd (univ.filter fun i : Fin 8 ↦ x.1 i < 0).card) {A : Finset (Fin 8)}
    (hA : Odd A.card) : (4 - (A.card : ℝ)) / 4 ∈ dotProductSetFinset x e8Set := by
  let B := univ.filter fun i : Fin 8 ↦ x.1 i < 0
  let f : Fin 8 → Bool := fun i ↦ xor (decide (x.1 i < 0)) (decide (i ∈ A))
  have hsymm : (univ.filter fun i : Fin 8 ↦ f i = true) = symmDiff B A := by
    ext i; simp only [mem_filter, mem_univ, true_and, f, B, mem_symmDiff]
    by_cases h1 : x.1 i < 0 <;> by_cases h2 : i ∈ A <;> simp [h1, h2]
  have hε : Even (univ.filter fun i : Fin 8 ↦ f i = true).card := by
    rw [hsymm]; exact parity_symmDiff (Or.inr ⟨hodd, hA⟩)
  refine mem_dot_t2 ⟨f, hε⟩ ?_
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hterm (i : Fin 8) : (e8Type2Point ⟨f, hε⟩).1 i * x.1 i =
      (1 / 8 : ℝ) - if i ∈ A then (1 / 4 : ℝ) else 0 := by
    rw [e8Type2Point_apply]
    have hmul : (if f i then (-1 : ℝ) else 1) * x.1 i =
        if i ∈ A then -|x.1 i| else |x.1 i| := by
      by_cases hxi : x.1 i < 0 <;> by_cases hiA : i ∈ A <;>
        simp [f, hxi, hiA, abs_of_neg, abs_of_nonneg (not_lt.mp hxi)]
    calc ((if f i then (-1 : ℝ) else 1) * (1 / (2 * Real.sqrt 2))) * x.1 i
        = ((if f i then (-1 : ℝ) else 1) * x.1 i) * (1 / (2 * Real.sqrt 2)) := by ring
      _ = (if i ∈ A then -|x.1 i| else |x.1 i|) * (1 / (2 * Real.sqrt 2)) := by rw [hmul]
      _ = (1 / 8 : ℝ) - if i ∈ A then (1 / 4 : ℝ) else 0 := by
          split_ifs <;> rw [hx i] <;> field_simp <;> rw [hs2sq] <;> ring
  rw [PiLp.inner_apply]; simp_rw [RCLike.inner_apply, conj_trivial, hterm, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, sum_ite_mem, univ_inter]; norm_num; ring
private lemma e8_five_two_pos {x : UnitSphere 7}
    (h5 : (e8Set.image fun y : UnitSphere 7 ↦ ⟪x.1, y.1⟫).card ≤ 5)
    (hxnorm : ∑ i : Fin 8, (x.1 i) ^ 2 = 1) {b a : ℝ} (hbpos : 0 < b) (hba : b < a)
    (ib0 ia0 : Fin 8) (hib0 : |x.1 ib0| = b) (hia0 : |x.1 ia0| = a)
    (hmem : ∀ i : Fin 8, |x.1 i| = b ∨ |x.1 i| = a) :
    (∃ i : Fin 8, |x.1 i| = 3 / 4 ∧ ∀ k : Fin 8, k ≠ i → |x.1 k| = 1 / 4) ∧
      Odd (univ.filter fun i : Fin 8 ↦ x.1 i < 0).card := by
  let Sa := univ.filter fun i : Fin 8 ↦ |x.1 i| = a
  by_cases hSa2 : 2 ≤ Sa.card
  · exfalso; rcases one_lt_card.mp hSa2 with ⟨i₁, hi₁, i₂, hi₂, hi12⟩
    have hi₁' : |x.1 i₁| = a := (mem_filter.mp hi₁).2
    have hi₂' : |x.1 i₂| = a := (mem_filter.mp hi₂).2
    have pa := mem_dot1_pair hi12 hi₁' hi₂'
    have pb := mem_dot1_pair (fun h ↦ by linarith [h ▸ hi₁'] : i₁ ≠ ib0) hi₁' hib0
    exact six_div_false h5 (-(a + a)) (-(a + b)) (-(a - b)) (a - b) (a + b) (a + a)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      pa.1 pb.1 pb.2.1 pb.2.2.1 pb.2.2.2 pa.2.2.2
  · have hSapos : 0 < Sa.card := card_pos.mpr ⟨ia0, mem_filter.mpr ⟨mem_univ _, hia0⟩⟩
    rcases card_eq_one.mp (by omega : Sa.card = 1) with ⟨i₀, hSi₀⟩
    have hi₀ : |x.1 i₀| = a := (mem_filter.mp (show i₀ ∈ Sa by rw [hSi₀]; simp)).2
    have hother (k : Fin 8) (hk : k ≠ i₀) : |x.1 k| = b := (hmem k).resolve_right fun h ↦
      hk (by have hkS : k ∈ Sa := mem_filter.mpr ⟨mem_univ _, h⟩
             rw [hSi₀, mem_singleton] at hkS; exact hkS)
    have h2 : 2 ≤ (univ.erase i₀).card := by rw [card_erase_of_mem (mem_univ _)]; simp
    rcases one_lt_card.mp h2 with ⟨k₁, hk₁, k₂, hk₂, hk12⟩
    have hk₁0 : k₁ ≠ i₀ := ne_of_mem_erase hk₁
    have hk₁b : |x.1 k₁| = b := hother k₁ hk₁0
    have hk₂b : |x.1 k₂| = b := hother k₂ (ne_of_mem_erase hk₂)
    by_cases ha3b : a = 3 * b
    · have hsq : a ^ 2 + 7 * b ^ 2 = 1 := by
        have hsum : ∑ i : Fin 8, (x.1 i) ^ 2 = a ^ 2 + 7 * b ^ 2 := by
          rw [← add_sum_erase _ _ (mem_univ i₀), ← sq_abs (x.1 i₀), hi₀,
            sum_congr rfl fun k hk ↦ by rw [← sq_abs, hother k (ne_of_mem_erase hk)],
            sum_const, card_erase_of_mem (mem_univ _)]; norm_num
        linarith
      have hb14 : b = 1 / 4 :=
        (sq_eq_sq₀ hbpos.le (by norm_num)).mp (by rw [ha3b] at hsq; linarith)
      have hi₀' : |x.1 i₀| = 3 / 4 := hi₀.trans (by rw [ha3b, hb14]; norm_num)
      have hother' (k : Fin 8) (hk : k ≠ i₀) : |x.1 k| = 1 / 4 := (hother k hk).trans hb14
      by_cases hodd : Odd (univ.filter fun i : Fin 8 ↦ x.1 i < 0).card
      · exact ⟨⟨i₀, hi₀', hother'⟩, hodd⟩
      · exfalso; have hev := Nat.not_odd_iff_even.mp hodd
        let zf : EvenBoolVec8 := ⟨fun i ↦ decide (x.1 i < 0), by simpa using hev⟩
        have hzval : ⟪x.1, (e8Type2Point zf).1⟫ = (5 / 4 : ℝ) / Real.sqrt 2 := by
          rw [inner_e8Type2_eq_sum_abs (fun _ _ ↦ rfl), ← add_sum_erase _ _ (mem_univ i₀), hi₀',
            sum_congr rfl fun k hk ↦ hother' k (ne_of_mem_erase hk), sum_const,
            card_erase_of_mem (mem_univ _)]; norm_num; ring
        have p1 := mem_dot1_pair hk₁0.symm hi₀' (hother' k₁ hk₁0)
        have p2 := mem_dot1_pair hk12 (hother' k₁ hk₁0) (hother' k₂ (ne_of_mem_erase hk₂))
        exact six_div_false h5 (-1) (-1 / 2) 0 (1 / 2) 1 (5 / 4) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by convert p1.1 using 2; norm_num) (by convert p2.1 using 2; norm_num)
          (by convert p2.2.1 using 2; norm_num) (by convert p2.2.2.2 using 2; norm_num)
          (by convert p1.2.2.2 using 2; norm_num) (mem_dot_t2 zf hzval)
    · exfalso; have p1 := mem_dot1_pair hk₁0.symm hi₀ hk₁b
      have p2 := mem_dot1_pair hk12 hk₁b hk₂b
      rcases lt_or_gt_of_ne ha3b with hlt | hgt
      · exact six_div_false h5 (-(a + b)) (-(b + b)) (-(a - b)) (a - b) (b + b) (a + b)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          p1.1 p2.1 p1.2.1 p1.2.2.1 p2.2.2.2 p1.2.2.2
      · exact six_div_false h5 (-(a + b)) (-(a - b)) (-(b + b)) (b + b) (a - b) (a + b)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          p1.1 p1.2.1 p2.1 p2.2.2.2 p1.2.2.1 p1.2.2.2
private lemma e8_five_two_zero {x : UnitSphere 7}
    (h5 : (e8Set.image fun y : UnitSphere 7 ↦ ⟪x.1, y.1⟫).card ≤ 5)
    (hxnorm : ∑ i : Fin 8, (x.1 i) ^ 2 = 1) {a : ℝ} (hapos : 0 < a)
    (ib0 ia0 : Fin 8) (hib0 : |x.1 ib0| = 0) (hia0 : |x.1 ia0| = a)
    (hmem : ∀ i : Fin 8, |x.1 i| = 0 ∨ |x.1 i| = a) :
    (∃ S : Finset (Fin 8), S.card = 4 ∧ (∀ i ∈ S, |x.1 i| = 1 / 2) ∧ (∀ i ∉ S, x.1 i = 0)) ∨
    (∃ i : Fin 8, |x.1 i| = 1 ∧ ∀ k : Fin 8, k ≠ i → x.1 k = 0) ∨
    (∃ i j : Fin 8, i ≠ j ∧ |x.1 i| = 1 / Real.sqrt 2 ∧ |x.1 j| = 1 / Real.sqrt 2 ∧
      ∀ k : Fin 8, k ≠ i → k ≠ j → x.1 k = 0) := by
  let S := univ.filter fun i : Fin 8 ↦ x.1 i ≠ 0
  have hinS (i : Fin 8) (hi : i ∈ S) : |x.1 i| = a :=
    (hmem i).resolve_left fun h ↦ (mem_filter.mp hi).2 (abs_eq_zero.mp h)
  have houtS (i : Fin 8) (hi : i ∉ S) : x.1 i = 0 := by simpa [S] using hi
  have hka : (S.card : ℝ) * a ^ 2 = 1 := by
    have hsum : ∑ i : Fin 8, (x.1 i) ^ 2 = (S.card : ℝ) * a ^ 2 := by
      rw [← sum_subset (subset_univ S) (fun i _ hi ↦ by simp [houtS i hi]),
        sum_congr rfl fun i hi ↦ by rw [← sq_abs, hinS i hi], sum_const, nsmul_eq_mul]
    linarith
  have hSpos : 1 ≤ S.card := card_pos.mpr
    ⟨ia0, mem_filter.mpr ⟨mem_univ _, fun h0 ↦ by rw [h0, abs_zero] at hia0; linarith⟩⟩
  have hj0 : ib0 ∉ S := by simp [S, abs_eq_zero.mp hib0]
  have hSle7 : S.card ≤ 7 := (card_le_card (fun i hi ↦
    mem_erase.mpr ⟨fun h ↦ hj0 (h ▸ hi), mem_univ _⟩ : S ⊆ univ.erase ib0)).trans (by simp)
  by_cases hk1 : S.card = 1
  · have ha1 : a = 1 :=
      (sq_eq_sq₀ hapos.le zero_le_one).mp (by rw [hk1] at hka; simpa using hka)
    rcases card_eq_one.mp hk1 with ⟨i₀, hSi₀⟩
    exact Or.inr (Or.inl ⟨i₀, (hinS i₀ (by rw [hSi₀]; simp)).trans ha1,
      fun k hk ↦ houtS k (by rw [hSi₀]; simp [hk])⟩)
  · by_cases hk2 : S.card = 2
    · have ha2 : a = 1 / Real.sqrt 2 := (sq_eq_sq₀ hapos.le (by positivity)).mp (by
        rw [hk2, Nat.cast_ofNat] at hka
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; linarith)
      rcases card_eq_two.mp hk2 with ⟨i₁, i₂, hi12, hSi⟩
      exact Or.inr (Or.inr ⟨i₁, i₂, hi12, (hinS i₁ (by rw [hSi]; simp)).trans ha2,
        (hinS i₂ (by rw [hSi]; simp)).trans ha2,
        fun k h1 h2 ↦ houtS k (by rw [hSi]; simp [h1, h2])⟩)
    · by_cases hk4 : S.card = 4
      · have ha4 : a = 1 / 2 :=
          (sq_eq_sq₀ hapos.le (by norm_num)).mp (by rw [hk4, Nat.cast_ofNat] at hka; linarith)
        exact Or.inl ⟨S, hk4, fun i hi ↦ (hinS i hi).trans ha4, houtS⟩
      · exfalso; rcases one_lt_card.mp (by omega : 2 ≤ S.card) with ⟨i₁, hi₁, i₂, hi₂, hi12⟩
        let A := S.filter fun i ↦ x.1 i < 0
        let B := if Odd A.card then insert ib0 A else A
        let f : Fin 8 → Bool := fun i ↦ decide (i ∈ B)
        have hε : Even (univ.filter fun i : Fin 8 ↦ f i = true).card :=
          even_insert_parity fun h ↦ hj0 (mem_filter.mp h).1
        have hzval :
            ⟪x.1, (e8Type2Point ⟨f, hε⟩).1⟫ = ((S.card : ℝ) * a / 2) / Real.sqrt 2 := by
          have hf (i : Fin 8) (hi : x.1 i ≠ 0) : f i = decide (x.1 i < 0) := by
            have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
            have hne : i ≠ ib0 := fun h ↦ hj0 (h ▸ hiS)
            dsimp [f, B]; split_ifs <;> simp [A, hiS, hne]
          rw [inner_e8Type2_eq_sum_abs hf, ← sum_subset (subset_univ S) (fun i _ hi ↦ by
            simp [houtS i hi]), sum_congr rfl fun i hi ↦ hinS i hi, sum_const, nsmul_eq_mul]
          ring
        have p1 := mem_dot1_pair hi12 (hinS i₁ hi₁) (hinS i₂ hi₂)
        have p2 := mem_dot1_pair (fun h ↦ hj0 (h ▸ hi₁) : i₁ ≠ ib0) (hinS i₁ hi₁) hib0
        have hzmem' : ((S.card : ℝ) * a / 2) / Real.sqrt 2 ∈ dotProductSetFinset x e8Set :=
          mem_dot_t2 ⟨f, hε⟩ hzval
        rcases (show S.card = 3 ∨ (S.card = 5 ∨ S.card = 6 ∨ S.card = 7) by omega) with h3 | h567
        · exact six_div_false h5 (-(a + a)) (-a) 0 a (3 * a / 2) (a + a) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) p1.1
            (by convert p2.1 using 2; ring) (by convert p1.2.1 using 2; ring)
            (by convert p2.2.2.2 using 2; ring) (by simpa [h3] using hzmem') p1.2.2.2
        · have hk5 : (5 : ℝ) ≤ S.card := by rcases h567 with h | h | h <;> rw [h] <;> norm_num
          have haa : a + a < (S.card : ℝ) * a / 2 := by
            have : 5 * a ≤ (S.card : ℝ) * a := mul_le_mul_of_nonneg_right hk5 hapos.le; linarith
          exact six_div_false h5 (-(a + a)) (-a) 0 a (a + a) ((S.card : ℝ) * a / 2)
            (by linarith) (by linarith) (by linarith) (by linarith) haa
            p1.1 (by convert p2.1 using 2; ring) (by convert p1.2.1 using 2; ring)
            (by convert p2.2.2.2 using 2; ring) p1.2.2.2 hzmem'
private lemma card_dotProduct_image_e8Set_le_five_imp_aux (x : UnitSphere 7)
    (h5 : (e8Set.image fun y : UnitSphere 7 ↦ ⟪x.1, y.1⟫).card ≤ 5) :
    ((∃ S : Finset (Fin 8), S.card = 4 ∧ (∀ i ∈ S, |x.1 i| = 1 / 2) ∧ (∀ i ∉ S, x.1 i = 0)) ∨
     (∃ i : Fin 8, |x.1 i| = 1 ∧ ∀ k : Fin 8, k ≠ i → x.1 k = 0) ∨
     ((∃ i : Fin 8, |x.1 i| = 3 / 4 ∧ ∀ k : Fin 8, k ≠ i → |x.1 k| = 1 / 4) ∧
      Odd (univ.filter fun i : Fin 8 ↦ x.1 i < 0).card)) ∨
    ((∃ i j : Fin 8, i ≠ j ∧ |x.1 i| = 1 / Real.sqrt 2 ∧ |x.1 j| = 1 / Real.sqrt 2 ∧
      ∀ k : Fin 8, k ≠ i → k ≠ j → x.1 k = 0) ∨
     ((∀ i : Fin 8, |x.1 i| = 1 / (2 * Real.sqrt 2)) ∧
      Even (univ.filter fun i : Fin 8 ↦ x.1 i < 0).card)) := by
  have hxnorm : ∑ i : Fin 8, (x.1 i) ^ 2 = 1 := by
    have hsq : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsq
  let T : Finset ℝ := univ.image fun i : Fin 8 ↦ |x.1 i|
  have hTne : T.Nonempty := ⟨|x.1 0|, mem_image_of_mem _ (mem_univ 0)⟩
  by_cases hT3 : 3 ≤ T.card
  · exfalso; let c := T.min' hTne; let T₁ := T.erase c
    have hT₁ : T₁.Nonempty := card_pos.mp (by
      dsimp [T₁]; rw [card_erase_of_mem (T.min'_mem hTne)]; omega)
    let b := T₁.min' hT₁; let T₂ := T₁.erase b
    have hT₂ : T₂.Nonempty := card_pos.mp (by
      dsimp [T₂]; rw [card_erase_of_mem (T₁.min'_mem hT₁), card_erase_of_mem (T.min'_mem hTne)]
      omega)
    rcases hT₂ with ⟨a, haT₂⟩; have hbT₁ : b ∈ T₁ := T₁.min'_mem hT₁
    have hcb : c < b :=
      lt_of_le_of_ne (T.min'_le b (mem_of_mem_erase hbT₁)) (ne_of_mem_erase hbT₁).symm
    have hba : b < a :=
      lt_of_le_of_ne (T₁.min'_le a (mem_of_mem_erase haT₂)) (ne_of_mem_erase haT₂).symm
    rcases mem_image.mp (T.min'_mem hTne) with ⟨ic, -, hic⟩
    rcases mem_image.mp (mem_of_mem_erase hbT₁) with ⟨ib, -, hib⟩
    rcases mem_image.mp (mem_of_mem_erase (mem_of_mem_erase haT₂)) with ⟨ia, -, hia⟩
    have hc0 : 0 ≤ c := by change 0 ≤ T.min' hTne; rw [← hic]; exact abs_nonneg _
    have p1 := mem_dot1_pair (fun h ↦ by linarith [h ▸ hia] : ia ≠ ib) hia hib
    have p2 := mem_dot1_pair (fun h ↦ by linarith [h ▸ hia] : ia ≠ ic) hia hic
    have p3 := mem_dot1_pair (fun h ↦ by linarith [h ▸ hib] : ib ≠ ic) hib hic
    exact six_div_false h5 (-(a + b)) (-(a + c)) (-(b + c)) (b + c) (a + c) (a + b)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      p1.1 p2.1 p3.1 p3.2.2.2 p2.2.2.2 p1.2.2.2
  · rcases Nat.lt_or_eq_of_le (by omega : T.card ≤ 2) with hT1 | hT2
    · rcases card_eq_one.mp (by have := card_pos.mpr hTne; omega : T.card = 1) with ⟨a, hTa⟩
      have habs (i : Fin 8) : |x.1 i| = a := by
        have hi : |x.1 i| ∈ T := mem_image_of_mem _ (mem_univ i); rwa [hTa, mem_singleton] at hi
      have h8 : 8 * a ^ 2 = 1 := by
        have hsum : ∑ i : Fin 8, (x.1 i) ^ 2 = ∑ _i : Fin 8, a ^ 2 :=
          sum_congr rfl fun i _ ↦ by rw [← sq_abs, habs i]
        rw [← hxnorm, hsum]; simp
      have ha : a = 1 / (2 * Real.sqrt 2) :=
        (sq_eq_sq₀ (habs 0 ▸ abs_nonneg _) (by positivity)).mp
          (by rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
      have habs' (i : Fin 8) : |x.1 i| = 1 / (2 * Real.sqrt 2) := (habs i).trans ha
      by_cases hev : Even (univ.filter fun i : Fin 8 ↦ x.1 i < 0).card
      · exact Or.inr (Or.inr ⟨habs', hev⟩)
      · exfalso; have hodd := Nat.not_even_iff_odd.mp hev
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hm12 : (-1 / 2 : ℝ) ∈ dotProductSetFinset x e8Set := by
          convert mem_dot1_eq (by decide : (0 : Fin 8) ≠ 1) true true
            (by rw [habs' 0, habs' 1]; ring : -|x.1 0| + -|x.1 1| = -(1 / Real.sqrt 2)) using 1
          field_simp; rw [hs2]
        have hp12 : (1 / 2 : ℝ) ∈ dotProductSetFinset x e8Set := by
          convert mem_dot1_eq (by decide : (0 : Fin 8) ≠ 1) false false
            (by rw [habs' 0, habs' 1]; ring : |x.1 0| + |x.1 1| = 1 / Real.sqrt 2) using 1
          field_simp; rw [hs2]
        exact six_lt_false h5 (a := -3 / 4) (b := -1 / 2) (c := -1 / 4) (d := 1 / 4) (e := 1 / 2)
          (f := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by convert mem_dot_e8Type2_flip habs' hodd (A := {0, 1, 2, 3, 4, 5, 6}) (by decide)
              using 1; norm_num)
          hm12
          (by convert mem_dot_e8Type2_flip habs' hodd (A := {0, 1, 2, 3, 4}) (by decide) using 1
              norm_num)
          (by convert mem_dot_e8Type2_flip habs' hodd (A := {0, 1, 2}) (by decide) using 1
              norm_num)
          hp12
          (by convert mem_dot_e8Type2_flip habs' hodd (A := {0}) (by decide) using 1; norm_num)
    · rcases card_eq_two.mp hT2 with ⟨b, a, hne, hTba⟩
      wlog hba : b < a generalizing b a
      · exact this a b hne.symm (by rw [hTba, pair_comm])
          (lt_of_le_of_ne (not_lt.mp hba) hne.symm)
      rcases mem_image.mp (hTba ▸ mem_insert_self b {a}) with ⟨ib0, -, hib0⟩
      rcases mem_image.mp (hTba ▸ mem_insert_of_mem (mem_singleton_self a)) with ⟨ia0, -, hia0⟩
      have hb0 : 0 ≤ b := hib0 ▸ abs_nonneg _
      have hmem (i : Fin 8) : |x.1 i| = b ∨ |x.1 i| = a := by
        have hi : |x.1 i| ∈ T := mem_image_of_mem _ (mem_univ i)
        rwa [hTba, mem_insert, mem_singleton] at hi
      by_cases hbpos : 0 < b
      · exact Or.inl (Or.inr (Or.inr
          (e8_five_two_pos h5 hxnorm hbpos hba ib0 ia0 hib0 hia0 hmem)))
      · have hb : b = 0 := by linarith
        rcases e8_five_two_zero h5 hxnorm (by linarith) ib0 ia0 (hib0.trans hb) hia0
          (fun i ↦ by rcases hmem i with h | h <;> [exact Or.inl (h.trans hb); exact Or.inr h])
          with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
private lemma card_image_e8Set_of_eq {x : UnitSphere 7} {S : Finset ℝ} (hS5 : S.card = 5)
    (hS : dotProductSetFinset x e8Set = (S : Set ℝ)) :
    (e8Set.image fun y : UnitSphere 7 ↦ ⟪x.1, y.1⟫).card = 5 := by
  rw [← hS5]; congr 1; ext t
  simpa only [mem_coe, mem_image, mem_dotProductSetFinset_iff] using (Set.ext_iff.mp hS t)
/-- The five dot-product nodes between $\overline{\omega}_{2160}$ and $\overline{\omega}_{240}$
in strictly increasing order. -/
def e8DualDotNodes : Fin 5 → ℝ :=
  ![-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2), 1 / Real.sqrt 2]
/-- Definitional unfolding of `e8DualDotNodes`. -/
theorem e8DualDotNodes_def :
    e8DualDotNodes = ![-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2),
      1 / Real.sqrt 2] := by rfl
/-- The dot-product nodes `e8DualDotNodes` are strictly increasing. -/
theorem e8DualDotNodes_strictMono : StrictMono e8DualDotNodes := by
  have ht : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have heq : e8DualDotNodes = ![-(1 / Real.sqrt 2), -(1 / Real.sqrt 2) / 2, 0,
      (1 / Real.sqrt 2) / 2, 1 / Real.sqrt 2] := by
    ext i; fin_cases i <;> simp [e8DualDotNodes] <;> ring
  rw [heq]; intro i j hij; fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | (dsimp; linarith)
private lemma mem_range_e8DualDotNodes (t : ℝ) :
    (∃ i : Fin 5, e8DualDotNodes i = t) ↔
      t ∈ ({-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2),
        1 / Real.sqrt 2} : Set ℝ) := by
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e8DualDotNodes]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
private lemma card_e8Dual_five :
    ({-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2),
      1 / Real.sqrt 2} : Finset ℝ).card = 5 := by
  have heq : ({-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2),
      1 / Real.sqrt 2} : Finset ℝ) = univ.image e8DualDotNodes := by
    ext t
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using (mem_range_e8DualDotNodes t).symm
  rw [heq, card_image_of_injective _ e8DualDotNodes_strictMono.injective, card_univ,
    Fintype.card_fin]
private lemma card_image_eq_five_of_cases {x : UnitSphere 7}
    (hx : ((∃ S : Finset (Fin 8), S.card = 4 ∧ (∀ i ∈ S, |x.1 i| = 1 / 2) ∧
        (∀ i ∉ S, x.1 i = 0)) ∨
      (∃ i : Fin 8, |x.1 i| = 1 ∧ ∀ k : Fin 8, k ≠ i → x.1 k = 0) ∨
      ((∃ i : Fin 8, |x.1 i| = 3 / 4 ∧ ∀ k : Fin 8, k ≠ i → |x.1 k| = 1 / 4) ∧
       Odd (univ.filter fun i : Fin 8 ↦ x.1 i < 0).card)) ∨ x ∈ e8Set) :
    (e8Set.image fun y : UnitSphere 7 ↦ ⟪x.1, y.1⟫).card = 5 := by
  rcases hx with hx | hx
  · exact card_image_e8Set_of_eq card_e8Dual_five (by
      simpa only [coe_insert, coe_singleton] using
        dotProductSetFinset_e8Set_of_mem_e8Dual_aux hx)
  · exact card_image_e8Set_of_eq (by norm_num : ({-1, -1 / 2, 0, 1 / 2, 1} : Finset ℝ).card = 5)
      (by simpa only [coe_insert, coe_singleton] using dotProductSetFinset_e8Set_of_mem_e8Set hx)
/-- **Lemma 7.1** (`E_8`), lower bound: for every $x \in S^7$, $D(x, \overline{\omega}_{240})$
has at least five distinct elements. -/
theorem five_le_card_dotProduct_image_e8Set (x : UnitSphere 7) :
    5 ≤ (e8Set.image fun y : UnitSphere 7 ↦
      ⟪(x : EuclideanSpace ℝ (Fin 8)), (y : EuclideanSpace ℝ (Fin 8))⟫).card := by
  by_contra! hlt
  have hcard : (e8Set.image fun y : UnitSphere 7 ↦ ⟪x.1, y.1⟫).card = 5 :=
    card_image_eq_five_of_cases (by
      rcases card_dotProduct_image_e8Set_le_five_imp_aux x hlt.le with hx | hx
      · exact Or.inl hx
      · exact Or.inr ((mem_e8Set_iff x).mpr hx))
  omega
/-- **Lemma 7.1** (`E_8`), equality case: $D(x, \overline{\omega}_{240})$ has exactly five
distinct elements if and only if $x \in \overline{\omega}_{2160} \cup \overline{\omega}_{240}$. -/
theorem card_dotProduct_image_e8Set_eq_five_iff (x : UnitSphere 7) :
    (e8Set.image fun y : UnitSphere 7 ↦
      ⟪(x : EuclideanSpace ℝ (Fin 8)), (y : EuclideanSpace ℝ (Fin 8))⟫).card = 5 ↔
      x ∈ e8DualSet ∪ e8Set := by
  constructor
  · intro h; rw [mem_union, mem_e8DualSet_iff]
    rcases card_dotProduct_image_e8Set_le_five_imp_aux x h.le with hx | hx
    · exact Or.inl hx
    · exact Or.inr ((mem_e8Set_iff x).mpr hx)
  · rw [mem_union, mem_e8DualSet_iff]; exact card_image_eq_five_of_cases
private lemma coe_image_dot_e8Set (x : UnitSphere 7) :
    ((e8Set.image fun y : UnitSphere 7 ↦
      ⟪(x : EuclideanSpace ℝ (Fin 8)), (y : EuclideanSpace ℝ (Fin 8))⟫ : Finset ℝ) : Set ℝ) =
      dotProductSetFinset x e8Set := by
  ext t; simp [dotProductSetFinset_def]
/-- **Lemma 7.1** (`E_8`, `Set.ncard` lower bound): for every $x \in S^7$,
$5 \le \mathrm{ncard}(D(x, \overline{\omega}_{240}))$. -/
theorem five_le_ncard_dotProductSetFinset_e8Set (x : UnitSphere 7) :
    5 ≤ (dotProductSetFinset x e8Set).ncard := by
  rw [← coe_image_dot_e8Set, Set.ncard_coe_finset]
  exact five_le_card_dotProduct_image_e8Set x
/-- **Lemma 7.1** (`E_8`, `Set.ncard` equality case):
$\mathrm{ncard}(D(x, \overline{\omega}_{240})) = 5$ if and only if
$x \in \overline{\omega}_{2160} \cup \overline{\omega}_{240}$. -/
theorem ncard_dotProductSetFinset_e8Set_eq_five_iff (x : UnitSphere 7) :
    (dotProductSetFinset x e8Set).ncard = 5 ↔ x ∈ e8DualSet ∪ e8Set := by
  rw [← coe_image_dot_e8Set, Set.ncard_coe_finset]
  exact card_dotProduct_image_e8Set_eq_five_iff x

/-! ### 3. Table 1 Index Set and Sum-of-Squares Verification -/

/-- Every odd integer $n \ge 1$ lies in the index set
$\mathcal{I}_7(\overline{\omega}_{240})$. -/
theorem odd_mem_indexSetFinset_e8Set {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    n ∈ indexSetFinset 7 e8Set := by
  rw [mem_indexSetFinset_iff]; refine ⟨hn, sum_eq_zero fun u hu ↦ ?_⟩
  rw [sum_e8Set_dotProduct hu (fun t ↦ (gegenbauerPoly 7 n).eval t)]
  have hneg (t : ℝ) : (gegenbauerPoly 7 n).eval (-t) = -(gegenbauerPoly 7 n).eval t := by
    rw [gegenbauerPoly_eval_neg, hodd.neg_one_pow]; ring
  have h0 : (gegenbauerPoly 7 n).eval 0 = 0 := by have := hneg 0; simp at this; linarith
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, hneg 1, hneg (1 / 2), h0]; ring
private abbrev gp7 (n : ℕ) : ℝ[X] := gegenbauerPoly 7 n
private lemma gp7_add2 (k : ℕ) (t : ℝ) :
    (gp7 (k + 2)).eval t = ((2 * (k : ℝ) + 8) / ((k : ℝ) + 7)) * t * (gp7 (k + 1)).eval t -
      (((k : ℝ) + 1) / ((k : ℝ) + 7)) * (gp7 k).eval t := by
  simp only [gp7, gegenbauerPoly_def, Polynomial.sphericalGegenbauerPoly_add_two, eval_sub,
    eval_mul, eval_C, eval_X]; push_cast; ring_nf
private lemma even_mem_indexSetFinset_e8Set {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    (hsum : 2 + 112 * (gp7 n).eval (1 / 2) + 126 * (gp7 n).eval 0 = 0) :
    n ∈ indexSetFinset 7 e8Set := by
  rw [mem_indexSetFinset_iff]; refine ⟨hn, sum_eq_zero fun u hu ↦ ?_⟩
  rw [sum_e8Set_dotProduct hu (fun t ↦ (gp7 n).eval t), show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    gp7, gegenbauerPoly_eval_neg, gegenbauerPoly_eval_neg,
    gegenbauerPoly_eval_one (by decide) n, heven.neg_one_pow]; linarith
/-- Table 1 index inclusion for $\overline{\omega}_{240}$:
$\{1,2,3,4,5,6,7,9,10\} \subseteq \mathcal{I}_7(\overline{\omega}_{240})$. -/
theorem indexSetFinset_e8Set_table1 :
    ({1, 2, 3, 4, 5, 6, 7, 9, 10} : Set ℕ) ⊆ indexSetFinset 7 e8Set := by
  have z0 : (gp7 0).eval 0 = 1 := by simp [gp7]
  have z2 : (gp7 2).eval 0 = -1 / 7 := by rw [gp7_add2 0, z0]; norm_num
  have z4 : (gp7 4).eval 0 = 1 / 21 := by rw [gp7_add2 2, z2]; norm_num
  have z6 : (gp7 6).eval 0 = -5 / 231 := by rw [gp7_add2 4, z4]; norm_num
  have z8 : (gp7 8).eval 0 = 5 / 429 := by rw [gp7_add2 6, z6]; norm_num
  have z10 : (gp7 10).eval 0 = -1 / 143 := by rw [gp7_add2 8, z8]; norm_num
  have h0 : (gp7 0).eval (1 / 2) = 1 := by simp [gp7]
  have h1 : (gp7 1).eval (1 / 2) = 1 / 2 := by simp [gp7]
  have h2 : (gp7 2).eval (1 / 2) = 1 / 7 := by rw [gp7_add2 0, h1, h0]; norm_num
  have h3 : (gp7 3).eval (1 / 2) = -1 / 28 := by rw [gp7_add2 1, h2, h1]; norm_num
  have h4 : (gp7 4).eval (1 / 2) = -1 / 14 := by rw [gp7_add2 2, h3, h2]; norm_num
  have h5 : (gp7 5).eval (1 / 2) = -1 / 28 := by rw [gp7_add2 3, h4, h3]; norm_num
  have h6 : (gp7 6).eval (1 / 2) = 1 / 154 := by rw [gp7_add2 4, h5, h4]; norm_num
  have h7 : (gp7 7).eval (1 / 2) = 1 / 44 := by rw [gp7_add2 5, h6, h5]; norm_num
  have h8 : (gp7 8).eval (1 / 2) = 2 / 143 := by rw [gp7_add2 6, h7, h6]; norm_num
  have h9 : (gp7 9).eval (1 / 2) = -2 / 1001 := by rw [gp7_add2 7, h8, h7]; norm_num
  have h10 : (gp7 10).eval (1 / 2) = -10 / 1001 := by rw [gp7_add2 8, h9, h8]; norm_num
  intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact odd_mem_indexSetFinset_e8Set (by decide) (by decide)
  · exact even_mem_indexSetFinset_e8Set (by decide) (by decide) (by rw [h2, z2]; norm_num)
  · exact odd_mem_indexSetFinset_e8Set (by decide) (by decide)
  · exact even_mem_indexSetFinset_e8Set (by decide) (by decide) (by rw [h4, z4]; norm_num)
  · exact odd_mem_indexSetFinset_e8Set (by decide) (by decide)
  · exact even_mem_indexSetFinset_e8Set (by decide) (by decide) (by rw [h6, z6]; norm_num)
  · exact odd_mem_indexSetFinset_e8Set (by decide) (by decide)
  · exact odd_mem_indexSetFinset_e8Set (by decide) (by decide)
  · exact even_mem_indexSetFinset_e8Set (by decide) (by decide) (by rw [h10, z10]; norm_num)

/-- Table 1 sharpness for $\overline{\omega}_{240}$:
$8 \notin \mathcal{I}_7(\overline{\omega}_{240})$. -/
theorem eight_not_mem_indexSetFinset_e8Set : 8 ∉ indexSetFinset 7 e8Set := by
  rw [mem_indexSetFinset_iff]; rintro ⟨-, hsum⟩
  have z0 : (gp7 0).eval 0 = 1 := by simp [gp7]
  have z2 : (gp7 2).eval 0 = -1 / 7 := by rw [gp7_add2 0, z0]; norm_num
  have z4 : (gp7 4).eval 0 = 1 / 21 := by rw [gp7_add2 2, z2]; norm_num
  have z6 : (gp7 6).eval 0 = -5 / 231 := by rw [gp7_add2 4, z4]; norm_num
  have z8 : (gp7 8).eval 0 = 5 / 429 := by rw [gp7_add2 6, z6]; norm_num
  have h0 : (gp7 0).eval (1 / 2) = 1 := by simp [gp7]
  have h1 : (gp7 1).eval (1 / 2) = 1 / 2 := by simp [gp7]
  have h2 : (gp7 2).eval (1 / 2) = 1 / 7 := by rw [gp7_add2 0, h1, h0]; norm_num
  have h3 : (gp7 3).eval (1 / 2) = -1 / 28 := by rw [gp7_add2 1, h2, h1]; norm_num
  have h4 : (gp7 4).eval (1 / 2) = -1 / 14 := by rw [gp7_add2 2, h3, h2]; norm_num
  have h5 : (gp7 5).eval (1 / 2) = -1 / 28 := by rw [gp7_add2 3, h4, h3]; norm_num
  have h6 : (gp7 6).eval (1 / 2) = 1 / 154 := by rw [gp7_add2 4, h5, h4]; norm_num
  have h7 : (gp7 7).eval (1 / 2) = 1 / 44 := by rw [gp7_add2 5, h6, h5]; norm_num
  have h8 : (gp7 8).eval (1 / 2) = 2 / 143 := by rw [gp7_add2 6, h7, h6]; norm_num
  have he8 : Even (8 : ℕ) := by decide
  have hterm : ∀ u ∈ e8Set, ∑ y ∈ e8Set, (gegenbauerPoly 7 8).eval ⟪u.1, y.1⟫ =
      (720 / 143 : ℝ) := fun u hu ↦ by
    rw [sum_e8Set_dotProduct hu (fun t ↦ (gp7 8).eval t), show (-1 / 2 : ℝ) = -(1 / 2) by ring,
      gp7, gegenbauerPoly_eval_neg, gegenbauerPoly_eval_neg,
      gegenbauerPoly_eval_one (by decide) 8, he8.neg_one_pow]
    rw [← gp7, h8, z8]; norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_e8Set, nsmul_eq_mul] at hsum
  norm_num at hsum
/-- Every node of `e8DualDotNodes` lies in the open interval $(-1, 1)$. -/
theorem e8DualDotNodes_mem_Ioo (i : Fin 5) : e8DualDotNodes i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hd : (Real.sqrt 2)⁻¹ < 1 := by simpa [one_div] using (div_lt_one (by linarith)).mpr h1
  have hd0 : 0 < (Real.sqrt 2)⁻¹ := by positivity
  fin_cases i <;> simp [e8DualDotNodes, Set.mem_Ioo, neg_div, one_div] <;>
    constructor <;> linarith
/-- The five nodes of `e8DualDotNodes` sum to zero. -/
theorem sum_e8DualDotNodes_eq_zero : ∑ i : Fin 5, e8DualDotNodes i = 0 := by
  rw [Fin.sum_univ_five]; simp [e8DualDotNodes]; ring
/-- Symmetry bound $\sum_{i=1}^5 t_i < t_5 / 2$ for `e8DualDotNodes`. -/
theorem sum_e8DualDotNodes_lt : ∑ i : Fin 5, e8DualDotNodes i < e8DualDotNodes 4 / 2 := by
  rw [sum_e8DualDotNodes_eq_zero]; simp [e8DualDotNodes]
/-- Exact sum of squares $\sum_{i=1}^5 t_i^2 = 5/4$ for `e8DualDotNodes`. -/
theorem sum_e8DualDotNodes_sq : ∑ i : Fin 5, e8DualDotNodes i ^ 2 = 5 / 4 := by
  rw [Fin.sum_univ_five]; simp [e8DualDotNodes, div_pow, mul_pow]; norm_num
/-- Sum-of-squares condition \eqref{sumsq} for `e8DualDotNodes`: $5/4 < 15/8$. -/
theorem sum_e8DualDotNodes_sumsq : ∑ i : Fin 5, e8DualDotNodes i ^ 2 < (15 / 8 : ℝ) := by
  rw [sum_e8DualDotNodes_sq]; norm_num
/-- Characterization of `e8DualSet` via containment in `Set.range e8DualDotNodes`. -/
theorem dotProductSetFinset_e8Set_subset_range_iff (x : UnitSphere 7) :
    dotProductSetFinset x e8Set ⊆ Set.range e8DualDotNodes ↔ x ∈ e8DualSet := by
  have hrange : Set.range e8DualDotNodes =
      {-1 / Real.sqrt 2, -1 / (2 * Real.sqrt 2), 0, 1 / (2 * Real.sqrt 2), 1 / Real.sqrt 2} := by
    ext t; exact mem_range_e8DualDotNodes t
  constructor
  · intro hsub; rw [mem_e8DualSet_iff]
    have himg : (e8Set.image fun y : UnitSphere 7 ↦ ⟪x.1, y.1⟫) ⊆
        univ.image e8DualDotNodes := by
      intro t ht; rcases mem_image.mp ht with ⟨y, hy, rfl⟩
      rcases hsub ((mem_dotProductSetFinset_iff _ _ _).mpr ⟨y, hy, rfl⟩) with ⟨k, hk⟩
      exact mem_image.mpr ⟨k, mem_univ k, hk⟩
    have hle5 : (e8Set.image fun y : UnitSphere 7 ↦ ⟪x.1, y.1⟫).card ≤ 5 :=
      (card_le_card himg).trans ((card_image_le).trans (by simp))
    rcases card_dotProduct_image_e8Set_le_five_imp_aux x hle5 with hx | hx
    · exact hx
    · exfalso; have h1 : (1 : ℝ) ∈ dotProductSetFinset x e8Set := by
        rw [dotProductSetFinset_e8Set_of_mem_e8Set ((mem_e8Set_iff x).mpr hx)]; simp
      rcases hsub h1 with ⟨i, hi⟩; linarith [(e8DualDotNodes_mem_Ioo i).2]
  · rw [mem_e8DualSet_iff]; intro hx
    rw [dotProductSetFinset_e8Set_of_mem_e8Dual_aux hx, hrange]

end Papers.arxiv_2210_04295
