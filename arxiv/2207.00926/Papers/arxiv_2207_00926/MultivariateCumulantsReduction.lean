module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.HermiteDerivatives
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.CovarianceSigns
public import Papers.arxiv_2207_00926.CumulantMoments
public import Papers.arxiv_2207_00926.MultivariateCumulantsPointwise

/-!
# Fourth-Order Cumulant Sum Reductions and Overlap Bounds for `arXiv:2207.00926v1`

This module reduces the leading fourth-order approximation `approx4` and error terms (`starTerm4`,
`pathTerm4`, and pairwise quartic remainders) over `Distinct4`, and bounds index-overlap errors
between `I_{1,1}^2`, `I_{1,1} I_{2,2}`, and their `Distinct4` 4-fold sums.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

section Distinct4AndOverlapBounds

/-- Exact `Distinct4` sum of `approx4` in canonical `3 * u1 * u1 + 3 * u1 * u2` form. -/
theorem sum4_distinct_approx4_eq {p : ℕ} (S : Finset (Fin p)) (t : ℝ)
    (μ : EuclideanSpace ℝ (Fin p)) (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then approx4 t μ Sigma i j k l else 0) =
      3 * (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
          dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j *
            (dCoef1 t (μ k) * dCoef1 t (μ l) * Sigma k l) else 0) +
        3 * (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
          dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j *
            (dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2) else 0) := by
  let u1 : Fin p → Fin p → ℝ := fun a b => dCoef1 t (μ a) * dCoef1 t (μ b) * Sigma a b
  let u2 : Fin p → Fin p → ℝ := fun a b => dCoef2 t (μ a) * dCoef2 t (μ b) * Sigma a b ^ 2
  have hpt : ∀ i j k l : Fin p, approx4 t μ Sigma i j k l =
      (u1 i j * u1 k l + u1 i k * u1 j l + u1 i l * u1 j k) +
        ((1 / 2 : ℝ) * (u2 i j * u1 k l) + (1 / 2 : ℝ) * (u1 i j * u2 k l) +
          (1 / 2 : ℝ) * (u2 i k * u1 j l) + (1 / 2 : ℝ) * (u1 i k * u2 j l) +
          (1 / 2 : ℝ) * (u2 i l * u1 j k) + (1 / 2 : ℝ) * (u1 i l * u2 j k)) := by
    intro i j k l; rw [approx4_def]; dsimp only [u1, u2]; ring
  simp_rw [hpt, sum4_cond_add, sum4_cond_mul]
  have e1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then u1 i k * u1 j l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then u1 i j * u1 k l else 0 :=
    sum4_distinct_swap23 S (fun a b c d => u1 a c * u1 b d)
  have e2 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then u1 i l * u1 j k else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then u1 i j * u1 k l else 0 := by
    rw [sum4_distinct_swap34 S (fun a b c d => u1 a d * u1 b c)]
    exact sum4_distinct_swap23 S (fun a b c d => u1 a c * u1 b d)
  have e3 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then u2 i j * u1 k l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then u1 i j * u2 k l else 0 := by
    rw [sum4_distinct_swap_pairs S (fun a b c d => u2 a b * u1 c d)]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have e4 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then u2 i k * u1 j l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then u1 i j * u2 k l else 0 := by
    rw [sum4_distinct_swap23 S (fun a b c d => u2 a c * u1 b d)]; exact e3
  have e5 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then u1 i k * u2 j l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then u1 i j * u2 k l else 0 :=
    sum4_distinct_swap23 S (fun a b c d => u1 a c * u2 b d)
  have e6 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then u2 i l * u1 j k else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then u1 i j * u2 k l else 0 := by
    rw [sum4_distinct_swap34 S (fun a b c d => u2 a d * u1 b c)]; exact e4
  have e7 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then u1 i l * u2 j k else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then u1 i j * u2 k l else 0 := by
    rw [sum4_distinct_swap34 S (fun a b c d => u1 a d * u2 b c)]; exact e5
  rw [e1, e2, e3, e4, e5, e6, e7]
  change _ = _
  ring

private lemma ite_true_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (hc : ¬ c) :
    (if c then a else b) = b := by
  split_ifs
  rfl

private lemma sum_filter_ite_eq {p : ℕ} (S T : Finset (Fin p)) (hTS : T ⊆ S) (g : Fin p → ℝ) :
    (∑ x ∈ S, if x ∈ T then g x else 0) = ∑ x ∈ T, g x := by
  classical
  have hflt : S.filter (· ∈ T) = T := by
    ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hTS hx
  rw [← Finset.sum_filter, hflt]

/-- Upper bound on the `Distinct4` sum of `starTerm4`. -/
theorem sum4_distinct_star_le {p : ℕ} (S : Finset (Fin p))
    (μ : EuclideanSpace ℝ (Fin p)) (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then starTerm4 μ Sigma i j k l else 0) ≤
      ∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 3 := by
  classical
  let E : Fin p → Finset (Fin p) := fun i => (S ∩ H1 μ).erase i
  have hES : ∀ i, E i ⊆ S := fun i => (Finset.erase_subset i _).trans Finset.inter_subset_left
  have h1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then starTerm4 μ Sigma i j k l else 0) ≤
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i ∈ S ∩ H1 μ then if j ∈ E i then if k ∈ E i then if l ∈ E i then
          |Sigma i j| * |Sigma i k| * |Sigma i l| else 0 else 0 else 0 else 0 := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
    by_cases hd : Distinct4 i j k l
    · rw [starTerm4_def, ite_true_eq hd]
      by_cases hmem : i ∈ H1 μ ∧ j ∈ H1 μ ∧ k ∈ H1 μ ∧ l ∈ H1 μ
      · have hi' : i ∈ S ∩ H1 μ := Finset.mem_inter.mpr ⟨hi, hmem.1⟩
        have hj' : j ∈ E i := Finset.mem_erase.mpr ⟨hd.1.symm, Finset.mem_inter.mpr ⟨hj, hmem.2.1⟩⟩
        have hk' : k ∈ E i :=
          Finset.mem_erase.mpr ⟨hd.2.1.symm, Finset.mem_inter.mpr ⟨hk, hmem.2.2.1⟩⟩
        have hl' : l ∈ E i :=
          Finset.mem_erase.mpr ⟨hd.2.2.1.symm, Finset.mem_inter.mpr ⟨hl, hmem.2.2.2⟩⟩
        rw [ite_true_eq hmem, ite_true_eq hi', ite_true_eq hj', ite_true_eq hk', ite_true_eq hl']
      · rw [ite_false_eq hmem]; split_ifs <;> positivity
    · rw [ite_false_eq hd]; split_ifs <;> positivity
  refine h1.trans_eq ?_
  have hpull1 : ∀ (P : Prop) [Decidable P] (g : Fin p → ℝ),
      (∑ x ∈ S, if P then g x else 0) = if P then ∑ x ∈ S, g x else 0 := fun P _ g => by
    split_ifs <;> simp
  calc (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i ∈ S ∩ H1 μ then if j ∈ E i then if k ∈ E i then if l ∈ E i then
          |Sigma i j| * |Sigma i k| * |Sigma i l| else 0 else 0 else 0 else 0)
      = ∑ i ∈ S, if i ∈ S ∩ H1 μ then (∑ j ∈ E i, |Sigma i j|) ^ 3 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [hpull1]
          split_ifs with hi
          · have hl : ∀ j k : Fin p, (∑ l ∈ S, if l ∈ E i then
                |Sigma i j| * |Sigma i k| * |Sigma i l| else 0) =
                |Sigma i j| * |Sigma i k| * ∑ l ∈ E i, |Sigma i l| := fun j k => by
              rw [sum_filter_ite_eq S (E i) (hES i), ← Finset.mul_sum]
            have hk : ∀ j : Fin p, (∑ k ∈ S, if k ∈ E i then ∑ l ∈ S, if l ∈ E i then
                |Sigma i j| * |Sigma i k| * |Sigma i l| else 0 else 0) =
                |Sigma i j| * (∑ k ∈ E i, |Sigma i k|) * ∑ l ∈ E i, |Sigma i l| := fun j => by
              simp_rw [hl j]
              rw [sum_filter_ite_eq S (E i) (hES i), ← Finset.sum_mul, ← Finset.mul_sum]
            simp_rw [hk, sum_filter_ite_eq S (E i) (hES i), ← Finset.sum_mul]
            ring
          · rfl
    _ = ∑ i ∈ S ∩ H1 μ, (∑ j ∈ E i, |Sigma i j|) ^ 3 :=
        sum_filter_ite_eq S (S ∩ H1 μ) Finset.inter_subset_left _

/-- Upper bound on the `Distinct4` sum of `pathTerm4`. -/
theorem sum4_distinct_path_le {p : ℕ} (S : Finset (Fin p))
    (μ : EuclideanSpace ℝ (Fin p)) (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma i j k l else 0) ≤
      ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then
        |Sigma i j| * (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) *
          (∑ l ∈ (S ∩ H1 μ).erase j, |Sigma j l|) else 0 := by
  classical
  let E : Fin p → Finset (Fin p) := fun a => (S ∩ H1 μ).erase a
  have hES : ∀ a, E a ⊆ S := fun a => (Finset.erase_subset a _).trans Finset.inter_subset_left
  have h1 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if Distinct4 i j k l then pathTerm4 μ Sigma i j k l else 0) ≤
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i ≠ j then if k ∈ E i then if l ∈ E j then
          |Sigma i j| * |Sigma i k| * |Sigma j l| else 0 else 0 else 0 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
    by_cases hd : Distinct4 i j k l
    · rw [pathTerm4_def, ite_true_eq hd]
      by_cases hkl : k ∈ H1 μ ∧ l ∈ H1 μ
      · have hk' : k ∈ E i := Finset.mem_erase.mpr ⟨hd.2.1.symm, Finset.mem_inter.mpr ⟨hk, hkl.1⟩⟩
        have hl' : l ∈ E j :=
          Finset.mem_erase.mpr ⟨hd.2.2.2.2.1.symm, Finset.mem_inter.mpr ⟨hl, hkl.2⟩⟩
        rw [ite_true_eq hkl, ite_true_eq hd.1, ite_true_eq hk', ite_true_eq hl']
      · rw [ite_false_eq hkl]
        split_ifs <;> positivity
    · rw [ite_false_eq hd]
      split_ifs <;> positivity
  refine h1.trans_eq ?_
  have hpull1 : ∀ (P : Prop) [Decidable P] (g : Fin p → ℝ),
      (∑ x ∈ S, if P then g x else 0) = if P then ∑ x ∈ S, g x else 0 := fun P _ g => by
    split_ifs <;> simp
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp_rw [hpull1]
  split_ifs with hij
  · have hl : ∀ k : Fin p, (∑ l ∈ S, if l ∈ E j then
        |Sigma i j| * |Sigma i k| * |Sigma j l| else 0) =
        |Sigma i j| * |Sigma i k| * ∑ l ∈ E j, |Sigma j l| := fun k => by
      rw [sum_filter_ite_eq S (E j) (hES j), ← Finset.mul_sum]
    simp_rw [hl, sum_filter_ite_eq S (E i) (hES i), ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  · rfl

/-- Upper bound on the `Distinct4` sum of symmetric pairwise quartic remainders. -/
theorem sum4_distinct_rem4_le {p : ℕ} (S : Finset (Fin p))
    (g : Fin p → Fin p → ℝ) (hg : ∀ i j, 0 ≤ g i j) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
        g i j + g i k + g i l + g j k + g j l + g k l else 0) ≤
      6 * (#S : ℝ) ^ 2 * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then g i j else 0 := by
  have hpt : ∀ i j k l : Fin p, (if Distinct4 i j k l then
        g i j + g i k + g i l + g j k + g j l + g k l else 0) ≤
      (if i ≠ j then g i j else 0) + (if i ≠ k then g i k else 0) +
        (if i ≠ l then g i l else 0) + (if j ≠ k then g j k else 0) +
        (if j ≠ l then g j l else 0) + (if k ≠ l then g k l else 0) := fun i j k l => by
    by_cases hd : Distinct4 i j k l
    · have := hd.1; have := hd.2.1; have := hd.2.2.1
      have := hd.2.2.2.1; have := hd.2.2.2.2.1; have := hd.2.2.2.2.2
      split_ifs; exact le_rfl
    · split_ifs <;> linarith [hg i j, hg i k, hg i l, hg j k, hg j l, hg k l]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ S) =>
    Finset.sum_le_sum fun j (_ : j ∈ S) =>
      Finset.sum_le_sum fun k (_ : k ∈ S) =>
        Finset.sum_le_sum fun l (_ : l ∈ S) => hpt i j k l
  simp only [Finset.sum_add_distrib] at hsum
  set B : ℝ := ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then g i j else 0
  have e1 : (∑ i ∈ S, ∑ j ∈ S, ∑ _k ∈ S, ∑ _l ∈ S, if i ≠ j then g i j else 0) =
      (#S : ℝ) ^ 2 * B := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, B]; ring
  have e2 : (∑ i ∈ S, ∑ _j ∈ S, ∑ k ∈ S, ∑ _l ∈ S, if i ≠ k then g i k else 0) =
      (#S : ℝ) ^ 2 * B := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, B]; ring
  have e3 : (∑ i ∈ S, ∑ _j ∈ S, ∑ _k ∈ S, ∑ l ∈ S, if i ≠ l then g i l else 0) =
      (#S : ℝ) ^ 2 * B := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, B]; ring
  have e4 : (∑ _i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ _l ∈ S, if j ≠ k then g j k else 0) =
      (#S : ℝ) ^ 2 * B := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, B]; ring
  have e5 : (∑ _i ∈ S, ∑ j ∈ S, ∑ _k ∈ S, ∑ l ∈ S, if j ≠ l then g j l else 0) =
      (#S : ℝ) ^ 2 * B := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, B]; ring
  have e6 : (∑ _i ∈ S, ∑ _j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if k ≠ l then g k l else 0) =
      (#S : ℝ) ^ 2 * B := by
    simp only [Finset.sum_const, nsmul_eq_mul, B]; ring
  linarith

private lemma pair_not_distinct4_cases {α : Type*} {i j k l : α}
    (h1 : i ≠ j) (h2 : k ≠ l) (hnd : ¬ Distinct4 i j k l) :
    (i = k ∧ i ≠ j ∧ i ≠ l) ∨ (i = l ∧ i ≠ j ∧ i ≠ k) ∨
      (j = k ∧ j ≠ i ∧ j ≠ l) ∨ (j = l ∧ j ≠ i ∧ j ≠ k) := by
  by_cases hik : i = k
  · exact Or.inl ⟨hik, h1, fun h => h2 (hik ▸ h)⟩
  · by_cases hil : i = l
    · exact Or.inr (Or.inl ⟨hil, h1, hik⟩)
    · by_cases hjk : j = k
      · exact Or.inr (Or.inr (Or.inl ⟨hjk, h1.symm, fun h => h2 (hjk ▸ h)⟩))
      · by_cases hjl : j = l
        · exact Or.inr (Or.inr (Or.inr ⟨hjl, h1.symm, hjk⟩))
        · exact absurd ⟨h1, hik, hil, hjk, hjl, h2⟩ hnd

private lemma le_add4_of_branch {a b c d x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : x ≤ a ∨ x ≤ b ∨ x ≤ c ∨ x ≤ d) : x ≤ a + b + c + d := by
  rcases h with h | h | h | h <;> linarith

private lemma dCoef1_eq_zero_of_not_mem {p : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {μ : EuclideanSpace ℝ (Fin p)} {a : Fin p} (ha : a ∉ H1 μ) : dCoef1 t (μ a) = 0 := by
  have h0 : μ a = 0 := not_not.mp fun hne => ha ((mem_H1_iff μ a).mpr hne)
  rw [h0, dCoef1_zero ht]

/-- Index-overlap difference bound for `I_{1,1}^2` vs its `Distinct4` 4-fold sum on `S`. -/
theorem sum4_overlap_u1_u1_le {p : ℕ} (S : Finset (Fin p)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) :
    |(∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then
          dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) ^ 2 -
        ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
          dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j *
            (dCoef1 t (μ k) * dCoef1 t (μ l) * Sigma k l) else 0| ≤
      4 * dCoef1Bound ^ 4 *
        ∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2 := by
  classical
  let u : Fin p → Fin p → ℝ := fun a b => dCoef1 t (μ a) * dCoef1 t (μ b) * Sigma a b
  have hu_zero : ∀ a b : Fin p, (a ∉ H1 μ ∨ b ∉ H1 μ) → u a b = 0 := by
    rintro a b (ha | hb)
    · simp [u, dCoef1_eq_zero_of_not_mem ht ha]
    · simp [u, dCoef1_eq_zero_of_not_mem ht hb]
  have hsq := sum2_H1_eq_sum2 S μ u hu_zero
  have hexp : (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then u i j else 0) ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if i ≠ j ∧ k ≠ l then u i j * u k l else 0 := by
    rw [sq, sum2_mul_sum2_eq_sum4]
  have hdiff := sum4_pair_sub_distinct_eq S (fun i j k l => u i j * u k l)
  have habs_bd := abs_sum4_cond_le S (fun i j k l => (i ≠ j ∧ k ≠ l) ∧ ¬ Distinct4 i j k l)
    (fun i j k l => u i j * u k l)
  let f : Fin p → Fin p → ℝ := fun a b =>
    if a ∈ H1 μ ∧ b ∈ H1 μ then |Sigma a b| else 0
  have hf_sym : ∀ a b, f a b = f b a := fun a b => by
    have hs : Sigma b a = Sigma a b := by simpa using hSigma.isHermitian.apply a b
    dsimp only [f]
    by_cases ha : a ∈ H1 μ <;> by_cases hb : b ∈ H1 μ <;> simp [ha, hb, hs]
  have hu_bd : ∀ a b, |u a b| ≤ dCoef1Bound ^ 2 * f a b := fun a b => by
    by_cases h : a ∈ H1 μ ∧ b ∈ H1 μ
    · dsimp only [u, f]
      rw [ite_true_eq h, abs_mul, abs_mul]
      have h1 := abs_dCoef1_le t (μ a)
      have h2 := abs_dCoef1_le t (μ b)
      have hb1 := dCoef1Bound_nonneg
      have hsa := abs_nonneg (Sigma a b)
      calc |dCoef1 t (μ a)| * |dCoef1 t (μ b)| * |Sigma a b|
          ≤ dCoef1Bound * dCoef1Bound * |Sigma a b| := by gcongr
        _ = dCoef1Bound ^ 2 * |Sigma a b| := by ring
    · have hz : u a b = 0 := hu_zero a b (not_and_or.mp h)
      dsimp only [f]
      rw [hz, abs_zero, ite_false_eq h, mul_zero]
  have hf_nn : ∀ a b, 0 ≤ f a b := fun a b => by dsimp only [f]; split_ifs <;> positivity
  have hpt : ∀ i j k l : Fin p,
      (if (i ≠ j ∧ k ≠ l) ∧ ¬ Distinct4 i j k l then |u i j * u k l| else 0) ≤
        dCoef1Bound ^ 4 *
          ((if i = k ∧ i ≠ j ∧ i ≠ l then f i j * f i l else 0) +
           (if i = l ∧ i ≠ j ∧ i ≠ k then f i j * f i k else 0) +
           (if j = k ∧ j ≠ i ∧ j ≠ l then f j i * f j l else 0) +
           (if j = l ∧ j ≠ i ∧ j ≠ k then f j i * f j k else 0)) := fun i j k l => by
    by_cases hcond : (i ≠ j ∧ k ≠ l) ∧ ¬ Distinct4 i j k l
    · rw [ite_true_eq hcond, abs_mul]
      have hprod : |u i j| * |u k l| ≤ dCoef1Bound ^ 4 * (f i j * f k l) := by
        calc |u i j| * |u k l|
            ≤ (dCoef1Bound ^ 2 * f i j) * (dCoef1Bound ^ 2 * f k l) :=
              mul_le_mul (hu_bd i j) (hu_bd k l) (abs_nonneg _) (by positivity)
          _ = dCoef1Bound ^ 4 * (f i j * f k l) := by ring
      refine hprod.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine le_add4_of_branch (by split_ifs <;> positivity) (by split_ifs <;> positivity)
        (by split_ifs <;> positivity) (by split_ifs <;> positivity) ?_
      rcases pair_not_distinct4_cases hcond.1.1 hcond.1.2 hcond.2 with
        ⟨hik, hij, hil⟩ | ⟨hil, hij, hik⟩ | ⟨hjk, hji, hjl⟩ | ⟨hjl, hji, hjk⟩
      · left; subst hik; simp [hij, hil]
      · right; left; subst hil; rw [hf_sym k i]; simp [hij, hik]
      · right; right; left; subst hjk; rw [hf_sym i j]; simp [hji, hjl]
      · right; right; right; subst hjl; rw [hf_sym i j, hf_sym k j]; simp [hji, hjk]
    · rw [ite_false_eq hcond]
      refine mul_nonneg (by positivity) ?_
      split_ifs <;> positivity
  have hsum_bd := Finset.sum_le_sum fun i (_ : i ∈ S) => Finset.sum_le_sum fun j (_ : j ∈ S) =>
    Finset.sum_le_sum fun k (_ : k ∈ S) => Finset.sum_le_sum fun l (_ : l ∈ S) => hpt i j k l
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_bd
  have hcoll : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = k ∧ i ≠ j ∧ i ≠ l then f i j * f i l else 0) =
      ∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2 := by
    have hflt_s := filter_inter_H1 S μ
    have hflt_e := filter_inter_H1_erase S μ
    have hstep1 : ∀ i ∈ S, (∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          if i = k ∧ i ≠ j ∧ i ≠ l then f i j * f i l else 0) =
        ∑ j ∈ S, ∑ l ∈ S, if i ≠ j ∧ i ≠ l then f i j * f i l else 0 := by
      intro i hi
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi'; exact absurd hi hi'
    rw [Finset.sum_congr rfl hstep1]
    calc (∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, if i ≠ j ∧ i ≠ l then f i j * f i l else 0)
        = ∑ i ∈ S, if i ∈ S ∩ H1 μ then
            (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          by_cases hi1 : i ∈ S ∩ H1 μ
          · have hiH : i ∈ H1 μ := (Finset.mem_inter.mp hi1).2
            rw [ite_true_eq hi1]
            have hfx : ∀ x ∈ S, (if i ≠ x then f i x else 0) =
                if x ∈ (S ∩ H1 μ).erase i then |Sigma i x| else 0 := fun x hx => by
              by_cases hix : i ≠ x <;> by_cases hxH : x ∈ H1 μ
              · have hx' : x ∈ (S ∩ H1 μ).erase i :=
                  Finset.mem_erase.mpr ⟨hix.symm, Finset.mem_inter.mpr ⟨hx, hxH⟩⟩
                dsimp only [f]
                rw [ite_true_eq hix, ite_true_eq ⟨hiH, hxH⟩, ite_true_eq hx']
              · have hx' : x ∉ (S ∩ H1 μ).erase i := fun h =>
                  hxH (Finset.mem_inter.mp (Finset.erase_subset i _ h)).2
                dsimp only [f]
                rw [ite_true_eq hix, ite_false_eq (fun h => hxH h.2), ite_false_eq hx']
              · have hx' : x ∉ (S ∩ H1 μ).erase i := fun h =>
                  hix (Finset.ne_of_mem_erase h).symm
                rw [ite_false_eq hix, ite_false_eq hx']
              · have hx' : x ∉ (S ∩ H1 μ).erase i := fun h =>
                  hix (Finset.ne_of_mem_erase h).symm
                rw [ite_false_eq hix, ite_false_eq hx']
            have hpt2 : ∀ j ∈ S, ∀ l ∈ S,
                (if i ≠ j ∧ i ≠ l then f i j * f i l else 0) =
                if j ∈ (S ∩ H1 μ).erase i then if l ∈ (S ∩ H1 μ).erase i then
                  |Sigma i j| * |Sigma i l| else 0 else 0 := fun j hj l hl => by
              have hsplit : (if i ≠ j ∧ i ≠ l then f i j * f i l else 0) =
                  (if i ≠ j then f i j else 0) * (if i ≠ l then f i l else 0) := by
                by_cases h1 : i ≠ j <;> by_cases h2 : i ≠ l <;> simp [h1, h2]
              rw [hsplit, hfx j hj, hfx l hl]
              by_cases hj' : j ∈ (S ∩ H1 μ).erase i <;>
                by_cases hl' : l ∈ (S ∩ H1 μ).erase i <;> simp [hj', hl']
            have hinner : ∀ j ∈ S, (∑ l ∈ S, if i ≠ j ∧ i ≠ l then f i j * f i l else 0) =
                if j ∈ (S ∩ H1 μ).erase i then
                  |Sigma i j| * ∑ l ∈ (S ∩ H1 μ).erase i, |Sigma i l| else 0 := fun j hj => by
              rw [Finset.sum_congr rfl (fun l hl => hpt2 j hj l hl)]
              by_cases hj' : j ∈ (S ∩ H1 μ).erase i
              · rw [ite_true_eq hj']
                simp_rw [ite_true_eq hj']
                rw [← Finset.sum_filter, hflt_e i, ← Finset.mul_sum]
              · rw [ite_false_eq hj']
                simp_rw [ite_false_eq hj']
                simp
            rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, hflt_e i, ← Finset.sum_mul, sq]
          · have hiH : i ∉ H1 μ := fun h => hi1 (Finset.mem_inter.mpr ⟨hi, h⟩)
            rw [ite_false_eq hi1]
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
            dsimp only [f]
            rw [ite_false_eq (show ¬ (i ∈ H1 μ ∧ j ∈ H1 μ) from fun h => hiH h.1),
              zero_mul, ite_self]
      _ = ∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 2 := by
          rw [← Finset.sum_filter, hflt_s]
  have hswap_l : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = l ∧ i ≠ j ∧ i ≠ k then f i j * f i k else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = k ∧ i ≠ j ∧ i ≠ l then f i j * f i l else 0 := by
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hswap_jk : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if j = k ∧ j ≠ i ∧ j ≠ l then f j i * f j l else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = k ∧ i ≠ j ∧ i ≠ l then f i j * f i l else 0 := Finset.sum_comm
  have hswap_jl : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if j = l ∧ j ≠ i ∧ j ≠ k then f j i * f j k else 0) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = k ∧ i ≠ j ∧ i ≠ l then f i j * f i l else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change |(∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then u i j else 0) ^ 2 -
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then u i j * u k l else 0| ≤ _
  rw [hsq, hexp, hdiff]
  rw [hswap_l, hswap_jk, hswap_jl, hcoll] at hsum_bd
  linarith

/-- Index-overlap difference bound for `I_{1,1} * I_{2,2}` vs its `Distinct4` 4-fold sum on `S`. -/
theorem sum4_overlap_u1_u2_le {p : ℕ} (S : Finset (Fin p)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin p)) {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) :
    |(∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then
          dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j else 0) *
        (∑ k ∈ S, ∑ l ∈ S, if k ≠ l then
          dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2 else 0) -
        ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then
          dCoef1 t (μ i) * dCoef1 t (μ j) * Sigma i j *
            (dCoef2 t (μ k) * dCoef2 t (μ l) * Sigma k l ^ 2) else 0| ≤
      4 * dCoef1Bound ^ 2 * dCoef2Bound ^ 2 * (#S : ℝ) *
        ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0 := by
  classical
  let u1 : Fin p → Fin p → ℝ := fun a b => dCoef1 t (μ a) * dCoef1 t (μ b) * Sigma a b
  let u2 : Fin p → Fin p → ℝ := fun a b => dCoef2 t (μ a) * dCoef2 t (μ b) * Sigma a b ^ 2
  have hu_zero : ∀ a b : Fin p, (a ∉ H1 μ ∨ b ∉ H1 μ) → u1 a b = 0 := by
    rintro a b (ha | hb)
    · simp [u1, dCoef1_eq_zero_of_not_mem ht ha]
    · simp [u1, dCoef1_eq_zero_of_not_mem ht hb]
  have hsq1 := sum2_H1_eq_sum2 S μ u1 hu_zero
  have hexp := sum2_mul_sum2_eq_sum4 S u1 u2
  have hdiff := sum4_pair_sub_distinct_eq S (fun i j k l => u1 i j * u2 k l)
  have habs_bd := abs_sum4_cond_le S (fun i j k l => (i ≠ j ∧ k ≠ l) ∧ ¬ Distinct4 i j k l)
    (fun i j k l => u1 i j * u2 k l)
  have hs : ∀ a b : Fin p, Sigma b a = Sigma a b := fun a b => by
    simpa using hSigma.isHermitian.apply a b
  have hu_bd : ∀ i j k l : Fin p, |u1 i j| * |u2 k l| ≤
      dCoef1Bound ^ 2 * dCoef2Bound ^ 2 * Sigma k l ^ 2 := fun i j k l => by
    dsimp only [u1, u2]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, sq_abs]
    have h1 := abs_dCoef1_le t (μ i)
    have h2 := abs_dCoef1_le t (μ j)
    have h3 := abs_dCoef2_le t (μ k)
    have h4 := abs_dCoef2_le t (μ l)
    have hsig := abs_sigma_le_one hSigma hdiag i j
    have hb1 := dCoef1Bound_nonneg
    have hb2 := dCoef2Bound_nonneg
    calc (|dCoef1 t (μ i)| * |dCoef1 t (μ j)| * |Sigma i j|) *
          (|dCoef2 t (μ k)| * |dCoef2 t (μ l)| * Sigma k l ^ 2)
        ≤ (dCoef1Bound * dCoef1Bound * 1) * (dCoef2Bound * dCoef2Bound * Sigma k l ^ 2) := by
          gcongr
      _ = dCoef1Bound ^ 2 * dCoef2Bound ^ 2 * Sigma k l ^ 2 := by ring
  have hpt : ∀ i j k l : Fin p,
      (if (i ≠ j ∧ k ≠ l) ∧ ¬ Distinct4 i j k l then |u1 i j * u2 k l| else 0) ≤
        dCoef1Bound ^ 2 * dCoef2Bound ^ 2 *
          ((if i = k ∧ i ≠ l then Sigma i l ^ 2 else 0) +
           (if i = l ∧ i ≠ k then Sigma i k ^ 2 else 0) +
           (if j = k ∧ j ≠ l then Sigma j l ^ 2 else 0) +
           (if j = l ∧ j ≠ k then Sigma j k ^ 2 else 0)) := fun i j k l => by
    by_cases hcond : (i ≠ j ∧ k ≠ l) ∧ ¬ Distinct4 i j k l
    · rw [ite_true_eq hcond, abs_mul]
      refine (hu_bd i j k l).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine le_add4_of_branch (by split_ifs <;> positivity) (by split_ifs <;> positivity)
        (by split_ifs <;> positivity) (by split_ifs <;> positivity) ?_
      rcases pair_not_distinct4_cases hcond.1.1 hcond.1.2 hcond.2 with
        ⟨hik, _, hil⟩ | ⟨hil, _, hik⟩ | ⟨hjk, _, hjl⟩ | ⟨hjl, _, hjk⟩
      · left; subst hik; simp [hil]
      · right; left; subst hil; rw [hs i k]; simp [hik]
      · right; right; left; subst hjk; simp [hjl]
      · right; right; right; subst hjl; rw [hs j k]; simp [hjk]
    · rw [ite_false_eq hcond]
      refine mul_nonneg (by positivity) ?_
      split_ifs <;> positivity
  have hsum_bd := Finset.sum_le_sum fun i (_ : i ∈ S) => Finset.sum_le_sum fun j (_ : j ∈ S) =>
    Finset.sum_le_sum fun k (_ : k ∈ S) => Finset.sum_le_sum fun l (_ : l ∈ S) => hpt i j k l
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_bd
  set B : ℝ := ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0
  have he1 : (∑ i ∈ S, ∑ _j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = k ∧ i ≠ l then Sigma i l ^ 2 else 0) = (#S : ℝ) * B := by
    have hs1 : ∀ i ∈ S, (∑ k ∈ S, ∑ l ∈ S, if i = k ∧ i ≠ l then Sigma i l ^ 2 else 0) =
        ∑ l ∈ S, if i ≠ l then Sigma i l ^ 2 else 0 := by
      intro i hi
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi'; exact absurd hi hi'
    calc (∑ i ∈ S, ∑ _j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if i = k ∧ i ≠ l then Sigma i l ^ 2 else 0)
        = ∑ i ∈ S, (#S : ℝ) * ∑ k ∈ S, ∑ l ∈ S,
            if i = k ∧ i ≠ l then Sigma i l ^ 2 else 0 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ S, (#S : ℝ) * ∑ l ∈ S, if i ≠ l then Sigma i l ^ 2 else 0 :=
          Finset.sum_congr rfl fun i hi => by rw [hs1 i hi]
      _ = (#S : ℝ) * B := by rw [← Finset.mul_sum]
  have he2 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if i = l ∧ i ≠ k then Sigma i k ^ 2 else 0) = (#S : ℝ) * B := by
    rw [← he1]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have he3 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if j = k ∧ j ≠ l then Sigma j l ^ 2 else 0) = (#S : ℝ) * B := by
    rw [Finset.sum_comm, ← he1]
  have he4 : (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
        if j = l ∧ j ≠ k then Sigma j k ^ 2 else 0) = (#S : ℝ) * B := by
    rw [Finset.sum_comm, ← he1]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change |(∑ i ∈ S ∩ H1 μ, ∑ j ∈ S ∩ H1 μ, if i ≠ j then u1 i j else 0) *
      (∑ k ∈ S, ∑ l ∈ S, if k ≠ l then u2 k l else 0) -
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, if Distinct4 i j k l then u1 i j * u2 k l else 0| ≤ _
  rw [hsq1, hexp, hdiff]
  rw [he1, he2, he3, he4] at hsum_bd
  linarith

end Distinct4AndOverlapBounds

end Papers.arxiv_2207_00926

end
