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
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.CovarianceSigns
public import Papers.arxiv_2207_00926.CumulantMoments

/-!
# Degree-Sum Bounds and One-Pair Fourth-Moment Cumulant Reduction (`arXiv:2207.00926v1`)

This module supplies the Cauchy–Schwarz degree bounds and elementary cumulant identities backing the
fourth-moment upper bounds in Lemma 5 (`\label{lem-7}` of `Supp.tex:629-802`):

1. **Degree-cube and quadratic degree bounds** (`sum_cube_abs_offDiag_sq_le`,
   `sum_star_H1_le_sum_cube`, `sum_path_H1_le_sum_cube`, `sum_sq_abs_offDiag_le`,
   `sum3_distinct_abs_prod_le`): purely algebraic Cauchy–Schwarz estimates avoiding fractional
   powers, bounding $\sum_i d_i^3$ by $\bigl(|S|^4 S_2 S_4\bigr)^{1/2}$.
2. **Centered fourth-moment expansion and one-pair reduction** (`fourth_moment_sum_eq_sum_cumul4`,
   `cumul4_one_pair_eq`, `abs_cumul4_le_one`, `abs_cumul4_one_pair_le`): expresses the centered
   fourth moment as a 4-fold sum of `cumul4` and reduces one-pair cumulants `cumul4 P t Z i j k k`
   via $t_k^2 = t_k$ (`Supp.tex:756`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Cauchy–Schwarz Degree-Sum Bounds -/

section DegreeSumBounds

private lemma sum_erase_eq_sum_ite {p : ℕ} (S : Finset (Fin p)) (i : Fin p) (f : Fin p → ℝ) :
    (∑ j ∈ S.erase i, f j) = ∑ j ∈ S, if i ≠ j then f j else 0 := by
  have hflt : S.filter (fun j => i ≠ j) = S.erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, ne_comm, and_comm]
  rw [← hflt, Finset.sum_filter]

/-- Algebraic Cauchy–Schwarz bound for cubed absolute row sums:
`(∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 3) ^ 2 ≤ (#S)^4 * S2 * S4`. -/
theorem sum_cube_abs_offDiag_sq_le {p : ℕ} (S : Finset (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    (∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 3) ^ 2 ≤
      (#S : ℝ) ^ 4 * (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0) *
        (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 4 else 0) := by
  let a : Fin p → Fin p → ℝ := fun i j => if i ≠ j then |Sigma i j| else 0
  let S2 : ℝ := ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0
  let S4 : ℝ := ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 4 else 0
  let X : Fin p → Fin p → ℝ := fun k l => ∑ i ∈ S, ∑ j ∈ S, a i j * (a i k * a i l)
  have ha2 : ∀ i j, a i j ^ 2 = if i ≠ j then Sigma i j ^ 2 else 0 := fun i j => by
    dsimp [a]; by_cases h : i ≠ j <;> simp [h, sq_abs]
  have ha4 : ∀ i j, a i j ^ 4 = if i ≠ j then Sigma i j ^ 4 else 0 := fun i j => by
    dsimp [a]
    by_cases h : i ≠ j
    · simp only [h, not_false_eq_true, ↓reduceIte]
      calc |Sigma i j| ^ 4 = (|Sigma i j| ^ 2) ^ 2 := by ring
        _ = (Sigma i j ^ 2) ^ 2 := by rw [sq_abs]
        _ = Sigma i j ^ 4 := by ring
    · simp [h]
  have hS2_eq : (∑ y ∈ S ×ˢ S, a y.1 y.2 ^ 2) = S2 := by
    rw [Finset.sum_product]
    simp_rw [ha2]
    rfl
  have hS4_eq : (∑ i ∈ S, ∑ k ∈ S, a i k ^ 4) = S4 := by
    simp_rw [ha4]
    rfl
  have hsum_eq : (∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 3) =
      ∑ x ∈ S ×ˢ S, X x.1 x.2 := by
    have hcube : ∀ i : Fin p, (∑ j ∈ S.erase i, |Sigma i j|) ^ 3 =
        ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, a i j * (a i k * a i l) := fun i => by
      rw [sum_erase_eq_sum_ite S i (fun j => |Sigma i j|)]
      change (∑ j ∈ S, a i j) ^ 3 = _
      calc (∑ j ∈ S, a i j) ^ 3
          = (∑ j ∈ S, a i j) * ((∑ k ∈ S, a i k) * (∑ l ∈ S, a i l)) := by ring
        _ = ∑ j ∈ S, a i j * ((∑ k ∈ S, a i k) * (∑ l ∈ S, a i l)) := Finset.sum_mul _ _ _
        _ = ∑ j ∈ S, ∑ k ∈ S, a i j * (a i k * ∑ l ∈ S, a i l) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, a i j * (a i k * a i l) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hcube]
    rw [Finset.sum_product]
    dsimp only [X]
    calc ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, a i j * (a i k * a i l)
        = ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, ∑ j ∈ S, a i j * (a i k * a i l) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k ∈ S, ∑ i ∈ S, ∑ l ∈ S, ∑ j ∈ S, a i j * (a i k * a i l) := Finset.sum_comm
      _ = ∑ k ∈ S, ∑ l ∈ S, ∑ i ∈ S, ∑ j ∈ S, a i j * (a i k * a i l) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have hcs1 : (∑ x ∈ S ×ˢ S, X x.1 x.2) ^ 2 ≤
      (#S : ℝ) ^ 2 * ∑ x ∈ S ×ˢ S, X x.1 x.2 ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S) (fun _ => (1 : ℝ)) (fun x => X x.1 x.2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one] at h
    simpa [Nat.cast_mul, sq] using h
  have hcs2 : ∀ k l : Fin p, X k l ^ 2 ≤
      S2 * ((#S : ℝ) * ∑ i ∈ S, a i k ^ 2 * a i l ^ 2) := fun k l => by
    have hX_eq : X k l = ∑ y ∈ S ×ˢ S, a y.1 y.2 * (a y.1 k * a y.1 l) := by
      dsimp only [X]; rw [Finset.sum_product]
    rw [hX_eq]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S)
      (fun y => a y.1 y.2) (fun y => a y.1 k * a y.1 l)
    rw [hS2_eq] at h
    have h2 : (∑ y ∈ S ×ˢ S, (a y.1 k * a y.1 l) ^ 2) =
        (#S : ℝ) * ∑ i ∈ S, a i k ^ 2 * a i l ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_pow]
    rwa [h2] at h
  have hcs3 : ∑ x ∈ S ×ˢ S, X x.1 x.2 ^ 2 ≤
      S2 * (#S : ℝ) * ∑ i ∈ S, (∑ k ∈ S, a i k ^ 2) ^ 2 := by
    have h1 : ∑ x ∈ S ×ˢ S, X x.1 x.2 ^ 2 ≤
        ∑ x ∈ S ×ˢ S, S2 * ((#S : ℝ) * ∑ i ∈ S, a i x.1 ^ 2 * a i x.2 ^ 2) :=
      Finset.sum_le_sum fun x _ => hcs2 x.1 x.2
    have hpull : (∑ x ∈ S ×ˢ S, S2 * ((#S : ℝ) * ∑ i ∈ S, a i x.1 ^ 2 * a i x.2 ^ 2)) =
        S2 * (#S : ℝ) * ∑ k ∈ S, ∑ l ∈ S, ∑ i ∈ S, a i k ^ 2 * a i l ^ 2 := by
      rw [Finset.sum_product]
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hreord : (∑ k ∈ S, ∑ l ∈ S, ∑ i ∈ S, a i k ^ 2 * a i l ^ 2) =
        ∑ i ∈ S, (∑ k ∈ S, a i k ^ 2) ^ 2 := by
      calc ∑ k ∈ S, ∑ l ∈ S, ∑ i ∈ S, a i k ^ 2 * a i l ^ 2
          = ∑ k ∈ S, ∑ i ∈ S, ∑ l ∈ S, a i k ^ 2 * a i l ^ 2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, a i k ^ 2 * a i l ^ 2 := Finset.sum_comm
        _ = ∑ i ∈ S, (∑ k ∈ S, a i k ^ 2) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    exact h1.trans_eq (hpull.trans (by rw [hreord]))
  have hcs4 : ∀ i : Fin p, (∑ k ∈ S, a i k ^ 2) ^ 2 ≤ (#S : ℝ) * ∑ k ∈ S, a i k ^ 4 := fun i => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun k => a i k ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    refine h.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hcs5 : ∑ i ∈ S, (∑ k ∈ S, a i k ^ 2) ^ 2 ≤ (#S : ℝ) * S4 := by
    calc ∑ i ∈ S, (∑ k ∈ S, a i k ^ 2) ^ 2
        ≤ ∑ i ∈ S, (#S : ℝ) * ∑ k ∈ S, a i k ^ 4 := Finset.sum_le_sum fun i _ => hcs4 i
      _ = (#S : ℝ) * S4 := by rw [← Finset.mul_sum, hS4_eq]
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  rw [hsum_eq]
  calc (∑ x ∈ S ×ˢ S, X x.1 x.2) ^ 2
      ≤ (#S : ℝ) ^ 2 * ∑ x ∈ S ×ˢ S, X x.1 x.2 ^ 2 := hcs1
    _ ≤ (#S : ℝ) ^ 2 * (S2 * (#S : ℝ) * ∑ i ∈ S, (∑ k ∈ S, a i k ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs3 (sq_nonneg _)
    _ ≤ (#S : ℝ) ^ 2 * (S2 * (#S : ℝ) * ((#S : ℝ) * S4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs5 (by positivity)) (sq_nonneg _)
    _ = (#S : ℝ) ^ 4 * S2 * S4 := by ring

/-- Bounding the H1 star-degree cube sum by the full `S`-degree cube sum. -/
theorem sum_star_H1_le_sum_cube {p : ℕ} (S : Finset (Fin p))
    (μ : EuclideanSpace ℝ (Fin p)) (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    (∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 3) ≤
      ∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 3 := by
  have hsub : ∀ i : Fin p, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 3 ≤
      (∑ j ∈ S.erase i, |Sigma i j|) ^ 3 := fun i => by
    have hs : (S ∩ H1 μ).erase i ⊆ S.erase i :=
      Finset.erase_subset_erase i Finset.inter_subset_left
    have hsum : ∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j| ≤ ∑ j ∈ S.erase i, |Sigma i j| :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum 3
  calc ∑ i ∈ S ∩ H1 μ, (∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|) ^ 3
      ≤ ∑ i ∈ S ∩ H1 μ, (∑ j ∈ S.erase i, |Sigma i j|) ^ 3 :=
          Finset.sum_le_sum fun i _ => hsub i
    _ ≤ ∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => by positivity

/-- Bounding the path-graph error sum `sPath` by `∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 3`
via AM-GM and Hermitian symmetry. -/
theorem sum_path_H1_le_sum_cube {p : ℕ} (S : Finset (Fin p))
    (μ : EuclideanSpace ℝ (Fin p)) {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : Sigma.PosSemidef) :
    (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then
        |Sigma i j| * (∑ k ∈ (S ∩ H1 μ).erase i, |Sigma i k|) *
          (∑ l ∈ (S ∩ H1 μ).erase j, |Sigma j l|) else 0) ≤
      ∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 3 := by
  let d : Fin p → ℝ := fun i => ∑ j ∈ S.erase i, |Sigma i j|
  let d1 : Fin p → ℝ := fun i => ∑ j ∈ (S ∩ H1 μ).erase i, |Sigma i j|
  have hd_nn : ∀ i, 0 ≤ d i := fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd1_le : ∀ i, d1 i ≤ d i := fun i =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i Finset.inter_subset_left)
      fun _ _ _ => abs_nonneg _
  have hd1_nn : ∀ i, 0 ≤ d1 i := fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsymm : ∀ i j : Fin p, |Sigma i j| = |Sigma j i| := fun i j => by
    have h := hSigma.isHermitian.apply j i
    simp only [star_trivial] at h
    rw [h]
  have hpt : ∀ i j : Fin p,
      (if i ≠ j then |Sigma i j| * d1 i * d1 j else 0) ≤
        (if i ≠ j then (1 / 2 : ℝ) * |Sigma i j| * d i ^ 2 else 0) +
          (if i ≠ j then (1 / 2 : ℝ) * |Sigma i j| * d j ^ 2 else 0) := fun i j => by
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
      have h1 : d1 i * d1 j ≤ d i * d j :=
        mul_le_mul (hd1_le i) (hd1_le j) (hd1_nn j) (hd_nn i)
      have h2 : d i * d j ≤ (1 / 2 : ℝ) * d i ^ 2 + (1 / 2 : ℝ) * d j ^ 2 := by
        nlinarith [sq_nonneg (d i - d j)]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg (Sigma i j))
      linarith
  have hsum : (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then |Sigma i j| * d1 i * d1 j else 0) ≤
      (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then (1 / 2 : ℝ) * |Sigma i j| * d i ^ 2 else 0) +
        (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then (1 / 2 : ℝ) * |Sigma i j| * d j ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hpt i j
  have hleft : (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then (1 / 2 : ℝ) * |Sigma i j| * d i ^ 2 else 0) =
      (1 / 2 : ℝ) * ∑ i ∈ S, d i ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : (∑ j ∈ S, if i ≠ j then (1 / 2 : ℝ) * |Sigma i j| * d i ^ 2 else 0) =
        ((1 / 2 : ℝ) * d i ^ 2) * ∑ j ∈ S, if i ≠ j then |Sigma i j| else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsplit, ← sum_erase_eq_sum_ite S i (fun j => |Sigma i j|)]
    change (1 / 2 : ℝ) * d i ^ 2 * d i = _
    ring
  have hright : (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then (1 / 2 : ℝ) * |Sigma i j| * d j ^ 2 else 0) =
      (1 / 2 : ℝ) * ∑ i ∈ S, d i ^ 3 := by
    rw [Finset.sum_comm, ← hleft]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      simp only [ne_comm, hsymm j i]
  change (∑ i ∈ S, ∑ j ∈ S, if i ≠ j then |Sigma i j| * d1 i * d1 j else 0) ≤
      ∑ i ∈ S, d i ^ 3
  linarith

/-- Quadratic degree-sum bound: `∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 2 ≤ (#S) * S2`. -/
theorem sum_sq_abs_offDiag_le {p : ℕ} (S : Finset (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    (∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 2) ≤
      (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0 := by
  have hpt : ∀ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 2 ≤
      (#S : ℝ) * ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0 := fun i _ => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (S.erase i) (fun _ => (1 : ℝ))
      (fun j => |Sigma i j|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
    have hcard : (#(S.erase i) : ℝ) ≤ (#S : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset i S))
    have hS2_eq : ∑ j ∈ S.erase i, Sigma i j ^ 2 =
        ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0 :=
      sum_erase_eq_sum_ite S i (fun j => Sigma i j ^ 2)
    rw [hS2_eq] at h
    have hS2_nn : 0 ≤ ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcard hS2_nn)
  calc ∑ i ∈ S, (∑ j ∈ S.erase i, |Sigma i j|) ^ 2
      ≤ ∑ i ∈ S, (#S : ℝ) * ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0 :=
        Finset.sum_le_sum hpt
    _ = (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0 := by
        rw [← Finset.mul_sum]

/-- Bounding the distinct triple product sum `∑_{Distinct3} |σ_{ij} σ_{ik} σ_{jk}|` by
`(#S : ℝ) * ∑_{i ≠ j ∈ S} σ_{ij}^2`. -/
theorem sum3_distinct_abs_prod_le {p : ℕ} (S : Finset (Fin p))
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosSemidef)
    (hdiag : ∀ k, Sigma k k = 1) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
        if Distinct3 i j k then |Sigma i j * Sigma i k * Sigma j k| else 0) ≤
      (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0 := by
  have hpt : ∀ i j k : Fin p,
      (if Distinct3 i j k then |Sigma i j * Sigma i k * Sigma j k| else 0) ≤
        (if i ≠ j then (1 / 2 : ℝ) * Sigma i j ^ 2 else 0) +
          (if i ≠ k then (1 / 2 : ℝ) * Sigma i k ^ 2 else 0) := fun i j k => by
    by_cases hd : Distinct3 i j k
    · simp only [hd, ↓reduceIte, hd.1, hd.2.1, ne_eq, not_false_eq_true]
      have hjk : |Sigma j k| ≤ 1 := abs_sigma_le_one hSigma hdiag j k
      have hmul : |Sigma i j * Sigma i k * Sigma j k| ≤ |Sigma i j| * |Sigma i k| := by
        rw [abs_mul, abs_mul]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hjk
      have ham : |Sigma i j| * |Sigma i k| ≤ (1 / 2 : ℝ) * Sigma i j ^ 2 +
          (1 / 2 : ℝ) * Sigma i k ^ 2 := by
        nlinarith [sq_nonneg (|Sigma i j| - |Sigma i k|), sq_abs (Sigma i j), sq_abs (Sigma i k)]
      exact hmul.trans ham
    · simp only [hd, ↓reduceIte]
      split_ifs <;> positivity
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ S) => Finset.sum_le_sum fun j (_ : j ∈ S) =>
    Finset.sum_le_sum fun k (_ : k ∈ S) => hpt i j k
  simp only [Finset.sum_add_distrib] at hsum
  have hs1 : (∑ i ∈ S, ∑ j ∈ S, ∑ _k ∈ S, if i ≠ j then (1 / 2 : ℝ) * Sigma i j ^ 2 else 0) =
      (1 / 2 : ℝ) * (#S : ℝ) * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then Sigma i j ^ 2 else 0 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hs2 : (∑ i ∈ S, ∑ _j ∈ S, ∑ k ∈ S, if i ≠ k then (1 / 2 : ℝ) * Sigma i k ^ 2 else 0) =
      (1 / 2 : ℝ) * (#S : ℝ) * ∑ i ∈ S, ∑ k ∈ S, if i ≠ k then Sigma i k ^ 2 else 0 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  linarith

end DegreeSumBounds

/-! ### Centered Fourth-Moment Sum Expansion and One-Pair Reduction -/

section OnePairCumulantReduction

private lemma abs_centered_testInd_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (a : Fin p) (ω : Ω) :
    |testInd t (Z ω) a - ∫ ω', testInd t (Z ω') a ∂P| ≤ 1 := by
  have hm0 : 0 ≤ ∫ ω', testInd t (Z ω') a ∂P :=
    integral_nonneg fun ω' => testInd_nonneg t (Z ω') a
  have hm1 : ∫ ω', testInd t (Z ω') a ∂P ≤ 1 := by
    simpa using integral_mono ((memLp_testInd hZ t a 1).integrable le_rfl)
      (integrable_const (1 : ℝ)) fun ω' => testInd_le_one t (Z ω') a
  rw [abs_le]
  constructor <;> linarith [testInd_nonneg t (Z ω) a, testInd_le_one t (Z ω) a]

private lemma measurable_centered_testInd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P) (t : ℝ) (a : Fin p) :
    AEMeasurable (fun ω => testInd t (Z ω) a - ∫ ω', testInd t (Z ω') a ∂P) P :=
  ((measurable_testInd t a).comp_aemeasurable hZ).sub aemeasurable_const

private lemma integrable_centered_prod2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (i j : Fin p) :
    Integrable (fun ω =>
      (testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P) *
        (testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P)) P := by
  refine Integrable.of_bound
    (((measurable_centered_testInd hZ t i).mul
      (measurable_centered_testInd hZ t j)).aestronglyMeasurable)
    1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P| *
        |testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P|
      ≤ 1 * 1 := mul_le_mul (abs_centered_testInd_le_one hZ t i ω)
          (abs_centered_testInd_le_one hZ t j ω) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma integrable_centered_prod3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (i j k : Fin p) :
    Integrable (fun ω =>
      (testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P) *
        (testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P) *
        (testInd t (Z ω) k - ∫ ω', testInd t (Z ω') k ∂P)) P := by
  refine Integrable.of_bound
    ((((measurable_centered_testInd hZ t i).mul
      (measurable_centered_testInd hZ t j)).mul
      (measurable_centered_testInd hZ t k)).aestronglyMeasurable)
    1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hi := abs_centered_testInd_le_one hZ t i ω
  have hj := abs_centered_testInd_le_one hZ t j ω
  have hk := abs_centered_testInd_le_one hZ t k ω
  calc |testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P| *
        |testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P| *
        |testInd t (Z ω) k - ∫ ω', testInd t (Z ω') k ∂P|
      ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

private lemma integrable_centered_prod4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (i j k l : Fin p) :
    Integrable (fun ω =>
      (testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P) *
        (testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P) *
        (testInd t (Z ω) k - ∫ ω', testInd t (Z ω') k ∂P) *
        (testInd t (Z ω) l - ∫ ω', testInd t (Z ω') l ∂P)) P := by
  refine Integrable.of_bound
    (((((measurable_centered_testInd hZ t i).mul
      (measurable_centered_testInd hZ t j)).mul
      (measurable_centered_testInd hZ t k)).mul
      (measurable_centered_testInd hZ t l)).aestronglyMeasurable)
    1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have hi := abs_centered_testInd_le_one hZ t i ω
  have hj := abs_centered_testInd_le_one hZ t j ω
  have hk := abs_centered_testInd_le_one hZ t k ω
  have hl := abs_centered_testInd_le_one hZ t l ω
  calc |testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P| *
        |testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P| *
        |testInd t (Z ω) k - ∫ ω', testInd t (Z ω') k ∂P| *
        |testInd t (Z ω) l - ∫ ω', testInd t (Z ω') l ∂P|
      ≤ 1 * 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-- Centered fourth moment of a subset sum of rejection indicators equals the 4-fold sum of
`cumul4 P t Z i j k l`. -/
theorem fourth_moment_sum_eq_sum_cumul4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (S : Finset (Fin p)) :
    ∫ ω, ((∑ i ∈ S, testInd t (Z ω) i) - ∫ ω', (∑ i ∈ S, testInd t (Z ω') i) ∂P) ^ 4 ∂P =
      ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, cumul4 P t Z i j k l := by
  let c : Fin p → Ω → ℝ := fun a ω => testInd t (Z ω) a - ∫ ω', testInd t (Z ω') a ∂P
  have hmean : (∫ ω', (∑ i ∈ S, testInd t (Z ω') i) ∂P) =
      ∑ i ∈ S, ∫ ω', testInd t (Z ω') i ∂P :=
    integral_finsetSum S fun i _ => (memLp_testInd hZ t i 1).integrable le_rfl
  have hexp : ∀ ω : Ω,
      ((∑ i ∈ S, testInd t (Z ω) i) - ∫ ω', (∑ i ∈ S, testInd t (Z ω') i) ∂P) ^ 4 =
        ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, c i ω * c j ω * c k ω * c l ω := fun ω => by
    rw [hmean, ← Finset.sum_sub_distrib]
    change (∑ i ∈ S, c i ω) ^ 4 = _
    calc (∑ i ∈ S, c i ω) ^ 4
        = (∑ i ∈ S, c i ω) * ((∑ j ∈ S, c j ω) * ((∑ k ∈ S, c k ω) * (∑ l ∈ S, c l ω))) := by
            ring
      _ = ∑ i ∈ S, c i ω * ((∑ j ∈ S, c j ω) * ((∑ k ∈ S, c k ω) * (∑ l ∈ S, c l ω))) :=
            Finset.sum_mul _ _ _
      _ = ∑ i ∈ S, ∑ j ∈ S, c i ω * (c j ω * ((∑ k ∈ S, c k ω) * (∑ l ∈ S, c l ω))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, c i ω * (c j ω * (c k ω * (∑ l ∈ S, c l ω))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, c i ω * c j ω * c k ω * c l ω := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexp]
  have hint4 : ∀ i j k l : Fin p, Integrable (fun ω => c i ω * c j ω * c k ω * c l ω) P :=
    fun i j k l => integrable_centered_prod4 hZ t i j k l
  have hint3 : ∀ i j k : Fin p,
      Integrable (fun ω => ∑ l ∈ S, c i ω * c j ω * c k ω * c l ω) P :=
    fun i j k => integrable_finsetSum S fun l _ => hint4 i j k l
  have hint2 : ∀ i j : Fin p,
      Integrable (fun ω => ∑ k ∈ S, ∑ l ∈ S, c i ω * c j ω * c k ω * c l ω) P :=
    fun i j => integrable_finsetSum S fun k _ => hint3 i j k
  have hint1 : ∀ i : Fin p,
      Integrable (fun ω => ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, c i ω * c j ω * c k ω * c l ω) P :=
    fun i => integrable_finsetSum S fun j _ => hint2 i j
  rw [integral_finsetSum S fun i _ => hint1 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum S fun j _ => hint2 i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum S fun k _ => hint3 i j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact integral_finsetSum S fun l _ => hint4 i j k l

/-- Exact algebraic reduction of a one-pair fourth-order cumulant `cumul4 P t Z i j k k` using
idempotence `testInd ^ 2 = testInd` (`Supp.tex:756`). -/
theorem cumul4_one_pair_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (i j k : Fin p) :
    cumul4 P t Z i j k k =
      (1 - 2 * ∫ ω', testInd t (Z ω') k ∂P) * cumul3 P t Z i j k +
        ((∫ ω', testInd t (Z ω') k ∂P) * (1 - ∫ ω', testInd t (Z ω') k ∂P)) *
          cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] := by
  let X : Fin p → Ω → ℝ := fun a ω => testInd t (Z ω) a
  let m : Fin p → ℝ := fun a => ∫ ω', X a ω' ∂P
  have hid : ∀ ω : Ω, (X i ω - m i) * (X j ω - m j) * (X k ω - m k) * (X k ω - m k) =
      (1 - 2 * m k) * ((X i ω - m i) * (X j ω - m j) * (X k ω - m k)) +
        (m k * (1 - m k)) * ((X i ω - m i) * (X j ω - m j)) := fun ω => by
    have hsq : X k ω ^ 2 = X k ω := testInd_sq t (Z ω) k
    have h1 : (X k ω - m k) ^ 2 = (1 - 2 * m k) * (X k ω - m k) + m k * (1 - m k) := by
      calc (X k ω - m k) ^ 2 = X k ω ^ 2 - 2 * m k * X k ω + m k ^ 2 := by ring
        _ = X k ω - 2 * m k * X k ω + m k ^ 2 := by rw [hsq]
        _ = (1 - 2 * m k) * (X k ω - m k) + m k * (1 - m k) := by ring
    calc (X i ω - m i) * (X j ω - m j) * (X k ω - m k) * (X k ω - m k)
        = (X i ω - m i) * (X j ω - m j) * (X k ω - m k) ^ 2 := by ring
      _ = (X i ω - m i) * (X j ω - m j) * ((1 - 2 * m k) * (X k ω - m k) + m k * (1 - m k)) := by
          rw [h1]
      _ = _ := by ring
  have hc3 : Integrable (fun ω => (X i ω - m i) * (X j ω - m j) * (X k ω - m k)) P :=
    integrable_centered_prod3 hZ t i j k
  have hc2 : Integrable (fun ω => (X i ω - m i) * (X j ω - m j)) P :=
    integrable_centered_prod2 hZ t i j
  have hcov_eq : cov[fun ω => X i ω, fun ω => X j ω; P] =
      ∫ ω, (X i ω - m i) * (X j ω - m j) ∂P := rfl
  rw [cumul4_def, cumul3_def]
  change ∫ ω, (X i ω - m i) * (X j ω - m j) * (X k ω - m k) * (X k ω - m k) ∂P = _
  simp_rw [hid]
  rw [integral_add (hc3.const_mul _) (hc2.const_mul _), integral_const_mul, integral_const_mul,
    hcov_eq]

/-- Universal bound `|cumul4 P t Z i j k l| ≤ 1`. -/
theorem abs_cumul4_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Z : Ω → EuclideanSpace ℝ (Fin p)} (hZ : AEMeasurable Z P)
    (t : ℝ) (i j k l : Fin p) :
    |cumul4 P t Z i j k l| ≤ 1 := by
  have hpt : ∀ ω : Ω, |(testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P) *
      (testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P) *
      (testInd t (Z ω) k - ∫ ω', testInd t (Z ω') k ∂P) *
      (testInd t (Z ω) l - ∫ ω', testInd t (Z ω') l ∂P)| ≤ 1 := fun ω => by
    rw [abs_mul, abs_mul, abs_mul]
    have hi := abs_centered_testInd_le_one hZ t i ω
    have hj := abs_centered_testInd_le_one hZ t j ω
    have hk := abs_centered_testInd_le_one hZ t k ω
    have hl := abs_centered_testInd_le_one hZ t l ω
    calc |testInd t (Z ω) i - ∫ ω', testInd t (Z ω') i ∂P| *
          |testInd t (Z ω) j - ∫ ω', testInd t (Z ω') j ∂P| *
          |testInd t (Z ω) k - ∫ ω', testInd t (Z ω') k ∂P| *
          |testInd t (Z ω) l - ∫ ω', testInd t (Z ω') l ∂P|
        ≤ 1 * 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  rw [cumul4_def]
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (integrable_centered_prod4 hZ t i j k l).abs (integrable_const (1 : ℝ))
    hpt

/-- Pointwise bound `|cumul4 P t Z i j k k| ≤ |cumul3 P t Z i j k| + |covTest t μ Sigma i j|`
under `HasLaw Z (multivariateGaussian μ Sigma) P`. -/
theorem abs_cumul4_one_pair_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (t : ℝ) (i j k : Fin p) :
    |cumul4 P t Z i j k k| ≤ |cumul3 P t Z i j k| + |covTest t μ Sigma i j| := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hm0 : 0 ≤ ∫ ω', testInd t (Z ω') k ∂P :=
    integral_nonneg fun ω => testInd_nonneg t (Z ω) k
  have hm1 : ∫ ω', testInd t (Z ω') k ∂P ≤ 1 := by
    simpa using integral_mono ((memLp_testInd hZ.aemeasurable t k 1).integrable le_rfl)
      (integrable_const (1 : ℝ)) fun ω => testInd_le_one t (Z ω) k
  have hc1 : |1 - 2 * ∫ ω', testInd t (Z ω') k ∂P| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hc2 : |(∫ ω', testInd t (Z ω') k ∂P) * (1 - ∫ ω', testInd t (Z ω') k ∂P)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hm0 (sub_nonneg.mpr hm1))]
    nlinarith
  rw [cumul4_one_pair_eq hZ.aemeasurable t i j k,
    cov_testInd_eq_hasLaw Sigma hZ t i j, ← covTest_def]
  have htri := abs_add_le
    ((1 - 2 * ∫ ω', testInd t (Z ω') k ∂P) * cumul3 P t Z i j k)
    ((∫ ω', testInd t (Z ω') k ∂P) * (1 - ∫ ω', testInd t (Z ω') k ∂P) * covTest t μ Sigma i j)
  rw [abs_mul, abs_mul] at htri
  have ha : |1 - 2 * ∫ ω', testInd t (Z ω') k ∂P| * |cumul3 P t Z i j k| ≤
      |cumul3 P t Z i j k| := mul_le_of_le_one_left (abs_nonneg _) hc1
  have hb : |(∫ ω', testInd t (Z ω') k ∂P) * (1 - ∫ ω', testInd t (Z ω') k ∂P)| *
      |covTest t μ Sigma i j| ≤ |covTest t μ Sigma i j| :=
    mul_le_of_le_one_left (abs_nonneg _) hc2
  linarith

end OnePairCumulantReduction

end Papers.arxiv_2207_00926

end
