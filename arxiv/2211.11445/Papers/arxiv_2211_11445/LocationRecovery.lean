module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Kumar Upadhyaya, Srinivas Vivek,
   "Revisiting a Privacy-Preserving Location-based Service Protocol using Edge Computing",
   arXiv:2211.11445, https://arxiv.org/abs/2211.11445, DOI:
   https://doi.org/10.1145/3538969.3544432. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import Papers.arxiv_2211_11445.Protocol

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Security Implications: Virtual and Actual Location Recovery (`arXiv:2211.11445` §3.1)

Formalizes Section 3.1 of Upadhyaya and Vivek (`arXiv:2211.11445`), analyzing the consequences
when `z = 2^l + dₐ - d_b` (hence all pairwise differences `d_i - d_j`) is leaked to the LBS:

* **Pairwise difference extraction & linear-system formalization note** (`main.tex:369-373`):
  subtracting `2^l` yields `d_i - d_j`. Because the linear system `{d_i - d_j = Δ_{ij}}` is
  invariant under uniform shifts `d_i ↦ d_i + c`, `(d_1, ..., d_n)` is not uniquely determined by
  those linear equations alone (`exists_distinct_same_pairwiseDiff`).
* **Repaired Euclidean recovery from pairwise differences** (`main.tex:370-384`): substituting
  `d_i = sqDist v (poi i)` into `d_i - d_j` cancels `‖v‖^2`, yielding a linear system
  (`trilaterateFromSqDiff`) that uniquely recovers `v = (X_va, Y_va)` and all `d_i` whenever three
  POIs are non-collinear (`eq_of_sqDist_sub_threeAnchors`,
  `recover_all_sqDists_of_sqDist_sub`).
* **Circle-intersection trilateration** (`main.tex:374-384`): directly instantiates
  `EuclideanGeometry.eq_circleInterPos_or_circleInterNeg_of_dist_eq`,
  `EuclideanGeometry.trilaterateThreeAnchors_eq_self_of_not_collinear`, and
  `EuclideanGeometry.eq_of_dist_eq_threeAnchors` from
  `PaperLib.Geometry.Euclidean.AnnulusTrilateration`.
* **Moving-average inversion and initial randomness** (`main.tex:385-403`): recovers `(X_a, Y_a)`
  given historical coordinates (`recover_location_of_virtualLocation`), proves independence from
  initial random values for `η ≥ t` (`virtualLocation_eq_of_eqOn_pos`), and proves
  non-recoverability of individual points when initial values are unknown (`t ≥ 2`,
  `exists_distinct_locations_same_virtualLocation`).
-/

public section

namespace Papers.arxiv_2211_11445

open EuclideanGeometry

section LinearDifferenceSystemNote

/-- Recovering the signed difference `dₐ - d_b` from `z = 2^l + dₐ - d_b` (`main.tex:369-370`)
whenever `d_b ≤ 2^l + dₐ`. -/
theorem int_diff_of_shiftedDiff {l dₐ d_b : ℕ} (hbound : d_b ≤ 2 ^ l + dₐ) :
    (shiftedDiff l dₐ d_b : ℤ) - (2 ^ l : ℤ) = (dₐ : ℤ) - (d_b : ℤ) :=
  shiftedDiff_sub_two_pow_int hbound

/-- Real-valued version of `int_diff_of_shiftedDiff`. -/
theorem real_diff_of_shiftedDiff {l dₐ d_b : ℕ} (hbound : d_b ≤ 2 ^ l + dₐ) :
    (shiftedDiff l dₐ d_b : ℝ) - (2 : ℝ) ^ l = (dₐ : ℝ) - (d_b : ℝ) := by
  have h := int_diff_of_shiftedDiff hbound
  have hr : ((shiftedDiff l dₐ d_b : ℤ) - (2 ^ l : ℤ) : ℝ) = ((dₐ : ℤ) - (d_b : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast at hr
  exact hr

/-- The `n × n` matrix of pairwise distance differences `d_i - d_j` recovered by subtracting
`2 ^ l` from `z_{ij}` (`main.tex:370-373`). -/
def pairwiseDiff {n : ℕ} (d : Fin n → ℝ) (i j : Fin n) : ℝ :=
  d i - d j

/-- Uniform shift invariance of the pairwise difference system (`main.tex:370-373` note):
adding any constant `c` to every `d_i` preserves all `n(n - 1)/2` equations `d_i - d_j`. -/
theorem pairwiseDiff_shift_invariant {n : ℕ} (d : Fin n → ℝ) (c : ℝ) :
    pairwiseDiff (fun i ↦ d i + c) = pairwiseDiff d := by
  funext i j
  simp only [pairwiseDiff]
  ring

/-- Counterexample for the claim in `main.tex:370-373`: for every `n ≥ 1` (including `n = 3`,
where `n(n - 1)/2 = 3 ≥ n`), distinct distance vectors `d₁ ≠ d₂` satisfy the exact same pairwise
difference equations `d i - d j`. -/
theorem exists_distinct_same_pairwiseDiff {n : ℕ} (hn : 1 ≤ n) :
    ∃ d₁ d₂ : Fin n → ℝ, d₁ ≠ d₂ ∧ pairwiseDiff d₁ = pairwiseDiff d₂ := by
  let d₁ : Fin n → ℝ := fun i ↦ (i.val : ℝ) ^ 2
  let d₂ : Fin n → ℝ := fun i ↦ (i.val : ℝ) ^ 2 + 1
  refine ⟨d₁, d₂, ?_, (pairwiseDiff_shift_invariant d₁ 1).symm⟩
  intro heq
  have h0 := congrFun heq ⟨0, hn⟩
  dsimp [d₁, d₂] at h0
  linarith

end LinearDifferenceSystemNote

section EuclideanDifferenceTrilateration

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Linearization of the difference of two squared Euclidean distances (`main.tex:370-384`
repaired): `sqDist v p₁ - sqDist v p₂ = 2 * ⟪v, p₂ - p₁⟫ + (‖p₁‖^2 - ‖p₂‖^2)`, canceling
`‖v‖^2` directly without needing `d_1` individually. -/
theorem sqDist_sub_sqDist_eq (v p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    sqDist v p₁ - sqDist v p₂ =
      2 * inner ℝ v (p₂ - p₁) + (‖p₁‖ ^ 2 - ‖p₂‖ ^ 2) := by
  rw [sqDist_eq_coords, sqDist_eq_coords, fin2_inner_eq]
  have h1 : ‖p₁‖ ^ 2 = p₁ 0 ^ 2 + p₁ 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring
  have h2 : ‖p₂‖ ^ 2 = p₂ 0 ^ 2 + p₂ 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring
  rw [h1, h2]
  simp only [PiLp.sub_apply]
  ring

/-- Inner-product identity for centered difference `v - p₁` in terms of `δ₁₂ = sqDist v p₁ -
sqDist v p₂`. -/
theorem inner_sub_eq_of_sqDist_sub (v p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (v - p₁) (p₂ - p₁) =
      ((sqDist v p₁ - sqDist v p₂) + ‖p₂ - p₁‖ ^ 2) / 2 := by
  rw [sqDist_eq_dist_sq, sqDist_eq_dist_sq, dist_eq_norm v p₁, dist_eq_norm v p₂,
    show v - p₂ = (v - p₁) - (p₂ - p₁) by abel, norm_sub_sq_real (v - p₁) (p₂ - p₁)]
  ring

/-- Closed-form linear recovery of a planar virtual location `v` from three POIs `p₁, p₂, p₃` and
only the two squared-distance differences `δ₁₂ = d₁ - d₂` and `δ₁₃ = d₁ - d₃`. -/
noncomputable def trilaterateFromSqDiff (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (δ₁₂ δ₁₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let v := p₂ - p₁
  let w := p₃ - p₁
  let b₁ := (δ₁₂ + ‖v‖ ^ 2) / 2
  let b₂ := (δ₁₃ + ‖w‖ ^ 2) / 2
  p₁ + (planarCross v w)⁻¹ • (b₂ • rot90 v - b₁ • rot90 w)

/-- Exact recovery of `x` from `sqDist x p₁ - sqDist x p₂` and `sqDist x p₁ - sqDist x p₃`
whenever `p₁, p₂, p₃` are non-collinear (`main.tex:370-384` repaired). -/
theorem trilaterateFromSqDiff_eq_self {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) :
    trilaterateFromSqDiff p₁ p₂ p₃
      (sqDist x p₁ - sqDist x p₂) (sqDist x p₁ - sqDist x p₃) = x := by
  have hne : planarCross (p₂ - p₁) (p₃ - p₁) ≠ 0 :=
    (planarCross_ne_zero_iff_not_collinear p₁ p₂ p₃).mpr hnc
  unfold trilaterateFromSqDiff
  dsimp only
  rw [← inner_sub_eq_of_sqDist_sub x p₁ p₂, ← inner_sub_eq_of_sqDist_sub x p₁ p₃]
  set v := p₂ - p₁
  set w := p₃ - p₁
  set z := x - p₁
  have hvec : inner ℝ z w • rot90 v - inner ℝ z v • rot90 w = planarCross v w • z := by
    ext i
    fin_cases i
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, fin2_inner_eq, planarCross_def,
        rot90_apply_zero, Fin.zero_eta]
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, fin2_inner_eq, planarCross_def,
        rot90_apply_one, Fin.mk_one]
      ring
  rw [hvec, smul_smul, inv_mul_cancel₀ hne, one_smul]
  dsimp [z]
  abel

/-- Uniqueness of the virtual location `x` and all squared distances `sqDist x (poi i)` from
pairwise squared-distance differences at three non-collinear POIs (`main.tex:370-384`). -/
theorem eq_of_sqDist_sub_threeAnchors {p₁ p₂ p₃ x y : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (h₁₂ : sqDist x p₁ - sqDist x p₂ = sqDist y p₁ - sqDist y p₂)
    (h₁₃ : sqDist x p₁ - sqDist x p₃ = sqDist y p₁ - sqDist y p₃) :
    x = y := by
  rw [← trilaterateFromSqDiff_eq_self hnc x, ← trilaterateFromSqDiff_eq_self hnc y, h₁₂, h₁₃]

/-- Recovery of all `n` squared distances `d_i = sqDist va (poi i)` from pairwise differences
alone whenever three POIs `i₁, i₂, i₃` are non-collinear (repaired security implication for
`main.tex:370-373`). -/
theorem recover_all_sqDists_of_sqDist_sub {n : ℕ} (poi : Fin n → EuclideanSpace ℝ (Fin 2))
    {i₁ i₂ i₃ : Fin n}
    (hnc : ¬ Collinear ℝ ({poi i₁, poi i₂, poi i₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (va : EuclideanSpace ℝ (Fin 2)) :
    let vRec := trilaterateFromSqDiff (poi i₁) (poi i₂) (poi i₃)
      (sqDist va (poi i₁) - sqDist va (poi i₂)) (sqDist va (poi i₁) - sqDist va (poi i₃))
    vRec = va ∧ ∀ i : Fin n, sqDist vRec (poi i) = sqDist va (poi i) := by
  have hrec := trilaterateFromSqDiff_eq_self hnc va
  exact ⟨hrec, fun i ↦ by rw [hrec]⟩

/-- Two-circle intersection dichotomy (`main.tex:375-380`), directly via
`PaperLib.Geometry.Euclidean.AnnulusTrilateration`. -/
theorem two_circles_inter_eq_pos_or_neg {p₁ p₂ x : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hne : p₁ ≠ p₂) (hx₁ : dist x p₁ = r₁) (hx₂ : dist x p₂ = r₂) :
    x = circleInterPos p₁ p₂ r₁ r₂ ∨ x = circleInterNeg p₁ p₂ r₁ r₂ :=
  eq_circleInterPos_or_circleInterNeg_of_dist_eq hne hx₁ hx₂

/-- Three-circle intersection recovery and uniqueness (`main.tex:381-384`), directly via
`PaperLib.Geometry.Euclidean.AnnulusTrilateration`. -/
theorem three_circles_inter_unique {p₁ p₂ p₃ x y : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (h₁ : dist x p₁ = dist y p₁) (h₂ : dist x p₂ = dist y p₂) (h₃ : dist x p₃ = dist y p₃) :
    x = y ∧ trilaterateThreeAnchors p₁ p₂ p₃ (dist x p₁) (dist x p₂) (dist x p₃) = x :=
  ⟨eq_of_dist_eq_threeAnchors ((planarCross_ne_zero_iff_not_collinear p₁ p₂ p₃).mpr hnc) h₁ h₂ h₃,
   trilaterateThreeAnchors_eq_self_of_not_collinear hnc x⟩

/-- Sharpness of non-collinearity: if all POIs are collinear on the `x`-axis, distinct points
`(0, 1)` and `(0, -1)` share identical distances and squared-distance differences to every POI. -/
theorem exists_collinear_ambiguous_sqDist_sub :
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 ![(i : ℝ), 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    x₁ ≠ x₂ ∧ (∀ i : ℕ, sqDist x₁ (p i) = sqDist x₂ (p i)) ∧
      (∀ i j : ℕ, sqDist x₁ (p i) - sqDist x₁ (p j) = sqDist x₂ (p i) - sqDist x₂ (p j)) := by
  intro p x₁ x₂
  have hne : x₁ ≠ x₂ := by
    intro h
    have hy := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
    norm_num [x₁, x₂] at hy
  have hsq : ∀ i : ℕ, sqDist x₁ (p i) = sqDist x₂ (p i) := fun i ↦ by
    rw [sqDist_eq_coords, sqDist_eq_coords]
    norm_num [x₁, x₂, p]
  exact ⟨hne, hsq, fun i j ↦ by rw [hsq i, hsq j]⟩

end EuclideanDifferenceTrilateration

section MovingAverageRecovery

/-- Exact recovery of the current user's location vector from the virtual location and the
`t - 1` preceding coordinates (`main.tex:391-396`). -/
theorem recover_location_of_virtualLocation {t : ℕ} (ht : 0 < t)
    (loc : ℤ → EuclideanSpace ℝ (Fin 2)) (η : ℤ) :
    loc η = (t : ℝ) • virtualLocation t loc η - ∑ s ∈ Finset.Ico 1 t, loc (η - s) := by
  rw [smul_virtualLocation ht, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) ht]
  rw [show Finset.Ico 0 1 = ({0} : Finset ℕ) by decide]
  simp

/-- Exact recovery of `X_a` matching `main.tex:392`. -/
theorem recover_x_of_virtualLocation {t : ℕ} (ht : 0 < t)
    (loc : ℤ → EuclideanSpace ℝ (Fin 2)) (η : ℤ) :
    loc η 0 = (t : ℝ) * virtualLocation t loc η 0 -
      ∑ s ∈ Finset.Ico 1 t, loc (η - s) 0 := by
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0)
    (recover_location_of_virtualLocation ht loc η)
  simpa [WithLp.ofLp_sum] using h

/-- Exact recovery of `Y_a` matching `main.tex:395`. -/
theorem recover_y_of_virtualLocation {t : ℕ} (ht : 0 < t)
    (loc : ℤ → EuclideanSpace ℝ (Fin 2)) (η : ℤ) :
    loc η 1 = (t : ℝ) * virtualLocation t loc η 1 -
      ∑ s ∈ Finset.Ico 1 t, loc (η - s) 1 := by
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1)
    (recover_location_of_virtualLocation ht loc η)
  simpa [WithLp.ofLp_sum] using h

/-- Initial random history elimination (`main.tex:398-401`): once `t` genuine queries have been
invoked (`η ≥ t`), the virtual location depends only on genuine coordinates `loc k` (`1 ≤ k`) and
is completely unaffected by initial values `loc k` for `k ≤ 0`. -/
theorem virtualLocation_eq_of_eqOn_pos (t : ℕ)
    {loc₁ loc₂ : ℤ → EuclideanSpace ℝ (Fin 2)}
    (hagree : ∀ k : ℤ, 1 ≤ k → loc₁ k = loc₂ k)
    {η : ℤ} (hη : (t : ℤ) ≤ η) :
    virtualLocation t loc₁ η = virtualLocation t loc₂ η := by
  apply virtualLocation_congr
  intro s hs
  apply hagree
  omega

/-- Non-recoverability of individual points from virtual locations alone when initial historical
values are unknown (`main.tex:401-403`): for every window `t ≥ 2`, there exist everywhere-distinct
location trajectories `loc₁, loc₂` whose moving-average virtual locations coincide for all `η : ℤ`.
-/
theorem exists_distinct_locations_same_virtualLocation {t : ℕ} (ht : 2 ≤ t) :
    ∃ loc₁ loc₂ : ℤ → EuclideanSpace ℝ (Fin 2),
      (∀ k : ℤ, loc₁ k ≠ loc₂ k) ∧
      (∀ η : ℤ, virtualLocation t loc₁ η = virtualLocation t loc₂ η) := by
  let δ : ℤ → ℝ := fun k ↦ if k % (t : ℤ) = 0 then (t : ℝ) - 1 else -1
  let loc₁ : ℤ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let loc₂ : ℤ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![δ k, 0]
  refine ⟨loc₁, loc₂, ?_, ?_⟩
  · intro k heq
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq
    dsimp [loc₁, loc₂, δ] at h0
    split_ifs at h0
    · have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    · norm_num at h0
  · intro η
    have ht0 : 0 < t := lt_of_lt_of_le (by decide) ht
    have htZ : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht0
    have hzero : ∑ s ∈ Finset.range t, loc₁ (η - s) = 0 := by simp [loc₁]
    rw [virtualLocation_eq_zero_of_sum_eq_zero t loc₁ η hzero]
    symm
    apply virtualLocation_eq_zero_of_sum_eq_zero
    ext i
    fin_cases i
    · simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
      change ∑ s ∈ Finset.range t, δ (η - s) = 0
      let r : ℕ := (η % (t : ℤ)).toNat
      have hr_lt : r < t := by
        have h1 : 0 ≤ η % (t : ℤ) := Int.emod_nonneg η htZ.ne'
        have h2 : η % (t : ℤ) < (t : ℤ) := Int.emod_lt_of_pos η htZ
        omega
      have hr_eq : (r : ℤ) = η % (t : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg η htZ.ne')
      have hiff : ∀ s ∈ Finset.range t, (η - (s : ℤ)) % (t : ℤ) = 0 ↔ s = r := by
        intro s hs
        rw [Finset.mem_range] at hs
        constructor
        · intro hdiv
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
          have hdiv_eq : η = (t : ℤ) * (η / (t : ℤ)) + (r : ℤ) := by
            rw [hr_eq, Int.emod_def]
            ring
          have hdiff : (s : ℤ) - (r : ℤ) = (t : ℤ) * (η / (t : ℤ) - q) := by linarith
          have hm : η / (t : ℤ) - q = 0 := by nlinarith
          rw [hm, mul_zero] at hdiff
          omega
        · rintro rfl
          rw [hr_eq, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
      have hsplit : ∑ s ∈ Finset.range t, δ (η - s) =
          (∑ s ∈ Finset.range t, if s = r then (t : ℝ) else 0) +
            ∑ s ∈ Finset.range t, (-1 : ℝ) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s hs
        dsimp only [δ]
        have heq := hiff s hs
        split_ifs with hcond hsr hsr
        · ring
        · exact absurd (heq.mp hcond) hsr
        · exact absurd (heq.mpr hsr) hcond
        · ring
      rw [hsplit, Finset.sum_ite_eq', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [Finset.mem_range, hr_lt, ↓reduceIte]
      ring
    · simp [loc₂]

/-- Concrete end-to-end recovery witness (`main.tex:370-396`): with `t = 3`, historical sequence
`loc(1) = (1, 1), loc(2) = (2, 0), loc(3) = (3, 1)`, and three non-collinear POIs `(0,0), (1,0),
(0,1)`, `trilaterateFromSqDiff` recovers the exact virtual location `va = (2, 2/3)` from pairwise
squared-distance differences, and moving-average inversion recovers the user's true location
`loc(3) = (3, 1)`. -/
theorem recover_user_and_virtual_location_witness :
    let poi : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let loc : ℤ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 1 then WithLp.toLp 2 ![1, 1]
      else if k = 2 then WithLp.toLp 2 ![2, 0]
      else WithLp.toLp 2 ![3, 1]
    let va := virtualLocation 3 loc 3
    let δ₁₂ := sqDist va (poi 0) - sqDist va (poi 1)
    let δ₁₃ := sqDist va (poi 0) - sqDist va (poi 2)
    ¬ Collinear ℝ ({poi 0, poi 1, poi 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      trilaterateFromSqDiff (poi 0) (poi 1) (poi 2) δ₁₂ δ₁₃ = va ∧
      (3 : ℝ) • trilaterateFromSqDiff (poi 0) (poi 1) (poi 2) δ₁₂ δ₁₃ -
        ∑ s ∈ Finset.Ico 1 3, loc (3 - s) = loc 3 := by
  intro poi loc va δ₁₂ δ₁₃
  have hnc : ¬ Collinear ℝ ({poi 0, poi 1, poi 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← planarCross_ne_zero_iff_not_collinear, planarCross_def]
    norm_num [poi]
  have hrec := trilaterateFromSqDiff_eq_self hnc va
  have hloc := recover_location_of_virtualLocation (by decide : 0 < 3) loc 3
  refine ⟨hnc, hrec, ?_⟩
  rw [hrec]
  exact hloc.symm

end MovingAverageRecovery

end Papers.arxiv_2211_11445
