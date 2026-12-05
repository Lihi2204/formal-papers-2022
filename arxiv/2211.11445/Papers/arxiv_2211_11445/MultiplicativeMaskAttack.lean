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

public import Papers.arxiv_2211_11445.LocationRecovery

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cryptanalysis of the Multiplicatively Masked Difference Fix (`arXiv:2211.11445` §3.2)

Formalizes Section 3.2 ("Another Failed Attempt") of Upadhyaya and Vivek (`arXiv:2211.11445`),
analyzing the scheme `z = (dₐ - d_b) · R`:

* **Small-factor recovery** (`main.tex:419-427`): when `0 ≤ dₐ, d_b ≤ m`, the difference
  `Δ = dₐ - d_b` satisfies `|Δ| ≤ m` and `Δ ∣ z`. Zero outputs reveal `dₐ = d_b` whenever
  `R ≠ 0` (`maskedProduct_eq_zero_iff`), and nonzero outputs restrict `Δ` to the finite set
  `boundedDivisors m z` (`diff_mem_boundedDivisors`). Clarifies the variable-naming swap in
  `main.tex:421-426` (`large_mask_not_bounded_witness`).
* **Multi-pair consistency & unique attack witness** (`main.tex:428-431`): defines
  `ConsistentDiffMatrix`, proves the true difference matrix is consistent
  (`trueDiffMatrix_consistent`), and constructs a concrete non-degenerate 3-POI attack instance
  where consistency uniquely determines `(d_i - d_j)` and recovers `(X_va, Y_va)`
  (`exists_unique_consistent_attack_instance`).
* **Worst-case candidate ambiguity** (`main.tex:430-431`): constructs distinct planar virtual
  locations `va₁ ≠ va₂` and positive masks yielding identical observed `z_{ij}`
  (`exists_multiple_consistent_locations`).
-/

public section

namespace Papers.arxiv_2211_11445

open EuclideanGeometry

section FactorRecovery

/-- Multiplicatively masked distance difference `z = (dₐ - d_b) · R` (`main.tex:415`). -/
@[expose] def maskedProduct (dₐ d_b R : ℤ) : ℤ :=
  (dₐ - d_b) * R

/-- Whenever the random mask `R` is nonzero, `z = 0` iff `dₐ = d_b`. -/
theorem maskedProduct_eq_zero_iff {dₐ d_b R : ℤ} (hR : R ≠ 0) :
    maskedProduct dₐ d_b R = 0 ↔ dₐ = d_b := by
  unfold maskedProduct
  rw [mul_eq_zero]
  constructor
  · intro h
    exact sub_eq_zero.mp (h.resolve_right hR)
  · intro h
    left
    exact sub_eq_zero.mpr h

/-- When `0 ≤ dₐ, d_b ≤ m`, the true signed difference `dₐ - d_b` is a divisor of `z` bounded
in absolute value by `m`, and division by `R` (or by `dₐ - d_b`) recovers the complementary
factor (`main.tex:420-427`). -/
theorem diff_dvd_maskedProduct_and_bound {m : ℕ} {dₐ d_b R : ℤ}
    (ha0 : 0 ≤ dₐ) (ham : dₐ ≤ m) (hb0 : 0 ≤ d_b) (hbm : d_b ≤ m) :
    |dₐ - d_b| ≤ (m : ℤ) ∧ (dₐ - d_b) ∣ maskedProduct dₐ d_b R := by
  refine ⟨abs_le.mpr ⟨by omega, by omega⟩, ⟨R, ?_⟩⟩
  rfl

/-- Exact integer quotient identities recovering `dₐ - d_b = z / R` (`main.tex:426`) and
`R = z / (dₐ - d_b)`. -/
theorem maskedProduct_div_identities {dₐ d_b R : ℤ} (hR : R ≠ 0) (hd : dₐ ≠ d_b) :
    maskedProduct dₐ d_b R / R = dₐ - d_b ∧
      maskedProduct dₐ d_b R / (dₐ - d_b) = R := by
  unfold maskedProduct
  exact ⟨Int.mul_ediv_cancel _ hR, Int.mul_ediv_cancel_left _ (sub_ne_zero.mpr hd)⟩

/-- Finite candidate set of nonzero divisors `Δ` of `z` with `|Δ| ≤ m` (`main.tex:421-424`). -/
def boundedDivisors (m : ℕ) (z : ℤ) : Finset ℤ :=
  (Finset.Icc (-(m : ℤ)) (m : ℤ)).filter (fun Δ ↦ Δ ≠ 0 ∧ Δ ∣ z)

/-- Exact membership specification for `boundedDivisors`. -/
theorem mem_boundedDivisors_iff (m : ℕ) (z Δ : ℤ) :
    Δ ∈ boundedDivisors m z ↔ Δ ≠ 0 ∧ |Δ| ≤ (m : ℤ) ∧ Δ ∣ z := by
  simp only [boundedDivisors, Finset.mem_filter, Finset.mem_Icc, abs_le]
  tauto

/-- Completeness of small-divisor search (`main.tex:420-427`): whenever `0 ≤ dₐ, d_b ≤ m` and
`dₐ ≠ d_b`, the true difference `dₐ - d_b` lies in `boundedDivisors m (maskedProduct dₐ d_b R)`. -/
theorem diff_mem_boundedDivisors {m : ℕ} {dₐ d_b R : ℤ}
    (ha0 : 0 ≤ dₐ) (ham : dₐ ≤ m) (hb0 : 0 ≤ d_b) (hbm : d_b ≤ m) (hd : dₐ ≠ d_b) :
    dₐ - d_b ∈ boundedDivisors m (maskedProduct dₐ d_b R) := by
  rw [mem_boundedDivisors_iff]
  have h := diff_dvd_maskedProduct_and_bound (R := R) ha0 ham hb0 hbm
  exact ⟨sub_ne_zero.mpr hd, h.1, h.2⟩

/-- Formalization note witness (`main.tex:421-426`): in `z = (dₐ - d_b) · R`, the factor bounded
by `m` is `Δ = dₐ - d_b`, whereas a large random mask `R` (the intended case) need not satisfy
`|R| ≤ m`. -/
theorem large_mask_not_bounded_witness :
    let m : ℕ := 10
    let dₐ : ℤ := 5
    let d_b : ℤ := 2
    let R : ℤ := 101
    let z := maskedProduct dₐ d_b R
    dₐ - d_b ∈ boundedDivisors m z ∧ R ∉ boundedDivisors m z := by
  refine ⟨?_, ?_⟩
  · exact diff_mem_boundedDivisors (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [mem_boundedDivisors_iff]
    decide

end FactorRecovery

section ConsistencyAndRecovery

/-- Consistency conditions for a candidate matrix `Δ : Fin n → Fin n → ℤ` of pairwise distance
differences against observed multiplicatively masked products `z : Fin n → Fin n → ℤ`
(`main.tex:428-431`). -/
structure ConsistentDiffMatrix {n : ℕ} (m : ℕ) (z : Fin n → Fin n → ℤ)
    (Δ : Fin n → Fin n → ℤ) : Prop where
  /-- Antisymmetry `Δ_{ij} = -Δ_{ji}`. -/
  antisymm : ∀ i j, Δ i j = -Δ j i
  /-- Cocycle consistency `Δ_{ij} + Δ_{jk} = Δ_{ik}`. -/
  cocycle : ∀ i j k, Δ i j + Δ j k = Δ i k
  /-- Bounded range `|Δ_{ij}| ≤ m`. -/
  bound : ∀ i j, |Δ i j| ≤ (m : ℤ)
  /-- Divisibility constraint `Δ_{ij} ∣ z_{ij}`. -/
  dvd : ∀ i j, Δ i j ∣ z i j
  /-- Zero consistency `z_{ij} = 0 ↔ Δ_{ij} = 0`. -/
  zero_iff : ∀ i j, z i j = 0 ↔ Δ i j = 0
  /-- Sign consistency (when masks `R_{ij} > 0` reveal the comparison sign, `main.tex:417`). -/
  sign_eq : ∀ i j, (0 < z i j ↔ 0 < Δ i j) ∧ (z i j < 0 ↔ Δ i j < 0)

/-- The true pairwise differences `Δ i j = d i - d j` always satisfy `ConsistentDiffMatrix`
whenever `0 ≤ d i ≤ m` and every mask `R i j` is strictly positive. -/
theorem trueDiffMatrix_consistent {n : ℕ} (m : ℕ) (d : Fin n → ℤ)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ (m : ℤ))
    (R : Fin n → Fin n → ℤ) (hR : ∀ i j, 0 < R i j) :
    ConsistentDiffMatrix m (fun i j ↦ maskedProduct (d i) (d j) (R i j))
      (fun i j ↦ d i - d j) where
  antisymm i j := by ring
  cocycle i j k := by ring
  bound i j :=
    (diff_dvd_maskedProduct_and_bound (R := R i j) (hd i).1 (hd i).2 (hd j).1 (hd j).2).1
  dvd i j :=
    (diff_dvd_maskedProduct_and_bound (R := R i j) (hd i).1 (hd i).2 (hd j).1 (hd j).2).2
  zero_iff i j := (maskedProduct_eq_zero_iff (hR i j).ne').trans sub_eq_zero.symm
  sign_eq i j := by
    unfold maskedProduct
    have hr := hR i j
    constructor
    · exact mul_pos_iff_of_pos_right hr
    · exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h hr⟩

/-- Whenever a consistent candidate matrix matches the true differences at three non-collinear
POIs `i₁, i₂, i₃`, `trilaterateFromSqDiff` recovers the exact virtual location `va`. -/
theorem recover_virtualLocation_of_consistentDiffMatrix {n : ℕ}
    (poi : Fin n → EuclideanSpace ℝ (Fin 2)) (va : EuclideanSpace ℝ (Fin 2))
    {i₁ i₂ i₃ : Fin n}
    (hnc : ¬ Collinear ℝ ({poi i₁, poi i₂, poi i₃} : Set (EuclideanSpace ℝ (Fin 2))))
    {Δ : Fin n → Fin n → ℤ}
    (h₁₂ : (Δ i₁ i₂ : ℝ) = sqDist va (poi i₁) - sqDist va (poi i₂))
    (h₁₃ : (Δ i₁ i₃ : ℝ) = sqDist va (poi i₁) - sqDist va (poi i₃)) :
    trilaterateFromSqDiff (poi i₁) (poi i₂) (poi i₃) (Δ i₁ i₂) (Δ i₁ i₃) = va := by
  rw [h₁₂, h₁₃]
  exact trilaterateFromSqDiff_eq_self hnc va

/-- Concrete non-vacuous unique-recovery attack instance (`main.tex:428-433`): for 3 non-collinear
POIs `(0,0), (1,0), (0,1)`, `va = (3, 1)`, bound `m = 10`, and prime masks `R_{01} = 101`,
`R_{02} = 103`, `R_{12} = 107`, cocycle consistency uniquely forces `Δ` to equal the true
differences `(d_i - d_j)` and uniquely recovers `va = (3, 1)`. -/
theorem exists_unique_consistent_attack_instance :
    ∃ (poi : Fin 3 → EuclideanSpace ℝ (Fin 2)) (va : EuclideanSpace ℝ (Fin 2))
      (d : Fin 3 → ℤ) (R : Fin 3 → Fin 3 → ℤ),
      ¬ Collinear ℝ ({poi 0, poi 1, poi 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ i, (d i : ℝ) = sqDist va (poi i)) ∧
      (∀ i, 0 ≤ d i ∧ d i ≤ 10) ∧
      (∀ i j, 0 < R i j) ∧
      let z := fun i j ↦ maskedProduct (d i) (d j) (R i j)
      ConsistentDiffMatrix 10 z (fun i j ↦ d i - d j) ∧
      (∀ Δ, ConsistentDiffMatrix 10 z Δ →
        (∀ i j, Δ i j = d i - d j) ∧
          trilaterateFromSqDiff (poi 0) (poi 1) (poi 2) (Δ 0 1) (Δ 0 2) = va) := by
  let poi : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let va : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
  let d : Fin 3 → ℤ := ![10, 5, 9]
  let R : Fin 3 → Fin 3 → ℤ :=
    ![![1, 101, 103], ![101, 1, 107], ![103, 107, 1]]
  have hnc : ¬ Collinear ℝ ({poi 0, poi 1, poi 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← planarCross_ne_zero_iff_not_collinear, planarCross_def]
    norm_num [poi]
  have hd_sq : ∀ i, (d i : ℝ) = sqDist va (poi i) := fun i ↦ by
    fin_cases i <;> rw [sqDist_eq_coords] <;> norm_num [poi, va, d]
  have hd_bound : ∀ i, 0 ≤ d i ∧ d i ≤ (10 : ℤ) := fun i ↦ by fin_cases i <;> decide
  have hR_pos : ∀ i j, 0 < R i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  refine ⟨poi, va, d, R, hnc, hd_sq, hd_bound, hR_pos,
    trueDiffMatrix_consistent 10 d hd_bound R hR_pos, ?_⟩
  intro Δ hΔ
  have h01_dvd : Δ 0 1 ∣ 505 := by simpa [maskedProduct, d, R] using hΔ.dvd 0 1
  have h02_dvd : Δ 0 2 ∣ 103 := by simpa [maskedProduct, d, R] using hΔ.dvd 0 2
  have h12_dvd : Δ 1 2 ∣ -428 := by simpa [maskedProduct, d, R] using hΔ.dvd 1 2
  have h01_pos : 0 < Δ 0 1 := ((hΔ.sign_eq 0 1).1).mp (by decide)
  have h02_pos : 0 < Δ 0 2 := ((hΔ.sign_eq 0 2).1).mp (by decide)
  have h12_neg : Δ 1 2 < 0 := ((hΔ.sign_eq 1 2).2).mp (by decide)
  have h01_le : Δ 0 1 ≤ 10 := (abs_le.mp (hΔ.bound 0 1)).2
  have h02_le : Δ 0 2 ≤ 10 := (abs_le.mp (hΔ.bound 0 2)).2
  have h12_ge : -10 ≤ Δ 1 2 := (abs_le.mp (hΔ.bound 1 2)).1
  have hcoc : Δ 0 1 + Δ 1 2 = Δ 0 2 := hΔ.cocycle 0 1 2
  have h02_eq : Δ 0 2 = 1 := by
    have hfin : ∀ x ∈ Finset.Icc (1 : ℤ) 10, x ∣ 103 → x = 1 := by decide
    exact hfin (Δ 0 2) (Finset.mem_Icc.mpr ⟨h02_pos, h02_le⟩) h02_dvd
  have h01_cases : Δ 0 1 = 1 ∨ Δ 0 1 = 5 := by
    have hfin : ∀ x ∈ Finset.Icc (1 : ℤ) 10, x ∣ 505 → x = 1 ∨ x = 5 := by decide
    exact hfin (Δ 0 1) (Finset.mem_Icc.mpr ⟨h01_pos, h01_le⟩) h01_dvd
  have h12_cases : Δ 1 2 = -1 ∨ Δ 1 2 = -2 ∨ Δ 1 2 = -4 := by
    have hfin : ∀ x ∈ Finset.Icc (-10 : ℤ) (-1), x ∣ -428 →
        x = -1 ∨ x = -2 ∨ x = -4 := by decide
    exact hfin (Δ 1 2) (Finset.mem_Icc.mpr ⟨h12_ge, by omega⟩) h12_dvd
  have h01_eq : Δ 0 1 = 5 := by
    rcases h01_cases with h | h <;> rcases h12_cases with g | g | g <;> omega
  have h12_eq : Δ 1 2 = -4 := by omega
  have hdiag : ∀ i, Δ i i = 0 := fun i ↦ ((hΔ.zero_iff i i).mp (by simp [maskedProduct]))
  have h10_eq : Δ 1 0 = -5 := by rw [hΔ.antisymm 1 0, h01_eq]
  have h20_eq : Δ 2 0 = -1 := by rw [hΔ.antisymm 2 0, h02_eq]
  have h21_eq : Δ 2 1 = 4 := by rw [hΔ.antisymm 2 1, h12_eq]; decide
  have hall : ∀ i j, Δ i j = d i - d j := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp <;>
      simp only [hdiag, h01_eq, h02_eq, h10_eq, h12_eq, h20_eq, h21_eq, d] <;> decide
  refine ⟨hall, ?_⟩
  rw [hall 0 1, hall 0 2]
  have h1 : ((d 0 - d 1 : ℤ) : ℝ) = sqDist va (poi 0) - sqDist va (poi 1) := by
    push_cast; rw [← hd_sq 0, ← hd_sq 1]
  have h2 : ((d 0 - d 2 : ℤ) : ℝ) = sqDist va (poi 0) - sqDist va (poi 2) := by
    push_cast; rw [← hd_sq 0, ← hd_sq 2]
  rw [h1, h2]
  exact trilaterateFromSqDiff_eq_self hnc va

/-- Worst-case candidate ambiguity (`main.tex:430-431`): there exist two distinct virtual
locations `va₁ ≠ va₂` (with corresponding squared distance vectors `d₁, d₂` bounded by `m = 10`
and positive masks `R₁, R₂`) yielding the exact same observed masked difference matrix `z`. -/
theorem exists_multiple_consistent_locations :
    ∃ (poi : Fin 3 → EuclideanSpace ℝ (Fin 2)) (va₁ va₂ : EuclideanSpace ℝ (Fin 2))
      (d₁ d₂ : Fin 3 → ℤ) (R₁ R₂ : Fin 3 → Fin 3 → ℤ),
      va₁ ≠ va₂ ∧
      ¬ Collinear ℝ ({poi 0, poi 1, poi 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ i, (d₁ i : ℝ) = sqDist va₁ (poi i)) ∧
      (∀ i, (d₂ i : ℝ) = sqDist va₂ (poi i)) ∧
      (∀ i, 0 ≤ d₁ i ∧ d₁ i ≤ 10) ∧
      (∀ i, 0 ≤ d₂ i ∧ d₂ i ≤ 10) ∧
      (∀ i j, 0 < R₁ i j ∧ 0 < R₂ i j) ∧
      (∀ i j, maskedProduct (d₁ i) (d₁ j) (R₁ i j) =
        maskedProduct (d₂ i) (d₂ j) (R₂ i j)) := by
  let poi : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let va₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let va₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
  let d₁ : Fin 3 → ℤ := ![1, 0, 2]
  let d₂ : Fin 3 → ℤ := ![5, 2, 8]
  let R₁ : Fin 3 → Fin 3 → ℤ := fun _ _ ↦ 303
  let R₂ : Fin 3 → Fin 3 → ℤ := fun _ _ ↦ 101
  refine ⟨poi, va₁, va₂, d₁, d₂, R₁, R₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    norm_num [va₁, va₂] at h0
  · rw [← planarCross_ne_zero_iff_not_collinear, planarCross_def]
    norm_num [poi]
  · intro i; fin_cases i <;> rw [sqDist_eq_coords] <;> norm_num [poi, va₁, d₁]
  · intro i; fin_cases i <;> rw [sqDist_eq_coords] <;> norm_num [poi, va₂, d₂]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro _ _; decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

end ConsistencyAndRecovery

end Papers.arxiv_2211_11445
