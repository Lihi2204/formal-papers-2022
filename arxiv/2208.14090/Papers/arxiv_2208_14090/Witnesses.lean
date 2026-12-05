module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco D'Anna and Alessio Moscariello, "Bounds for invariants of numerical semigroups and Wilf's
Conjecture", arXiv:2208.14090, https://arxiv.org/abs/2208.14090v1 (DOI: 10.1007/s00209-023-03295-6,
Mathematische Zeitschrift, 2023). Original paper copyright (c) 2022-2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2208_14090.AlmostSymmetric

/-!
# Intended-Domain, Boundary, and Sharpness Witnesses (`arXiv:2208.14090`)

This module consolidates concrete non-vacuity, boundary, branch-coverage, and sharpness witnesses
for D'Anna and Moscariello (arXiv:2208.14090, *Mathematische Zeitschrift*, 2023), exercising
`Papers.arxiv_2208_14090.MultiplicityBound`, `Papers.arxiv_2208_14090.TypeBound`, and
`Papers.arxiv_2208_14090.AlmostSymmetric` on concrete numerical semigroups.

## Main declarations

All declarations live in `namespace Papers.arxiv_2208_14090`:

- `two_three_multiplicity_bound_sharp`, `four_five_six_seven_multiplicity_bound_sharp`,
  `three_five_bounds_witness`, `four_five_seven_bounds_witness`, `top_bounds_witness`:
  sharpness, intended-domain, and boundary witnesses for Theorems 1 and 2.
- `four_five_six_seven_type_bound_sharp`, `five_six_seven_nine_type_bound_witness`,
  `three_five_type_bound_witness`:
  sharpness, no-`f₂`-branch, and `e = 2` boundary witnesses for the type remark and Theorem 3.
- `four_six_seven_nine_almostSymmetric_witness`, `deltaSemigroup_four_almostSymmetric_witness`,
  `three_five_seven_almostSymmetric_witness`:
  intended-domain, half-line equality, and `e ≤ 3` witnesses for the almost-symmetric Corollary.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14090

open AddSubmonoid

section MembershipHelpers

private lemma mem_closure_of_ge {s : Set ℕ} {a c : ℕ} (ha : a ∈ s) (hapos : 0 < a)
    (hbase : ∀ k, c ≤ k → k < c + a → k ∈ AddSubmonoid.closure s) {n : ℕ} (hn : c ≤ n) :
    n ∈ AddSubmonoid.closure s := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k (c + a) with hk | hk
    · exact hbase k hn hk
    · simpa [Nat.sub_add_cancel (by omega : a ≤ k)] using
        add_mem (ih (k - a) (by omega) (by omega)) (AddSubmonoid.subset_closure ha)

private lemma range_vec2 (a b : ℕ) : Set.range (![a, b] : Fin 2 → ℕ) = {a, b} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma range_vec3 (a b c : ℕ) : Set.range (![a, b, c] : Fin 3 → ℕ) = {a, b, c} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma range_vec4 (a b c d : ℕ) :
    Set.range (![a, b, c, d] : Fin 4 → ℕ) = {a, b, c, d} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma ne_top_of_one_notMem {S : AddSubmonoid ℕ} (h : (1 : ℕ) ∉ S) : S ≠ ⊤ :=
  fun htop ↦ h (htop ▸ trivial)

private lemma mem_closure_three_five_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n := by
  refine ⟨fun hn ↦ ?_, ?_⟩
  · induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | rfl | rfl | rfl | hn)
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (by simp)
    · exact AddSubmonoid.subset_closure (by simp)
    · exact add_mem (AddSubmonoid.subset_closure (by simp : (3 : ℕ) ∈ _))
        (AddSubmonoid.subset_closure (by simp : (3 : ℕ) ∈ _))
    · refine mem_closure_of_ge (a := 3) (c := 8) (by simp) (by decide) (fun k _ _ ↦ ?_) hn
      interval_cases k
      · exact add_mem (AddSubmonoid.subset_closure (by simp : (3 : ℕ) ∈ _))
          (AddSubmonoid.subset_closure (by simp : (5 : ℕ) ∈ _))
      · simpa using nsmul_mem (AddSubmonoid.subset_closure (by simp : (3 : ℕ) ∈ _)) 3
      · simpa using nsmul_mem (AddSubmonoid.subset_closure (by simp : (5 : ℕ) ∈ _)) 2

private lemma mem_closure_four_five_seven_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, 5, 7} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ n = 5 ∨ 7 ≤ n := by
  refine ⟨fun hn ↦ ?_, ?_⟩
  · induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | rfl | rfl | hn)
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (by simp)
    · exact AddSubmonoid.subset_closure (by simp)
    · refine mem_closure_of_ge (a := 4) (c := 7) (by simp) (by decide) (fun k _ _ ↦ ?_) hn
      interval_cases k
      · exact AddSubmonoid.subset_closure (by simp)
      · simpa using nsmul_mem (AddSubmonoid.subset_closure (by simp : (4 : ℕ) ∈ _)) 2
      · exact add_mem (AddSubmonoid.subset_closure (by simp : (4 : ℕ) ∈ _))
          (AddSubmonoid.subset_closure (by simp : (5 : ℕ) ∈ _))
      · simpa using nsmul_mem (AddSubmonoid.subset_closure (by simp : (5 : ℕ) ∈ _)) 2

private lemma mem_closure_four_five_six_seven_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) ↔ n = 0 ∨ 4 ≤ n := by
  refine ⟨fun hn ↦ ?_, ?_⟩
  · induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | hn)
    · exact zero_mem _
    · refine mem_closure_of_ge (a := 4) (c := 4) (by simp) (by decide) (fun k _ _ ↦ ?_) hn
      interval_cases k <;> exact AddSubmonoid.subset_closure (by simp)

private lemma mem_closure_five_six_seven_nine_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({5, 6, 7, 9} : Set ℕ) ↔ n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 9 ≤ n := by
  refine ⟨fun hn ↦ ?_, ?_⟩
  · induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | rfl | rfl | rfl | hn)
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (by simp)
    · exact AddSubmonoid.subset_closure (by simp)
    · exact AddSubmonoid.subset_closure (by simp)
    · refine mem_closure_of_ge (a := 5) (c := 9) (by simp) (by decide) (fun k _ _ ↦ ?_) hn
      interval_cases k
      · exact AddSubmonoid.subset_closure (by simp)
      · simpa using nsmul_mem (AddSubmonoid.subset_closure (by simp : (5 : ℕ) ∈ _)) 2
      · exact add_mem (AddSubmonoid.subset_closure (by simp : (5 : ℕ) ∈ _))
          (AddSubmonoid.subset_closure (by simp : (6 : ℕ) ∈ _))
      · simpa using nsmul_mem (AddSubmonoid.subset_closure (by simp : (6 : ℕ) ∈ _)) 2
      · exact add_mem (AddSubmonoid.subset_closure (by simp : (6 : ℕ) ∈ _))
          (AddSubmonoid.subset_closure (by simp : (7 : ℕ) ∈ _))

private lemma mem_closure_four_six_seven_nine_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ 6 ≤ n := by
  refine ⟨fun hn ↦ ?_, ?_⟩
  · induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | rfl | hn)
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (by simp)
    · refine mem_closure_of_ge (a := 4) (c := 6) (by simp) (by decide) (fun k _ _ ↦ ?_) hn
      interval_cases k
      · exact AddSubmonoid.subset_closure (by simp)
      · exact AddSubmonoid.subset_closure (by simp)
      · simpa using nsmul_mem (AddSubmonoid.subset_closure (by simp : (4 : ℕ) ∈ _)) 2
      · exact AddSubmonoid.subset_closure (by simp)

end MembershipHelpers

section MultiplicityAndWilfWitnesses

/-- Sharpness witness on `⟨2, 3⟩`: `m = 2`, `e = 2`, `n = 1`, `F = 1`, `q = 1`, achieving exact
equality `g₁ = (e - 1) * n + 1` as well as `F + 1 = q * e * n = e * n^2 = 2`. -/
theorem two_three_multiplicity_bound_sharp :
    let g : Fin 2 → ℕ := ![2, 3]
    let S := AddSubmonoid.closure (Set.range g)
    S = AddSubmonoid.closure ({2, 3} : Set ℕ) ∧
      S.IsNumericalSemigroup ∧
      S.numericalMultiplicity = 2 ∧
      S.embeddingDimension = 2 ∧
      S.sporadicCount = 1 ∧
      S.numericalFrobenius = 1 ∧
      g ⟨0, by decide⟩ = (2 - 1) * S.sporadicCount + 1 ∧
      Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) = 1 ∧
      S.numericalFrobenius + 1 = (1 : ℤ) * 2 * S.sporadicCount ∧
      S.numericalFrobenius + 1 = (2 : ℤ) * S.sporadicCount ^ 2 := by
  intro g S
  have hrange : Set.range g = {2, 3} := range_vec2 2 3
  have hS_eq : S = AddSubmonoid.closure ({2, 3} : Set ℕ) := by dsimp [S]; rw [hrange]
  have hg_mono : StrictMono g := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g]
  have hg_gcd : Nat.setGcd (Set.range g) = 1 := by rw [hrange, Nat.setGcd_pair]; decide
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hg_gcd
  have hm : S.numericalMultiplicity = 2 := by
    rw [numericalMultiplicity_closure_range_eq_zero (by decide) hg_mono (by decide) hg_gcd]; rfl
  have hmingen : S.minimalGenerators = {2, 3} := by
    rw [hS_eq]
    refine Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl) fun x hx ↦ ?_
    rcases hx with rfl | rfl <;>
      exact (isMinimalGenerator_iff _ _).mpr ⟨AddSubmonoid.subset_closure (by simp), by decide,
        fun a ha b hb _ _ _ ↦ by rw [mem_closure_two_three_iff] at ha hb; omega⟩
  have he : S.embeddingDimension = 2 := by rw [embeddingDimension_def, hmingen]; norm_num
  have hF : S.numericalFrobenius = 1 := hS_eq ▸ (numericalFrobenius_eq_natCast_iff _ 1).mpr
    ⟨by rw [mem_closure_two_three_iff]; omega,
      fun k hk ↦ (mem_closure_two_three_iff k).mpr (Or.inr (by omega))⟩
  have hc : S.numericalConductor = 2 := by have := numericalFrobenius_add_one S; omega
  have hspor_eq : S.sporadicSet = {0} := by
    ext x; rw [mem_sporadicSet_iff, hc, hS_eq, mem_closure_two_three_iff, Set.mem_singleton_iff]
    omega
  have hn : S.sporadicCount = 1 := by rw [sporadicCount_def, hspor_eq, Set.ncard_singleton]
  have hq : Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) = 1 := by
    rw [hF]; norm_num [g]
  have hmult_le := multiplicity_le_of_strictMono (by decide) hg_mono (by decide) hg_gcd
  have hwilf :=
    numericalFrobenius_add_one_bounds_of_strictMono (by decide) hg_mono (by decide) hg_gcd
  have hwilf1 := hwilf.1
  rw [hq] at hwilf1
  exact ⟨hS_eq, hS, hm, he, hn, hF, le_antisymm hmult_le (by rw [hn]; norm_num [g]), hq,
    le_antisymm hwilf1 (by rw [hF, hn]; norm_num),
    le_antisymm hwilf.2 (by rw [hF, hn]; norm_num)⟩

/-- Sharpness witness on `⟨4, 5, 6, 7⟩`: `m = 4`, `e = 4`, `n = 1`, `F = 3`, `q = 1`, achieving
exact equality `g₁ = (e - 1) * n + 1` as well as `F + 1 = q * e * n = e * n^2 = 4`. -/
theorem four_five_six_seven_multiplicity_bound_sharp :
    let g : Fin 4 → ℕ := ![4, 5, 6, 7]
    let S := AddSubmonoid.closure (Set.range g)
    S.IsNumericalSemigroup ∧
      S.numericalMultiplicity = 4 ∧
      S.embeddingDimension = 4 ∧
      S.sporadicCount = 1 ∧
      S.numericalFrobenius = 3 ∧
      g ⟨0, by decide⟩ = (4 - 1) * S.sporadicCount + 1 ∧
      Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) = 1 ∧
      S.numericalFrobenius + 1 = (1 : ℤ) * 4 * S.sporadicCount ∧
      S.numericalFrobenius + 1 = (4 : ℤ) * S.sporadicCount ^ 2 := by
  intro g S
  have hS_eq : S = AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) := by dsimp [S]; rw [range_vec4]
  have hS : S.IsNumericalSemigroup := hS_eq ▸ (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨4, fun n hn ↦ (mem_closure_four_five_six_seven_iff n).mpr (Or.inr hn)⟩
  have hg_mono : StrictMono g := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g]
  have hg_gcd : Nat.setGcd (Set.range g) = 1 := (isNumericalSemigroup_closure_iff _).mp hS
  have hm : S.numericalMultiplicity = 4 := by
    rw [numericalMultiplicity_closure_range_eq_zero (by decide) hg_mono (by decide) hg_gcd]; rfl
  have he : S.embeddingDimension = 4 := hS_eq ▸ embeddingDimension_closure_four_five_six_seven
  have hF : S.numericalFrobenius = 3 := hS_eq ▸ (numericalFrobenius_eq_natCast_iff _ 3).mpr
    ⟨by rw [mem_closure_four_five_six_seven_iff]; omega,
      fun k hk ↦ (mem_closure_four_five_six_seven_iff k).mpr (Or.inr (by omega))⟩
  have hc : S.numericalConductor = 4 := by have := numericalFrobenius_add_one S; omega
  have hspor_eq : S.sporadicSet = {0} := by
    ext x
    rw [mem_sporadicSet_iff, hc, hS_eq, mem_closure_four_five_six_seven_iff, Set.mem_singleton_iff]
    omega
  have hn : S.sporadicCount = 1 := by rw [sporadicCount_def, hspor_eq, Set.ncard_singleton]
  have hq : Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) = 1 := by
    rw [hF]; norm_num [g]
  have hmult_le := multiplicity_le_of_strictMono (by decide) hg_mono (by decide) hg_gcd
  have hwilf :=
    numericalFrobenius_add_one_bounds_of_strictMono (by decide) hg_mono (by decide) hg_gcd
  have hwilf1 := hwilf.1
  rw [hq] at hwilf1
  exact ⟨hS, hm, he, hn, hF, le_antisymm hmult_le (by rw [hn]; norm_num [g]), hq,
    le_antisymm hwilf1 (by rw [hF, hn]; norm_num),
    le_antisymm hwilf.2 (by rw [hF, hn]; norm_num)⟩

/-- Intended-domain witness on `⟨3, 5⟩`: `m = 3`, `e = 2`, `F = 7`, `n = 4`, `q = 3`, checking
both the ordered tuple `![3, 5]` and the unordered tuple `![5, 3]`. -/
theorem three_five_bounds_witness :
    let g₁ : Fin 2 → ℕ := ![3, 5]
    let g₂ : Fin 2 → ℕ := ![5, 3]
    let S₁ := AddSubmonoid.closure (Set.range g₁)
    let S₂ := AddSubmonoid.closure (Set.range g₂)
    S₁ = S₂ ∧
      S₁.numericalMultiplicity = 3 ∧
      S₁.embeddingDimension = 2 ∧
      S₁.sporadicCount = 4 ∧
      S₁.numericalFrobenius = 7 ∧
      g₁ ⟨0, by decide⟩ ≤ (2 - 1) * S₁.sporadicCount + 1 ∧
      S₁.numericalFrobenius + 1 ≤
        (Nat.ceil (((S₁.numericalFrobenius + 1 : ℤ) : ℚ) / g₁ ⟨0, by decide⟩) : ℤ) * 2 *
          S₁.sporadicCount ∧
      S₂.numericalFrobenius + 1 ≤ (2 : ℤ) * S₂.sporadicCount ^ 2 := by
  intro g₁ g₂ S₁ S₂
  have hr₁ : Set.range g₁ = {3, 5} := range_vec2 3 5
  have hr₂ : Set.range g₂ = {3, 5} := by rw [range_vec2, Set.pair_comm]
  have hS₁_eq : S₁ = AddSubmonoid.closure ({3, 5} : Set ℕ) := by dsimp [S₁]; rw [hr₁]
  have hS_eq : S₁ = S₂ := by dsimp [S₁, S₂]; rw [hr₁, hr₂]
  have hg₁_mono : StrictMono g₁ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g₁]
  have hg₁_gcd : Nat.setGcd (Set.range g₁) = 1 := by rw [hr₁, Nat.setGcd_pair]; decide
  have hg₂_gcd : Nat.setGcd (Set.range g₂) = 1 := by rw [hr₂, Nat.setGcd_pair]; decide
  have hm : S₁.numericalMultiplicity = 3 := by
    rw [numericalMultiplicity_closure_range_eq_zero (by decide) hg₁_mono (by decide) hg₁_gcd]; rfl
  have he : S₁.embeddingDimension = 2 := hS₁_eq ▸ embeddingDimension_closure_three_five
  have hF : S₁.numericalFrobenius = 7 := hS₁_eq ▸ (numericalFrobenius_eq_natCast_iff _ 7).mpr
    ⟨by rw [mem_closure_three_five_iff]; omega,
      fun k hk ↦ (mem_closure_three_five_iff k).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩
  have hc : S₁.numericalConductor = 8 := by have := numericalFrobenius_add_one S₁; omega
  have hspor_eq : S₁.sporadicSet = {0, 3, 5, 6} := by
    ext x
    rw [mem_sporadicSet_iff, hc, hS₁_eq, mem_closure_three_five_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hn : S₁.sporadicCount = 4 := by rw [sporadicCount_def, hspor_eq]; norm_num
  exact ⟨hS_eq, hm, he, hn, hF,
    multiplicity_le_of_strictMono (by decide) hg₁_mono (by decide) hg₁_gcd,
    numericalFrobenius_add_one_le_ceil_mul_of_strictMono (by decide) hg₁_mono (by decide) hg₁_gcd,
    numericalFrobenius_add_one_le_mul_sporadicCount_sq (g := g₂)
      (fun i ↦ by fin_cases i <;> decide) hg₂_gcd⟩

/-- Intended-domain witness on `⟨4, 5, 7⟩`: `m = 4`, `e = 3`, `F = 6`, `n = 3`, `q = 2`. -/
theorem four_five_seven_bounds_witness :
    let g : Fin 3 → ℕ := ![4, 5, 7]
    let S := AddSubmonoid.closure (Set.range g)
    S.numericalMultiplicity = 4 ∧
      S.embeddingDimension = 3 ∧
      S.sporadicCount = 3 ∧
      S.numericalFrobenius = 6 ∧
      g ⟨0, by decide⟩ ≤ (3 - 1) * S.sporadicCount + 1 ∧
      S.numericalFrobenius + 1 ≤
        (Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) : ℤ) * 3 *
          S.sporadicCount ∧
      S.numericalFrobenius + 1 ≤ (3 : ℤ) * S.sporadicCount ^ 2 := by
  intro g S
  have hS_eq : S = AddSubmonoid.closure ({4, 5, 7} : Set ℕ) := by dsimp [S]; rw [range_vec3]
  have hS : S.IsNumericalSemigroup := hS_eq ▸ (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨7, fun n hn ↦ (mem_closure_four_five_seven_iff n).mpr (Or.inr (Or.inr (Or.inr hn)))⟩
  have hg_mono : StrictMono g := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g]
  have hg_gcd : Nat.setGcd (Set.range g) = 1 := (isNumericalSemigroup_closure_iff _).mp hS
  have hm : S.numericalMultiplicity = 4 := by
    rw [numericalMultiplicity_closure_range_eq_zero (by decide) hg_mono (by decide) hg_gcd]; rfl
  have he : S.embeddingDimension = 3 := hS_eq ▸ embeddingDimension_closure_four_five_seven
  have hF : S.numericalFrobenius = 6 := hS_eq ▸ (numericalFrobenius_eq_natCast_iff _ 6).mpr
    ⟨by rw [mem_closure_four_five_seven_iff]; omega,
      fun k hk ↦ (mem_closure_four_five_seven_iff k).mpr (Or.inr (Or.inr (Or.inr (by omega))))⟩
  have hc : S.numericalConductor = 7 := by have := numericalFrobenius_add_one S; omega
  have hspor_eq : S.sporadicSet = {0, 4, 5} := by
    ext x
    rw [mem_sporadicSet_iff, hc, hS_eq, mem_closure_four_five_seven_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hn : S.sporadicCount = 3 := by rw [sporadicCount_def, hspor_eq]; norm_num
  have hwilf :=
    numericalFrobenius_add_one_bounds_of_strictMono (by decide) hg_mono (by decide) hg_gcd
  exact ⟨hm, he, hn, hF,
    multiplicity_le_of_strictMono (by decide) hg_mono (by decide) hg_gcd, hwilf.1, hwilf.2⟩

/-- Boundary witness on `⊤ : AddSubmonoid ℕ`: both the intrinsic multiplicity bound and the
second relaxed Wilf inequality hold with equality (`1 ≤ (1 - 1) * 0 + 1` and `0 ≤ 1 * 0^2`). -/
theorem top_bounds_witness :
    (⊤ : AddSubmonoid ℕ).numericalMultiplicity ≤
        ((⊤ : AddSubmonoid ℕ).embeddingDimension - 1) * (⊤ : AddSubmonoid ℕ).sporadicCount + 1 ∧
      (⊤ : AddSubmonoid ℕ).numericalFrobenius + 1 ≤
        ((⊤ : AddSubmonoid ℕ).embeddingDimension : ℤ) * (⊤ : AddSubmonoid ℕ).sporadicCount ^ 2 :=
  ⟨numericalMultiplicity_le_embeddingDimension_sub_one_mul_sporadicCount_add_one
      isNumericalSemigroup_top,
    numericalFrobenius_add_one_le_embeddingDimension_mul_sporadicCount_sq
      isNumericalSemigroup_top⟩

end MultiplicityAndWilfWitnesses

section TypeBoundWitnesses

/-- Sharpness witness on `⟨4, 5, 6, 7⟩`: `m = 4`, `e = 4`, `n = 1`, `F = 3`, `q = 1`,
`PF = {1, 2, 3}`, `t = 3`, witnessing exact equality `t = g₁ - 1` for the multiplicity bound on
type and `3 ≤ (4 - 2) * (1 - 1 + 1) + 2 = 4`. -/
theorem four_five_six_seven_type_bound_sharp :
    let g : Fin 4 → ℕ := ![4, 5, 6, 7]
    let S := AddSubmonoid.closure (Set.range g)
    S.IsNumericalSemigroup ∧
      S.numericalMultiplicity = 4 ∧
      S.embeddingDimension = 4 ∧
      S.sporadicCount = 1 ∧
      S.numericalFrobenius = 3 ∧
      S.pseudoFrobeniusSet = {1, 2, 3} ∧
      S.numericalType = 3 ∧
      S.numericalType = g ⟨0, by decide⟩ - 1 ∧
      Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) = 1 ∧
      S.numericalType ≤
        (4 - 2) *
            (S.sporadicCount -
              Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) + 1) +
          2 ∧
      (4 - 2) *
          (S.sporadicCount -
            Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) + 1) +
        2 = 4 := by
  intro g S
  obtain ⟨hS, hm, he, hn, hF, -, hq, -, -⟩ := four_five_six_seven_multiplicity_bound_sharp
  have hS_eq : S = AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) := by dsimp [S]; rw [range_vec4]
  have hg_mono : StrictMono g := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g]
  have hg_gcd : Nat.setGcd (Set.range g) = 1 := (isNumericalSemigroup_closure_iff _).mp hS
  have ht : S.numericalType = 3 := hS_eq ▸ numericalType_closure_four_five_six_seven
  exact ⟨hS, hm, he, hn, hF, hS_eq ▸ pseudoFrobeniusSet_closure_four_five_six_seven, ht,
    by rw [ht]; rfl, hq,
    numericalType_le_sub_two_mul_sporadicCount_sub_ceil_add_two_of_strictMono
      (by decide) hg_mono (by decide) hg_gcd, by rw [hn, hq]⟩

/-- Intended-domain witness on `⟨5, 6, 7, 9⟩`: `m = 5`, `e = 4`, `F = 8`, `PF = {4, 8}`, `t = 2`,
`n = 4`, `q = 2`, witnessing the branch where no `f ∈ PF(S)` has the form `k * g₂ - g₁`. -/
theorem five_six_seven_nine_type_bound_witness :
    let g : Fin 4 → ℕ := ![5, 6, 7, 9]
    let S := AddSubmonoid.closure (Set.range g)
    S.IsNumericalSemigroup ∧
      S.numericalMultiplicity = 5 ∧
      S.embeddingDimension = 4 ∧
      S.sporadicCount = 4 ∧
      S.numericalFrobenius = 8 ∧
      S.pseudoFrobeniusSet = {4, 8} ∧
      S.numericalType = 2 ∧
      Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) = 2 ∧
      (∀ f ∈ S.pseudoFrobeniusSet,
        ¬ ∃ k : ℕ, f + (g ⟨0, by decide⟩ : ℤ) = ((k * g ⟨1, by decide⟩ : ℕ) : ℤ)) ∧
      S.numericalType ≤
        (4 - 2) *
            (S.sporadicCount -
              Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) + 1) +
          2 ∧
      S.numericalType ≤ (4 - 2) * S.sporadicCount + 2 := by
  intro g S
  have hS_eq : S = AddSubmonoid.closure ({5, 6, 7, 9} : Set ℕ) := by dsimp [S]; rw [range_vec4]
  have hS : S.IsNumericalSemigroup := hS_eq ▸ (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨9, fun n hn ↦ (mem_closure_five_six_seven_nine_iff n).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr hn))))⟩
  have hne : S ≠ ⊤ :=
    ne_top_of_one_notMem (by rw [hS_eq, mem_closure_five_six_seven_nine_iff]; omega)
  have hg_mono : StrictMono g := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g]
  have hg_gcd : Nat.setGcd (Set.range g) = 1 := (isNumericalSemigroup_closure_iff _).mp hS
  have hm : S.numericalMultiplicity = 5 := by
    rw [numericalMultiplicity_closure_range_eq_zero (by decide) hg_mono (by decide) hg_gcd]; rfl
  have hmingen : S.minimalGenerators = {5, 6, 7, 9} := by
    rw [hS_eq]
    refine Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl) fun x hx ↦ ?_
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact (isMinimalGenerator_iff _ _).mpr ⟨AddSubmonoid.subset_closure (by simp), by decide,
        fun a ha b hb _ _ _ ↦ by rw [mem_closure_five_six_seven_nine_iff] at ha hb; omega⟩
  have he : S.embeddingDimension = 4 := by rw [embeddingDimension_def, hmingen]; norm_num
  have hF : S.numericalFrobenius = 8 := hS_eq ▸ (numericalFrobenius_eq_natCast_iff _ 8).mpr
    ⟨by rw [mem_closure_five_six_seven_nine_iff]; omega,
      fun k hk ↦ (mem_closure_five_six_seven_nine_iff k).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩
  have hc : S.numericalConductor = 9 := by have := numericalFrobenius_add_one S; omega
  have hspor_eq : S.sporadicSet = {0, 5, 6, 7} := by
    ext x
    rw [mem_sporadicSet_iff, hc, hS_eq, mem_closure_five_six_seven_nine_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hn : S.sporadicCount = 4 := by rw [sporadicCount_def, hspor_eq]; norm_num
  have hpf : S.pseudoFrobeniusSet = {4, 8} := by
    ext x
    rw [mem_pseudoFrobeniusSet_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨fun s hs _ ↦ ?_, fun s hs _ ↦ ?_⟩⟩
    · have := pos_of_mem_pseudoFrobeniusSet hS hne hx
      have : x ≤ 8 := hF ▸ le_numericalFrobenius_of_mem_pseudoFrobeniusSet hS hx
      have hnot (k : ℕ) (hk : k ∈ ({5, 6, 7, 9} : Set ℕ)) : x ≠ k :=
        fun h ↦ hx.1 k (hS_eq ▸ AddSubmonoid.subset_closure hk) (by omega)
      have hne_of (a s : ℕ) (hs : s ∈ ({5, 6, 7, 9} : Set ℕ)) (hs0 : s ≠ 0)
          (hbad : a + s = 8) : x ≠ a := by
        rintro rfl
        obtain ⟨t, htS, ht⟩ := hx.2 s (hS_eq ▸ AddSubmonoid.subset_closure hs) hs0
        rw [hS_eq, mem_closure_five_six_seven_nine_iff] at htS; omega
      have := hnot 5 (by simp); have := hnot 6 (by simp); have := hnot 7 (by simp)
      have := hne_of 1 7 (by simp) (by decide) (by decide)
      have := hne_of 2 6 (by simp) (by decide) (by decide)
      have := hne_of 3 5 (by simp) (by decide) (by decide)
      omega
    · rw [hS_eq, mem_closure_five_six_seven_nine_iff] at hs
      rcases hx with rfl | rfl <;> omega
    · rw [hS_eq, mem_closure_five_six_seven_nine_iff] at hs
      refine ⟨x.toNat + s, hS_eq ▸ (mem_closure_five_six_seven_nine_iff _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ?_)))), ?_⟩ <;> rcases hx with rfl | rfl <;> omega
  have ht : S.numericalType = 2 := by rw [numericalType_def, hpf]; norm_num
  have hq : Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) = 2 := by
    have hg0 : g ⟨0, by decide⟩ = 5 := rfl
    rw [nat_ceil_numericalFrobenius_add_one_div S (by decide), hc, hg0]
  have hno : ∀ f ∈ S.pseudoFrobeniusSet,
      ¬ ∃ k : ℕ, f + (g ⟨0, by decide⟩ : ℤ) = ((k * g ⟨1, by decide⟩ : ℕ) : ℤ) := by
    intro f hf ⟨k, hk⟩
    rw [hpf] at hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    change f + (5 : ℕ) = ((k * 6 : ℕ) : ℤ) at hk
    rcases hf with rfl | rfl <;> omega
  have hbounds := numericalType_bounds_of_strictMono (by decide) hg_mono (by decide) hg_gcd
  exact ⟨hS, hm, he, hn, hF, hpf, ht, hq, hno, hbounds.2.1, hbounds.2.2.2⟩

/-- Boundary witness on `⟨3, 5⟩`: `e = 2`, `m = 3`, `F = 7`, `PF = {7}`, `t = 1`, `n = 4`,
`q = 3`, illustrating both `t ≤ m - 1` and the `e - 2 = 0` boundary of the type bound. -/
theorem three_five_type_bound_witness :
    let g : Fin 2 → ℕ := ![3, 5]
    let S := AddSubmonoid.closure (Set.range g)
    S.numericalMultiplicity = 3 ∧
      S.embeddingDimension = 2 ∧
      S.sporadicCount = 4 ∧
      S.numericalFrobenius = 7 ∧
      S.pseudoFrobeniusSet = {7} ∧
      S.numericalType = 1 ∧
      S.numericalType ≤ S.numericalMultiplicity - 1 ∧
      S.numericalType ≤
        (2 - 2) *
            (S.sporadicCount -
              Nat.ceil (((S.numericalFrobenius + 1 : ℤ) : ℚ) / g ⟨0, by decide⟩) + 1) +
          2 ∧
      S.numericalType ≤ (2 - 2) * S.sporadicCount + 2 := by
  intro g S
  obtain ⟨-, hm, he, hn, hF, -, -, -⟩ := three_five_bounds_witness
  have hrange : Set.range g = {3, 5} := range_vec2 3 5
  have hS_eq : S = AddSubmonoid.closure ({3, 5} : Set ℕ) := by dsimp [S]; rw [hrange]
  have hg_mono : StrictMono g := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g]
  have hg_gcd : Nat.setGcd (Set.range g) = 1 := by rw [hrange, Nat.setGcd_pair]; decide
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hg_gcd
  have hne : S ≠ ⊤ := ne_top_of_one_notMem (by rw [hS_eq, mem_closure_three_five_iff]; omega)
  have hpf : S.pseudoFrobeniusSet = {7} := by
    rw [pseudoFrobeniusSet_eq_singleton_of_isSymmetricNumerical
      (isSymmetricNumerical_of_embeddingDimension_eq_two hS he), hF]
  have hbounds := numericalType_bounds_of_strictMono (by decide) hg_mono (by decide) hg_gcd
  exact ⟨hm, he, hn, hF, hpf, hS_eq ▸ numericalType_closure_three_five,
    numericalType_le_numericalMultiplicity_sub_one hS hne, hbounds.2.1, hbounds.2.2.2⟩

end TypeBoundWitnesses

section AlmostSymmetricWitnesses

/-- Intended-domain witness on `⟨4, 6, 7, 9⟩`: `e = 4`, `m = 4`, `F = 5`, `n = 2`,
`PF = {2, 3, 5}`, `t = 3`, `S ≠ deltaSemigroup 3`, `S` is almost symmetric and Wilf, and
`S` realizes the strict proof chain `6 ≤ 4 * 2 - 4 + 3 = 7 < 8 = 4 * 2`. -/
theorem four_six_seven_nine_almostSymmetric_witness :
    let S := AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)
    S.embeddingDimension = 4 ∧
      S.numericalMultiplicity = 4 ∧
      S.numericalFrobenius = 5 ∧
      S.sporadicCount = 2 ∧
      S.pseudoFrobeniusSet = {2, 3, 5} ∧
      S.numericalType = 3 ∧
      S ≠ deltaSemigroup 3 ∧
      S.IsAlmostSymmetricNumerical ∧
      S.IsWilfNumerical ∧
      S.numericalFrobenius + 1 ≤
        (S.embeddingDimension : ℤ) * S.sporadicCount - S.embeddingDimension + 3 ∧
      S.numericalFrobenius + 1 < (S.embeddingDimension : ℤ) * S.sporadicCount := by
  intro S
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨6, fun n hn ↦ (mem_closure_four_six_seven_nine_iff n).mpr (Or.inr (Or.inr hn))⟩
  have hne : S ≠ ⊤ := ne_top_of_one_notMem (by
    change (1 : ℕ) ∉ AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)
    rw [mem_closure_four_six_seven_nine_iff]; omega)
  have hm : S.numericalMultiplicity = 4 := by
    refine le_antisymm
      (numericalMultiplicity_le (AddSubmonoid.subset_closure (by simp)) (by decide)) ?_
    have hmem : S.numericalMultiplicity ∈ AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ) :=
      numericalMultiplicity_mem hS
    have := numericalMultiplicity_pos hS
    rw [mem_closure_four_six_seven_nine_iff] at hmem; omega
  have hmin : S.minimalGenerators = {4, 6, 7, 9} := by
    refine Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl) fun x hx ↦ ?_
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact (isMinimalGenerator_iff _ _).mpr ⟨AddSubmonoid.subset_closure (by simp), by decide,
        fun a ha b hb _ _ _ ↦ by rw [mem_closure_four_six_seven_nine_iff] at ha hb; omega⟩
  have he : S.embeddingDimension = 4 := by rw [embeddingDimension_def, hmin]; norm_num
  have hF : S.numericalFrobenius = 5 := (numericalFrobenius_eq_natCast_iff _ 5).mpr
    ⟨by change (5 : ℕ) ∉ AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)
        rw [mem_closure_four_six_seven_nine_iff]; omega,
      fun k hk ↦ (mem_closure_four_six_seven_nine_iff k).mpr (Or.inr (Or.inr (by omega)))⟩
  have hc : S.numericalConductor = 6 := by have := numericalFrobenius_add_one S; omega
  have hsp : S.sporadicSet = {0, 4} := by
    ext x
    rw [mem_sporadicSet_iff, hc]
    change x ∈ AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ) ∧ x < 6 ↔ x ∈ ({0, 4} : Set ℕ)
    rw [mem_closure_four_six_seven_nine_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hn : S.sporadicCount = 2 := by rw [sporadicCount_def, hsp, Set.ncard_pair (by decide)]
  have hpf : S.pseudoFrobeniusSet = {2, 3, 5} := by
    ext x
    rw [mem_pseudoFrobeniusSet_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨fun s hs _ ↦ ?_, fun s hs _ ↦ ?_⟩⟩
    · have := pos_of_mem_pseudoFrobeniusSet hS hne hx
      have := le_numericalFrobenius_of_mem_pseudoFrobeniusSet hS hx
      have : x ≠ 4 := fun h4 ↦ hx.1 4 (AddSubmonoid.subset_closure (by simp)) (by omega)
      have hne1 : x ≠ 1 := by
        rintro rfl
        obtain ⟨t, htS, ht⟩ := hx.2 4 (AddSubmonoid.subset_closure (by simp)) (by decide)
        dsimp only [S] at htS; rw [mem_closure_four_six_seven_nine_iff] at htS; omega
      omega
    · dsimp only [S] at hs; rw [mem_closure_four_six_seven_nine_iff] at hs
      rcases hx with rfl | rfl | rfl <;> omega
    · dsimp only [S] at hs; rw [mem_closure_four_six_seven_nine_iff] at hs
      refine ⟨x.toNat + s, (mem_closure_four_six_seven_nine_iff _).mpr (Or.inr (Or.inr ?_)), ?_⟩
        <;> rcases hx with rfl | rfl | rfl <;> omega
  have ht : S.numericalType = 3 := by rw [numericalType_def, hpf]; norm_num
  have hdelta : S ≠ deltaSemigroup 3 := fun heq ↦ by
    have h5 : (5 : ℕ) ∈ S := by rw [heq, mem_deltaSemigroup_iff]; decide
    dsimp only [S] at h5; rw [mem_closure_four_six_seven_nine_iff] at h5; omega
  have has : S.IsAlmostSymmetricNumerical := by
    rw [isAlmostSymmetricNumerical_iff_eq hS, hn, ht, hc]
  have hineq := numericalFrobenius_add_one_le_sub_add_three_of_isAlmostSymmetric has
    (by omega) (by rw [hm]; exact hdelta)
  exact ⟨he, hm, hF, hn, hpf, ht, hdelta, has, isWilfNumerical_of_isAlmostSymmetric has,
    hineq.1, hineq.2⟩

/-- Boundary equality witness on `deltaSemigroup 4`: `e = 5`, `m = 5`, `F = 4`, `n = 1`, `t = 4`,
witnessing the half-line equality branch `F + 1 = 5 = e * n`. -/
theorem deltaSemigroup_four_almostSymmetric_witness :
    let S := deltaSemigroup 4
    S.embeddingDimension = 5 ∧
      S.numericalMultiplicity = 5 ∧
      S.numericalFrobenius = 4 ∧
      S.sporadicCount = 1 ∧
      S.numericalType = 4 ∧
      S.IsAlmostSymmetricNumerical ∧
      S.IsWilfNumerical ∧
      S.numericalFrobenius + 1 = (S.embeddingDimension : ℤ) * S.sporadicCount := by
  intro S
  have he : S.embeddingDimension = 5 := embeddingDimension_deltaSemigroup 4
  have hF : S.numericalFrobenius = 4 := numericalFrobenius_deltaSemigroup (by decide)
  have hn : S.sporadicCount = 1 := sporadicCount_deltaSemigroup 4
  exact ⟨he, numericalMultiplicity_deltaSemigroup 4, hF, hn,
    numericalType_deltaSemigroup (by decide), isAlmostSymmetricNumerical_deltaSemigroup 4,
    isWilfNumerical_deltaSemigroup 4, by rw [hF, he, hn]; norm_num⟩

/-- Intended-domain witness on `⟨3, 5, 7⟩`: `e = 3`, `n = 2`, `t = 2`, `F = 4`, witnessing the
`e ≤ 3` branch of Wilf's conjecture for almost symmetric numerical semigroups. -/
theorem three_five_seven_almostSymmetric_witness :
    let S := AddSubmonoid.closure ({3, 5, 7} : Set ℕ)
    S.embeddingDimension = 3 ∧
      S.sporadicCount = 2 ∧
      S.numericalType = 2 ∧
      S.numericalFrobenius = 4 ∧
      S.IsAlmostSymmetricNumerical ∧
      S.IsWilfNumerical ∧
      S.numericalFrobenius + 1 ≤ (S.embeddingDimension : ℤ) * S.sporadicCount := by
  intro S
  have hlow : ∀ x ∈ S, x = 0 ∨ x = 3 ∨ 5 ≤ x := fun x hx ↦ by
    induction hx using closure_induction with
    | mem y hy => rcases hy with rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ iha ihb => omega
  have hmin : S.minimalGenerators = {3, 5, 7} := by
    refine Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl) fun x hx ↦ ?_
    rcases hx with rfl | rfl | rfl <;>
      exact (isMinimalGenerator_iff _ _).mpr ⟨AddSubmonoid.subset_closure (by simp), by decide,
        fun a ha b hb _ _ _ ↦ by have := hlow a ha; have := hlow b hb; omega⟩
  have he : S.embeddingDimension = 3 := by rw [embeddingDimension_def, hmin]; norm_num
  have has : S.IsAlmostSymmetricNumerical := isAlmostSymmetricNumerical_closure_three_five_seven
  exact ⟨he, sporadicCount_closure_three_five_seven, numericalType_closure_three_five_seven,
    numericalFrobenius_closure_three_five_seven, has, isWilfNumerical_of_isAlmostSymmetric has,
    numericalFrobenius_add_one_le_of_isAlmostSymmetric has⟩

end AlmostSymmetricWitnesses

end Papers.arxiv_2208_14090
