module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, A. Vigneron-Tenorio, "The complexity of
a numerical semigroup", arXiv:2202.00920, https://arxiv.org/abs/2202.00920. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2202_00920.IdealExtensions

/-!
# Algorithm 10 and Worked Examples for Ideal Extensions (`arXiv:2202.00920`, Section 1)

This module formalizes Algorithm 10 (`idealExtensionsAlg`) and Examples 7 and 10
(`S = ⟨5, 6, 8, 9, 12⟩ = {0, 5, 6, 8, →}`) from Section 1 of J. I. García-García,
M. A. Moreno-Frías, J. C. Rosales, and A. Vigneron-Tenorio, *The complexity of a numerical
semigroup* (`main.tex`, arXiv:2202.00920), together with boundary
and negative witnesses on `⊤` and `⊥`.

## Main declarations

- **Algorithm 10**: `idealExtensionsAlg`, `idealExtensionsAlg_def`, `mem_idealExtensionsAlg_iff`,
  `coe_idealExtensionsAlg`.
- **Example 7 (`⟨5, 6, 8, 9, 12⟩`)**: `mem_closure_five_six_eight_nine_twelve_iff`,
  `isNumericalSemigroup_closure_five_six_eight_nine_twelve`,
  `aperySet_closure_five_six_eight_nine_twelve`,
  `pseudoFrobeniusSet_closure_five_six_eight_nine_twelve`,
  `numericalType_closure_five_six_eight_nine_twelve`,
  `maximals_aperySet_closure_five_six_eight_nine_twelve`,
  `example7_aperySet_and_pseudoFrobenius`.
- **Example 10 (`⟨5, 6, 8, 9, 12⟩`)**: `example10_isIPertinentSet_iff`,
  `example10_not_isIPertinentSet_pair`, `example10_idealExtensionsOf_eq_unionIntSubset`,
  `example10_card_idealExtensionsOf`, `example10_idealExtensionsOf_eq_closures`,
  `example10_coe_proper_extensions`, `example10_minimalGenerators_proper_extensions`,
  `example10_image_minimalGenerators`.

## Source correspondence

Source file: `main.tex` (arXiv:2202.00920, lines 269–334).

- : `maximals_aperySet_closure_five_six_eight_nine_twelve`,
  `example7_aperySet_and_pseudoFrobenius`.
-  (Algorithm 10): `idealExtensionsAlg`, `idealExtensionsAlg_def`,
  `mem_idealExtensionsAlg_iff`, `coe_idealExtensionsAlg`.
- Example 10 (lines 319–334): `example10_isIPertinentSet_iff`,
  `example10_not_isIPertinentSet_pair`, `example10_idealExtensionsOf_eq_unionIntSubset`,
  `example10_card_idealExtensionsOf`, `example10_idealExtensionsOf_eq_closures`,
  `example10_coe_proper_extensions`, `example10_minimalGenerators_proper_extensions`,
  `example10_image_minimalGenerators`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_00920

open AddSubmonoid

section AlgorithmTen

/-- Constructive finite set of all ideal extensions of a proper numerical semigroup `S ≠ ⊤`,
computed by filtering subsets of `PF(S)` for the `i(S)`-pertinence condition and forming
`unionIntSubset S A`. -/
noncomputable def idealExtensionsAlg (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    Finset (AddSubmonoid ℕ) := by
  classical
  exact ((finite_pseudoFrobeniusSet hS).toFinset.powerset.filter
    (fun A : Finset ℤ ↦ IsIPertinentSet S (A : Set ℤ))).image
    (fun A : Finset ℤ ↦ unionIntSubset S (A : Set ℤ))

/-- Definitional unfolding of `idealExtensionsAlg`. -/
theorem idealExtensionsAlg_def (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    idealExtensionsAlg S hS = by
      classical
      exact ((finite_pseudoFrobeniusSet hS).toFinset.powerset.filter
        (fun A : Finset ℤ ↦ IsIPertinentSet S (A : Set ℤ))).image
        (fun A : Finset ℤ ↦ unionIntSubset S (A : Set ℤ)) :=
  rfl

/-- Correctness of `idealExtensionsAlg`: for any proper numerical semigroup `S ≠ ⊤`, membership in
`idealExtensionsAlg S hS` coincides with membership in `idealExtensionsOf S`. -/
theorem mem_idealExtensionsAlg_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) {Δ : AddSubmonoid ℕ} :
    Δ ∈ idealExtensionsAlg S hS ↔ Δ ∈ idealExtensionsOf S := by
  rw [idealExtensionsAlg_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  rw [corollary9_idealExtensionsOf_eq hS hSne]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, ⟨_, hIP⟩, rfl⟩
    exact ⟨(A : Set ℤ), hIP, rfl⟩
  · rintro ⟨A, hIP, rfl⟩
    have hA_fin : A.Finite := (finite_pseudoFrobeniusSet hS).subset hIP.1
    refine ⟨hA_fin.toFinset, ⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
    · rw [Set.Finite.mem_toFinset] at hx ⊢
      exact hIP.1 hx
    · simpa [Set.Finite.coe_toFinset] using hIP
    · simp [Set.Finite.coe_toFinset]

/-- Set coercion of `idealExtensionsAlg S hS` equals `idealExtensionsOf S` when `S ≠ ⊤`. -/
theorem coe_idealExtensionsAlg {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hSne : S ≠ ⊤) : (idealExtensionsAlg S hS : Set (AddSubmonoid ℕ)) = idealExtensionsOf S := by
  ext Δ
  exact mem_idealExtensionsAlg_iff hS hSne

end AlgorithmTen

section ExampleSevenAndTen

/-- Membership characterization for `⟨5, 6, 8, 9, 12⟩ = {0, 5, 6, 8, →}`. -/
theorem mem_closure_five_six_eight_nine_twelve_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ) ↔ n = 0 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy => omega
  · rintro (rfl | rfl | rfl | hn)
    · exact zero_mem _
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · induction n using Nat.strong_induction_on with
      | ind k ih =>
        rcases le_or_gt k 12 with hk12 | hk12
        · interval_cases k
          · exact subset_closure (by simp)
          · exact subset_closure (by simp)
          · have h10 : (5 : ℕ) + 5 = 10 := rfl
            exact h10 ▸ add_mem (subset_closure (by simp)) (subset_closure (by simp))
          · have h11 : (5 : ℕ) + 6 = 11 := rfl
            exact h11 ▸ add_mem (subset_closure (by simp)) (subset_closure (by simp))
          · exact subset_closure (by simp)
        · have hmem := add_mem (ih (k - 5) (by omega) (by omega))
            (subset_closure (by simp : 5 ∈ ({5, 6, 8, 9, 12} : Set ℕ)))
          simpa [Nat.sub_add_cancel (by omega : 5 ≤ k)] using hmem

/-- `⟨5, 6, 8, 9, 12⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_five_six_eight_nine_twelve :
    (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨8, fun n hn ↦ (mem_closure_five_six_eight_nine_twelve_iff n).mpr (.inr (.inr (.inr hn)))⟩

/-- The Apéry set of `⟨5, 6, 8, 9, 12⟩` with respect to `5` is `{0, 6, 8, 9, 12}`. -/
@[simp]
theorem aperySet_closure_five_six_eight_nine_twelve :
    (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)).aperySet 5 = {0, 6, 8, 9, 12} := by
  ext s
  rw [mem_aperySet_iff_sub, mem_closure_five_six_eight_nine_twelve_iff,
    mem_closure_five_six_eight_nine_twelve_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- For `S = ⟨5, 6, 8, 9, 12⟩`, the maximal elements of `Ap(S, 5)` under `≤_S` are `{8, 9, 12}`.
-/
theorem maximals_aperySet_closure_five_six_eight_nine_twelve :
    {w ∈ (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)).aperySet 5 |
      ∀ w' ∈ (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)).aperySet 5,
        (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)).SemigroupLE w w' →
          w' = w} = {8, 9, 12} := by
  rw [aperySet_closure_five_six_eight_nine_twelve]
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    semigroupLE_natCast_iff, mem_closure_five_six_eight_nine_twelve_iff]
  constructor
  · rintro ⟨hw, hmax⟩
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact absurd (hmax 6 (by simp) ⟨6, by omega, rfl⟩) (by decide)
    · exact absurd (hmax 12 (by simp) ⟨6, by omega, rfl⟩) (by decide)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · refine ⟨by simp, fun w' hw' ⟨s, hs, hseq⟩ ↦ ?_⟩
      rcases hw' with rfl | rfl | rfl | rfl | rfl <;> omega
    · refine ⟨by simp, fun w' hw' ⟨s, hs, hseq⟩ ↦ ?_⟩
      rcases hw' with rfl | rfl | rfl | rfl | rfl <;> omega
    · refine ⟨by simp, fun w' hw' ⟨s, hs, hseq⟩ ↦ ?_⟩
      rcases hw' with rfl | rfl | rfl | rfl | rfl <;> omega

/-- The pseudo-Frobenius set of `⟨5, 6, 8, 9, 12⟩` is `{3, 4, 7}`. -/
@[simp]
theorem pseudoFrobeniusSet_closure_five_six_eight_nine_twelve :
    (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)).pseudoFrobeniusSet = {3, 4, 7} := by
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ) := subset_closure (by simp)
  rw [proposition6_pseudoFrobenius_eq_maximals_aperySet h5 (by decide),
    maximals_aperySet_closure_five_six_eight_nine_twelve]
  ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨8, Or.inl rfl, by norm_num⟩
    · exact ⟨9, Or.inr (Or.inl rfl), by norm_num⟩
    · exact ⟨12, Or.inr (Or.inr rfl), by norm_num⟩

/-- The type of `⟨5, 6, 8, 9, 12⟩` is `3`. -/
@[simp]
theorem numericalType_closure_five_six_eight_nine_twelve :
    (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)).numericalType = 3 := by
  rw [numericalType_def, pseudoFrobeniusSet_closure_five_six_eight_nine_twelve]
  have h1 : (3 : ℤ) ∉ ({4, 7} : Set ℤ) := by simp
  have h2 : (4 : ℤ) ∉ ({7} : Set ℤ) := by simp
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2, Set.ncard_singleton]

/-- Explicit computation for `⟨5, 6, 8, 9, 12⟩`: `Ap(S, 5) = {0, 6, 8, 9, 12}` and
`PF(S) = {3, 4, 7}`. -/
theorem example7_aperySet_and_pseudoFrobenius :
    (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)).aperySet 5 = {0, 6, 8, 9, 12} ∧
      (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)).pseudoFrobeniusSet = {3, 4, 7} :=
  ⟨aperySet_closure_five_six_eight_nine_twelve,
    pseudoFrobeniusSet_closure_five_six_eight_nine_twelve⟩

private lemma example10_closure_ne_top :
    AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ) ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℕ) ∈ AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ) := htop.symm ▸ trivial
  rw [mem_closure_five_six_eight_nine_twelve_iff] at h1
  omega

/-- Complete classification of `i(S)`-pertinent sets for `S = ⟨5, 6, 8, 9, 12⟩`: a set `A ⊆ ℤ`
is `i(S)`-pertinent if and only if `A ⊆ {3, 4, 7}` and `A ≠ {3, 4}`. -/
theorem example10_isIPertinentSet_iff (A : Set ℤ) :
    IsIPertinentSet (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)) A ↔
      A ⊆ {3, 4, 7} ∧ A ≠ {3, 4} := by
  rw [isIPertinentSet_iff, pseudoFrobeniusSet_closure_five_six_eight_nine_twelve]
  constructor
  · rintro ⟨hsub, hclosed⟩
    refine ⟨hsub, fun h34 ↦ ?_⟩
    subst h34
    have h7 : (7 : ℤ) ∈ ({3, 4} : Set ℤ) :=
      hclosed 3 (by simp) 4 (by simp) (by simp)
    simp at h7
  · rintro ⟨hsub, hne⟩
    refine ⟨hsub, fun a ha b hb hab_pf ↦ ?_⟩
    have ha' := hsub ha
    have hb' := hsub hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb' hab_pf
    have h34 : (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by omega
    have h3 : (3 : ℤ) ∈ A := by rcases h34 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> assumption
    have h4 : (4 : ℤ) ∈ A := by rcases h34 with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
    have h7_eq : a + b = 7 := by rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [h7_eq]
    by_contra h7not
    apply hne
    ext z
    constructor
    · intro hz
      rcases hsub hz with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hz h7not
    · rintro (rfl | rfl)
      · exact h3
      · exact h4

/-- For `S = ⟨5, 6, 8, 9, 12⟩`, `{3, 4}` is not `i(S)`-pertinent. -/
theorem example10_not_isIPertinentSet_pair :
    ¬ IsIPertinentSet (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)) {3, 4} := by
  rw [example10_isIPertinentSet_iff]
  simp

private lemma subset_three_four_seven_cases {A : Set ℤ} (hsub : A ⊆ {3, 4, 7}) (hne : A ≠ {3, 4}) :
    A = ∅ ∨ A = {3} ∨ A = {4} ∨ A = {7} ∨ A = {3, 7} ∨ A = {4, 7} ∨ A = {3, 4, 7} := by
  classical
  have hmem : ∀ B : Set ℤ, (∀ z ∈ A, z ∈ B) → (∀ z ∈ B, z ∈ A) → A = B :=
    fun B hAB hBA ↦ Set.Subset.antisymm hAB hBA
  by_cases h3 : (3 : ℤ) ∈ A <;> by_cases h4 : (4 : ℤ) ∈ A <;> by_cases h7 : (7 : ℤ) ∈ A
  · have heq : A = {3, 4, 7} := hmem _ hsub (by rintro z (rfl | rfl | rfl) <;> assumption)
    simp [heq]
  · exfalso
    exact hne (hmem _ (fun z hz ↦ by
      rcases hsub hz with rfl | rfl | rfl <;> [simp; simp; exact absurd hz h7])
      (by rintro z (rfl | rfl) <;> assumption))
  · have heq : A = {3, 7} := hmem _ (fun z hz ↦ by
      rcases hsub hz with rfl | rfl | rfl <;> [simp; exact absurd hz h4; simp])
      (by rintro z (rfl | rfl) <;> assumption)
    simp [heq]
  · have heq : A = {3} := hmem _ (fun z hz ↦ by
      rcases hsub hz with rfl | rfl | rfl <;> [simp; exact absurd hz h4; exact absurd hz h7])
      (by rintro z rfl; exact h3)
    simp [heq]
  · have heq : A = {4, 7} := hmem _ (fun z hz ↦ by
      rcases hsub hz with rfl | rfl | rfl <;> [exact absurd hz h3; simp; simp])
      (by rintro z (rfl | rfl) <;> assumption)
    simp [heq]
  · have heq : A = {4} := hmem _ (fun z hz ↦ by
      rcases hsub hz with rfl | rfl | rfl <;> [exact absurd hz h3; simp; exact absurd hz h7])
      (by rintro z rfl; exact h4)
    simp [heq]
  · have heq : A = {7} := hmem _ (fun z hz ↦ by
      rcases hsub hz with rfl | rfl | rfl <;> [exact absurd hz h3; exact absurd hz h4; simp])
      (by rintro z rfl; exact h7)
    simp [heq]
  · have heq : A = ∅ := hmem _ (fun z hz ↦ by
      rcases hsub hz with rfl | rfl | rfl <;>
        [exact absurd hz h3; exact absurd hz h4; exact absurd hz h7])
      (fun _ h ↦ h.elim)
    simp [heq]

private lemma unionIntSubset_empty (S : AddSubmonoid ℕ) : unionIntSubset S ∅ = S := by
  rw [unionIntSubset_def]
  simp [closure_eq]

private lemma pertinent_seven_subsets {A : Set ℤ}
    (hA : A = ∅ ∨ A = {3} ∨ A = {4} ∨ A = {7} ∨ A = {3, 7} ∨ A = {4, 7} ∨ A = {3, 4, 7}) :
    IsIPertinentSet (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)) A := by
  rw [example10_isIPertinentSet_iff]
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp, fun h ↦ absurd (congrArg ((3 : ℤ) ∈ ·) h) (by simp)⟩
  · exact ⟨by simp, fun h ↦ absurd (congrArg ((4 : ℤ) ∈ ·) h) (by simp)⟩
  · exact ⟨by simp, fun h ↦ absurd (congrArg ((3 : ℤ) ∈ ·) h) (by simp)⟩
  · exact ⟨by simp, fun h ↦ absurd (congrArg ((3 : ℤ) ∈ ·) h) (by simp)⟩
  · exact ⟨by simp, fun h ↦ absurd (congrArg ((4 : ℤ) ∈ ·) h) (by simp)⟩
  · exact ⟨by simp, fun h ↦ absurd (congrArg ((3 : ℤ) ∈ ·) h) (by simp)⟩
  · exact ⟨by simp, fun h ↦ absurd (congrArg ((7 : ℤ) ∈ ·) h) (by simp)⟩

/-- For `S = ⟨5, 6, 8, 9, 12⟩`, `idealExtensionsOf S` consists of the seven submonoids obtained
by adjoining `∅`, `{3}`, `{4}`, `{7}`, `{3, 7}`, `{4, 7}`, `{3, 4, 7}`. -/
theorem example10_idealExtensionsOf_eq_unionIntSubset :
    let S := AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)
    idealExtensionsOf S =
      { S, unionIntSubset S {3}, unionIntSubset S {4}, unionIntSubset S {7},
        unionIntSubset S {3, 7}, unionIntSubset S {4, 7}, unionIntSubset S {3, 4, 7} } := by
  intro S
  have hS := isNumericalSemigroup_closure_five_six_eight_nine_twelve
  rw [corollary9_idealExtensionsOf_eq hS example10_closure_ne_top]
  ext Δ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hIP, rfl⟩
    rw [example10_isIPertinentSet_iff] at hIP
    rcases subset_three_four_seven_cases hIP.1 hIP.2 with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (unionIntSubset_empty S)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨∅, pertinent_seven_subsets (.inl rfl), (unionIntSubset_empty S).symm⟩
    · exact ⟨{3}, pertinent_seven_subsets (.inr (.inl rfl)), rfl⟩
    · exact ⟨{4}, pertinent_seven_subsets (.inr (.inr (.inl rfl))), rfl⟩
    · exact ⟨{7}, pertinent_seven_subsets (.inr (.inr (.inr (.inl rfl)))), rfl⟩
    · exact ⟨{3, 7}, pertinent_seven_subsets (.inr (.inr (.inr (.inr (.inl rfl))))), rfl⟩
    · exact ⟨{4, 7}, pertinent_seven_subsets (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), rfl⟩
    · exact ⟨{3, 4, 7},
        pertinent_seven_subsets (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))), rfl⟩

/-- `⟨5, 6, 8, 9, 12⟩` has exactly `7` ideal extensions. -/
theorem example10_card_idealExtensionsOf :
    Nat.card (idealExtensionsOf (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ))) = 7 := by
  let S := AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)
  have hS := isNumericalSemigroup_closure_five_six_eight_nine_twelve
  have hinj := injOn_unionIntSubset_isIPertinentSet hS example10_closure_ne_top
  let P : Set (Set ℤ) := {∅, {3}, {4}, {7}, {3, 7}, {4, 7}, {3, 4, 7}}
  have hP_sub : P ⊆ {A : Set ℤ | IsIPertinentSet S A} := fun A hA ↦ by
    simp only [Set.mem_ofPred_eq, P, Set.mem_insert_iff, Set.mem_singleton_iff] at hA ⊢
    exact pertinent_seven_subsets hA
  have hImg : unionIntSubset S '' P = idealExtensionsOf S := by
    rw [example10_idealExtensionsOf_eq_unionIntSubset]
    ext Δ
    simp only [Set.mem_image, P, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨A, rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
      · exact .inl (unionIntSubset_empty S)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨∅, .inl rfl, unionIntSubset_empty S⟩
      · exact ⟨{3}, .inr (.inl rfl), rfl⟩
      · exact ⟨{4}, .inr (.inr (.inl rfl)), rfl⟩
      · exact ⟨{7}, .inr (.inr (.inr (.inl rfl))), rfl⟩
      · exact ⟨{3, 7}, .inr (.inr (.inr (.inr (.inl rfl)))), rfl⟩
      · exact ⟨{4, 7}, .inr (.inr (.inr (.inr (.inr (.inl rfl))))), rfl⟩
      · exact ⟨{3, 4, 7}, .inr (.inr (.inr (.inr (.inr (.inr rfl))))), rfl⟩
  have hcardP : P.ncard = 7 := by
    dsimp [P]
    rw [Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.ext_iff]; push Not
      exact ⟨⟨3, by simp⟩, ⟨4, by simp⟩, ⟨7, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩,
        ⟨3, by simp⟩⟩)]
    rw [Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.ext_iff]; push Not
      exact ⟨⟨3, by simp⟩, ⟨3, by simp⟩, ⟨7, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩⟩)]
    rw [Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.ext_iff]; push Not
      exact ⟨⟨4, by simp⟩, ⟨3, by simp⟩, ⟨7, by simp⟩, ⟨3, by simp⟩⟩)]
    rw [Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.ext_iff]; push Not
      exact ⟨⟨3, by simp⟩, ⟨4, by simp⟩, ⟨3, by simp⟩⟩)]
    rw [Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.ext_iff]; push Not
      exact ⟨⟨3, by simp⟩, ⟨4, by simp⟩⟩)]
    rw [Set.ncard_insert_of_notMem (by
      simp only [Set.mem_singleton_iff, Set.ext_iff]; push Not
      exact ⟨3, by simp⟩)]
    rw [Set.ncard_singleton]
  rw [Nat.card_coe_set_eq, ← hImg, (hinj.mono hP_sub).ncard_image, hcardP]

private lemma unionIntSubset_eq_closure {A : Set ℤ} {G : Set ℕ}
    (h5 : (5 : ℕ) ∈ AddSubmonoid.closure G) (h6 : (6 : ℕ) ∈ AddSubmonoid.closure G)
    (h8 : (8 : ℕ) ∈ AddSubmonoid.closure G) (h9 : (9 : ℕ) ∈ AddSubmonoid.closure G)
    (h12 : (12 : ℕ) ∈ AddSubmonoid.closure G)
    (hA : ∀ n : ℕ, (n : ℤ) ∈ A → n ∈ AddSubmonoid.closure G)
    (hG : ∀ g ∈ G, g ∈ AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ) ∨ (g : ℤ) ∈ A) :
    unionIntSubset (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)) A =
      AddSubmonoid.closure G := by
  apply le_antisymm
  · rw [unionIntSubset_def, closure_le]
    rintro n (hnS | hnA)
    · have hle : AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ) ≤ AddSubmonoid.closure G := by
        rw [closure_le]
        rintro x (rfl | rfl | rfl | rfl | rfl) <;> assumption
      exact hle hnS
    · exact hA n hnA
  · rw [closure_le]
    intro g hg
    rcases hG g hg with hgS | hgA
    · exact le_unionIntSubset _ _ hgS
    · exact mem_unionIntSubset_of_mem hgA

private lemma minimalGenerators_eq_of_lt_two_mul {G : Set ℕ} {m : ℕ} (hm : 0 < m)
    (hbound : ∀ g ∈ G, m ≤ g ∧ g < 2 * m) :
    (AddSubmonoid.closure G).minimalGenerators = G := by
  apply Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl)
  intro g hg
  have hmin_ge : ∀ x ∈ AddSubmonoid.closure G, x = 0 ∨ m ≤ x := by
    intro x hx
    induction hx using closure_induction with
    | mem y hy => exact Or.inr (hbound y hy).1
    | zero => exact Or.inl rfl
    | add a b _ _ iha ihb =>
      rcases iha with rfl | ha <;> rcases ihb with rfl | hb <;> omega
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨subset_closure hg, by have := (hbound g hg).1; omega, fun a ha b hb ha0 hb0 ↦ ?_⟩
  have ha' := (hmin_ge a ha).resolve_left ha0.ne'
  have hb' := (hmin_ge b hb).resolve_left hb0.ne'
  have hg_lt := (hbound g hg).2
  omega

private lemma unionIntSubset_three_eq :
    unionIntSubset (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)) {3} =
      AddSubmonoid.closure ({3, 5} : Set ℕ) := by
  have h3 : (3 : ℕ) ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) := subset_closure (by simp)
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) := subset_closure (by simp)
  have h6 : (6 : ℕ) ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) :=
    show (3 : ℕ) + 3 ∈ _ from add_mem h3 h3
  have h8 : (8 : ℕ) ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) :=
    show (3 : ℕ) + 5 ∈ _ from add_mem h3 h5
  have h9 : (9 : ℕ) ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) :=
    show (3 : ℕ) + 6 ∈ _ from add_mem h3 h6
  have h12 : (12 : ℕ) ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) :=
    show (6 : ℕ) + 6 ∈ _ from add_mem h6 h6
  refine unionIntSubset_eq_closure h5 h6 h8 h9 h12 (fun n hn ↦ ?_) ?_
  · simp only [Set.mem_singleton_iff] at hn
    exact (by omega : n = 3) ▸ h3
  · rintro g (rfl | rfl)
    · exact Or.inr (by simp)
    · exact Or.inl (subset_closure (by simp))

private lemma unionIntSubset_four_eq :
    unionIntSubset (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)) {4} =
      AddSubmonoid.closure ({4, 5, 6} : Set ℕ) := by
  have h4 : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6} : Set ℕ) := subset_closure (by simp)
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6} : Set ℕ) := subset_closure (by simp)
  have h6 : (6 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6} : Set ℕ) := subset_closure (by simp)
  have h8 : (8 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6} : Set ℕ) :=
    show (4 : ℕ) + 4 ∈ _ from add_mem h4 h4
  have h9 : (9 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6} : Set ℕ) :=
    show (4 : ℕ) + 5 ∈ _ from add_mem h4 h5
  have h12 : (12 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6} : Set ℕ) :=
    show (6 : ℕ) + 6 ∈ _ from add_mem h6 h6
  refine unionIntSubset_eq_closure h5 h6 h8 h9 h12 (fun n hn ↦ ?_) ?_
  · simp only [Set.mem_singleton_iff] at hn
    exact (by omega : n = 4) ▸ h4
  · rintro g (rfl | rfl | rfl)
    · exact Or.inr (by simp)
    · exact Or.inl (subset_closure (by simp))
    · exact Or.inl (subset_closure (by simp))

private lemma unionIntSubset_seven_eq :
    unionIntSubset (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)) {7} =
      AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) := by
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) := subset_closure (by simp)
  have h6 : (6 : ℕ) ∈ AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) := subset_closure (by simp)
  have h7 : (7 : ℕ) ∈ AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) := subset_closure (by simp)
  have h8 : (8 : ℕ) ∈ AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) := subset_closure (by simp)
  have h9 : (9 : ℕ) ∈ AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) := subset_closure (by simp)
  have h12 : (12 : ℕ) ∈ AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) :=
    show (6 : ℕ) + 6 ∈ _ from add_mem h6 h6
  refine unionIntSubset_eq_closure h5 h6 h8 h9 h12 (fun n hn ↦ ?_) ?_
  · simp only [Set.mem_singleton_iff] at hn
    exact (by omega : n = 7) ▸ h7
  · rintro g (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (subset_closure (by simp))
    · exact Or.inl (subset_closure (by simp))
    · exact Or.inr (by simp)
    · exact Or.inl (subset_closure (by simp))
    · exact Or.inl (subset_closure (by simp))

private lemma unionIntSubset_three_seven_eq :
    unionIntSubset (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)) {3, 7} =
      AddSubmonoid.closure ({3, 5, 7} : Set ℕ) := by
  have h3 : (3 : ℕ) ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) := subset_closure (by simp)
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) := subset_closure (by simp)
  have h7 : (7 : ℕ) ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) := subset_closure (by simp)
  have h6 : (6 : ℕ) ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) :=
    show (3 : ℕ) + 3 ∈ _ from add_mem h3 h3
  have h8 : (8 : ℕ) ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) :=
    show (3 : ℕ) + 5 ∈ _ from add_mem h3 h5
  have h9 : (9 : ℕ) ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) :=
    show (3 : ℕ) + 6 ∈ _ from add_mem h3 h6
  have h12 : (12 : ℕ) ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) :=
    show (5 : ℕ) + 7 ∈ _ from add_mem h5 h7
  refine unionIntSubset_eq_closure h5 h6 h8 h9 h12 (fun n hn ↦ ?_) ?_
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases (by omega : n = 3 ∨ n = 7) with rfl | rfl <;> assumption
  · rintro g (rfl | rfl | rfl)
    · exact Or.inr (by simp)
    · exact Or.inl (subset_closure (by simp))
    · exact Or.inr (by simp)

private lemma unionIntSubset_four_seven_eq :
    unionIntSubset (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)) {4, 7} =
      AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) := by
  have h4 : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) := subset_closure (by simp)
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) := subset_closure (by simp)
  have h6 : (6 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) := subset_closure (by simp)
  have h7 : (7 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) := subset_closure (by simp)
  have h8 : (8 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) :=
    show (4 : ℕ) + 4 ∈ _ from add_mem h4 h4
  have h9 : (9 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) :=
    show (4 : ℕ) + 5 ∈ _ from add_mem h4 h5
  have h12 : (12 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) :=
    show (5 : ℕ) + 7 ∈ _ from add_mem h5 h7
  refine unionIntSubset_eq_closure h5 h6 h8 h9 h12 (fun n hn ↦ ?_) ?_
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases (by omega : n = 4 ∨ n = 7) with rfl | rfl <;> assumption
  · rintro g (rfl | rfl | rfl | rfl)
    · exact Or.inr (by simp)
    · exact Or.inl (subset_closure (by simp))
    · exact Or.inl (subset_closure (by simp))
    · exact Or.inr (by simp)

private lemma unionIntSubset_three_four_seven_eq :
    unionIntSubset (AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)) {3, 4, 7} =
      AddSubmonoid.closure ({3, 4, 5} : Set ℕ) := by
  have h3 : (3 : ℕ) ∈ AddSubmonoid.closure ({3, 4, 5} : Set ℕ) := subset_closure (by simp)
  have h4 : (4 : ℕ) ∈ AddSubmonoid.closure ({3, 4, 5} : Set ℕ) := subset_closure (by simp)
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({3, 4, 5} : Set ℕ) := subset_closure (by simp)
  have h6 : (6 : ℕ) ∈ AddSubmonoid.closure ({3, 4, 5} : Set ℕ) :=
    show (3 : ℕ) + 3 ∈ _ from add_mem h3 h3
  have h7 : (7 : ℕ) ∈ AddSubmonoid.closure ({3, 4, 5} : Set ℕ) :=
    show (3 : ℕ) + 4 ∈ _ from add_mem h3 h4
  have h8 : (8 : ℕ) ∈ AddSubmonoid.closure ({3, 4, 5} : Set ℕ) :=
    show (3 : ℕ) + 5 ∈ _ from add_mem h3 h5
  have h9 : (9 : ℕ) ∈ AddSubmonoid.closure ({3, 4, 5} : Set ℕ) :=
    show (4 : ℕ) + 5 ∈ _ from add_mem h4 h5
  have h12 : (12 : ℕ) ∈ AddSubmonoid.closure ({3, 4, 5} : Set ℕ) :=
    show (6 : ℕ) + 6 ∈ _ from add_mem h6 h6
  refine unionIntSubset_eq_closure h5 h6 h8 h9 h12 (fun n hn ↦ ?_) ?_
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases (by omega : n = 3 ∨ n = 4 ∨ n = 7) with rfl | rfl | rfl <;> assumption
  · rintro g (rfl | rfl | rfl)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (subset_closure (by simp))

private lemma minimalGenerators_three_five_seven :
    (AddSubmonoid.closure ({3, 5, 7} : Set ℕ)).minimalGenerators = {3, 5, 7} := by
  apply Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl)
  have hstruct : ∀ x ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ), x = 0 ∨ x = 3 ∨ x = 5 ∨ 6 ≤ x := by
    intro x hx
    induction hx using closure_induction with
    | mem y hy => rcases hy with rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add a b _ _ iha ihb => omega
  rintro g (rfl | rfl | rfl) <;>
    exact (mem_minimalGenerators_iff _).mpr ((isMinimalGenerator_iff _ _).mpr
      ⟨subset_closure (by simp), by decide, fun a ha b hb ha0 hb0 ↦ by
        have ha' := hstruct a ha; have hb' := hstruct b hb; omega⟩)

/-- Explicit AddSubmonoid.closure form of `idealExtensionsOf` for `S = ⟨5, 6, 8, 9, 12⟩`. -/
theorem example10_idealExtensionsOf_eq_closures :
    let S := AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)
    idealExtensionsOf S =
      { S, AddSubmonoid.closure ({3, 5} : Set ℕ), AddSubmonoid.closure ({4, 5, 6} : Set ℕ),
        AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ), AddSubmonoid.closure ({3, 5, 7} : Set ℕ),
        AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ),
        AddSubmonoid.closure ({3, 4, 5} : Set ℕ) } := by
  intro S
  rw [example10_idealExtensionsOf_eq_unionIntSubset,
    unionIntSubset_three_eq, unionIntSubset_four_eq, unionIntSubset_seven_eq,
    unionIntSubset_three_seven_eq, unionIntSubset_four_seven_eq,
    unionIntSubset_three_four_seven_eq]

/-- Underlying `Set ℕ` carrier identities `S ∪ A` for the six proper ideal extensions of
`S = ⟨5, 6, 8, 9, 12⟩`. -/
theorem example10_coe_proper_extensions :
    let S := AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)
    (AddSubmonoid.closure ({3, 5} : Set ℕ) : Set ℕ) = (S : Set ℕ) ∪ {3} ∧
      (AddSubmonoid.closure ({4, 5, 6} : Set ℕ) : Set ℕ) = (S : Set ℕ) ∪ {4} ∧
      (AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) : Set ℕ) = (S : Set ℕ) ∪ {7} ∧
      (AddSubmonoid.closure ({3, 5, 7} : Set ℕ) : Set ℕ) = (S : Set ℕ) ∪ {3, 7} ∧
      (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) : Set ℕ) = (S : Set ℕ) ∪ {4, 7} ∧
      (AddSubmonoid.closure ({3, 4, 5} : Set ℕ) : Set ℕ) = (S : Set ℕ) ∪ {3, 4, 7} := by
  intro S
  have hS := isNumericalSemigroup_closure_five_six_eight_nine_twelve
  have hne := example10_closure_ne_top
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← unionIntSubset_three_eq,
      coe_unionIntSubset_of_isIPertinentSet hS hne (pertinent_seven_subsets (by simp))]
    ext n; simp; norm_cast; dsimp only [S]; tauto
  · rw [← unionIntSubset_four_eq,
      coe_unionIntSubset_of_isIPertinentSet hS hne (pertinent_seven_subsets (by simp))]
    ext n; simp; norm_cast; dsimp only [S]; tauto
  · rw [← unionIntSubset_seven_eq,
      coe_unionIntSubset_of_isIPertinentSet hS hne (pertinent_seven_subsets (by simp))]
    ext n; simp; norm_cast; dsimp only [S]; tauto
  · rw [← unionIntSubset_three_seven_eq,
      coe_unionIntSubset_of_isIPertinentSet hS hne (pertinent_seven_subsets (by simp))]
    ext n; simp; norm_cast; dsimp only [S]; tauto
  · rw [← unionIntSubset_four_seven_eq,
      coe_unionIntSubset_of_isIPertinentSet hS hne (pertinent_seven_subsets (by simp))]
    ext n; simp; norm_cast; dsimp only [S]; tauto
  · rw [← unionIntSubset_three_four_seven_eq,
      coe_unionIntSubset_of_isIPertinentSet hS hne (pertinent_seven_subsets (by simp))]
    ext n; simp; norm_cast; dsimp only [S]; tauto

/-- Minimal generating sets of the six proper ideal extensions of `S = ⟨5, 6, 8, 9, 12⟩`. -/
theorem example10_minimalGenerators_proper_extensions :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).minimalGenerators = {3, 5} ∧
      (AddSubmonoid.closure ({4, 5, 6} : Set ℕ)).minimalGenerators = {4, 5, 6} ∧
      (AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ)).minimalGenerators = {5, 6, 7, 8, 9} ∧
      (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)).minimalGenerators = {3, 4, 5} ∧
      (AddSubmonoid.closure ({3, 5, 7} : Set ℕ)).minimalGenerators = {3, 5, 7} ∧
      (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).minimalGenerators = {4, 5, 6, 7} := by
  refine ⟨?_, ?_, ?_, ?_, minimalGenerators_three_five_seven, ?_⟩
  · refine minimalGenerators_eq_of_lt_two_mul (by decide : 0 < 3) ?_
    rintro g (rfl | rfl) <;> omega
  · refine minimalGenerators_eq_of_lt_two_mul (by decide : 0 < 4) ?_
    rintro g (rfl | rfl | rfl) <;> omega
  · refine minimalGenerators_eq_of_lt_two_mul (by decide : 0 < 5) ?_
    rintro g (rfl | rfl | rfl | rfl | rfl) <;> omega
  · refine minimalGenerators_eq_of_lt_two_mul (by decide : 0 < 3) ?_
    rintro g (rfl | rfl | rfl) <;> omega
  · refine minimalGenerators_eq_of_lt_two_mul (by decide : 0 < 4) ?_
    rintro g (rfl | rfl | rfl | rfl) <;> omega

/-- The minimal generating sets of the proper ideal extensions `Δ ∈ idealExtensionsOf S \ {S}`
of `S = ⟨5, 6, 8, 9, 12⟩` are precisely `{3, 5}`, `{4, 5, 6}`, `{5, 6, 7, 8, 9}`, `{3, 4, 5}`,
`{3, 5, 7}`, and `{4, 5, 6, 7}`. -/
theorem example10_image_minimalGenerators :
    let S := AddSubmonoid.closure ({5, 6, 8, 9, 12} : Set ℕ)
    (fun Δ : AddSubmonoid ℕ ↦ Δ.minimalGenerators) '' (idealExtensionsOf S \ {S}) =
      { {3, 5}, {4, 5, 6}, {5, 6, 7, 8, 9}, {3, 4, 5}, {3, 5, 7}, {4, 5, 6, 7} } := by
  intro S
  have hmem3 : (3 : ℕ) ∉ S := by rw [mem_closure_five_six_eight_nine_twelve_iff]; omega
  have hmem4 : (4 : ℕ) ∉ S := by rw [mem_closure_five_six_eight_nine_twelve_iff]; omega
  have hmem7 : (7 : ℕ) ∉ S := by rw [mem_closure_five_six_eight_nine_twelve_iff]; omega
  have hne1 : AddSubmonoid.closure ({3, 5} : Set ℕ) ≠ S := fun h ↦
    hmem3 (h ▸ subset_closure (by simp))
  have hne2 : AddSubmonoid.closure ({4, 5, 6} : Set ℕ) ≠ S := fun h ↦
    hmem4 (h ▸ subset_closure (by simp))
  have hne3 : AddSubmonoid.closure ({5, 6, 7, 8, 9} : Set ℕ) ≠ S := fun h ↦
    hmem7 (h ▸ subset_closure (by simp))
  have hne4 : AddSubmonoid.closure ({3, 5, 7} : Set ℕ) ≠ S := fun h ↦
    hmem3 (h ▸ subset_closure (by simp))
  have hne5 : AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) ≠ S := fun h ↦
    hmem4 (h ▸ subset_closure (by simp))
  have hne6 : AddSubmonoid.closure ({3, 4, 5} : Set ℕ) ≠ S := fun h ↦
    hmem3 (h ▸ subset_closure (by simp))
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ := example10_minimalGenerators_proper_extensions
  ext G
  rw [Set.mem_image]
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  rw [example10_idealExtensionsOf_eq_closures]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Δ, ⟨hΔ | hΔ | hΔ | hΔ | hΔ | hΔ | hΔ, hne⟩, rfl⟩
    · exact absurd hΔ hne
    · rw [hΔ, hg1]; simp
    · rw [hΔ, hg2]; simp
    · rw [hΔ, hg3]; simp
    · rw [hΔ, hg5]; simp
    · rw [hΔ, hg6]; simp
    · rw [hΔ, hg4]; simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨AddSubmonoid.closure {3, 5}, ⟨Or.inr (Or.inl rfl), hne1⟩, hg1⟩
    · exact ⟨AddSubmonoid.closure {4, 5, 6}, ⟨Or.inr (Or.inr (Or.inl rfl)), hne2⟩, hg2⟩
    · exact ⟨AddSubmonoid.closure {5, 6, 7, 8, 9}, ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hne3⟩,
        hg3⟩
    · exact ⟨AddSubmonoid.closure {3, 4, 5},
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), hne6⟩, hg4⟩
    · exact ⟨AddSubmonoid.closure {3, 5, 7}, ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hne4⟩,
        hg5⟩
    · exact ⟨AddSubmonoid.closure {4, 5, 6, 7},
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hne5⟩, hg6⟩

end ExampleSevenAndTen

section BoundaryWitnesses

/-- Boundary witness: for `⊤ : AddSubmonoid ℕ`, `idealExtensionsOf ⊤ = {⊤}` and
`1 > ⊤.numericalFrobenius + ⊤.numericalMultiplicity` (showing `S ≠ ⊤` is sharp in
`le_numericalFrobenius_add_multiplicity_of_mem_minimalGenerators`). -/
example :
    idealExtensionsOf (⊤ : AddSubmonoid ℕ) = {⊤} ∧
      ((1 : ℕ) : ℤ) > (⊤ : AddSubmonoid ℕ).numericalFrobenius +
        (⊤ : AddSubmonoid ℕ).numericalMultiplicity := by
  refine ⟨?_, by simp⟩
  ext Δ
  rw [mem_idealExtensionsOf_eq]
  constructor
  · intro hExt
    exact top_unique hExt.le
  · rintro rfl
    rw [theorem3_isIdealExtension_iff_forall isNumericalSemigroup_top isNumericalSemigroup_top]
    exact ⟨le_rfl, fun d _ hd ↦ absurd trivial hd⟩

/-- Negative witness: `⊥ : AddSubmonoid ℕ` is not a numerical semigroup and has no ideal
extensions (`idealExtensionsOf ⊥ = ∅`). -/
example :
    ¬ (⊥ : AddSubmonoid ℕ).IsNumericalSemigroup ∧
      idealExtensionsOf (⊥ : AddSubmonoid ℕ) = ∅ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨n, hn, _⟩ := h.exists_pos
    simp only [mem_bot] at hn
    omega
  · ext Δ
    simp only [mem_idealExtensionsOf_iff, isISemigroup_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨n, hn, _⟩ := h.1.exists_pos
    simp only [mem_bot] at hn
    omega

end BoundaryWitnesses

end Papers.arxiv_2202_00920
