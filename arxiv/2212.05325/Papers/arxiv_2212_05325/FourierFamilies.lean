module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Il'inskaya, "Description of the class
   of probability measures on the group ${\mathbb Z}_2^3$ that have a trivial equivalence
   class", arXiv:2212.05325, https://arxiv.org/abs/2212.05325. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05325.Defs
public import Papers.arxiv_2212_05325.SignPatterns

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_05325.WalshFourier

/-!
# The 128 Solution Families and Non-Negativity Criteria on $\mathbb{Z}_2^3$

This module defines the four solution families $\mathcal{A}$, $\mathcal{B}$, $\mathcal{C}$,
$\mathcal{D}$ corresponding to the $128$ normalized sign patterns on $\mathbb{Z}_2^3$, proves
the fundamental equivalence `abs_walshCharFun_eq_iff_in_families`, provides shared coset and
shift helper lemmas, and establishes the non-negativity criteria for all $128$ linear systems.

## Main declarations

* `InFamilyA`, `InFamilyB`, `InFamilyC`, `InFamilyD`: the four solution families (`eq7`).
* `abs_walshCharFun_eq_iff_in_families`: $|\widehat{\nu}(y)| = |\widehat{\mu}(y)|$ holds for
  all $y$ if and only if the weights of $\nu$ belong to one of the four families.
* `add_mem_K_iff_of_not_mem`, `sum_subgroupCarrier_shift_eq`, `cosetCompl_eq_image`,
  `subgroupCarrier_A2_nonempty`, `sum_subgroupCarrier_add_cosetCompl`, `shift_exists_eq_iff`:
  shared shift and coset identities for $\mathfrak{A}_2$ subgroups.
* `familyA_nonneg`, `familyB_nonneg_iff`, `familyC_nonneg_iff`, `familyC_no_solution_iff`,
  `familyC_all_no_solution_iff`, `familyD_nonneg_iff`, `familyD_no_solution_iff`,
  `familyD_all_no_solution_iff`: non-negativity and no-solution criteria.

## Source correspondence

* `main.tex`, Section 5 (`eq7`, lines 920–992).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory

section FourSolutionFamilies

/-- Family $\mathcal{A}$ (`eq7`): $b_x = a_{x + x_j}$ for some $x_j \in \mathbb{Z}_2^3$. -/
def InFamilyA (a b : Z2Cube → ℝ) : Prop :=
  ∃ x_j : Z2Cube, ∀ x : Z2Cube, b x = a (x + x_j)

theorem inFamilyA_iff (a b : Z2Cube → ℝ) :
    InFamilyA a b ↔ ∃ x_j : Z2Cube, ∀ x : Z2Cube, b x = a (x + x_j) :=
  Iff.rfl

/-- Family $\mathcal{B}$: $b_x = \frac{1}{4} - a_{x + x_j}$ for some $x_j \in \mathbb{Z}_2^3$. -/
def InFamilyB (a b : Z2Cube → ℝ) : Prop :=
  ∃ x_j : Z2Cube, ∀ x : Z2Cube, b x = 1 / 4 - a (x + x_j)

theorem inFamilyB_iff (a b : Z2Cube → ℝ) :
    InFamilyB a b ↔ ∃ x_j : Z2Cube, ∀ x : Z2Cube, b x = 1 / 4 - a (x + x_j) :=
  Iff.rfl

/-- Family $\mathcal{C}$: $b_x = c^{(K)}_{x + x_j}$ for some $K \in \mathfrak{A}_2$ and
$x_j \in \mathbb{Z}_2^3$. -/
def InFamilyC (a b : Z2Cube → ℝ) : Prop :=
  ∃ K ∈ A2, ∃ x_j : Z2Cube, ∀ x : Z2Cube, b x = coeffC K a (x + x_j)

theorem inFamilyC_iff (a b : Z2Cube → ℝ) :
    InFamilyC a b ↔ ∃ K ∈ A2, ∃ x_j : Z2Cube, ∀ x : Z2Cube, b x = coeffC K a (x + x_j) :=
  Iff.rfl

/-- Family $\mathcal{D}$: $b_x = d^{(K)}_{x + x_j}$ for some $K \in \mathfrak{A}_2$ and
$x_j \in \mathbb{Z}_2^3$. -/
def InFamilyD (a b : Z2Cube → ℝ) : Prop :=
  ∃ K ∈ A2, ∃ x_j : Z2Cube, ∀ x : Z2Cube, b x = coeffD K a (x + x_j)

theorem inFamilyD_iff (a b : Z2Cube → ℝ) :
    InFamilyD a b ↔ ∃ K ∈ A2, ∃ x_j : Z2Cube, ∀ x : Z2Cube, b x = coeffD K a (x + x_j) :=
  Iff.rfl

private lemma walshTransform_eq_of_signPattern (a b ε : Z2Cube → ℝ) :
    (∀ y : Z2Cube, (∑ x : Z2Cube, b x * z2Sign x y) = ε y * (∑ x : Z2Cube, a x * z2Sign x y)) ↔
      ∀ x : Z2Cube, b x =
        (∑ y : Z2Cube, ε y * (∑ z : Z2Cube, a z * z2Sign z y) * z2Sign x y) / 8 := by
  constructor
  · intro h x₀
    have hinv : ∑ y : Z2Cube, (∑ z : Z2Cube, b z * z2Sign z y) * z2Sign x₀ y =
        (2 : ℝ) ^ 3 * b x₀ := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      have hterm : ∀ z : Z2Cube,
          ∑ y : Z2Cube, b z * (z2Sign z y * z2Sign x₀ y) =
            if z = x₀ then (2 : ℝ) ^ 3 * b x₀ else 0 := by
        intro z
        rw [← Finset.mul_sum]
        simp_rw [← z2Sign_add_left, sum_z2Sign_eq]
        have hzx : z + x₀ = 0 ↔ z = x₀ := by
          constructor
          · intro h0; have := congrArg (fun w ↦ w + x₀) h0; simpa using this
          · rintro rfl; exact z2Pow_add_self _
        by_cases heq : z = x₀
        · subst heq; simp [mul_comm]
        · simp [heq, mt hzx.mp heq]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [eq_div_iff (by norm_num : (8 : ℝ) ≠ 0), mul_comm]
    have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
    rw [← h8, ← hinv]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [h y]
  · intro hb y
    simp_rw [hb, div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_eq_iff (by norm_num : (8 : ℝ) ≠ 0)]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ y' : Z2Cube,
        ∑ x : Z2Cube, ε y' * (∑ z : Z2Cube, a z * z2Sign z y') * z2Sign x y' * z2Sign x y =
          if y' = y then (ε y * ∑ z : Z2Cube, a z * z2Sign z y) * 8 else 0 := by
      intro y'
      have hfac : ∀ x : Z2Cube,
          ε y' * (∑ z : Z2Cube, a z * z2Sign z y') * z2Sign x y' * z2Sign x y =
            (ε y' * ∑ z : Z2Cube, a z * z2Sign z y') * z2Sign x (y' + y) := by
        intro x; rw [z2Sign_add_right]; ring
      simp_rw [hfac, ← Finset.mul_sum, z2Sign_comm _ (y' + y), sum_z2Sign_eq]
      have hyy : y' + y = 0 ↔ y' = y := by
        constructor
        · intro h0
          have := congrArg (fun w ↦ w + y) h0
          rw [z2Pow_add_cancel_right, zero_add] at this
          exact this
        · rintro rfl; exact z2Pow_add_self _
      by_cases heq : y' = y
      · subst heq; simp; norm_num
      · simp [heq, mt hyy.mp heq]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma walsh_signPatternA (a : Z2Cube → ℝ) (x_j y : Z2Cube) :
    ∑ x : Z2Cube, a (x + x_j) * z2Sign x y =
      signPatternA x_j y * ∑ x : Z2Cube, a x * z2Sign x y := by
  rw [signPatternA_def, Finset.mul_sum]
  have hcomp : ∑ w : Z2Cube, a (w + x_j) * z2Sign w y =
      ∑ x : Z2Cube, a x * z2Sign (x + x_j) y :=
    (Finset.sum_congr rfl fun w _ ↦
      congrArg (fun z ↦ a (w + x_j) * z2Sign z y) (z2Pow_add_cancel_right w x_j).symm).trans
      (Equiv.sum_comp (Equiv.addRight x_j) (fun x ↦ a x * z2Sign (x + x_j) y))
  rw [hcomp]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [z2Sign_add_left]; ring

private lemma walsh_signPatternB {a : Z2Cube → ℝ} (ha_sum : ∑ x : Z2Cube, a x = 1)
    (x_j y : Z2Cube) :
    ∑ x : Z2Cube, (1 / 4 - a (x + x_j)) * z2Sign x y =
      signPatternB x_j y * ∑ x : Z2Cube, a x * z2Sign x y := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, walsh_signPatternA, signPatternA_def]
  have hconst : ∑ x : Z2Cube, (1 / 4 : ℝ) * z2Sign x y = if y = 0 then 2 else 0 := by
    rw [← Finset.mul_sum]
    simp_rw [z2Sign_comm _ y]
    rw [sum_z2Sign_eq]; split_ifs <;> norm_num
  rw [hconst, signPatternB_def]
  by_cases hy : y = 0
  · subst hy; simp [ha_sum]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    ring

private lemma walsh_coeffC {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (a : Z2Cube → ℝ) (y : Z2Cube) :
    ∑ x : Z2Cube, coeffC K a x * z2Sign x y =
      (if y = 0 ∨ y = annihilatorElem K then 1 else -1) * ∑ x : Z2Cube, a x * z2Sign x y := by
  simp_rw [coeffC_def, sub_mul, div_mul_eq_mul_div, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hdouble : ∑ x : Z2Cube, (∑ w ∈ subgroupCarrier K, a (x + w)) * z2Sign x y =
      (∑ w ∈ subgroupCarrier K, z2Sign w y) * (∑ x : Z2Cube, a x * z2Sign x y) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcomp : ∑ x : Z2Cube, a (x + w) * z2Sign x y =
        ∑ u : Z2Cube, a u * z2Sign (u + w) y :=
      (Finset.sum_congr rfl fun x _ ↦
        congrArg (fun z ↦ a (x + w) * z2Sign z y) (z2Pow_add_cancel_right x w).symm).trans
        (Equiv.sum_comp (Equiv.addRight w) (fun u ↦ a u * z2Sign (u + w) y))
    rw [hcomp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [z2Sign_add_left]; ring
  rw [hdouble, sum_subgroupCarrier_z2Sign hK y]
  split_ifs <;> ring

private lemma walsh_signPatternC {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (a : Z2Cube → ℝ)
    (x_j y : Z2Cube) :
    ∑ x : Z2Cube, coeffC K a (x + x_j) * z2Sign x y =
      signPatternC K x_j y * ∑ x : Z2Cube, a x * z2Sign x y := by
  have hshift : ∑ x : Z2Cube, coeffC K a (x + x_j) * z2Sign x y =
      z2Sign x_j y * ∑ x : Z2Cube, coeffC K a x * z2Sign x y := by
    rw [Finset.mul_sum]
    have hcomp : ∑ x : Z2Cube, coeffC K a (x + x_j) * z2Sign x y =
        ∑ u : Z2Cube, coeffC K a u * z2Sign (u + x_j) y :=
      (Finset.sum_congr rfl fun w _ ↦
        congrArg (fun z ↦ coeffC K a (w + x_j) * z2Sign z y)
          (z2Pow_add_cancel_right w x_j).symm).trans
        (Equiv.sum_comp (Equiv.addRight x_j) (fun u ↦ coeffC K a u * z2Sign (u + x_j) y))
    rw [hcomp]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [z2Sign_add_left]; ring
  rw [hshift, walsh_coeffC hK a y, signPatternC_def, mul_assoc]

private lemma walsh_signPatternD {K : AddSubgroup Z2Cube} (hK : K ∈ A2) {a : Z2Cube → ℝ}
    (ha_sum : ∑ x : Z2Cube, a x = 1) (x_j y : Z2Cube) :
    ∑ x : Z2Cube, coeffD K a (x + x_j) * z2Sign x y =
      signPatternD K x_j y * ∑ x : Z2Cube, a x * z2Sign x y := by
  simp_rw [coeffD_def, sub_mul, Finset.sum_sub_distrib, walsh_signPatternC hK]
  have hconst : ∑ x : Z2Cube, (1 / 4 : ℝ) * z2Sign x y = if y = 0 then 2 else 0 := by
    rw [← Finset.mul_sum]
    simp_rw [z2Sign_comm _ y]
    rw [sum_z2Sign_eq]; split_ifs <;> norm_num
  rw [hconst, signPatternC_def, signPatternD_def]
  by_cases hy : y = 0
  · subst hy; simp [ha_sum]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    by_cases hyK : y = annihilatorElem K
    · simp [hyK]
    · rw [ite_eq_right_iff.mpr fun h ↦ by simp [hy, hyK] at h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hyK]
      ring

/-- Main theorem of Section 5: two probability measures $\mu, \nu \in M^1(\mathbb{Z}_2^3)$
satisfy $|\widehat{\nu}(y)| = |\widehat{\mu}(y)|$ for all $y \in \mathbb{Z}_2^3$ if and only if
the point masses $(b_0, \ldots, b_7)$ of $\nu$ belong to one of the $128$ solution families
$\mathcal{A}$, $\mathcal{B}$, $\mathcal{C}_K$, or $\mathcal{D}_K$. -/
theorem abs_walshCharFun_eq_iff_in_families (μ ν : Measure Z2Cube)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ y : Z2Cube, |walshCharFun ν y| = |walshCharFun μ y|) ↔
      InFamilyA (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) ∨
      InFamilyB (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) ∨
      InFamilyC (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) ∨
      InFamilyD (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) := by
  let a : Z2Cube → ℝ := fun x ↦ μ.real {x}
  let b : Z2Cube → ℝ := fun x ↦ ν.real {x}
  have ha_sum : ∑ x : Z2Cube, a x = 1 := by
    have h := probReal_univ (μ := μ)
    rwa [← Finset.coe_univ, ← sum_measureReal_singleton] at h
  have hb_sum : ∑ x : Z2Cube, b x = 1 := by
    have h := probReal_univ (μ := ν)
    rwa [← Finset.coe_univ, ← sum_measureReal_singleton] at h
  constructor
  · intro habs
    let ε : Z2Cube → ℝ := fun y ↦
      if y = 0 then 1 else if walshCharFun ν y = walshCharFun μ y then 1 else -1
    have hε_norm : IsNormalizedSignPattern ε := (isNormalizedSignPattern_iff ε).mpr
      ⟨by simp [ε], fun y ↦ by dsimp [ε]; split_ifs <;> simp⟩
    have hε_eq : ∀ y : Z2Cube,
        (∑ x : Z2Cube, b x * z2Sign x y) = ε y * (∑ x : Z2Cube, a x * z2Sign x y) := by
      intro y
      dsimp only [a, b]
      rw [← walshCharFun_def, ← walshCharFun_def]
      dsimp [ε]
      by_cases hy : y = 0
      · subst hy
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, walshCharFun_def, walshCharFun_def]
        simp_rw [z2Sign_zero_right, mul_one]
        exact hb_sum.trans ha_sum.symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
        rcases abs_eq_abs.mp (habs y) with hpos | hneg
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, one_mul, hpos]
        · split_ifs with hpos
          · rw [one_mul, hpos]
          · rw [neg_one_mul, hneg]
    have hb_formula := (walshTransform_eq_of_signPattern a b ε).mp hε_eq
    rcases signPattern_classification ε hε_norm with
      ⟨x_j, hεA⟩ | ⟨x_j, hεB⟩ | ⟨K, hK, x_j, hεC⟩ | ⟨K, hK, x_j, hεD⟩
    · left; refine ⟨x_j, fun x ↦ ?_⟩
      have hA := (walshTransform_eq_of_signPattern a (fun z ↦ a (z + x_j))
        (signPatternA x_j)).mp (fun y ↦ walsh_signPatternA a x_j y) x
      change b x = a (x + x_j)
      rw [hb_formula x, hεA, hA]
    · right; left; refine ⟨x_j, fun x ↦ ?_⟩
      have hB := (walshTransform_eq_of_signPattern a (fun z ↦ 1 / 4 - a (z + x_j))
        (signPatternB x_j)).mp (fun y ↦ walsh_signPatternB ha_sum x_j y) x
      change b x = 1 / 4 - a (x + x_j)
      rw [hb_formula x, hεB, hB]
    · right; right; left; refine ⟨K, hK, x_j, fun x ↦ ?_⟩
      have hC := (walshTransform_eq_of_signPattern a (fun z ↦ coeffC K a (z + x_j))
        (signPatternC K x_j)).mp (fun y ↦ walsh_signPatternC hK a x_j y) x
      change b x = coeffC K a (x + x_j)
      rw [hb_formula x, hεC, hC]
    · right; right; right; refine ⟨K, hK, x_j, fun x ↦ ?_⟩
      have hD := (walshTransform_eq_of_signPattern a (fun z ↦ coeffD K a (z + x_j))
        (signPatternD K x_j)).mp (fun y ↦ walsh_signPatternD hK ha_sum x_j y) x
      change b x = coeffD K a (x + x_j)
      rw [hb_formula x, hεD, hD]
  · intro hfam y
    rcases hfam with ⟨x_j, hb_eq⟩ | ⟨x_j, hb_eq⟩ | ⟨K, hK, x_j, hb_eq⟩ | ⟨K, hK, x_j, hb_eq⟩
    · have h1 : walshCharFun ν y = signPatternA x_j y * walshCharFun μ y := by
        simp only [walshCharFun_def, hb_eq]; exact walsh_signPatternA a x_j y
      rw [h1, abs_mul]
      rcases ((isNormalizedSignPattern_iff _).mp (signPatternA_normalized x_j)).2 y with h | h <;>
        simp [h]
    · have h1 : walshCharFun ν y = signPatternB x_j y * walshCharFun μ y := by
        simp only [walshCharFun_def, hb_eq]; exact walsh_signPatternB ha_sum x_j y
      rw [h1, abs_mul]
      rcases ((isNormalizedSignPattern_iff _).mp (signPatternB_normalized x_j)).2 y with h | h <;>
        simp [h]
    · have h1 : walshCharFun ν y = signPatternC K x_j y * walshCharFun μ y := by
        simp only [walshCharFun_def, hb_eq]; exact walsh_signPatternC hK a x_j y
      rw [h1, abs_mul]
      rcases ((isNormalizedSignPattern_iff _).mp (signPatternC_normalized K x_j)).2 y with h | h <;>
        simp [h]
    · have h1 : walshCharFun ν y = signPatternD K x_j y * walshCharFun μ y := by
        simp only [walshCharFun_def, hb_eq]; exact walsh_signPatternD hK ha_sum x_j y
      rw [h1, abs_mul]
      rcases ((isNormalizedSignPattern_iff _).mp (signPatternD_normalized K x_j)).2 y with h | h <;>
        simp [h]

end FourSolutionFamilies

section ShiftAndCosetHelpers

private lemma shift_forall_iff (P : Z2Cube → Prop) (x_j : Z2Cube) :
    (∀ x : Z2Cube, P (x + x_j)) ↔ ∀ x : Z2Cube, P x :=
  ⟨fun h x ↦ by simpa using h (x + x_j), fun h x ↦ h (x + x_j)⟩

/-- Shift reindexing for existential equality `∃ g, ∀ x, f (x + x_j) = a (x + g)`. -/
theorem shift_exists_eq_iff (f a : Z2Cube → ℝ) (x_j : Z2Cube) :
    (∃ g : Z2Cube, ∀ x : Z2Cube, f (x + x_j) = a (x + g)) ↔
      ∃ h : Z2Cube, ∀ x : Z2Cube, f x = a (x + h) := by
  constructor
  · rintro ⟨g, hg⟩; refine ⟨g + x_j, fun x ↦ ?_⟩
    have hx := hg (x + x_j); simp only [z2Pow_add_cancel_right] at hx
    have harg : x + x_j + g = x + (g + x_j) := by abel
    rwa [harg] at hx
  · rintro ⟨h, hh⟩; refine ⟨h + x_j, fun x ↦ ?_⟩
    have hx := hh (x + x_j)
    have harg : x + x_j + h = x + (h + x_j) := by abel
    rwa [harg] at hx

/-- Adding an element outside $K \in \mathfrak{A}_2$ swaps membership in $K$. -/
theorem add_mem_K_iff_of_not_mem {K : AddSubgroup Z2Cube} (hK : K ∈ A2)
    {g₀ : Z2Cube} (hg₀ : g₀ ∉ K) (x : Z2Cube) :
    g₀ + x ∈ K ↔ x ∉ K := by
  simp only [mem_iff_z2Sign_annihilatorElem hK] at hg₀ ⊢
  rw [z2Sign_add_left]
  rcases z2Sign_eq_one_or_neg_one g₀ (annihilatorElem K) with h1 | h2
  · exact absurd h1 hg₀
  · rcases z2Sign_eq_one_or_neg_one x (annihilatorElem K) with h3 | h3 <;>
      simp [h2, h3] <;> norm_num

/-- Shifted sum over a subgroup $K \in \mathfrak{A}_2$ equals the sum over $K$ or over
$\overline{K}$. -/
theorem sum_subgroupCarrier_shift_eq {K : AddSubgroup Z2Cube}
    (hK : K ∈ A2) (a : Z2Cube → ℝ) (x : Z2Cube) :
    ∑ w ∈ subgroupCarrier K, a (x + w) =
      if x ∈ subgroupCarrier K then ∑ w ∈ subgroupCarrier K, a w
      else ∑ w ∈ cosetCompl K, a w := by
  classical
  split_ifs with hx
  · have hxK : x ∈ K := (mem_subgroupCarrier_iff K x).mp hx
    refine Finset.sum_bij (fun w _ ↦ x + w)
      (fun w hw ↦ (mem_subgroupCarrier_iff K (x + w)).mpr
        (K.add_mem hxK ((mem_subgroupCarrier_iff K w).mp hw)))
      (fun _ _ _ _ h ↦ add_left_cancel h)
      (fun w hw ↦ ⟨x + w, (mem_subgroupCarrier_iff K (x + w)).mpr
        (K.add_mem hxK ((mem_subgroupCarrier_iff K w).mp hw)), by simp⟩)
      (fun _ _ ↦ rfl)
  · have hxK : x ∉ K := fun h ↦ hx ((mem_subgroupCarrier_iff K x).mpr h)
    refine Finset.sum_bij (fun w _ ↦ x + w)
      (fun w hw ↦ (mem_cosetCompl_iff K (x + w)).mpr
        ((add_mem_K_iff_of_not_mem hK hxK w).not.mpr
          (not_not.mpr ((mem_subgroupCarrier_iff K w).mp hw))))
      (fun _ _ _ _ h ↦ add_left_cancel h)
      (fun z hz ↦ ⟨x + z, (mem_subgroupCarrier_iff K (x + z)).mpr
        ((add_mem_K_iff_of_not_mem hK hxK z).mpr ((mem_cosetCompl_iff K z).mp hz)), by simp⟩)
      (fun _ _ ↦ rfl)

/-- The coset complement $\overline{K}$ is the translate of $K$ by any element outside $K$. -/
theorem cosetCompl_eq_image {K : AddSubgroup Z2Cube} (hK : K ∈ A2)
    {g₀ : Z2Cube} (hg₀_not : g₀ ∉ K) :
    cosetCompl K = (subgroupCarrier K).image (fun w ↦ g₀ + w) := by
  classical
  ext z
  simp only [mem_cosetCompl_iff, Finset.mem_image, mem_subgroupCarrier_iff]
  exact ⟨fun hzK ↦ ⟨g₀ + z, (add_mem_K_iff_of_not_mem hK hg₀_not z).mpr hzK, by simp⟩,
    fun ⟨w, hwK, heq⟩ hmem ↦ by
      subst heq
      exact (add_mem_K_iff_of_not_mem hK hg₀_not w).not.mpr (not_not.mpr hwK) hmem⟩

private lemma card_cosetCompl_of_mem_A2 {K : AddSubgroup Z2Cube} (hK : K ∈ A2) :
    (cosetCompl K).card = 4 := by
  have hcK : (subgroupCarrier K).card = 4 := (mem_A2_iff_card K).mp hK
  have hpart := card_subgroupCarrier_add_cosetCompl K
  have hu : Fintype.card Z2Cube = 8 := by decide
  omega

/-- Both $K$ and $\overline{K}$ are nonempty for $K \in \mathfrak{A}_2$. -/
theorem subgroupCarrier_A2_nonempty {K : AddSubgroup Z2Cube} (hK : K ∈ A2) :
    (subgroupCarrier K).Nonempty ∧ (cosetCompl K).Nonempty :=
  ⟨Finset.card_pos.mp (by rw [(mem_A2_iff_card K).mp hK]; omega),
   Finset.card_pos.mp (by rw [card_cosetCompl_of_mem_A2 hK]; omega)⟩

/-- Total mass split $\mu(K) + \mu(\overline{K}) = 1$ for a probability measure $\mu$. -/
theorem sum_subgroupCarrier_add_cosetCompl (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    (K : AddSubgroup Z2Cube) :
    μ.real (subgroupCarrier K : Set Z2Cube) + μ.real (cosetCompl K : Set Z2Cube) = 1 := by
  rw [← sum_measureReal_singleton, ← sum_measureReal_singleton,
    sum_subgroupCarrier_add_cosetCompl_fun K (fun x ↦ μ.real {x}),
    sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

end ShiftAndCosetHelpers

section NonnegativityCriteria

/-- Every solution in family $\mathcal{A}$ is non-negative whenever $a \ge 0$. -/
theorem familyA_nonneg {a b : Z2Cube → ℝ} (ha : ∀ x : Z2Cube, 0 ≤ a x)
    (hb : InFamilyA a b) : ∀ x : Z2Cube, 0 ≤ b x := by
  rcases hb with ⟨x_j, h⟩
  exact fun x ↦ by rw [h x]; exact ha (x + x_j)

/-- Necessary and sufficient condition $a_{\max} \le 1/4$ for a system in family $\mathcal{B}$
to have a non-negative solution. -/
theorem familyB_nonneg_iff (μ : Measure Z2Cube) (x_j : Z2Cube) :
    (∀ x : Z2Cube, 0 ≤ 1 / 4 - μ.real {x + x_j}) ↔ maxMass μ ≤ 1 / 4 := by
  rw [maxMass_def, Finset.sup'_le_iff]
  simp_rw [mass_def]
  refine ⟨fun h i _ ↦ ?_, fun h x ↦ ?_⟩
  · have hx := sub_nonneg.mp (h (cubeElem i + x_j))
    rwa [z2Pow_add_cancel_right] at hx
  · have hi := h (cubeIndex (x + x_j)) (Finset.mem_univ _)
    rw [cubeElem_cubeIndex] at hi
    exact sub_nonneg.mpr hi

/-- Necessary and sufficient condition for a system in family $\mathcal{C}_K$ to have a
non-negative solution: neither $K$ nor $\overline{K}$ belongs to $U(\mu)$ (`main.tex`
lines 973–979). -/
theorem familyC_nonneg_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (x_j : Z2Cube) :
    (∀ x : Z2Cube, 0 ≤ coeffC K (fun z ↦ μ.real {z}) (x + x_j)) ↔
      ¬ InU μ (subgroupCarrier K) ∧ ¬ InU μ (cosetCompl K) := by
  obtain ⟨hneK, hneC⟩ := subgroupCarrier_A2_nonempty hK
  rw [shift_forall_iff (fun x ↦ 0 ≤ coeffC K (fun z ↦ μ.real {z}) x) x_j]
  simp only [coeffC_def, sum_subgroupCarrier_shift_eq hK (fun z ↦ μ.real {z}),
    sum_measureReal_singleton, inU_iff, setMaxMass_of_nonempty μ hneK,
    setMaxMass_of_nonempty μ hneC, not_lt]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hle : (subgroupCarrier K).sup' hneK (fun x ↦ μ.real {x}) ≤
          μ.real (subgroupCarrier K : Set Z2Cube) / 2 := Finset.sup'_le hneK _ fun x hx ↦ by
        have h0 := h x
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot] at h0
        linarith
      linarith
    · have hle : (cosetCompl K).sup' hneC (fun x ↦ μ.real {x}) ≤
          μ.real (cosetCompl K : Set Z2Cube) / 2 := Finset.sup'_le hneC _ fun x hx ↦ by
        have h0 := h x
        rw [ite_eq_right_iff.mpr fun hmem ↦
          absurd ((mem_subgroupCarrier_iff K x).mp hmem) ((mem_cosetCompl_iff K x).mp hx)] at h0
        linarith
      linarith
  · rintro ⟨h1, h2⟩ x
    split_ifs with hx
    · have hle : μ.real {x} ≤ (subgroupCarrier K).sup' hneK (fun z ↦ μ.real {z}) :=
        Finset.le_sup' (fun z ↦ μ.real {z}) hx
      linarith
    · have hxC : x ∈ cosetCompl K :=
        (mem_cosetCompl_iff K x).mpr (fun hmem ↦ hx ((mem_subgroupCarrier_iff K x).mpr hmem))
      have hle : μ.real {x} ≤ (cosetCompl K).sup' hneC (fun z ↦ μ.real {z}) :=
        Finset.le_sup' (fun z ↦ μ.real {z}) hxC
      linarith

/-- A system in family $\mathcal{C}_K$ has no non-negative solution if and only if
$\mu \in U(K) \vee \mu \in U(\overline{K})$. -/
theorem familyC_no_solution_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (x_j : Z2Cube) :
    (∃ x : Z2Cube, coeffC K (fun z ↦ μ.real {z}) (x + x_j) < 0) ↔
      InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K) := by
  have h := not_congr (familyC_nonneg_iff μ hK x_j)
  simp only [not_forall, not_le, not_and_or, not_not] at h
  exact h

/-- All $56$ systems in family $\mathcal{C}$ have no non-negative solution if and only if
Condition II.1(a) holds (`main.tex` line 989). -/
theorem familyC_all_no_solution_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ] :
    (∀ K ∈ A2, ∀ x_j : Z2Cube, ∃ x : Z2Cube, coeffC K (fun z ↦ μ.real {z}) (x + x_j) < 0) ↔
      ∀ K ∈ A2, InU μ (subgroupCarrier K) ∨ InU μ (cosetCompl K) :=
  ⟨fun h K hK ↦ (familyC_no_solution_iff μ hK 0).mp (h K hK 0),
   fun h K hK x_j ↦ (familyC_no_solution_iff μ hK x_j).mpr (h K hK)⟩

/-- Necessary and sufficient condition for a system in family $\mathcal{D}_K$ to have a
non-negative solution: neither $K$ nor $\overline{K}$ belongs to $V(\mu)$. -/
theorem familyD_nonneg_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (x_j : Z2Cube) :
    (∀ x : Z2Cube, 0 ≤ coeffD K (fun z ↦ μ.real {z}) (x + x_j)) ↔
      ¬ InV μ (subgroupCarrier K) ∧ ¬ InV μ (cosetCompl K) := by
  obtain ⟨hneK, hneC⟩ := subgroupCarrier_A2_nonempty hK
  rw [shift_forall_iff (fun x ↦ 0 ≤ coeffD K (fun z ↦ μ.real {z}) x) x_j]
  simp only [coeffD_def, coeffC_def, sum_subgroupCarrier_shift_eq hK (fun z ↦ μ.real {z}),
    sum_measureReal_singleton, inV_iff, setMinMass_of_nonempty μ hneK,
    setMinMass_of_nonempty μ hneC, not_lt]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hle : (μ.real (subgroupCarrier K : Set Z2Cube) - 1 / 2) / 2 ≤
          (subgroupCarrier K).inf' hneK (fun x ↦ μ.real {x}) :=
        Finset.le_inf' hneK _ fun x hx ↦ by
          have h0 := h x
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot] at h0
          linarith
      linarith
    · have hle : (μ.real (cosetCompl K : Set Z2Cube) - 1 / 2) / 2 ≤
          (cosetCompl K).inf' hneC (fun x ↦ μ.real {x}) :=
        Finset.le_inf' hneC _ fun x hx ↦ by
          have h0 := h x
          rw [ite_eq_right_iff.mpr fun hmem ↦
            absurd ((mem_subgroupCarrier_iff K x).mp hmem) ((mem_cosetCompl_iff K x).mp hx)] at h0
          linarith
      linarith
  · rintro ⟨h1, h2⟩ x
    split_ifs with hx
    · have hle : (subgroupCarrier K).inf' hneK (fun z ↦ μ.real {z}) ≤ μ.real {x} :=
        Finset.inf'_le (fun z ↦ μ.real {z}) hx
      linarith
    · have hxC : x ∈ cosetCompl K :=
        (mem_cosetCompl_iff K x).mpr (fun hmem ↦ hx ((mem_subgroupCarrier_iff K x).mpr hmem))
      have hle : (cosetCompl K).inf' hneC (fun z ↦ μ.real {z}) ≤ μ.real {x} :=
        Finset.inf'_le (fun z ↦ μ.real {z}) hxC
      linarith

/-- A system in family $\mathcal{D}_K$ has no non-negative solution if and only if
$\mu \in V(K) \vee \mu \in V(\overline{K})$. -/
theorem familyD_no_solution_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (x_j : Z2Cube) :
    (∃ x : Z2Cube, coeffD K (fun z ↦ μ.real {z}) (x + x_j) < 0) ↔
      InV μ (subgroupCarrier K) ∨ InV μ (cosetCompl K) := by
  have h := not_congr (familyD_nonneg_iff μ hK x_j)
  simp only [not_forall, not_le, not_and_or, not_not] at h
  exact h

/-- All $56$ systems in family $\mathcal{D}$ have no non-negative solution if and only if
Condition II.1(b) holds (`main.tex` line 989). -/
theorem familyD_all_no_solution_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ] :
    (∀ K ∈ A2, ∀ x_j : Z2Cube, ∃ x : Z2Cube, coeffD K (fun z ↦ μ.real {z}) (x + x_j) < 0) ↔
      ∀ K ∈ A2, InV μ (subgroupCarrier K) ∨ InV μ (cosetCompl K) :=
  ⟨fun h K hK ↦ (familyD_no_solution_iff μ hK 0).mp (h K hK 0),
   fun h K hK x_j ↦ (familyD_no_solution_iff μ hK x_j).mpr (h K hK)⟩

end NonnegativityCriteria

end Papers.arxiv_2212_05325
