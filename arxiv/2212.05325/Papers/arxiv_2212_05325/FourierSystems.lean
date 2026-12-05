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
import Papers.arxiv_2212_05325.FourierFamilies
import Papers.arxiv_2212_05325.Subgroups
import Papers.arxiv_2212_05325.WalshFourier

/-!
# Shift-Triviality Criteria and Equivalence-Class System Reduction on $\mathbb{Z}_2^3$

This module establishes the shift-triviality criteria for the solution families $\mathcal{B}$,
$\mathcal{C}_K$, and $\mathcal{D}_K$, proves the impossibility remark excluding simultaneous
triviality of all $\mathcal{C}_K$ systems and non-existence of solutions in all $\mathcal{D}_K$
systems, constructs probability measures from prescribed weights, and characterizes membership in
$TEC(\mathbb{Z}_2^3)$ via the $128$ linear systems.

## Main declarations

* `familyB_trivial_iff`, `familyC_trivial_iff`, `familyD_trivial_iff`: necessary and sufficient
  conditions for systems in $\mathcal{B}$, $\mathcal{C}_K$, and $\mathcal{D}_K$ to have
  shift-trivial solutions.
* `not_all_familyC_trivial_and_all_familyD_no_solution`: impossibility of simultaneous
  shift-triviality for all $\mathcal{C}_K$ and non-solvability for all $\mathcal{D}_K$.
* `exists_cube_measure_of_weights`: construction of a probability measure on $\mathbb{Z}_2^3$
  from non-negative weights summing to $1$.
* `hasTrivialEquivalenceClass_iff_systems`: characterization of `HasTrivialEquivalenceClass μ`
  in terms of non-solvability or shift-triviality across families $\mathcal{B}$, $\mathcal{C}$,
  and $\mathcal{D}$.

## Source correspondence

* `main.tex`, Section 5 (lines 975–1002).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05325

open MeasureTheory
open scoped ENNReal

section ShiftTrivialityAndBridge

private lemma subgroupCarrier_A1_eq {X₁ : AddSubgroup Z2Cube} (hX₁ : X₁ ∈ A1) :
    ∃ g : Z2Cube, g ≠ 0 ∧ subgroupCarrier X₁ = {0, g} := by
  classical
  have h0 : (0 : Z2Cube) ∈ subgroupCarrier X₁ := (mem_subgroupCarrier_iff X₁ 0).mpr X₁.zero_mem
  rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h0, (mem_A1_iff_card X₁).mp hX₁])
    with ⟨g, hg⟩
  have hg_mem : g ∈ (subgroupCarrier X₁).erase 0 := by rw [hg]; exact Finset.mem_singleton_self g
  refine ⟨g, (Finset.mem_erase.mp hg_mem).1, ?_⟩
  rw [← Finset.insert_erase h0, hg, Finset.insert_eq]

private lemma subgroupCarrier_A1_disjoint {X₁ K : AddSubgroup Z2Cube}
    (hX₁ : X₁ ∈ A1) (hdisj : Disjoint X₁ K) :
    ∃ g : Z2Cube, g ∈ X₁ ∧ g ≠ 0 ∧ g ∉ K ∧ subgroupCarrier X₁ = {0, g} := by
  rcases subgroupCarrier_A1_eq hX₁ with ⟨g, hg0, hcar⟩
  have hg_mem : g ∈ X₁ := (mem_subgroupCarrier_iff X₁ g).mp (by rw [hcar]; simp)
  exact ⟨g, hg_mem, hg0, fun hm ↦ hg0 (AddSubgroup.disjoint_def.mp hdisj hg_mem hm), hcar⟩

private lemma pairSubgroup_exists (h : Z2Cube) (hh0 : h ≠ 0) :
    ∃ X₁ : AddSubgroup Z2Cube, X₁ ∈ A1 ∧ subgroupCarrier X₁ = {0, h} ∧ h ∈ X₁ := by
  classical
  let X₁ : AddSubgroup Z2Cube :=
    { carrier := {0, h}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
      neg_mem' := fun ha ↦ by rw [z2Pow_neg_eq_self]; exact ha }
  have hcar : subgroupCarrier X₁ = {0, h} := by ext z; simp [mem_subgroupCarrier_iff, X₁]
  refine ⟨X₁, (mem_A1_iff_card X₁).mpr ?_, hcar, by simp [X₁]⟩
  rw [hcar, Finset.card_pair (Ne.symm hh0)]

private lemma pairSubgroup_disjoint (h : Z2Cube) {K : AddSubgroup Z2Cube} (hhK : h ∉ K) :
    ∃ X₁ : AddSubgroup Z2Cube,
      X₁ ∈ A1 ∧ Disjoint X₁ K ∧ h ∈ X₁ ∧ subgroupCarrier X₁ = {0, h} := by
  obtain ⟨X₁, hX₁, hcar, hh_mem⟩ := pairSubgroup_exists h (fun h0 ↦ hhK (h0 ▸ K.zero_mem))
  refine ⟨X₁, hX₁, ?_, hh_mem, hcar⟩
  rw [AddSubgroup.disjoint_def]; intro z hz1 hz2
  rcases (by simpa [mem_subgroupCarrier_iff] using
      (Finset.ext_iff.mp hcar z).mp ((mem_subgroupCarrier_iff X₁ z).mpr hz1) : z = 0 ∨ z = h)
      with rfl | rfl <;> [rfl; exact absurd hz2 hhK]

private lemma image_pair_measureReal (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    (y u v : Z2Cube) (huv : u ≠ v) :
    μ.real (({u, v} : Finset Z2Cube).image (fun x ↦ y + x) : Set Z2Cube) =
      μ.real {y + u} + μ.real {y + v} := by
  rw [← sum_measureReal_singleton,
    Finset.sum_image (fun _ _ _ _ he ↦ add_left_cancel he), Finset.sum_pair huv]

private lemma pair_measureReal (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {a b : Z2Cube} (hab : a ≠ b) :
    μ.real ({a, b} : Set Z2Cube) = μ.real {a} + μ.real {b} := by
  have hcoe : (({a, b} : Finset Z2Cube) : Set Z2Cube) = {a, b} := by simp
  rw [← hcoe, ← sum_measureReal_singleton, Finset.sum_pair hab]

private lemma set_eq_pair_of_subgroupCarrier {X₁ : AddSubgroup Z2Cube} {g : Z2Cube}
    (hcar : subgroupCarrier X₁ = {0, g}) :
    (X₁ : Set Z2Cube) = ({0, g} : Finset Z2Cube) := by
  ext z; simpa [mem_subgroupCarrier_iff] using Finset.ext_iff.mp hcar z

private lemma condI1_A1_A2_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {X₁ K : AddSubgroup Z2Cube} {g₀ : Z2Cube} (hg₀_ne : g₀ ≠ 0)
    (hcar1 : subgroupCarrier X₁ = {0, g₀}) :
    CondI1 μ X₁ K ↔ ∀ s ∈ K, μ.real {s} + μ.real {g₀ + s} = 1 / 4 := by
  have hX₁_set := set_eq_pair_of_subgroupCarrier hcar1
  rw [condI1_iff]
  refine ⟨fun hI1 s hs ↦ ?_, fun hall s hs ↦ ?_⟩
  · have h1 := hI1 s hs
    rwa [hX₁_set, ← Finset.coe_image, image_pair_measureReal μ s 0 g₀ (Ne.symm hg₀_ne),
      add_zero, add_comm s g₀] at h1
  · rw [hX₁_set, ← Finset.coe_image, image_pair_measureReal μ s 0 g₀ (Ne.symm hg₀_ne),
      add_zero, add_comm s g₀]
    exact hall s hs

/-- Necessary and sufficient condition for a system in family $\mathcal{B}$ to have a
shift-trivial solution: Condition I.1 holds for some decomposition
$\mathbb{Z}_2^3 = X_1 \oplus X_2$ (`main.tex` line 987). -/
theorem familyB_trivial_iff (μ : Measure Z2Cube) [IsProbabilityMeasure μ] (x_j : Z2Cube) :
    (∃ g : Z2Cube, ∀ x : Z2Cube, 1 / 4 - μ.real {x + x_j} = μ.real {x + g}) ↔
      ∃ X₁ ∈ A1, ∃ X₂ ∈ A2, Disjoint X₁ X₂ ∧ CondI1 μ X₁ X₂ := by
  classical
  rw [shift_exists_eq_iff (fun x ↦ 1 / 4 - μ.real {x}) (fun x ↦ μ.real {x}) x_j]
  constructor
  · rintro ⟨h, hh⟩
    have hh_sum : ∀ x : Z2Cube, μ.real {x} + μ.real {x + h} = 1 / 4 := fun x ↦ by
      have := hh x; linarith
    by_cases hh0 : h = 0
    · subst hh0
      have hunif : ∀ x : Z2Cube, μ.real {x} = 1 / 8 := fun x ↦ by
        have := hh_sum x; simp at this; linarith
      have hx1_ne : x₁ ≠ 0 := by rw [x₁_def]; decide
      have hcarH : subgroupCarrier H₁ = {0, x₁} := by
        rw [subgroupCarrier_H₁, show x₀ = 0 by rw [x₀_def]; decide]
      refine ⟨H₁, H₁_mem_A1, K₁, K₁_mem_A2, disjoint_H1_K1,
        (condI1_A1_A2_iff μ hx1_ne hcarH).mpr fun s _ ↦ ?_⟩
      rw [hunif s, hunif (x₁ + s)]; norm_num
    · have hne_z : ∃ y : Z2Cube, y ≠ 0 ∧ z2Sign h y = -1 := by
        by_contra hall; push Not at hall
        have hall1 : ∀ y : Z2Cube, z2Sign h y = 1 := fun y ↦ by
          by_cases hy0 : y = 0
          · subst hy0; exact z2Sign_zero_right h
          · exact (z2Sign_eq_one_or_neg_one h y).resolve_right (hall y hy0)
        have hsum : ∑ y : Z2Cube, z2Sign h y = 8 := by
          rw [Finset.sum_congr rfl fun y _ ↦ hall1 y, Finset.sum_const, Finset.card_univ,
            Fintype.card_congr cubeElemEquiv.symm, Fintype.card_fin]; norm_num
        rw [sum_z2Sign_eq, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hh0] at hsum; norm_num at hsum
      rcases hne_z with ⟨y, hy0, hhy⟩
      rcases exists_mem_A2_annihilatorElem_eq hy0 with ⟨X₂, hX₂, hX₂_ann⟩
      obtain ⟨X₁, hX₁, hcar1, _⟩ := pairSubgroup_exists h hh0
      have hdisj : Disjoint X₁ X₂ := by
        rw [AddSubgroup.disjoint_def]; intro z hz1 hz2
        have hz_pair : z = 0 ∨ z = h := by
          simpa [mem_subgroupCarrier_iff] using
            (Finset.ext_iff.mp hcar1 z).mp ((mem_subgroupCarrier_iff X₁ z).mpr hz1)
        rcases hz_pair with rfl | rfl
        · rfl
        · rw [mem_iff_z2Sign_annihilatorElem hX₂, hX₂_ann, hhy] at hz2; norm_num at hz2
      refine ⟨X₁, hX₁, X₂, hX₂, hdisj, (condI1_A1_A2_iff μ hh0 hcar1).mpr fun z _ ↦ ?_⟩
      rw [add_comm h z]; exact hh_sum z
  · rintro ⟨X₁, hX₁, X₂, hX₂, hdisj, hI1⟩
    obtain ⟨h, _, hh0, hh_not, hcar1⟩ := subgroupCarrier_A1_disjoint hX₁ hdisj
    have hI1_all := (condI1_A1_A2_iff μ hh0 hcar1).mp hI1
    refine ⟨h, fun x ↦ ?_⟩
    by_cases hx : x ∈ X₂
    · have h1 := hI1_all x hx; rw [add_comm h x] at h1; linarith
    · have hxh : x + h ∈ X₂ := by
        rw [add_comm x h]; exact (add_mem_K_iff_of_not_mem hX₂ hh_not x).mpr hx
      have h1 := hI1_all (x + h) hxh
      rw [add_comm h (x + h), z2Pow_add_cancel_right] at h1; linarith

private lemma two_subset_K_iff {K : AddSubgroup Z2Cube} (E : Finset Z2Cube) :
    ((∀ x ∈ E, x ∈ K) ∧ E.card = 2) ↔
      ∃ u ∈ K, ∃ h ∈ K, h ≠ 0 ∧ E = {u, u + h} := by
  classical
  constructor
  · rintro ⟨hsub, hcard⟩
    rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
    refine ⟨u, hsub u (by simp), u + v, K.add_mem (hsub u (by simp)) (hsub v (by simp)),
      fun h0 ↦ huv (by have := congrArg (fun z ↦ u + z) h0; simpa using this.symm), by simp⟩
  · rintro ⟨u, hu, h, hh, hh0, rfl⟩
    refine ⟨fun x hx ↦ ?_, Finset.card_pair fun heq ↦ hh0
      (by have := congrArg (fun z ↦ u + z) heq; simp at this; exact this.symm)⟩
    rcases (by simpa using hx : x = u ∨ x = u + h) with rfl | rfl <;>
      [exact hu; exact K.add_mem hu hh]

private lemma coeffC_eval_mem {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (μ : Measure Z2Cube)
    [IsFiniteMeasure μ] {x : Z2Cube} (hx : x ∈ K) :
    coeffC K (fun z ↦ μ.real {z}) x =
      μ.real (subgroupCarrier K : Set Z2Cube) / 2 - μ.real {x} := by
  simp only [coeffC_def, sum_subgroupCarrier_shift_eq hK (fun z ↦ μ.real {z}),
    sum_measureReal_singleton,
    ite_eq_left_iff.mpr fun h ↦ absurd ((mem_subgroupCarrier_iff K x).mpr hx) h]

private lemma coeffC_eval_not_mem {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (μ : Measure Z2Cube)
    [IsFiniteMeasure μ] {x : Z2Cube} (hx : x ∉ K) :
    coeffC K (fun z ↦ μ.real {z}) x =
      μ.real (cosetCompl K : Set Z2Cube) / 2 - μ.real {x} := by
  simp only [coeffC_def, sum_subgroupCarrier_shift_eq hK (fun z ↦ μ.real {z}),
    sum_measureReal_singleton,
    ite_eq_right_iff.mpr fun h ↦ absurd ((mem_subgroupCarrier_iff K x).mp h) hx]

private lemma exists_mem_K_coeffC_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {X₁ : AddSubgroup Z2Cube} (hX₁ : X₁ ∈ A1)
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (hdisj : Disjoint X₁ K) :
    (∃ h ∈ K, ∀ x : Z2Cube, coeffC K (fun z ↦ μ.real {z}) x = μ.real {x + h}) ↔
      ∃ E : Finset Z2Cube, (∀ x ∈ E, x ∈ K) ∧ E.card = 2 ∧
        ∀ y ∈ X₁,
          μ.real (E.image (fun x ↦ y + x) : Set Z2Cube) =
            μ.real ((subgroupCarrier K \ E).image (fun x ↦ y + x) : Set Z2Cube) := by
  classical
  let a : Z2Cube → ℝ := fun z ↦ μ.real {z}
  obtain ⟨g₀, hg₀_mem, _, hg₀_not, hcar1⟩ := subgroupCarrier_A1_disjoint hX₁ hdisj
  have hcardK : (subgroupCarrier K).card = 4 := (mem_A2_iff_card K).mp hK
  have hy_cases : ∀ y ∈ X₁, y = 0 ∨ y = g₀ := fun y hy ↦ by
    simpa [mem_subgroupCarrier_iff] using
      (Finset.ext_iff.mp hcar1 y).mp ((mem_subgroupCarrier_iff X₁ y).mpr hy)
  constructor
  · rintro ⟨h, hhK, hh⟩
    have hpair_ex : ∃ s ∈ K, s ≠ 0 ∧
        a 0 + a s = μ.real (subgroupCarrier K : Set Z2Cube) / 2 ∧
        a g₀ + a (g₀ + s) = μ.real (cosetCompl K : Set Z2Cube) / 2 := by
      by_cases hh0 : h = 0
      · subst hh0
        have h0K : (0 : Z2Cube) ∈ subgroupCarrier K := (mem_subgroupCarrier_iff K 0).mpr K.zero_mem
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0K, hcardK]; omega) with ⟨s, hs⟩
        have hsK : s ∈ K := (mem_subgroupCarrier_iff K s).mp (Finset.mem_erase.mp hs).2
        have ha0 := hh 0; have has := hh s; have hag := hh g₀; have hags := hh (g₀ + s)
        have hgs_not : g₀ + s ∉ K :=
          (add_mem_K_iff_of_not_mem hK hg₀_not s).not.mpr (not_not.mpr hsK)
        rw [coeffC_eval_mem hK μ K.zero_mem, add_zero] at ha0
        rw [coeffC_eval_mem hK μ hsK, add_zero] at has
        rw [coeffC_eval_not_mem hK μ hg₀_not, add_zero] at hag
        rw [coeffC_eval_not_mem hK μ hgs_not, add_zero] at hags
        exact ⟨s, hsK, (Finset.mem_erase.mp hs).1, by linarith, by linarith⟩
      · have h0 := hh 0; have hg := hh g₀
        rw [coeffC_eval_mem hK μ K.zero_mem, zero_add] at h0
        rw [coeffC_eval_not_mem hK μ hg₀_not] at hg
        exact ⟨h, hhK, hh0, by linarith, by linarith⟩
    rcases hpair_ex with ⟨s, hsK, hs0, hsum_K0, hsum_C0⟩
    let E : Finset Z2Cube := {0, s}
    have hE_sub : ∀ x ∈ E, x ∈ K := fun x hx ↦ by
      rcases (by simpa [E] using hx : x = 0 ∨ x = s) with rfl | rfl <;>
        [exact K.zero_mem; exact hsK]
    have hE_subK : E ⊆ subgroupCarrier K := fun x hx ↦
      (mem_subgroupCarrier_iff K x).mpr (hE_sub x hx)
    have hcomp_card : (subgroupCarrier K \ E).card = 2 := by
      rw [Finset.card_sdiff_of_subset hE_subK, hcardK, Finset.card_pair (Ne.symm hs0)]
    rcases Finset.card_eq_two.mp hcomp_card with ⟨u, v, huv, hcomp_eq⟩
    refine ⟨E, hE_sub, Finset.card_pair (Ne.symm hs0), fun y hy ↦ ?_⟩
    rw [hcomp_eq, image_pair_measureReal μ y 0 s (Ne.symm hs0), image_pair_measureReal μ y u v huv]
    have hunion : subgroupCarrier K = E ∪ (subgroupCarrier K \ E) :=
      (Finset.union_sdiff_of_subset hE_subK).symm
    rcases hy_cases y hy with hy0 | hyg₀
    · rw [hy0]; simp only [zero_add]
      have hsum4 : μ.real (subgroupCarrier K : Set Z2Cube) = a 0 + a s + a u + a v := by
        rw [← sum_measureReal_singleton, hunion, Finset.sum_union Finset.disjoint_sdiff, hcomp_eq]
        simp [E, Finset.sum_pair (Ne.symm hs0), Finset.sum_pair huv, a, add_assoc]
      linarith
    · rw [hyg₀, add_zero]
      have hcoset4 : μ.real (cosetCompl K : Set Z2Cube) =
          a g₀ + a (g₀ + s) + a (g₀ + u) + a (g₀ + v) := by
        rw [← sum_measureReal_singleton, cosetCompl_eq_image hK hg₀_not,
          Finset.sum_image (fun _ _ _ _ he ↦ add_left_cancel he), hunion,
          Finset.sum_union Finset.disjoint_sdiff, hcomp_eq]
        simp [E, Finset.sum_pair (Ne.symm hs0), Finset.sum_pair huv, a, add_assoc]
      linarith
  · rintro ⟨E, hE_sub, hE_card, hE_eq⟩
    rcases (two_subset_K_iff E).mp ⟨hE_sub, hE_card⟩ with ⟨u, huK, h, hhK, hh0, rfl⟩
    refine ⟨h, hhK, fun x ↦ ?_⟩
    have hE_subK : ({u, u + h} : Finset Z2Cube) ⊆ subgroupCarrier K := fun z hz ↦
      (mem_subgroupCarrier_iff K z).mpr (hE_sub z hz)
    have hcomp_card : (subgroupCarrier K \ ({u, u + h} : Finset Z2Cube)).card = 2 := by
      rw [Finset.card_sdiff_of_subset hE_subK, hcardK, hE_card]
    rcases Finset.card_eq_two.mp hcomp_card with ⟨p, q, hpq, hcomp_eq⟩
    have hpK : p ∈ K := (mem_subgroupCarrier_iff K p).mp
      (Finset.mem_sdiff.mp (by rw [hcomp_eq]; simp)).1
    have hunion : subgroupCarrier K = ({u, u + h} : Finset Z2Cube) ∪
        (subgroupCarrier K \ ({u, u + h} : Finset Z2Cube)) :=
      (Finset.union_sdiff_of_subset hE_subK).symm
    have huv_ne : u ≠ u + h := fun he ↦ hh0
      (by have := congrArg (fun z ↦ u + z) he; simpa using this.symm)
    have hpq_swap : p + h = q ∧ q + h = p := by
      have hph : p + h ∈ subgroupCarrier K \ ({u, u + h} : Finset Z2Cube) := by
        rw [Finset.mem_sdiff]
        refine ⟨(mem_subgroupCarrier_iff K (p + h)).mpr (K.add_mem hpK hhK), fun hm ↦ ?_⟩
        have hp_not : p ∉ ({u, u + h} : Finset Z2Cube) :=
          (Finset.mem_sdiff.mp (by rw [hcomp_eq]; simp)).2
        rcases (by simpa using hm : p + h = u ∨ p + h = u + h) with he | he
        · have := congrArg (fun z ↦ z + h) he; rw [z2Pow_add_cancel_right] at this
          exact hp_not (by simp [this])
        · exact hp_not (by simp [add_right_cancel he])
      rw [hcomp_eq] at hph
      rcases (by simpa using hph : p + h = p ∨ p + h = q) with hpu | hpq_eq
      · exact absurd (add_left_cancel (hpu.trans (add_zero p).symm)) hh0
      · exact ⟨hpq_eq, by rw [← hpq_eq]; simp⟩
    have hpair_y : ∀ y ∈ X₁, ∀ z ∈ K,
        a (y + z) + a (y + (z + h)) = (∑ w ∈ subgroupCarrier K, a (y + w)) / 2 := by
      intro y hym z hzK
      have h1 := hE_eq y hym; rw [hcomp_eq] at h1
      rw [image_pair_measureReal μ y u (u + h) huv_ne, image_pair_measureReal μ y p q hpq] at h1
      have hsum4 : ∑ w ∈ subgroupCarrier K, a (y + w) =
          a (y + u) + a (y + (u + h)) + (a (y + p) + a (y + q)) := by
        rw [hunion, Finset.sum_union Finset.disjoint_sdiff, hcomp_eq,
          Finset.sum_pair huv_ne, Finset.sum_pair hpq, add_assoc]
      have hz_in : z ∈ ({u, u + h} : Finset Z2Cube) ∪ {p, q} := by
        rw [← hcomp_eq, ← hunion]; exact (mem_subgroupCarrier_iff K z).mpr hzK
      rcases (by simpa using hz_in : z = p ∨ z = u ∨ z = u + h ∨ z = q)
          with rfl | rfl | rfl | rfl <;> [(rw [hpq_swap.1]; linarith); linarith;
        (rw [z2Pow_add_cancel_right]; linarith); (rw [hpq_swap.2]; linarith)]
    by_cases hxK : x ∈ K
    · have hp := hpair_y 0 X₁.zero_mem x hxK
      dsimp only [a] at hp; simp only [zero_add, sum_measureReal_singleton] at hp
      rw [coeffC_eval_mem hK μ hxK]; linarith
    · have hwK : g₀ + x ∈ K := (add_mem_K_iff_of_not_mem hK hg₀_not x).mpr hxK
      have hp := hpair_y g₀ hg₀_mem (g₀ + x) hwK
      have hsum_coset : ∑ w ∈ subgroupCarrier K, a (g₀ + w) =
          μ.real (cosetCompl K : Set Z2Cube) := by
        rw [← sum_measureReal_singleton, cosetCompl_eq_image hK hg₀_not,
          Finset.sum_image (fun _ _ _ _ he ↦ add_left_cancel he)]
      have hgxh : g₀ + (g₀ + x + h) = x + h := by
        calc g₀ + (g₀ + x + h) = (g₀ + g₀) + (x + h) := by abel
          _ = x + h := by rw [z2Pow_add_self, zero_add]
      rw [z2Pow_add_cancel_left, hgxh, hsum_coset] at hp
      rw [coeffC_eval_not_mem hK μ hxK]; linarith

private lemma condProjX1Haar_A1_A2_iff (μ : Measure Z2Cube)
    {X₁ K : AddSubgroup Z2Cube} (hK : K ∈ A2)
    {g₀ : Z2Cube} (hg₀_mem : g₀ ∈ X₁) (hg₀_not : g₀ ∉ K)
    (hcar1 : subgroupCarrier X₁ = {0, g₀}) :
    CondProjX1Haar μ X₁ K ↔
      μ.real (subgroupCarrier K : Set Z2Cube) = 1 / 2 ∧
        μ.real (cosetCompl K : Set Z2Cube) = 1 / 2 := by
  have hcar_K : (K : Set Z2Cube) = (subgroupCarrier K : Set Z2Cube) := by
    ext z; simp [mem_subgroupCarrier_iff]
  have hcar_C : ((fun x ↦ g₀ + x) '' (K : Set Z2Cube)) = (cosetCompl K : Set Z2Cube) := by
    rw [hcar_K, ← Finset.coe_image, cosetCompl_eq_image hK hg₀_not]
  have himg0 : ((fun x ↦ (0 : Z2Cube) + x) '' (K : Set Z2Cube)) = (K : Set Z2Cube) := by
    ext z; simp
  rw [condProjX1Haar_iff]
  refine ⟨fun hp ↦ ⟨?_, ?_⟩, fun ⟨hK_half, hC_half⟩ y hy ↦ ?_⟩
  · have h0 := hp 0 X₁.zero_mem; rwa [himg0, hcar_K] at h0
  · have hg := hp g₀ hg₀_mem; rwa [hcar_C] at hg
  · rcases (by simpa [mem_subgroupCarrier_iff] using
        (Finset.ext_iff.mp hcar1 y).mp ((mem_subgroupCarrier_iff X₁ y).mpr hy) :
        y = 0 ∨ y = g₀) with rfl | rfl <;> [rwa [himg0, hcar_K]; rwa [hcar_C]]

private lemma inW_A1_A2_iff (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) {X₁ : AddSubgroup Z2Cube}
    {g₀ : Z2Cube} (hg₀_mem : g₀ ∈ X₁) (hg₀_ne : g₀ ≠ 0) (hg₀_not : g₀ ∉ K)
    (hcar1 : subgroupCarrier X₁ = {0, g₀}) :
    InW μ X₁ K ↔ ∀ s ∈ K, μ.real {0} + μ.real {g₀ + s} = μ.real {g₀} + μ.real {s} := by
  have hne : ∀ s ∈ K, (0 : Z2Cube) ≠ g₀ + s ∧ g₀ ≠ s := fun s hs ↦
    ⟨fun hm ↦ (add_mem_K_iff_of_not_mem hK hg₀_not s).not.mpr (not_not.mpr hs)
        (hm ▸ K.zero_mem),
     fun hm ↦ hg₀_not (hm ▸ hs)⟩
  rw [inW_iff]
  constructor
  · rintro ⟨g, hg1, hg0', hW_eq⟩ s hs
    have hg_eq : g = g₀ :=
      (by simpa [mem_subgroupCarrier_iff] using
        (Finset.ext_iff.mp hcar1 g).mp ((mem_subgroupCarrier_iff X₁ g).mpr hg1) :
        g = 0 ∨ g = g₀).resolve_left hg0'
    subst hg_eq
    by_cases hs0 : s = 0
    · subst hs0; simp [add_comm]
    · have hw := hW_eq s hs hs0
      rwa [pair_measureReal μ (hne s hs).1, pair_measureReal μ (hne s hs).2] at hw
  · intro hall
    refine ⟨g₀, hg₀_mem, hg₀_ne, fun s hs _ ↦ ?_⟩
    rw [pair_measureReal μ (hne s hs).1, pair_measureReal μ (hne s hs).2]; exact hall s hs

/-- Necessary and sufficient condition for a system in family $\mathcal{C}_K$ to have a
shift-trivial solution (`main.tex` lines 988, 991, 995). -/
theorem familyC_trivial_iff (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    {X₁ : AddSubgroup Z2Cube} (hX₁ : X₁ ∈ A1)
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (hdisj : Disjoint X₁ K) (x_j : Z2Cube) :
    (∃ g : Z2Cube, ∀ x : Z2Cube,
        coeffC K (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) ↔
      (∃ E : Finset Z2Cube, (∀ x ∈ E, x ∈ K) ∧ E.card = 2 ∧
        ∀ y ∈ X₁,
          μ.real (E.image (fun x ↦ y + x) : Set Z2Cube) =
            μ.real ((subgroupCarrier K \ E).image (fun x ↦ y + x) : Set Z2Cube)) ∨
      (∃ X₁' ∈ A1, Disjoint X₁' K ∧ CondI1 μ X₁' K ∧ CondProjX1Haar μ X₁' K) := by
  classical
  let a : Z2Cube → ℝ := fun z ↦ μ.real {z}
  rw [shift_exists_eq_iff (coeffC K a) a x_j, ← exists_mem_K_coeffC_iff μ hX₁ hK hdisj]
  have hsum_total := sum_subgroupCarrier_add_cosetCompl μ K
  constructor
  · rintro ⟨h, hh⟩
    by_cases hhK : h ∈ K
    · exact Or.inl ⟨h, hhK, hh⟩
    · right
      have hh0 : h ≠ 0 := fun h0 ↦ hhK (h0 ▸ K.zero_mem)
      obtain ⟨X₁', hX₁', hdisj', hh_mem', hcar'⟩ := pairSubgroup_disjoint h hhK
      have hK_eq_C : μ.real (subgroupCarrier K : Set Z2Cube) =
          μ.real (cosetCompl K : Set Z2Cube) := by
        have hsum1 : ∑ s ∈ subgroupCarrier K, coeffC K a s =
            μ.real (subgroupCarrier K : Set Z2Cube) := by
          have hall : ∀ s ∈ subgroupCarrier K,
              coeffC K a s = μ.real (subgroupCarrier K : Set Z2Cube) / 2 - a s := fun s hs ↦
            coeffC_eval_mem hK μ ((mem_subgroupCarrier_iff K s).mp hs)
          rw [Finset.sum_congr rfl hall, Finset.sum_sub_distrib, Finset.sum_const,
            (mem_A2_iff_card K).mp hK, sum_measureReal_singleton]; ring
        have hsum2 : ∑ s ∈ subgroupCarrier K, a (s + h) = μ.real (cosetCompl K : Set Z2Cube) := by
          rw [← sum_measureReal_singleton, cosetCompl_eq_image hK hhK,
            Finset.sum_image (fun _ _ _ _ he ↦ add_left_cancel he)]
          exact Finset.sum_congr rfl fun s _ ↦ by rw [add_comm s h]
        rw [← hsum1, ← hsum2]
        exact Finset.sum_congr rfl fun s _ ↦ hh s
      have hK_half : μ.real (subgroupCarrier K : Set Z2Cube) = 1 / 2 := by linarith
      have hC_half : μ.real (cosetCompl K : Set Z2Cube) = 1 / 2 := by linarith
      refine ⟨X₁', hX₁', hdisj', (condI1_A1_A2_iff μ hh0 hcar').mpr fun s hs ↦ ?_,
        (condProjX1Haar_A1_A2_iff μ hK hh_mem' hhK hcar').mpr ⟨hK_half, hC_half⟩⟩
      have h1 := hh s; rw [coeffC_eval_mem hK μ hs, hK_half, add_comm s h] at h1; linarith
  · rintro (⟨h, hhK, hh⟩ | ⟨X₁', hX₁', hdisj', hI1, hProj⟩)
    · exact ⟨h, hh⟩
    · obtain ⟨g', hg'_mem, hg'_ne, hg'_not, hcar'⟩ := subgroupCarrier_A1_disjoint hX₁' hdisj'
      obtain ⟨hK_half, hC_half⟩ := (condProjX1Haar_A1_A2_iff μ hK hg'_mem hg'_not hcar').mp hProj
      have hI1_all := (condI1_A1_A2_iff μ hg'_ne hcar').mp hI1
      refine ⟨g', fun x ↦ ?_⟩
      by_cases hxK : x ∈ K
      · rw [coeffC_eval_mem hK μ hxK, hK_half, add_comm x g']; linarith [hI1_all x hxK]
      · have h1 := hI1_all (g' + x) ((add_mem_K_iff_of_not_mem hK hg'_not x).mpr hxK)
        rw [z2Pow_add_cancel_left, add_comm g' x] at h1
        rw [coeffC_eval_not_mem hK μ hxK, hC_half]; dsimp only [a]; linarith

/-- Necessary and sufficient condition for a system in family $\mathcal{D}_K$ to have a
shift-trivial solution (`main.tex` lines 988, 991, 995, 999). -/
theorem familyD_trivial_iff (μ : Measure Z2Cube) [IsProbabilityMeasure μ]
    {X₁ : AddSubgroup Z2Cube} (hX₁ : X₁ ∈ A1)
    {K : AddSubgroup Z2Cube} (hK : K ∈ A2) (hdisj : Disjoint X₁ K) (x_j : Z2Cube) :
    (∃ g : Z2Cube, ∀ x : Z2Cube,
        coeffD K (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) ↔
      CondProjX1Haar μ X₁ K ∨ (∃ X₁' ∈ A1, Disjoint X₁' K ∧ InW μ X₁' K) := by
  classical
  let a : Z2Cube → ℝ := fun z ↦ μ.real {z}
  obtain ⟨g₀, hg₀_mem, _, hg₀_not, hcar1⟩ := subgroupCarrier_A1_disjoint hX₁ hdisj
  rw [shift_exists_eq_iff (coeffD K a) a x_j]
  have hsum_total := sum_subgroupCarrier_add_cosetCompl μ K
  constructor
  · rintro ⟨h, hh⟩
    by_cases hhK : h ∈ K
    · left
      have hK_half : μ.real (subgroupCarrier K : Set Z2Cube) = 1 / 2 := by
        have h1 : ∑ x ∈ subgroupCarrier K, coeffD K a x =
            4 * (1 / 4 - μ.real (subgroupCarrier K : Set Z2Cube) / 2) +
              μ.real (subgroupCarrier K : Set Z2Cube) := by
          have hall : ∀ x ∈ subgroupCarrier K, coeffD K a x =
              (1 / 4 - μ.real (subgroupCarrier K : Set Z2Cube) / 2) + a x := fun x hx ↦ by
            rw [coeffD_def, coeffC_eval_mem hK μ ((mem_subgroupCarrier_iff K x).mp hx)]; ring
          rw [Finset.sum_congr rfl hall, Finset.sum_add_distrib, Finset.sum_const,
            (mem_A2_iff_card K).mp hK, sum_measureReal_singleton]; norm_num
        have h2 : ∑ x ∈ subgroupCarrier K, a (x + h) =
            μ.real (subgroupCarrier K : Set Z2Cube) := by
          rw [← sum_measureReal_singleton]
          refine Finset.sum_bij (fun x _ ↦ x + h)
            (fun x hx ↦ (mem_subgroupCarrier_iff K _).mpr
              (K.add_mem ((mem_subgroupCarrier_iff K x).mp hx) hhK))
            (fun _ _ _ _ he ↦ add_right_cancel he)
            (fun z hz ↦ ⟨z + h, (mem_subgroupCarrier_iff K _).mpr
              (K.add_mem ((mem_subgroupCarrier_iff K z).mp hz) hhK), by simp⟩) (fun _ _ ↦ rfl)
        have heq := Finset.sum_congr rfl fun x (_ : x ∈ subgroupCarrier K) ↦ hh x
        linarith
      exact (condProjX1Haar_A1_A2_iff μ hK hg₀_mem hg₀_not hcar1).mpr ⟨hK_half, by linarith⟩
    · right
      have hh0 : h ≠ 0 := fun h0 ↦ hhK (h0 ▸ K.zero_mem)
      obtain ⟨X₁', hX₁', hdisj', hh_mem', hcar'⟩ := pairSubgroup_disjoint h hhK
      refine ⟨X₁', hX₁', hdisj',
        (inW_A1_A2_iff μ hK hh_mem' hh0 hhK hcar').mpr fun s hs ↦ ?_⟩
      have h0 := hh 0; have hs_eq := hh s
      rw [coeffD_def, coeffC_eval_mem hK μ K.zero_mem, zero_add] at h0
      rw [coeffD_def, coeffC_eval_mem hK μ hs, add_comm s h] at hs_eq; linarith
  · rintro (hProj | ⟨X₁', hX₁', hdisj', hW⟩)
    · obtain ⟨hK_half, hC_half⟩ :=
        (condProjX1Haar_A1_A2_iff μ hK hg₀_mem hg₀_not hcar1).mp hProj
      refine ⟨0, fun x ↦ ?_⟩
      by_cases hxK : x ∈ K
      · rw [coeffD_def, coeffC_eval_mem hK μ hxK, hK_half, add_zero]; linarith
      · rw [coeffD_def, coeffC_eval_not_mem hK μ hxK, hC_half, add_zero]; linarith
    · obtain ⟨g', hg'_mem, hg'_ne, hg'_not, hcar'⟩ := subgroupCarrier_A1_disjoint hX₁' hdisj'
      have hW_all := (inW_A1_A2_iff μ hK hg'_mem hg'_ne hg'_not hcar').mp hW
      have hsum_diff : μ.real (cosetCompl K : Set Z2Cube) -
          μ.real (subgroupCarrier K : Set Z2Cube) = 4 * (a g' - a 0) := by
        calc μ.real (cosetCompl K : Set Z2Cube) - μ.real (subgroupCarrier K : Set Z2Cube)
            = (∑ s ∈ subgroupCarrier K, a (g' + s)) - ∑ s ∈ subgroupCarrier K, a s := by
              rw [← sum_measureReal_singleton, ← sum_measureReal_singleton,
                cosetCompl_eq_image hK hg'_not,
                Finset.sum_image (fun _ _ _ _ he ↦ add_left_cancel he)]
          _ = ∑ s ∈ subgroupCarrier K, (a (g' + s) - a s) := by rw [← Finset.sum_sub_distrib]
          _ = ∑ _ ∈ subgroupCarrier K, (a g' - a 0) := Finset.sum_congr rfl fun s hs ↦ by
                linarith [hW_all s ((mem_subgroupCarrier_iff K s).mp hs)]
          _ = 4 * (a g' - a 0) := by
              rw [Finset.sum_const, (mem_A2_iff_card K).mp hK]; norm_num
      refine ⟨g', fun x ↦ ?_⟩
      by_cases hxK : x ∈ K
      · rw [coeffD_def, coeffC_eval_mem hK μ hxK, add_comm x g']; linarith [hW_all x hxK]
      · have h1 := hW_all (g' + x) ((add_mem_K_iff_of_not_mem hK hg'_not x).mpr hxK)
        rw [z2Pow_add_cancel_left, add_comm g' x] at h1
        rw [coeffD_def, coeffC_eval_not_mem hK μ hxK]; dsimp only [a] at *; linarith

private lemma sum_four_ne (μ : Measure Z2Cube) [IsFiniteMeasure μ]
    {K : AddSubgroup Z2Cube} {a b c d : Z2Cube}
    (hcar : subgroupCarrier K = {a, b, c, d})
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    μ.real (subgroupCarrier K : Set Z2Cube) =
      μ.real {a} + μ.real {b} + μ.real {c} + μ.real {d} := by
  rw [← sum_measureReal_singleton, hcar, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]), Finset.sum_pair hne.2.2.2.2.2]; ring

private lemma sdiff_pair_four {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ({a, b, c, d} : Finset α) \ {a, b} = {c, d} := by
  ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨h, hnot⟩ ↦ by rcases h with rfl | rfl | rfl | rfl <;> tauto, fun h ↦ ?_⟩
  rcases h with rfl | rfl <;> simp [hac.symm, hbc.symm, had.symm, hbd.symm]

/-- Impossibility remark of Section 5 (`main.tex` lines 1000–1001): it is impossible for all
systems in $\mathcal{C}$ to have shift-trivial solutions while all systems in $\mathcal{D}$
have no non-negative solutions. -/
theorem not_all_familyC_trivial_and_all_familyD_no_solution (μ : Measure Z2Cube)
    [IsProbabilityMeasure μ] :
    ¬ ((∀ K ∈ A2, ∀ x_j : Z2Cube, ∃ g : Z2Cube, ∀ x : Z2Cube,
          coeffC K (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) ∧
       (∀ K ∈ A2, ∀ x_j : Z2Cube, ∃ x : Z2Cube,
          coeffD K (fun z ↦ μ.real {z}) (x + x_j) < 0)) := by
  classical
  rintro ⟨hC_triv, hD_none⟩
  have hD_V := (familyD_all_no_solution_iff μ).mp hD_none
  have hno_half : ∀ K ∈ A2, μ.real (subgroupCarrier K : Set Z2Cube) ≠ 1 / 2 := by
    intro K hK hhalf
    obtain ⟨hneK, hneC⟩ := subgroupCarrier_A2_nonempty hK
    have hsum_total := sum_subgroupCarrier_add_cosetCompl μ K
    have hmin : ∀ E : Finset Z2Cube, E.Nonempty → 0 ≤ setMinMass μ E := fun E hE ↦ by
      rw [setMinMass_of_nonempty μ hE, Finset.le_inf'_iff]; exact fun _ _ ↦ measureReal_nonneg
    rcases hD_V K hK with hVK | hVC <;>
      · rw [inV_iff] at *; linarith [hmin _ hneK, hmin _ hneC]
  have hC₁ := (familyC_trivial_iff μ H₁_mem_A1 K₁_mem_A2 disjoint_H1_K1 0).mp
    (hC_triv K₁ K₁_mem_A2 0)
  have htot : μ.real {x₀} + μ.real {x₁} + μ.real {x₂} + μ.real {x₃} +
      μ.real {x₄} + μ.real {x₅} + μ.real {x₆} + μ.real {x₇} = 1 := by
    have h := probReal_univ (μ := μ)
    rw [← Finset.coe_univ, ← sum_measureReal_singleton, sum_z2Cube_eq_sum_fin8,
      Fin.sum_univ_eight] at h
    simpa only [cubeElem_def] using h
  have hK2 := sum_four_ne μ subgroupCarrier_K₂
    (by simp only [x₀_def, x₁_def, x₃_def, x₅_def]; decide)
  have hK3 := sum_four_ne μ subgroupCarrier_K₃
    (by simp only [x₀_def, x₁_def, x₂_def, x₄_def]; decide)
  have hK4 := sum_four_ne μ subgroupCarrier_K₄
    (by simp only [x₀_def, x₁_def, x₆_def, x₇_def]; decide)
  have hx0_zero : x₀ = 0 := by rw [x₀_def]; decide
  have hx_add : x₁ + x₂ = x₄ ∧ x₁ + x₃ = x₅ ∧ x₁ + x₆ = x₇ := by
    simp only [x₁_def, x₂_def, x₃_def, x₄_def, x₅_def, x₆_def, x₇_def]; decide
  have hx_ne : x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₀ ≠ x₆ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₆ ∧ x₃ ≠ x₆ := by
    simp only [x₀_def, x₂_def, x₃_def, x₆_def]; decide
  rcases hC₁ with ⟨E, hE_sub, hE_card, hE_eq⟩ | ⟨X₁', hX₁', hdisj', _, hProj⟩
  · have hE_subK : E ⊆ subgroupCarrier K₁ := fun x hx ↦
      (mem_subgroupCarrier_iff K₁ x).mpr (hE_sub x hx)
    have hx0K : x₀ ∈ subgroupCarrier K₁ := (mem_subgroupCarrier_iff K₁ x₀).mpr
      ((mem_K₁_iff x₀).mpr (Or.inl rfl))
    let E' : Finset Z2Cube := if x₀ ∈ E then E else subgroupCarrier K₁ \ E
    have hx0E' : x₀ ∈ E' := by
      dsimp only [E']; split_ifs with h0 <;> [exact h0; exact Finset.mem_sdiff.mpr ⟨hx0K, h0⟩]
    have hE'_card : E'.card = 2 := by
      dsimp only [E']; split_ifs <;> [exact hE_card;
        rw [Finset.card_sdiff_of_subset hE_subK, (mem_A2_iff_card K₁).mp K₁_mem_A2, hE_card]]
    have hE'_sub : E' ⊆ subgroupCarrier K₁ := by
      dsimp only [E']; split_ifs <;> [exact hE_subK; exact Finset.sdiff_subset]
    have hE'_eq : ∀ y ∈ H₁,
        μ.real (E'.image (fun x ↦ y + x) : Set Z2Cube) =
          μ.real ((subgroupCarrier K₁ \ E').image (fun x ↦ y + x) : Set Z2Cube) := by
      intro y hy; dsimp only [E']; split_ifs <;>
        [exact hE_eq y hy; (rw [Finset.sdiff_sdiff_eq_self hE_subK]; exact (hE_eq y hy).symm)]
    rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx0E', hE'_card]) with ⟨v, hv⟩
    have hv_ne : x₀ ≠ v := (Finset.mem_erase.mp (hv ▸ Finset.mem_singleton_self v)).1.symm
    have hv_mem : v ∈ ({x₀, x₂, x₃, x₆} : Finset Z2Cube) := by
      rw [← subgroupCarrier_K₁]
      exact hE'_sub (Finset.mem_of_mem_erase (hv ▸ Finset.mem_singleton_self v))
    have hE'_pair : E' = {x₀, v} := by rw [← Finset.insert_erase hx0E', hv, Finset.insert_eq]
    have h3 : ∀ {r s : Z2Cube}, x₀ ≠ r → x₀ ≠ s → v ≠ r → v ≠ s → r ≠ s →
        ({x₀, x₂, x₃, x₆} : Finset Z2Cube) = {x₀, v, r, s} →
        μ.real {x₀} + μ.real {v} = μ.real {r} + μ.real {s} ∧
          μ.real {x₁} + μ.real {x₁ + v} = μ.real {x₁ + r} + μ.real {x₁ + s} := by
      intro r s h0r h0s hvr hvs hrs hK_eq'
      have h0 := hE'_eq x₀ ((mem_H₁_iff x₀).mpr (Or.inl rfl))
      have h1 := hE'_eq x₁ ((mem_H₁_iff x₁).mpr (Or.inr rfl))
      rw [subgroupCarrier_K₁, hK_eq', hE'_pair, sdiff_pair_four h0r h0s hvr hvs] at h0 h1
      rw [image_pair_measureReal μ x₀ x₀ v hv_ne, image_pair_measureReal μ x₀ r s hrs,
        hx0_zero, zero_add, zero_add, zero_add, zero_add, ← hx0_zero] at h0
      rw [image_pair_measureReal μ x₁ x₀ v hv_ne, image_pair_measureReal μ x₁ r s hrs,
        hx0_zero, add_zero] at h1; exact ⟨h0, h1⟩
    rcases (by simpa using hv_mem : v = x₀ ∨ v = x₂ ∨ v = x₃ ∨ v = x₆) with rfl | rfl | rfl | rfl
    · exact absurd rfl hv_ne
    · obtain ⟨e0, e1⟩ := h3 hx_ne.2.1 hx_ne.2.2.1 hx_ne.2.2.2.1 hx_ne.2.2.2.2.1 hx_ne.2.2.2.2.2 rfl
      rw [hx_add.1, hx_add.2.1, hx_add.2.2] at e1; exact hno_half K₃ K₃_mem_A2 (by linarith)
    · obtain ⟨e0, e1⟩ := h3 hx_ne.1 hx_ne.2.2.1 hx_ne.2.2.2.1.symm hx_ne.2.2.2.2.2
        hx_ne.2.2.2.2.1 (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      rw [hx_add.2.1, hx_add.1, hx_add.2.2] at e1; exact hno_half K₂ K₂_mem_A2 (by linarith)
    · obtain ⟨e0, e1⟩ := h3 hx_ne.1 hx_ne.2.1 hx_ne.2.2.2.2.1.symm hx_ne.2.2.2.2.2.symm
        hx_ne.2.2.2.1 (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      rw [hx_add.2.2, hx_add.1, hx_add.2.1] at e1; exact hno_half K₄ K₄_mem_A2 (by linarith)
  · obtain ⟨g', hg'_mem, _, hg'_not, hcar'⟩ := subgroupCarrier_A1_disjoint hX₁' hdisj'
    exact hno_half K₁ K₁_mem_A2
      ((condProjX1Haar_A1_A2_iff μ K₁_mem_A2 hg'_mem hg'_not hcar').mp hProj).1

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ρ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, ρ i) E = ∑ i ∈ s, ρ i E := by
  classical induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Existence of a probability measure on $\mathbb{Z}_2^3$ with prescribed non-negative point
masses summing to $1$. -/
theorem exists_cube_measure_of_weights (b : Z2Cube → ℝ) (hb0 : ∀ x, 0 ≤ b x)
    (hbsum : ∑ x, b x = 1) :
    ∃ ν : Measure Z2Cube, IsProbabilityMeasure ν ∧ ∀ x, ν.real {x} = b x := by
  refine ⟨∑ x : Z2Cube, ENNReal.ofReal (b x) • Measure.dirac x, ⟨?_⟩, fun y ↦ ?_⟩
  · rw [measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hb0 x), hbsum, ENNReal.ofReal_one]
  · rw [Measure.real_def, measure_finset_sum_apply, Finset.sum_eq_single y]
    · rw [smul_apply, Measure.dirac_apply' y (measurableSet_singleton y),
        Set.indicator_of_mem (Set.mem_singleton y), Pi.one_apply, smul_eq_mul, mul_one,
        ENNReal.toReal_ofReal (hb0 y)]
    · intro x _ hxy
      rw [smul_apply, Measure.dirac_apply' x (measurableSet_singleton y),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy), smul_eq_mul, mul_zero]
    · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Reduction of `HasTrivialEquivalenceClass μ` on $\mathbb{Z}_2^3$ to the non-solvability or
shift-triviality of all $128$ linear systems in families $\mathcal{B}$, $\mathcal{C}$, and
$\mathcal{D}$. -/
theorem hasTrivialEquivalenceClass_iff_systems (μ : Measure Z2Cube) [IsProbabilityMeasure μ] :
    HasTrivialEquivalenceClass μ ↔
      (∀ x_j : Z2Cube, (∃ x : Z2Cube, 1 / 4 - μ.real {x + x_j} < 0) ∨
        ∃ g : Z2Cube, ∀ x : Z2Cube, 1 / 4 - μ.real {x + x_j} = μ.real {x + g}) ∧
      (∀ K ∈ A2, ∀ x_j : Z2Cube,
        (∃ x : Z2Cube, coeffC K (fun z ↦ μ.real {z}) (x + x_j) < 0) ∨
        ∃ g : Z2Cube, ∀ x : Z2Cube,
          coeffC K (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) ∧
      (∀ K ∈ A2, ∀ x_j : Z2Cube,
        (∃ x : Z2Cube, coeffD K (fun z ↦ μ.real {z}) (x + x_j) < 0) ∨
        ∃ g : Z2Cube, ∀ x : Z2Cube,
          coeffD K (fun z ↦ μ.real {z}) (x + x_j) = μ.real {x + g}) := by
  let a : Z2Cube → ℝ := fun z ↦ μ.real {z}
  have ha_sum : ∑ x : Z2Cube, a x = 1 := by
    have h := probReal_univ (μ := μ); rwa [← Finset.coe_univ, ← sum_measureReal_singleton] at h
  have hshift : ∀ w : Z2Cube, ∑ x : Z2Cube, a (x + w) = 1 := fun w ↦
    (Equiv.sum_comp (Equiv.addRight w) a).trans ha_sum
  have hcard8 : (Finset.univ : Finset Z2Cube).card = 8 := by
    rw [Finset.card_univ, Fintype.card_congr cubeElemEquiv.symm, Fintype.card_fin]
  have hsumB : ∀ x_j : Z2Cube, ∑ x : Z2Cube, (1 / 4 - a (x + x_j)) = 1 := fun x_j ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard8, hshift x_j]; norm_num
  have hsumC : ∀ {K : AddSubgroup Z2Cube}, K ∈ A2 → ∀ x_j : Z2Cube,
      ∑ x : Z2Cube, coeffC K a (x + x_j) = 1 := fun {K} hK x_j ↦ by
    have hstep : ∑ x : Z2Cube, coeffC K a (x + x_j) = ∑ x : Z2Cube, coeffC K a x :=
      Equiv.sum_comp (Equiv.addRight x_j) (coeffC K a)
    rw [hstep]
    simp_rw [coeffC_def, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have h4 : ∑ w ∈ subgroupCarrier K, ∑ x : Z2Cube, a (x + w) = 4 := by
      simp_rw [hshift, Finset.sum_const, (mem_A2_iff_card K).mp hK]; norm_num
    rw [h4, ha_sum]; norm_num
  have hsumD : ∀ {K : AddSubgroup Z2Cube}, K ∈ A2 → ∀ x_j : Z2Cube,
      ∑ x : Z2Cube, coeffD K a (x + x_j) = 1 := fun {K} hK x_j ↦ by
    simp_rw [coeffD_def, Finset.sum_sub_distrib, Finset.sum_const, hcard8]
    rw [hsumC hK x_j]; norm_num
  have hmeas_eq : ∀ {ν : Measure Z2Cube} [IsProbabilityMeasure ν] {g : Z2Cube},
      (∀ x : Z2Cube, ν.real {x} = μ.real {x + g}) → ν = shiftMeasure μ g := by
    intro ν hν g hgx
    refine measure_eq_of_walshCharFun_eq fun y ↦ ?_
    simp only [walshCharFun_def, shiftMeasure_z2Pow_real_singleton]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hgx x]
  rw [hasTrivialEquivalenceClass_z2Pow_iff]
  constructor
  · rintro ⟨_, htriv⟩
    have hbranch : ∀ (f : Z2Cube → ℝ), (∑ x, f x = 1) →
        (∀ ν : Measure Z2Cube, IsProbabilityMeasure ν →
          (∀ x, ν.real {x} = f x) → ∀ y, |walshCharFun ν y| = |walshCharFun μ y|) →
        (∃ x, f x < 0) ∨ ∃ g, ∀ x, f x = μ.real {x + g} := by
      intro f hf_sum hf_eq
      by_cases hneg : ∃ x, f x < 0
      · exact Or.inl hneg
      · push Not at hneg
        obtain ⟨ν, hν, hν_eq⟩ := exists_cube_measure_of_weights f hneg hf_sum
        obtain ⟨g, rfl⟩ := htriv ν hν (hf_eq ν hν hν_eq)
        exact Or.inr ⟨g, fun x ↦ by rw [← hν_eq x, shiftMeasure_z2Pow_real_singleton]⟩
    refine ⟨fun x_j ↦ hbranch _ (hsumB x_j) fun ν hν hν_eq ↦ ?_,
        fun K hK x_j ↦ hbranch _ (hsumC hK x_j) fun ν hν hν_eq ↦ ?_,
        fun K hK x_j ↦ hbranch _ (hsumD hK x_j) fun ν hν hν_eq ↦ ?_⟩
    · exact (abs_walshCharFun_eq_iff_in_families μ ν).mpr <|
        Or.inr (Or.inl ((inFamilyB_iff _ _).mpr ⟨x_j, hν_eq⟩))
    · exact (abs_walshCharFun_eq_iff_in_families μ ν).mpr <|
        Or.inr (Or.inr (Or.inl ((inFamilyC_iff _ _).mpr ⟨K, hK, x_j, hν_eq⟩)))
    · exact (abs_walshCharFun_eq_iff_in_families μ ν).mpr <|
        Or.inr (Or.inr (Or.inr ((inFamilyD_iff _ _).mpr ⟨K, hK, x_j, hν_eq⟩)))
  · rintro ⟨hB, hC, hD⟩
    refine ⟨inferInstance, fun ν hν heq ↦ ?_⟩
    have hfam := (abs_walshCharFun_eq_iff_in_families μ ν).mp heq
    rw [inFamilyA_iff, inFamilyB_iff, inFamilyC_iff, inFamilyD_iff] at hfam
    have hstep : ∀ {f : Z2Cube → ℝ}, (∀ x, ν.real {x} = f x) →
        ((∃ x, f x < 0) ∨ ∃ g, ∀ x, f x = μ.real {x + g}) → ∃ g, ν = shiftMeasure μ g := by
      rintro f hf (⟨x, hlt⟩ | ⟨g, hg⟩)
      · exact absurd (by rw [← hf x]; exact measureReal_nonneg) (not_le_of_gt hlt)
      · exact ⟨g, hmeas_eq fun x ↦ by rw [hf x, hg x]⟩
    rcases hfam with ⟨x_j, hx⟩ | ⟨x_j, hx⟩ | ⟨K, hK, x_j, hx⟩ | ⟨K, hK, x_j, hx⟩
    · exact ⟨x_j, hmeas_eq hx⟩
    · exact hstep hx (hB x_j)
    · exact hstep hx (hC K hK x_j)
    · exact hstep hx (hD K hK x_j)

end ShiftTrivialityAndBridge

end Papers.arxiv_2212_05325
