module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "A Class of
   Dissimilarity Semimetrics for Preference Relations", arXiv:2203.04418,
   https://arxiv.org/abs/2203.04418, DOI: https://doi.org/10.1287/moor.2022.0351. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04418.Defs
public import Papers.arxiv_2203_04418.Perturbations

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Linarith

/-!
# Axiomatic Characterization of Top-Difference Semimetrics

Equivalence of Axiom 1 and Axiom 1', verification of Axioms 1–4 for the $\mu$-top-difference
semimetric $D^\mu$ and top-difference semimetric $D$, and the main representation theorems
(Theorems 3.1 and 3.2) of Nishimura and Ok (`arXiv:2203.04418`, Sections 3.2–3.3), verified
under standard Lean axioms.

## Main declarations

- `axiom1_iff_axiom1'`
- `lemma_3_3`
- `topDiffSemimetric_axiom1'`, `topDiffSemimetric_axiom1`, `topDiffSemimetric_elemTestOrder`,
  `topDiffDist_axiom2`, `topDiffSemimetric_axiom3`, `topDiffSemimetric_axiom4`
- `lemma_3_4`
- `theorem_3_1`, `theorem_3_2`

## Source correspondence

- Section 3.2 (`main.tex:1278-1279`): `axiom1_iff_axiom1'`
- Section 3.3 (`main.tex:1530-1755`): `theorem_3_1`, `theorem_3_2`, `lemma_3_3`,
  `topDiffSemimetric_elemTestOrder` (`\ref{ni}`), the verification of Axioms 1–4
  (`main.tex:1605-1634`), and `lemma_3_4`

## Formalization Notes

- `None.` in the statements formalized in this module. In the proof of the "if" direction of
  Theorem 3.1 (`main.tex:1619-1622`), the pivotal family for $\succsim_0 = \succsim \oplus (a, b)$
  is written with $b \in M(S, \succsim_0)$ instead of $b \in M(S, \succsim)$ (as correctly
  given in `main.tex:1457` and `main.tex:1572`); our proof uses the correct condition
  $b \in M(S, \succsim)$. When $|X| = 1$, $\mathbb{A}(X)$ is a singleton and $\mu = 0$
  satisfies Theorem 3.1.
-/

namespace Papers.arxiv_2203_04418

open MeasureTheory

public section

/-! ### Equivalence of Axiom 1 and Axiom 1' -/

/-- Axiom 1 (additivity along in-between orders) is equivalent to Axiom 1' (additivity along
one-step perturbations). -/
theorem axiom1_iff_axiom1' {X : Type*} {d : AcyclicOrder X → AcyclicOrder X → ℝ} :
    Axiom1 d ↔ Axiom1' d := by
  rw [axiom1_iff, axiom1'_iff]
  constructor
  · intro h1 R R₀ T h
    exact h1 R R₀ T (inBetween_of_oneStepPerturb h)
  · intro h1' R R₀ T h
    rw [inBetween_iff] at h
    induction h using Relation.TransGen.head_induction_on with
    | single hstep => exact h1' _ R₀ T hstep
    | head hAB hBR₀ ih =>
        have hAB' := OneStepPerturb.of_inBetween_right hAB (inBetween_iff.mpr hBR₀)
        have h1T := h1' _ _ T hAB
        have h1R₀ := h1' _ _ R₀ hAB'
        linarith

/-! ### Lemma 3.3 and Maximal-Set Symmetric Differences -/

private theorem maximalsFinset_eq_of_asym_eq {X : Type*} {S : Finset X}
    {R₁ R₂ : AcyclicOrder X} (h : R₁.asym = R₂.asym) :
    maximalsFinset S R₁.rel = maximalsFinset S R₂.rel := by
  ext x
  simp only [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart, h]

private theorem symmDiff_maximalsFinset_singleAdd {X : Type*} [DecidableEq X]
    {R : AcyclicOrder X} {a b : X} (hab : a ≠ b) (hinc : Incomp R.asym a b)
    (hacyc : IsAcyclic (rawSingleAdd R.rel a b)) (S : Finset X) :
    symmDiff (maximalsFinset S R.rel)
        (maximalsFinset S (singleAdd R a b hab hinc hacyc).rel) =
      if a ∈ S ∧ b ∈ maximalsFinset S R.rel then {b} else ∅ := by
  let R₀ := singleAdd R a b hab hinc hacyc
  have hasym : ∀ y x : X, R₀.asym y x ↔ R.asym y x ∨ (y = a ∧ x = b) :=
    fun y x => singleAdd_asym_iff hab hinc hacyc
  have hne : ∀ x ≠ b, x ∈ maximalsFinset S R.rel ↔ x ∈ maximalsFinset S R₀.rel := by
    intro x hxb
    simp only [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart, hasym]
    refine ⟨fun ⟨hxS, hmax⟩ => ⟨hxS, fun y hyS hy => ?_⟩,
      fun ⟨hxS, hmax⟩ => ⟨hxS, fun y hyS hyR => hmax y hyS (Or.inl hyR)⟩⟩
    rcases hy with hyR | ⟨_, rfl⟩
    · exact hmax y hyS hyR
    · exact hxb rfl
  split_ifs with hcond
  · rcases hcond with ⟨haS, hbR⟩
    have hbR₀ : b ∉ maximalsFinset S R₀.rel := by
      intro hmem
      have hnot := (mem_maximalsFinset.mp hmem).2 a haS
      rw [← AcyclicOrder.asym_eq_asymPart] at hnot
      exact hnot ((hasym a b).mpr (Or.inr ⟨rfl, rfl⟩))
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hxb : x = b
    · rw [hxb]; exact ⟨fun _ => rfl, fun _ => Or.inl ⟨hbR, hbR₀⟩⟩
    · constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact False.elim (h2 ((hne x hxb).mp h1))
        · exact False.elim (h2 ((hne x hxb).mpr h1))
      · intro hx; exact False.elim (hxb hx)
  · have heq : maximalsFinset S R.rel = maximalsFinset S R₀.rel := by
      ext x
      by_cases hxb : x = b
      · rw [hxb]
        simp only [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart, hasym]
        refine ⟨fun ⟨hxS, hmax⟩ => ⟨hxS, fun y hyS hy => ?_⟩,
          fun ⟨hxS, hmax⟩ => ⟨hxS, fun y hyS hyR => hmax y hyS (Or.inl hyR)⟩⟩
        have haS : a ∉ S := fun ha => hcond ⟨ha, mem_maximalsFinset.mpr ⟨hxS, by
          simpa only [← AcyclicOrder.asym_eq_asymPart] using hmax⟩⟩
        rcases hy with hyR | ⟨rfl, _⟩
        · exact hmax y hyS hyR
        · exact haS hyS
      · exact hne x hxb
    rw [heq, symmDiff_self, Finset.bot_eq_empty]

private theorem symmDiff_maximalsFinset_singleDel {X : Type*} [DecidableEq X]
    {R : AcyclicOrder X} {a b : X} (hab : R.asym a b) (S : Finset X) :
    symmDiff (maximalsFinset S R.rel) (maximalsFinset S (singleDel R a b hab).rel) =
      if a ∈ S ∧ b ∈ maximalsFinset S (singleDel R a b hab).rel then {b} else ∅ := by
  let R₀ := singleDel R a b hab
  have hasym : ∀ y x : X, R₀.asym y x ↔ R.asym y x ∧ ¬ (y = a ∧ x = b) :=
    fun y x => singleDel_asym_iff hab
  have hne : ∀ x ≠ b, x ∈ maximalsFinset S R.rel ↔ x ∈ maximalsFinset S R₀.rel := by
    intro x hxb
    simp only [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart, hasym]
    refine ⟨fun ⟨hxS, hmax⟩ => ⟨hxS, fun y hyS hy => hmax y hyS hy.1⟩,
      fun ⟨hxS, hmax⟩ => ⟨hxS, fun y hyS hyR => hmax y hyS ⟨hyR, fun ⟨_, h⟩ => hxb h⟩⟩⟩
  split_ifs with hcond
  · rcases hcond with ⟨haS, hbR₀⟩
    have hbR : b ∉ maximalsFinset S R.rel := by
      intro hmem
      have hnot := (mem_maximalsFinset.mp hmem).2 a haS
      rw [← AcyclicOrder.asym_eq_asymPart] at hnot
      exact hnot hab
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hxb : x = b
    · rw [hxb]; exact ⟨fun _ => rfl, fun _ => Or.inr ⟨hbR₀, hbR⟩⟩
    · constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact False.elim (h2 ((hne x hxb).mp h1))
        · exact False.elim (h2 ((hne x hxb).mpr h1))
      · intro hx; exact False.elim (hxb hx)
  · have heq : maximalsFinset S R.rel = maximalsFinset S R₀.rel := by
      ext x
      by_cases hxb : x = b
      · rw [hxb]
        simp only [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart, hasym]
        refine ⟨fun ⟨hxS, hmax⟩ => ⟨hxS, fun y hyS hy => hmax y hyS hy.1⟩, ?_⟩
        rintro ⟨hxS, hmax⟩
        have haS : a ∉ S := fun ha => by
          apply hcond
          refine ⟨ha, mem_maximalsFinset.mpr ⟨hxS, fun y hyS hyR₀ => ?_⟩⟩
          rw [← AcyclicOrder.asym_eq_asymPart, hasym] at hyR₀
          exact hmax y hyS ⟨hyR₀.1, fun h => hyR₀.2 ⟨h.1, rfl⟩⟩
        exact ⟨hxS, fun y hyS hyR => hmax y hyS ⟨hyR, fun ⟨rfl, _⟩ => haS hyS⟩⟩
      · exact hne x hxb
    rw [heq, symmDiff_self, Finset.bot_eq_empty]

private theorem symmDiff_tri_of_singleton {X : Type*} [DecidableEq X]
    {A B C : Finset X} {b : X}
    (hAB : symmDiff A B = {b}) (hbC : b ∉ symmDiff B C) :
    Disjoint (symmDiff A B) (symmDiff B C) ∧
      symmDiff A B ∪ symmDiff B C = symmDiff A C := by
  refine ⟨?_, ?_⟩
  · rw [hAB, Finset.disjoint_singleton_left]
    exact hbC
  · ext x
    simp only [Finset.mem_union, Finset.mem_symmDiff]
    by_cases hxb : x = b
    · rw [hxb]
      have hbAB : b ∈ symmDiff A B := by rw [hAB]; exact Finset.mem_singleton_self b
      rw [Finset.mem_symmDiff] at hbAB hbC
      constructor
      · intro _; tauto
      · intro _; exact Or.inl hbAB
    · have hxAB : x ∉ symmDiff A B := by rw [hAB, Finset.mem_singleton]; exact hxb
      rw [Finset.mem_symmDiff] at hxAB
      tauto

/-- Along any one-step perturbation `R → R₀ ↠ T` and for any menu `S ⊆ X`, the symmetric
differences `M(S, R) △ M(S, R₀)` and `M(S, R₀) △ M(S, T)` are disjoint and their union equals
`M(S, R) △ M(S, T)`. -/
theorem lemma_3_3 {X : Type*} [DecidableEq X] {R R₀ T : AcyclicOrder X}
    (h : OneStepPerturb R R₀ T) (S : Finset X) :
    Disjoint (symmDiff (maximalsFinset S R.rel) (maximalsFinset S R₀.rel))
      (symmDiff (maximalsFinset S R₀.rel) (maximalsFinset S T.rel)) ∧
    symmDiff (maximalsFinset S R.rel) (maximalsFinset S R₀.rel) ∪
      symmDiff (maximalsFinset S R₀.rel) (maximalsFinset S T.rel) =
    symmDiff (maximalsFinset S R.rel) (maximalsFinset S T.rel) := by
  cases h with
  | add a b hab hinc hT hacyc hR₀ =>
      subst hR₀
      have hsd := symmDiff_maximalsFinset_singleAdd hab hinc hacyc S
      by_cases hcond : a ∈ S ∧ b ∈ maximalsFinset S R.rel
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hcond))] at hsd
        have hbR₀ : b ∉ maximalsFinset S (singleAdd R a b hab hinc hacyc).rel := by
          intro hm
          have hnot := (mem_maximalsFinset.mp hm).2 a hcond.1
          rw [← AcyclicOrder.asym_eq_asymPart, singleAdd_asym_iff] at hnot
          exact hnot (Or.inr ⟨rfl, rfl⟩)
        have hbT : b ∉ maximalsFinset S T.rel := by
          intro hm
          have hnot := (mem_maximalsFinset.mp hm).2 a hcond.1
          rw [← AcyclicOrder.asym_eq_asymPart] at hnot
          exact hnot hT
        have hbBC :
            b ∉ symmDiff (maximalsFinset S (singleAdd R a b hab hinc hacyc).rel)
              (maximalsFinset S T.rel) := by
          rw [Finset.mem_symmDiff]
          tauto
        exact symmDiff_tri_of_singleton hsd hbBC
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hcond h)),
          ← Finset.bot_eq_empty, symmDiff_eq_bot] at hsd
        rw [hsd, symmDiff_self, Finset.bot_eq_empty, Finset.empty_union]
        exact ⟨Finset.disjoint_empty_left _, rfl⟩
  | del a b hab hnot hproper hR₀ =>
      subst hR₀
      have hsd := symmDiff_maximalsFinset_singleDel hab S
      by_cases hcond : a ∈ S ∧ b ∈ maximalsFinset S (singleDel R a b hab).rel
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hcond))] at hsd
        have hbT : b ∈ maximalsFinset S T.rel := by
          rcases mem_maximalsFinset.mp hcond.2 with ⟨hbS, hmax⟩
          refine mem_maximalsFinset.mpr ⟨hbS, fun y hyS hyT => ?_⟩
          rw [← AcyclicOrder.asym_eq_asymPart] at hyT
          have hyR : R.asym y b := hproper y hyT
          have hya : y ≠ a := fun h => hnot (h ▸ hyT)
          have hyR₀ : (singleDel R a b hab).asym y b :=
            (singleDel_asym_iff hab).mpr ⟨hyR, fun ⟨h1, _⟩ => hya h1⟩
          rw [AcyclicOrder.asym_eq_asymPart] at hyR₀
          exact hmax y hyS hyR₀
        have hbBC :
            b ∉ symmDiff (maximalsFinset S (singleDel R a b hab).rel)
              (maximalsFinset S T.rel) := by
          rw [Finset.mem_symmDiff]
          tauto
        exact symmDiff_tri_of_singleton hsd hbBC
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hcond h)),
          ← Finset.bot_eq_empty, symmDiff_eq_bot] at hsd
        rw [hsd, symmDiff_self, Finset.bot_eq_empty, Finset.empty_union]
        exact ⟨Finset.disjoint_empty_left _, rfl⟩

/-! ### Verification of Axioms 1–4 for `D^μ` and `D` -/

/-- The `μ`-top-difference semimetric satisfies Axiom 1' for every finite measure `μ`. -/
theorem topDiffSemimetric_axiom1' {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Axiom1' (topDiffSemimetric μ) := by
  rw [axiom1'_iff]
  intro R R₀ T h
  simp only [topDiffSemimetric_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rcases lemma_3_3 h S with ⟨hdisj, hunion⟩
  rw [← hunion, Finset.coe_union]
  exact measureReal_union (Finset.disjoint_coe.mpr hdisj) MeasurableSet.of_discrete

/-- The `μ`-top-difference semimetric satisfies Axiom 1 for every finite measure `μ`. -/
theorem topDiffSemimetric_axiom1 {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Axiom1 (topDiffSemimetric μ) :=
  axiom1_iff_axiom1'.mpr (topDiffSemimetric_axiom1' μ)

/-- Evaluation of `D^μ` on an elementary test pair: `D^μ(≿_{ab}, ≿_{ab}^+) = μ({b})`. -/
theorem topDiffSemimetric_elemTestOrder {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) {a b : X} (hab : a ≠ b) :
    topDiffSemimetric μ (elemTestOrder a b) (elemTestOrderPlus a b hab) = μ.real {b} := by
  rw [topDiffSemimetric_def, Finset.sum_eq_single {a, b}]
  · have hsd :
        symmDiff (maximalsFinset ({a, b} : Finset X) (elemTestOrder a b).rel)
          (maximalsFinset ({a, b} : Finset X) (elemTestOrderPlus a b hab).rel) = {b} := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, mem_maximalsFinset,
        Finset.mem_insert, ← AcyclicOrder.asym_eq_asymPart, elemTestOrder_asym,
        elemTestOrderPlus_asym]
      by_cases hxa : x = a
      · rw [hxa]
        simp [hab]
      · by_cases hxb : x = b
        · rw [hxb]
          simp [hab.symm]
        · simp [hxa, hxb]
    rw [hsd, Finset.coe_singleton]
  · intro S _ hSne
    have heq :
        maximalsFinset S (elemTestOrder a b).rel =
          maximalsFinset S (elemTestOrderPlus a b hab).rel := by
      ext x
      simp only [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart,
        elemTestOrder_asym, elemTestOrderPlus_asym]
      constructor
      · rintro ⟨hxS, hmax⟩
        refine ⟨hxS, fun y hyS hy => ?_⟩
        rcases hy with hyE | ⟨hya, hxb⟩
        · exact hmax y hyS hyE
        · have hex : ∃ z ∈ S, z ≠ a ∧ z ≠ b := by
            by_contra hnone
            apply hSne
            ext w
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hwS
              by_contra hnot
              exact hnone ⟨w, hwS, not_or.mp hnot⟩
            · rintro (rfl | rfl)
              · exact hya ▸ hyS
              · exact hxb ▸ hxS
          rcases hex with ⟨z, hzS, hza, hzb⟩
          exact hmax z hzS ⟨⟨hza, hzb⟩, Or.inr hxb⟩
      · rintro ⟨hxS, hmax⟩
        exact ⟨hxS, fun y hyS hyE => hmax y hyS (Or.inl hyE)⟩
    rw [heq, symmDiff_self, Finset.bot_eq_empty, Finset.coe_empty, measureReal_empty]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- The top-difference semimetric `D` satisfies Axiom 2. -/
theorem topDiffDist_axiom2 {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] :
    Axiom2 (topDiffDist (X := X)) := by
  rw [axiom2_iff]
  intro a b hab
  rw [topDiffDist_def, topDiffSemimetric_elemTestOrder Measure.count hab,
    Measure.real, Measure.count_singleton, ENNReal.toReal_one]

private theorem insert_erase_two {X : Type*} [DecidableEq X] {S : Finset X} {a b : X}
    (ha : a ∈ S) (hb : b ∈ S) : insert b (insert a ((S.erase b).erase a)) = S := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases hxb : x = b
  · rw [hxb]; simp [hb]
  · by_cases hxa : x = a
    · rw [hxa]; simp [ha]
    · simp [hxb, hxa]

private theorem sum_measureReal_ite_singleton {X : Type*} [Fintype X]
    [MeasurableSpace X] (μ : Measure X) (b : X) (P : Finset X → Prop) [DecidablePred P]
    (f : Finset X → Finset X) (hf : ∀ S, f S = if P S then {b} else ∅) :
    (∑ S : Finset X, μ.real ((f S : Finset X) : Set X)) =
      ((Finset.univ.filter P).card : ℝ) * μ.real {b} := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero :
      (∑ S ∈ Finset.univ.filter (fun S => ¬ P S), μ.real ((f S : Finset X) : Set X)) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [hf S, ite_eq_right_iff.mpr (fun h => False.elim (hS.2 h)),
      Finset.coe_empty, measureReal_empty]
  rw [hzero, add_zero]
  have hpos :
      (∑ S ∈ Finset.univ.filter P, μ.real ((f S : Finset X) : Set X)) =
        ∑ _S ∈ Finset.univ.filter P, μ.real {b} := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_filter] at hS
    rw [hf S, ite_eq_left_iff.mpr (fun hn => False.elim (hn hS.2)), Finset.coe_singleton]
  rw [hpos, Finset.sum_const, nsmul_eq_mul]

private theorem card_pivotal_singleAdd {X : Type*} [Fintype X] [DecidableEq X]
    {R : AcyclicOrder X} {a b : X} (hab : a ≠ b) (hinc : Incomp R.asym a b) :
    (Finset.univ.filter (fun S : Finset X => a ∈ S ∧ b ∈ maximalsFinset S R.rel)).card =
      2 ^ (notStrictlyAboveCount b R - 1) := by
  have haN : a ∈ notStrictlyAboveFinset b R :=
    mem_notStrictlyAboveFinset.mpr ⟨hab, (incomp_iff.mp hinc).1⟩
  have hcard :
      ((notStrictlyAboveFinset b R).erase a).card = notStrictlyAboveCount b R - 1 := by
    rw [notStrictlyAboveCount_def, Finset.card_erase_of_mem haN]
  rw [← hcard, ← Finset.card_powerset]
  refine Finset.card_bij (fun S _ => (S.erase b).erase a) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter] at hS
    rcases mem_maximalsFinset.mp hS.2.2 with ⟨_, hmax⟩
    rw [Finset.mem_powerset]
    intro x hx
    simp only [Finset.mem_erase] at hx
    refine Finset.mem_erase.mpr ⟨hx.1, mem_notStrictlyAboveFinset.mpr ⟨hx.2.1, ?_⟩⟩
    rw [AcyclicOrder.asym_eq_asymPart]
    exact hmax x hx.2.2
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_filter] at hS₁ hS₂
    have hb₁ : b ∈ S₁ := (mem_maximalsFinset.mp hS₁.2.2).1
    have hb₂ : b ∈ S₂ := (mem_maximalsFinset.mp hS₂.2.2).1
    rw [← insert_erase_two hS₁.2.1 hb₁, ← insert_erase_two hS₂.2.1 hb₂, heq]
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨insert b (insert a T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self a T)
    · refine mem_maximalsFinset.mpr ⟨Finset.mem_insert_self b _, fun y hy => ?_⟩
      rw [← AcyclicOrder.asym_eq_asymPart]
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hyT
      · exact R.asym_irrefl _
      · exact (incomp_iff.mp hinc).1
      · exact (mem_notStrictlyAboveFinset.mp (Finset.erase_subset _ _ (hT hyT))).2
    · ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxa, hxb, rfl | rfl | hxT⟩
        · exact False.elim (hxb rfl)
        · exact False.elim (hxa rfl)
        · exact hxT
      · intro hxT
        have hxN := hT hxT
        rw [Finset.mem_erase, mem_notStrictlyAboveFinset] at hxN
        exact ⟨hxN.1, hxN.2.1, Or.inr (Or.inr hxT)⟩

private theorem card_pivotal_singleDel {X : Type*} [Fintype X] [DecidableEq X]
    {R : AcyclicOrder X} {a b : X} (hab : R.asym a b) :
    (Finset.univ.filter (fun S : Finset X =>
        a ∈ S ∧ b ∈ maximalsFinset S (singleDel R a b hab).rel)).card =
      2 ^ notStrictlyAboveCount b R := by
  rw [notStrictlyAboveCount_def, ← Finset.card_powerset]
  refine Finset.card_bij (fun S _ => (S.erase b).erase a) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter] at hS
    rcases mem_maximalsFinset.mp hS.2.2 with ⟨_, hmax⟩
    rw [Finset.mem_powerset]
    intro x hx
    simp only [Finset.mem_erase] at hx
    refine mem_notStrictlyAboveFinset.mpr ⟨hx.2.1, fun hxR => ?_⟩
    have hxR₀ : (singleDel R a b hab).asym x b :=
      (singleDel_asym_iff hab).mpr ⟨hxR, fun ⟨h1, _⟩ => hx.1 h1⟩
    rw [AcyclicOrder.asym_eq_asymPart] at hxR₀
    exact hmax x hx.2.2 hxR₀
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_filter] at hS₁ hS₂
    have hb₁ : b ∈ S₁ := (mem_maximalsFinset.mp hS₁.2.2).1
    have hb₂ : b ∈ S₂ := (mem_maximalsFinset.mp hS₂.2.2).1
    rw [← insert_erase_two hS₁.2.1 hb₁, ← insert_erase_two hS₂.2.1 hb₂, heq]
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨insert b (insert a T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self a T)
    · refine mem_maximalsFinset.mpr ⟨Finset.mem_insert_self b _, fun y hy => ?_⟩
      rw [← AcyclicOrder.asym_eq_asymPart, singleDel_asym_iff]
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hyT
      · exact fun h => R.asym_irrefl _ h.1
      · exact fun h => h.2 ⟨rfl, rfl⟩
      · exact fun h => (mem_notStrictlyAboveFinset.mp (hT hyT)).2 h.1
    · ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxa, hxb, rfl | rfl | hxT⟩
        · exact False.elim (hxb rfl)
        · exact False.elim (hxa rfl)
        · exact hxT
      · intro hxT
        have hxN := mem_notStrictlyAboveFinset.mp (hT hxT)
        exact ⟨fun h => hxN.2 (h ▸ hab), hxN.1, Or.inr (Or.inr hxT)⟩

/-- Every `μ`-top-difference semimetric satisfies Axiom 3. -/
theorem topDiffSemimetric_axiom3 {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) :
    Axiom3 (topDiffSemimetric μ) := by
  classical
  rw [axiom3_iff]
  constructor
  · intro R a b hab hinc hacyc
    rw [topDiffSemimetric_elemTestOrder μ hab, topDiffSemimetric_def,
      sum_measureReal_ite_singleton μ b
        (fun S => a ∈ S ∧ b ∈ maximalsFinset S R.rel)
        (fun S => symmDiff (maximalsFinset S R.rel)
          (maximalsFinset S (singleAdd R a b hab hinc hacyc).rel))
        (symmDiff_maximalsFinset_singleAdd hab hinc hacyc),
      card_pivotal_singleAdd hab hinc, Nat.cast_pow, Nat.cast_ofNat]
  · intro R a b hab
    rw [topDiffSemimetric_elemTestOrder μ (R.asym_ne hab), topDiffSemimetric_def,
      sum_measureReal_ite_singleton μ b
        (fun S => a ∈ S ∧ b ∈ maximalsFinset S (singleDel R a b hab).rel)
        (fun S => symmDiff (maximalsFinset S R.rel)
          (maximalsFinset S (singleDel R a b hab).rel))
        (symmDiff_maximalsFinset_singleDel hab),
      card_pivotal_singleDel hab, Nat.cast_pow, Nat.cast_ofNat]

/-- Every `μ`-top-difference semimetric satisfies Axiom 4. -/
theorem topDiffSemimetric_axiom4 {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) :
    Axiom4 (topDiffSemimetric μ) := by
  rw [axiom4_iff]
  intro R T h
  rw [topDiffSemimetric_def]
  apply Finset.sum_eq_zero
  intro S _
  rw [maximalsFinset_eq_of_asym_eq h, symmDiff_self, Finset.bot_eq_empty,
    Finset.coe_empty, measureReal_empty]

/-! ### Lemma 3.4: Independence of the Base Test Alternative -/

private abbrev pairTopRel {X : Type*} (u v b : X) (x y : X) : Prop :=
  x = y ∨ ((x ≠ u ∧ x ≠ v ∧ x ≠ b) ∧ (y = u ∨ y = v ∨ y = b))

private abbrev pairTopPlusRel {X : Type*} (u v b : X) (x y : X) : Prop :=
  x = y ∨ ((x ≠ u ∧ x ≠ v ∧ x ≠ b) ∧ (y = u ∨ y = v ∨ y = b)) ∨ ((x = u ∨ x = v) ∧ y = b)

private def pairTopOrder {X : Type*} (u v b : X) : AcyclicOrder X where
  rel := pairTopRel u v b
  refl := isReflRel_def.mpr fun _ => Or.inl rfl
  acyclic := by
    apply isAcyclic_of_trans
    rw [isTransRel_def]
    intro x y z hxy hyz
    rcases hxy with rfl | ⟨⟨hxu, hxv, hxb⟩, hyu | hyv | hyb⟩
    · exact hyz
    · rcases hyz with rfl | ⟨⟨hyu', _⟩, _⟩
      · exact Or.inr ⟨⟨hxu, hxv, hxb⟩, Or.inl hyu⟩
      · exact False.elim (hyu' hyu)
    · rcases hyz with rfl | ⟨⟨_, hyv', _⟩, _⟩
      · exact Or.inr ⟨⟨hxu, hxv, hxb⟩, Or.inr (Or.inl hyv)⟩
      · exact False.elim (hyv' hyv)
    · rcases hyz with rfl | ⟨⟨_, _, hyb'⟩, _⟩
      · exact Or.inr ⟨⟨hxu, hxv, hxb⟩, Or.inr (Or.inr hyb)⟩
      · exact False.elim (hyb' hyb)

private def pairTopPlusOrder {X : Type*} (u v b : X) (hub : u ≠ b) (hvb : v ≠ b) :
    AcyclicOrder X where
  rel := pairTopPlusRel u v b
  refl := isReflRel_def.mpr fun _ => Or.inl rfl
  acyclic := by
    apply isAcyclic_of_trans
    rw [isTransRel_def]
    intro x y z hxy hyz
    rcases hxy with rfl | ⟨⟨hxu, hxv, hxb⟩, hyu | hyv | hyb⟩ | ⟨hxuv, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨⟨hyu', _⟩, _⟩ | ⟨_, rfl⟩
      · exact Or.inr (Or.inl ⟨⟨hxu, hxv, hxb⟩, Or.inl hyu⟩)
      · exact False.elim (hyu' hyu)
      · exact Or.inr (Or.inl ⟨⟨hxu, hxv, hxb⟩, Or.inr (Or.inr rfl)⟩)
    · rcases hyz with rfl | ⟨⟨_, hyv', _⟩, _⟩ | ⟨_, rfl⟩
      · exact Or.inr (Or.inl ⟨⟨hxu, hxv, hxb⟩, Or.inr (Or.inl hyv)⟩)
      · exact False.elim (hyv' hyv)
      · exact Or.inr (Or.inl ⟨⟨hxu, hxv, hxb⟩, Or.inr (Or.inr rfl)⟩)
    · rcases hyz with rfl | ⟨⟨_, _, hyb'⟩, _⟩ | ⟨hyu | hyv, _⟩
      · exact Or.inr (Or.inl ⟨⟨hxu, hxv, hxb⟩, Or.inr (Or.inr hyb)⟩)
      · exact False.elim (hyb' hyb)
      · exact False.elim (hub (hyu.symm.trans hyb))
      · exact False.elim (hvb (hyv.symm.trans hyb))
    · rcases hyz with rfl | ⟨⟨_, _, hbb⟩, _⟩ | ⟨hbu | hbv, _⟩
      · exact Or.inr (Or.inr ⟨hxuv, rfl⟩)
      · exact False.elim (hbb rfl)
      · exact False.elim (hub hbu.symm)
      · exact False.elim (hvb hbv.symm)

@[simp]
private theorem pairTopOrder_rel {X : Type*} {u v b x y : X} :
    (pairTopOrder u v b).rel x y ↔ pairTopRel u v b x y := by rfl

@[simp]
private theorem pairTopPlusOrder_rel {X : Type*} {u v b x y : X} {hub : u ≠ b} {hvb : v ≠ b} :
    (pairTopPlusOrder u v b hub hvb).rel x y ↔ pairTopPlusRel u v b x y := by rfl

private theorem pairTopOrder_asym {X : Type*} {u v b x y : X} :
    (pairTopOrder u v b).asym x y ↔ (x ≠ u ∧ x ≠ v ∧ x ≠ b) ∧ (y = u ∨ y = v ∨ y = b) := by
  rw [AcyclicOrder.asym_iff, pairTopOrder_rel, pairTopOrder_rel]
  constructor
  · rintro ⟨rfl | h, hnot⟩
    · exact False.elim (hnot (Or.inl rfl))
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | ⟨⟨hyu, hyv, hyb⟩, _⟩)
    · rcases h.2 with rfl | rfl | rfl <;> simp_all
    · rcases h.2 with rfl | rfl | rfl <;> contradiction

private theorem pairTopPlusOrder_asym {X : Type*} {u v b x y : X}
    (hub : u ≠ b) (hvb : v ≠ b) :
    (pairTopPlusOrder u v b hub hvb).asym x y ↔
      ((x ≠ u ∧ x ≠ v ∧ x ≠ b) ∧ (y = u ∨ y = v ∨ y = b)) ∨ ((x = u ∨ x = v) ∧ y = b) := by
  rw [AcyclicOrder.asym_iff, pairTopPlusOrder_rel, pairTopPlusOrder_rel]
  constructor
  · rintro ⟨rfl | h, hnot⟩
    · exact False.elim (hnot (Or.inl rfl))
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | ⟨⟨hyu, hyv, hyb⟩, _⟩ | ⟨_, hyb⟩)
    · rcases h with ⟨⟨hxu, hxv, hxb⟩, rfl | rfl | rfl⟩ | ⟨rfl | rfl, hba⟩
      · exact hxu rfl
      · exact hxv rfl
      · exact hxb rfl
      · exact hub hba
      · exact hvb hba
    · rcases h with ⟨_, rfl | rfl | rfl⟩ | ⟨_, rfl⟩ <;> contradiction
    · rcases h with ⟨⟨_, _, hxb⟩, _⟩ | ⟨h1 | h2, _⟩
      · exact hxb hyb
      · exact hub (h1.symm.trans hyb)
      · exact hvb (h2.symm.trans hyb)

private theorem lemma_3_4_chain {X : Type*} [Fintype X]
    {d : AcyclicOrder X → AcyclicOrder X → ℝ} (h1 : Axiom1 d) (h3 : Axiom3 d)
    {u v b : X} (hub : u ≠ b) (hvb : v ≠ b) (huv : u ≠ v) :
    d (pairTopOrder u v b) (pairTopPlusOrder u v b hub hvb) =
      2 * d (elemTestOrder u b) (elemTestOrderPlus u b hub) +
        d (elemTestOrder v b) (elemTestOrderPlus v b hvb) := by
  classical
  have hinc_ub : Incomp (pairTopOrder u v b).asym u b := by
    rw [incomp_iff, pairTopOrder_asym, pairTopOrder_asym]
    exact ⟨fun h => h.1.1 rfl, fun h => h.1.2.2 rfl⟩
  have hrel_ub : Incomp (pairTopOrder u v b).rel u b := by
    rw [incomp_iff, pairTopOrder_rel, pairTopOrder_rel]
    refine ⟨?_, ?_⟩
    · rintro (h | h)
      · exact hub h
      · exact h.1.1 rfl
    · rintro (h | h)
      · exact hub h.symm
      · exact h.1.2.2 rfl
  have hinc_ub' : Incomp (asymPart (pairTopOrder u v b).rel) u b := by
    rw [← AcyclicOrder.asym_eq_asymPart]; exact hinc_ub
  have hsub₁ : ∀ x y, asymPart (rawSingleAdd (pairTopOrder u v b).rel u b) x y →
      asymPart (pairTopPlusOrder u v b hub hvb).rel x y := by
    intro x y hxy
    rw [asymPart_iff] at hxy
    simp only [rawSingleAdd_iff, hinc_ub', hrel_ub, true_and, not_true_eq_false, false_and,
      or_false, pairTopOrder_rel] at hxy
    rw [← AcyclicOrder.asym_eq_asymPart, pairTopPlusOrder_asym hub hvb]
    rcases hxy.1 with (rfl | hR') | ⟨rfl, rfl⟩
    · exact False.elim (hxy.2 (Or.inl (Or.inl rfl)))
    · exact Or.inl hR'
    · exact Or.inr ⟨Or.inl rfl, rfl⟩
  have hacyc₁ : IsAcyclic (rawSingleAdd (pairTopOrder u v b).rel u b) :=
    isAcyclic_of_subrel_asym hsub₁ (pairTopPlusOrder u v b hub hvb).acyclic
  let R₁ := singleAdd (pairTopOrder u v b) u b hub hinc_ub hacyc₁
  have hT_ub : (pairTopPlusOrder u v b hub hvb).asym u b := by
    rw [pairTopPlusOrder_asym hub hvb]
    exact Or.inr ⟨Or.inl rfl, rfl⟩
  have hstep₁ : OneStepPerturb (pairTopOrder u v b) R₁ (pairTopPlusOrder u v b hub hvb) :=
    OneStepPerturb.add u b hub hinc_ub hT_ub hacyc₁ rfl
  have hinc_vb : Incomp R₁.asym v b := by
    rw [incomp_iff]
    simp only [R₁, singleAdd_asym_iff, pairTopOrder_asym]
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨h1, _⟩)
      · exact h.1.2.1 rfl
      · exact huv h1.symm
    · rintro (h | ⟨_, h2⟩)
      · exact h.1.2.2 rfl
      · exact hvb h2
  have hrel_vb : Incomp R₁.rel v b := by
    rw [incomp_iff]
    simp only [R₁, singleAdd_rel_of_incomp hub hinc_ub hacyc₁ hrel_ub, pairTopOrder_rel]
    exact ⟨fun h => by
        rcases h with (rfl | h) | ⟨h1, _⟩
        · exact hvb rfl
        · exact h.1.2.1 rfl
        · exact huv h1.symm,
      fun h => by
        rcases h with (rfl | h) | ⟨_, h2⟩
        · exact hvb rfl
        · exact h.1.2.2 rfl
        · exact hvb h2⟩
  have hinc_vb' : Incomp (asymPart R₁.rel) v b := by
    rw [← AcyclicOrder.asym_eq_asymPart]; exact hinc_vb
  have hrawT : rawSingleAdd R₁.rel v b = (pairTopPlusOrder u v b hub hvb).rel := by
    funext x y
    rw [rawSingleAdd_iff]
    simp only [hinc_vb', hrel_vb, true_and, not_true_eq_false, false_and, or_false,
      R₁, singleAdd_rel_of_incomp hub hinc_ub hacyc₁ hrel_ub, pairTopOrder_rel,
      pairTopPlusOrder_rel]
    exact propext (by tauto)
  have hacyc₂ : IsAcyclic (rawSingleAdd R₁.rel v b) := by
    rw [hrawT]; exact (pairTopPlusOrder u v b hub hvb).acyclic
  have hT_eq : pairTopPlusOrder u v b hub hvb = singleAdd R₁ v b hvb hinc_vb hacyc₂ := by
    ext x y
    rw [singleAdd_rel_of_incomp hvb hinc_vb hacyc₂ hrel_vb]
    simp only [R₁, singleAdd_rel_of_incomp hub hinc_ub hacyc₁ hrel_ub, pairTopOrder_rel,
      pairTopPlusOrder_rel]
    tauto
  have hT_vb : (pairTopPlusOrder u v b hub hvb).asym v b := by
    rw [pairTopPlusOrder_asym hub hvb]
    exact Or.inr ⟨Or.inr rfl, rfl⟩
  have hstep₂ : OneStepPerturb R₁ (pairTopPlusOrder u v b hub hvb)
      (pairTopPlusOrder u v b hub hvb) :=
    OneStepPerturb.add v b hvb hinc_vb hT_vb hacyc₂ hT_eq
  have hN_R : notStrictlyAboveFinset b (pairTopOrder u v b) = {u, v} := by
    ext x
    simp only [mem_notStrictlyAboveFinset, Finset.mem_insert, Finset.mem_singleton,
      pairTopOrder_asym]
    constructor
    · rintro ⟨hxb, hnot⟩
      by_contra hnotuv
      push Not at hnotuv
      exact hnot ⟨⟨hnotuv.1, hnotuv.2, hxb⟩, Or.inr (Or.inr trivial)⟩
    · rintro (rfl | rfl)
      · exact ⟨hub, fun h => h.1.1 rfl⟩
      · exact ⟨hvb, fun h => h.1.2.1 rfl⟩
  have hN_R₁ : notStrictlyAboveFinset b R₁ = {v} := by
    ext x
    simp only [mem_notStrictlyAboveFinset, Finset.mem_singleton, R₁, singleAdd_asym_iff,
      pairTopOrder_asym]
    constructor
    · rintro ⟨hxb, hnot⟩
      by_contra hxv
      by_cases hxu : x = u
      · exact hnot (Or.inr ⟨hxu, trivial⟩)
      · exact hnot (Or.inl ⟨⟨hxu, hxv, hxb⟩, Or.inr (Or.inr trivial)⟩)
    · rintro rfl
      refine ⟨hvb, ?_⟩
      rintro (h | ⟨h1, _⟩)
      · exact h.1.2.1 rfl
      · exact huv h1.symm
  have hcount_R : notStrictlyAboveCount b (pairTopOrder u v b) = 2 := by
    rw [notStrictlyAboveCount_def, hN_R, Finset.card_pair huv]
  have hcount_R₁ : notStrictlyAboveCount b R₁ = 1 := by
    rw [notStrictlyAboveCount_def, hN_R₁, Finset.card_singleton]
  have hadd := axiom1'_iff.mp (axiom1_iff_axiom1'.mp h1) _ _ _ hstep₁
  have h3a := (axiom3_iff.mp h3).1 (pairTopOrder u v b) u b hub hinc_ub hacyc₁
  have h3b := (axiom3_iff.mp h3).1 R₁ v b hvb hinc_vb hacyc₂
  rw [hcount_R] at h3a
  rw [hcount_R₁, ← hT_eq] at h3b
  rw [hadd, h3a, h3b]
  norm_num

/-- Under a semimetric satisfying Axioms 1 and 3, `d(≿_{ab}, ≿_{ab}^+)` is independent of the
choice of `a ≠ b`. -/
theorem lemma_3_4 {X : Type*} [Fintype X] {d : AcyclicOrder X → AcyclicOrder X → ℝ}
    (_hd : IsSemimetric d) (h1 : Axiom1 d) (h3 : Axiom3 d) {a b c : X}
    (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c) :
    d (elemTestOrder a b) (elemTestOrderPlus a b hab) =
      d (elemTestOrder c b) (elemTestOrderPlus c b hcb) := by
  have heq₁ : pairTopOrder a c b = pairTopOrder c a b := by
    ext x y
    simp only [pairTopOrder_rel]
    tauto
  have heq₂ : pairTopPlusOrder a c b hab hcb = pairTopPlusOrder c a b hcb hab := by
    ext x y
    simp only [pairTopPlusOrder_rel]
    tauto
  have hfirst := lemma_3_4_chain h1 h3 hab hcb hac
  have hsecond := lemma_3_4_chain h1 h3 hcb hab hac.symm
  rw [← heq₁, ← heq₂] at hsecond
  linarith

/-! ### Characterization Theorems (Theorems 3.1 and 3.2) -/

private theorem elemTestOrder_dist_congr {X : Type*}
    {d : AcyclicOrder X → AcyclicOrder X → ℝ} {a a' b : X}
    (ha : a ≠ b) (ha' : a' ≠ b) (heq : a = a') :
    d (elemTestOrder a b) (elemTestOrderPlus a b ha) =
      d (elemTestOrder a' b) (elemTestOrderPlus a' b ha') := by
  subst heq
  rfl

private theorem inBetween_agree {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {d : AcyclicOrder X → AcyclicOrder X → ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    (h1 : Axiom1 d)
    (hstep : ∀ R R₀ T : AcyclicOrder X, OneStepPerturb R R₀ T → d R R₀ = topDiffSemimetric μ R R₀)
    {R R' T : AcyclicOrder X} (h : InBetween R R' T) :
    d R R' = topDiffSemimetric μ R R' := by
  rw [axiom1_iff] at h1
  rw [inBetween_iff] at h
  induction h using Relation.TransGen.head_induction_on with
  | single hs => exact hstep _ R' T hs
  | head hs htail ih =>
      have hs' := OneStepPerturb.of_inBetween_right hs (inBetween_iff.mpr htail)
      have hd1 := h1 _ _ R' (inBetween_of_oneStepPerturb hs')
      have hd2 :=
        axiom1_iff.mp (topDiffSemimetric_axiom1 μ) _ _ R' (inBetween_of_oneStepPerturb hs')
      have hs_eq := hstep _ _ T hs
      linarith

private theorem semimetric_eq_of_zero_endpoints {X : Type*}
    {d : AcyclicOrder X → AcyclicOrder X → ℝ} (hd : IsSemimetric d)
    {R₁ R₁' R₂ R₂' : AcyclicOrder X} (h1 : d R₁ R₁' = 0) (h2 : d R₂ R₂' = 0) :
    d R₁ R₂ = d R₁' R₂' := by
  have ht1 := hd.triangle R₁ R₁' R₂
  have ht2 := hd.triangle R₁' R₂' R₂
  have ht3 := hd.triangle R₁' R₁ R₂'
  have ht4 := hd.triangle R₁ R₂ R₂'
  rw [hd.symm R₂' R₂, h2, add_zero] at ht2
  rw [hd.symm R₁' R₁, h1, zero_add] at ht3
  linarith

/-- Representation theorem for semimetrics: for any nonempty finite set `X`, a semimetric `d` on
`𝔸(X)` satisfies Axioms 1, 3, and 4 if and only if `d = D^μ` for some finite measure `μ` on
`X`. -/
theorem theorem_3_1 {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (d : AcyclicOrder X → AcyclicOrder X → ℝ) :
    (IsSemimetric d ∧ Axiom1 d ∧ Axiom3 d ∧ Axiom4 d) ↔
      ∃ μ : Measure X, IsFiniteMeasure μ ∧
        ∀ R₁ R₂ : AcyclicOrder X, d R₁ R₂ = topDiffSemimetric μ R₁ R₂ := by
  constructor
  · rintro ⟨hd, h1, h3, h4⟩
    have hpos : 0 < Fintype.card X := Fintype.card_pos
    by_cases hcard : Fintype.card X = 1
    · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      refine ⟨0, inferInstance, fun R₁ R₂ => ?_⟩
      have hR : R₁ = R₂ := by
        ext x y
        rw [Subsingleton.elim x y]
        exact iff_of_true (isReflRel_def.mp R₁.refl y) (isReflRel_def.mp R₂.refl y)
      rw [hR, hd.self, (topDiffSemimetric_isSemimetric 0).self]
    · have hgt : 1 < Fintype.card X := Nat.lt_of_le_of_ne hpos (Ne.symm hcard)
      have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp hgt
      let pickNe (b : X) : {a : X // a ≠ b} :=
        ⟨Classical.choose (exists_ne b), Classical.choose_spec (exists_ne b)⟩
      let m (b : X) : ℝ :=
        d (elemTestOrder (pickNe b).1 b) (elemTestOrderPlus (pickNe b).1 b (pickNe b).2)
      have hm_eq : ∀ {a b : X} (hab : a ≠ b),
          d (elemTestOrder a b) (elemTestOrderPlus a b hab) = m b := by
        intro a b hab
        by_cases ha : a = (pickNe b).1
        · exact elemTestOrder_dist_congr hab (pickNe b).2 ha
        · exact lemma_3_4 hd h1 h3 hab (pickNe b).2 ha
      have hm_nonneg : ∀ b : X, 0 ≤ m b := fun b => hd.nonneg _ _
      let μ : Measure X := Measure.sum (fun b : X => ENNReal.ofReal (m b) • Measure.dirac b)
      have hμ_fin : IsFiniteMeasure μ := by
        refine ⟨?_⟩
        change Measure.sum (fun b : X => ENNReal.ofReal (m b) • Measure.dirac b) Set.univ < ⊤
        rw [Measure.sum_apply _ MeasurableSet.univ]
        simp only [smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, tsum_fintype]
        exact ENNReal.sum_lt_top.mpr fun b _ => ENNReal.ofReal_lt_top
      have hμ_sing : ∀ b : X, μ.real {b} = m b := by
        intro b
        rw [Measure.real]
        change (Measure.sum (fun c : X => ENNReal.ofReal (m c) • Measure.dirac c) {b}).toReal = m b
        rw [Measure.sum_apply _ (measurableSet_singleton b)]
        simp only [smul_apply, smul_eq_mul, tsum_fintype]
        rw [Finset.sum_eq_single b]
        · rw [Measure.dirac_apply_of_mem (Set.mem_singleton b), mul_one,
            ENNReal.toReal_ofReal (hm_nonneg b)]
        · intro c _ hcb
          rw [Measure.dirac_apply' _ (measurableSet_singleton b)]
          simp [hcb.symm]
        · intro h; exact False.elim (h (Finset.mem_univ b))
      have hstep : ∀ R R₀ T : AcyclicOrder X, OneStepPerturb R R₀ T →
          d R R₀ = topDiffSemimetric μ R R₀ := by
        intro R R₀ T h
        cases h with
        | add a b hab hinc _ hacyc hR₀ =>
            subst hR₀
            rw [(axiom3_iff.mp h3).1 R a b hab hinc hacyc,
              (axiom3_iff.mp (topDiffSemimetric_axiom3 μ)).1 R a b hab hinc hacyc,
              hm_eq hab, topDiffSemimetric_elemTestOrder μ hab, hμ_sing b]
        | del a b hab _ _ hR₀ =>
            subst hR₀
            rw [(axiom3_iff.mp h3).2 R a b hab,
              (axiom3_iff.mp (topDiffSemimetric_axiom3 μ)).2 R a b hab,
              hm_eq (R.asym_ne hab), topDiffSemimetric_elemTestOrder μ (R.asym_ne hab), hμ_sing b]
      have hsym_eq : ∀ R T : AcyclicOrder X, R.sym = T.sym →
          d R T = topDiffSemimetric μ R T := by
        intro R T hsym
        by_cases hRT : R = T
        · subst hRT; rw [hd.self, (topDiffSemimetric_isSemimetric μ).self]
        · exact inBetween_agree h1 hstep (theorem_2_2 hRT hsym)
      refine ⟨μ, hμ_fin, fun R₁ R₂ => ?_⟩
      have hsym12 : (asymStrip R₁).sym = (asymStrip R₂).sym := by
        funext x y
        exact propext ((asymStrip_sym R₁).trans (asymStrip_sym R₂).symm)
      have hasym1 : R₁.asym = (asymStrip R₁).asym := by
        funext x y; exact propext (asymStrip_asym).symm
      have hasym2 : R₂.asym = (asymStrip R₂).asym := by
        funext x y; exact propext (asymStrip_asym).symm
      have hd1 : d R₁ (asymStrip R₁) = 0 := axiom4_iff.mp h4 R₁ (asymStrip R₁) hasym1
      have hd2 : d R₂ (asymStrip R₂) = 0 := axiom4_iff.mp h4 R₂ (asymStrip R₂) hasym2
      have hD1 : topDiffSemimetric μ R₁ (asymStrip R₁) = 0 :=
        axiom4_iff.mp (topDiffSemimetric_axiom4 μ) R₁ (asymStrip R₁) hasym1
      have hD2 : topDiffSemimetric μ R₂ (asymStrip R₂) = 0 :=
        axiom4_iff.mp (topDiffSemimetric_axiom4 μ) R₂ (asymStrip R₂) hasym2
      rw [semimetric_eq_of_zero_endpoints hd hd1 hd2,
        semimetric_eq_of_zero_endpoints (topDiffSemimetric_isSemimetric μ) hD1 hD2,
        hsym_eq (asymStrip R₁) (asymStrip R₂) hsym12]
  · rintro ⟨μ, hμ, hd⟩
    have hfun : d = topDiffSemimetric μ := funext fun R₁ => funext fun R₂ => hd R₁ R₂
    subst hfun
    exact ⟨topDiffSemimetric_isSemimetric μ, topDiffSemimetric_axiom1 μ,
      topDiffSemimetric_axiom3 μ, topDiffSemimetric_axiom4 μ⟩

/-- Characterization of the counting-measure top-difference semimetric: for any nonempty finite
set `X`, a semimetric `d` on `𝔸(X)` satisfies Axioms 1–4 if and only if `d = D`. -/
theorem theorem_3_2 {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (d : AcyclicOrder X → AcyclicOrder X → ℝ) :
    (IsSemimetric d ∧ Axiom1 d ∧ Axiom2 d ∧ Axiom3 d ∧ Axiom4 d) ↔
      ∀ R₁ R₂ : AcyclicOrder X, d R₁ R₂ = topDiffDist R₁ R₂ := by
  constructor
  · rintro ⟨hd, h1, h2, h3, h4⟩ R₁ R₂
    have hpos : 0 < Fintype.card X := Fintype.card_pos
    by_cases hcard : Fintype.card X = 1
    · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      have hR : R₁ = R₂ := by
        ext x y
        rw [Subsingleton.elim x y]
        exact iff_of_true (isReflRel_def.mp R₁.refl y) (isReflRel_def.mp R₂.refl y)
      rw [hR, hd.self, topDiffDist_def, (topDiffSemimetric_isSemimetric Measure.count).self]
    · have hgt : 1 < Fintype.card X := Nat.lt_of_le_of_ne hpos (Ne.symm hcard)
      have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp hgt
      rcases (theorem_3_1 d).mp ⟨hd, h1, h3, h4⟩ with ⟨μ, hμ, hμ_eq⟩
      have hμ_sing : ∀ b : X, μ {b} = Measure.count {b} := by
        intro b
        rcases exists_ne b with ⟨a, hab⟩
        have hreal : μ.real {b} = 1 := by
          rw [← topDiffSemimetric_elemTestOrder μ hab, ← hμ_eq, axiom2_iff.mp h2 a b hab]
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ {b}), ← Measure.real, hreal,
          ENNReal.ofReal_one, Measure.count_singleton]
      have hμ_count : μ = Measure.count := by
        ext s _
        let F : Finset X := s.toFinite.toFinset
        have hsF : (F : Set X) = s := s.toFinite.coe_toFinset
        rw [← hsF]
        have hunion : (F : Set X) = ⋃ x ∈ F, ({x} : Set X) := by
          ext y; simp
        rw [hunion, measure_biUnion_finset _ (fun _ _ => measurableSet_singleton _),
          measure_biUnion_finset _ (fun _ _ => measurableSet_singleton _)]
        · exact Finset.sum_congr rfl fun b _ => hμ_sing b
        · intro x _ y _ hxy; simp [hxy]
        · intro x _ y _ hxy; simp [hxy]
      rw [hμ_eq R₁ R₂, hμ_count, ← topDiffDist_def]
  · intro hd
    have hfin : IsFiniteMeasure (Measure.count : Measure X) := by
      refine ⟨?_⟩
      rw [← Finset.coe_univ, Measure.count_apply_finset]
      exact ENNReal.natCast_lt_top _
    have hd' : ∀ R₁ R₂, d R₁ R₂ = topDiffSemimetric Measure.count R₁ R₂ :=
      fun R₁ R₂ => (hd R₁ R₂).trans (topDiffDist_def R₁ R₂)
    rcases (theorem_3_1 d).mpr ⟨Measure.count, hfin, hd'⟩ with ⟨hs, h1, h3, h4⟩
    have hfun : d = topDiffDist := funext fun R₁ => funext fun R₂ => hd R₁ R₂
    refine ⟨hs, h1, ?_, h3, h4⟩
    rw [hfun]
    exact topDiffDist_axiom2

end

end Papers.arxiv_2203_04418
