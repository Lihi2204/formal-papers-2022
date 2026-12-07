module

public import Papers.arxiv_2209_02507.GradedCosets
public import Papers.arxiv_2209_02507.CodimTwoSubBreadth
public import Papers.arxiv_2209_02507.SmallBreadth
public import Papers.arxiv_2209_02507.CentralizerReduction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Sharp Classification of Mixed Superbreadth `(1, 1)` Nilpotent Lie Superalgebras

This module formalizes the sharp form of Theorem 4.3 (`main.tex:834–880`) of Shamsaki, Niroomand,
and Ladra (`arXiv:2209.02507`), proved under standard Lean axioms:

- **Theorem 4.3 (`main.tex:834`, sharp form)**: A finite-dimensional nilpotent Lie superalgebra
  `(L, ℒ)` over a field of characteristic `≠ 2` has `b(L) = (1, 1)` if and only if
  `superdim [L, L] = (1, 1)`, or `superdim [L, L] = (1, 2)`, `quotSuperdim (Z(L)) = (2, 1)`, and
  `[w, w] = 0` for all `w ∈ L`.
- **Impossibility of literal Theorem 4.3(ii)**: `not_thm4_3_literal_branch_ii` proves that
  `superdim [L, L] = (1, 2)`, `quotSuperdim (Z(L)) = (1, 2)`, and `∀ w, [w, w] = 0` cannot hold
  simultaneously over a field of characteristic `≠ 2`.

## Main declarations

- `Papers.arxiv_2209_02507.hasSuperbreadth_one_one_iff`: Sharp Theorem 4.3 (`main.tex:834`).
- `Papers.arxiv_2209_02507.not_thm4_3_literal_branch_ii`: Refutation of the literal `(1, 2)`
  disjunct of Theorem 4.3(ii).

## Source correspondence

- `main.tex` (`arXiv:2209.02507`, Section 4, lines 834–880):
  Theorem 4.3 (`main.tex:834–880`).

## Formalization notes

- In `main.tex:838`, Theorem 4.3(ii) asks for `dim L / Z(L) = (1, 2)` together with `[w, w] = 0`
  for all `w ∈ L`, which forces `[L₀, L₀] = [L₁, L₁] = 0` and `(superdim [L, L]).1 = 0 ≠ 1` in
  characteristic `≠ 2` (`not_thm4_3_literal_branch_ii`). Conversely, `main.tex:863` erroneously
  dismisses `dim L / Z(L) = (2, 1)` and omits it from Theorem 4.3(ii); `hasSuperbreadth_one_one_iff`
  establishes the sharp classification with `(2, 1)`, and
  `Papers.arxiv_2209_02507.not_thm4_3_literal` constructs an explicit 6-dimensional realization
  over every field of characteristic `≠ 2`.
-/

public section

namespace Papers.arxiv_2209_02507

open LieSuperalgebra hiding Module Subalgebra
open Superalgebra
open scoped LieSuperalgebra

/-! ### Theorem 4.3 (`main.tex:834–880`): Sharp Superbreadth `(1, 1)` Classification -/

section Theorem4_3

private lemma bracket_skew_of_mem_zero_right {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {x : L} (hx : x ∈ ℒ 0) (y : L) : bracket ℒ y x = -bracket ℒ x y := by
  rw [bracket_skew_of_mem_zero_left ℒ hx y, neg_neg]

private lemma finrank_span_singleton_le' {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (x : L) : Module.finrank K ↥(K ∙ x) ≤ 1 :=
  (finrank_span_le_card _).trans (by simp)

variable {K L : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- The literal `(1, 2)` subcase of Theorem 4.3(ii) (`main.tex:838`) is impossible over any field
of characteristic `≠ 2`: `quotSuperdim (Z(L)) = (1, 2)` together with `[w, w] = 0` for all `w ∈ L`
forces `(superdim [L, L]).1 = 0 ≠ 1`. -/
theorem not_thm4_3_literal_branch_ii :
    ¬ (superdim ℒ (derivedSubmodule ℒ) = (1, 2) ∧
      quotSuperdim ℒ (centerSubmodule ℒ) = (1, 2) ∧
      ∀ w : L, bracket ℒ w w = 0) := by
  rintro ⟨hD12, hq12, hself⟩
  have h0 :=
    superdim_derived_fst_eq_zero_of_quotSuperdim_one_two_of_bracket_self_eq_zero ℒ hq12 hself
  rw [hD12] at h0; simp only at h0; omega

/-- **Theorem 4.3 (`main.tex:834`, sharp form)**: A finite-dimensional nilpotent Lie superalgebra
`(L, ℒ)` over a field of characteristic `≠ 2` has `b(L) = (1, 1)` if and only if
`superdim [L, L] = (1, 1)`, or `superdim [L, L] = (1, 2)`, `quotSuperdim (Z(L)) = (2, 1)`,
and `[w, w] = 0` for all `w ∈ L`. -/
theorem hasSuperbreadth_one_one_iff (hN : IsNilpotent ℒ) :
    HasSuperbreadth ℒ 1 1 ↔
      superdim ℒ (derivedSubmodule ℒ) = (1, 1) ∨
        (superdim ℒ (derivedSubmodule ℒ) = (1, 2) ∧
          quotSuperdim ℒ (centerSubmodule ℒ) = (2, 1) ∧
          ∀ w : L, bracket ℒ w w = 0) := by
  set D := derivedSubmodule ℒ
  set Z := centerSubmodule ℒ
  refine ⟨fun hb ↦ ?_, fun hdisj ↦ ?_⟩
  · have htot2 : totalBreadth ℒ = 2 := by simpa using hb.1
    have hD0_ne : D ⊓ ℒ 0 ≠ ⊥ := fun h0 ↦
      (by omega : (1 : ℕ) ≠ 0) (((hasSuperbreadth_iff ℒ).mp hb).2.1.mpr h0)
    have hD1_ne : D ⊓ ℒ 1 ≠ ⊥ := fun h1 ↦
      (by omega : (1 : ℕ) ≠ 0) (((hasSuperbreadth_iff ℒ).mp hb).2.2.mpr h1)
    have hsd1_pos : 1 ≤ (superdim ℒ D).1 := by
      have hne : (superdim ℒ D).1 ≠ 0 := fun h0 ↦
        hD0_ne ((derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero ℒ).mpr h0)
      omega
    have hsd2_pos : 1 ≤ (superdim ℒ D).2 := by
      have hne : (superdim ℒ D).2 ≠ 0 := fun h0 ↦
        hD1_ne ((derived_inf_one_eq_bot_iff_superdim_snd_eq_zero ℒ).mpr h0)
      omega
    have hsd_sum : (superdim ℒ D).1 + (superdim ℒ D).2 = Module.finrank K D :=
      superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
    have h11_of_le2 (hle2 : Module.finrank K D ≤ 2) : superdim ℒ D = (1, 1) :=
      Prod.ext (by omega) (by omega)
    rcases exists_isMaximalAbelianIdeal ℒ with ⟨A, hA⟩
    have hA_le2 : subTotalBreadth ℒ A ≤ 2 := htot2 ▸ subTotalBreadth_le_totalBreadth ℒ A
    rcases (by omega : subTotalBreadth ℒ A = 0 ∨ subTotalBreadth ℒ A = 1 ∨
        subTotalBreadth ℒ A = 2) with hbA0 | hbA1 | hbA2
    · exact False.elim (not_hasSuperbreadth_one_one_of_subSuperbreadth_zero ℒ hN hA
        ⟨hb, hasSubSuperbreadth_zero_zero_of_subTotalBreadth_eq_zero ℒ hbA0⟩)
    · have hcase_lz3 : Module.finrank K (L ⧸ Z) ≤ 3 ∨ superdim ℒ D = (1, 1) := by
        rcases bracketSubmodule_top_inf_or_two_le_quot_centralizer_of_subTotalBreadth_eq_one
            ℒ hA.1.isGradedSubmodule hbA1 with h0 | h1b | hC2
        · rcases pr3_14 ℒ hN hA hb
              (hasSubSuperbreadth_left_zero_of_inf_zero_eq_bot ℒ hA.1.isGradedSubmodule
                hbA1 (by omega) h0) rfl
            with ⟨_, hLZ3⟩ | hD11
          · exact Or.inl hLZ3
          · exact Or.inr hD11
        · rcases pr3_14 ℒ hN hA hb
              (hasSubSuperbreadth_right_zero_of_inf_one_eq_bot ℒ hA.1.isGradedSubmodule
                hbA1 (by omega) h1b) rfl
            with ⟨_, hLZ3⟩ | hD11
          · exact Or.inl hLZ3
          · exact Or.inr hD11
        · rcases prr3_10 ℒ hN hA htot2 hbA1 hC2 with hder | ⟨_, hLZ3⟩
          · exact Or.inr (superdim_derivedSubmodule_of_finrank_eq_two ℒ hb (by norm_num) hder)
          · exact Or.inl hLZ3.le
      rcases hcase_lz3 with hLZ3 | hD11
      · obtain ⟨p, q, hq_eq, hq_sum⟩ :
            ∃ p q : ℕ, quotSuperdim ℒ Z = (p, q) ∧ p + q = Module.finrank K (L ⧸ Z) :=
          ⟨(quotSuperdim ℒ Z).1, (quotSuperdim ℒ Z).2, Prod.ext rfl rfl,
            quotSuperdim_add_eq_finrank_quotient ℒ (isGradedSubmodule_centerSubmodule ℒ)⟩
        rcases exists_homogeneous_coset_basis ℒ Z hq_eq with
          ⟨u, v, hu0, hv1, _, _, hrep⟩
        have hLZ2 : 2 ≤ p + q := by
          by_contra hlt
          have hle1 : Module.finrank K D ≤ 1 := by
            rcases (by omega : (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1)) with
              ⟨hp0, hq0⟩ | ⟨hp1, hq0⟩ | ⟨hp0, hq1⟩
            · have hDbot : D ≤ ⊥ := by
                rw [derivedSubmodule_le_iff]; intro x y
                rcases hrep x with ⟨zx, ax, bx, hzx, rfl⟩
                rcases hrep y with ⟨zy, ay, by_, hzy, rfl⟩
                rw [bracket_coset_decomp ℒ u v hzx hzy]; subst hp0 hq0; simp
              exact (Submodule.finrank_mono hDbot).trans (by simp)
            · have hD0 : D ≤ ⊥ := by
                rw [derivedSubmodule_le_iff]; intro x y
                rcases hrep x with ⟨zx, ax, bx, hzx, rfl⟩
                rcases hrep y with ⟨zy, ay, by_, hzy, rfl⟩
                rw [bracket_coset_decomp ℒ u v hzx hzy]; subst hp1 hq0
                simp [bracket_self_eq_zero_of_mem_zero' ℒ (hu0 0)]
              exact (Submodule.finrank_mono hD0).trans (by simp)
            · have hD1 : D ≤ (K ∙ bracket ℒ (v ⟨0, by omega⟩) (v ⟨0, by omega⟩)) := by
                rw [derivedSubmodule_le_iff]; intro x y
                rcases hrep x with ⟨zx, ax, bx, hzx, rfl⟩
                rcases hrep y with ⟨zy, ay, by_, hzy, rfl⟩
                rw [bracket_coset_decomp ℒ u v hzx hzy]; subst hp0 hq1
                simp only [Fin.sum_univ_zero, Fin.sum_univ_one, zero_add]
                exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
              exact (Submodule.finrank_mono hD1).trans ((finrank_span_le_card _).trans (by simp))
          omega
        have h_all_even (hD_le0 : D ≤ ℒ 0) : False := by
          apply hD1_ne; rw [eq_bot_iff]; intro x ⟨hxD, hx1⟩
          exact (Submodule.mem_bot K).mpr (eq_zero_of_mem_of_mem_add_one ℒ (hD_le0 hxD) hx1)
        have hq0_even (hq0 : q = 0) : False := by
          apply h_all_even; rw [derivedSubmodule_le_iff]; intro x y
          rcases hrep x with ⟨zx, ax, bx, hzx, rfl⟩
          rcases hrep y with ⟨zy, ay, by_, hzy, rfl⟩
          rw [bracket_coset_decomp ℒ u v hzx hzy]; subst hq0
          simp only [Fin.sum_univ_zero, Finset.sum_const_zero, add_zero]
          exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun i' _ ↦
            (ℒ 0).smul_mem _ (by simpa using bracket_mem_grading (hu0 i) (hu0 i'))
        have hp0_even (hp0 : p = 0) : False := by
          apply h_all_even; rw [derivedSubmodule_le_iff]; intro x y
          rcases hrep x with ⟨zx, ax, bx, hzx, rfl⟩
          rcases hrep y with ⟨zy, ay, by_, hzy, rfl⟩
          rw [bracket_coset_decomp ℒ u v hzx hzy]; subst hp0
          simp only [Fin.sum_univ_zero, Finset.sum_const_zero, zero_add]
          exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun j' _ ↦
            (ℒ 0).smul_mem _ (by
              simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
                bracket_mem_grading (hv1 j) (hv1 j'))
        have hpq_cases : (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨
            (p = 3 ∧ q = 0) ∨ (p = 0 ∧ q = 3) ∨ (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2) := by omega
        rcases hpq_cases with ⟨_, hq0⟩ | ⟨hp0, _⟩ | ⟨hp1, hq1⟩ |
            ⟨_, hq0⟩ | ⟨hp0, _⟩ | ⟨hp2, hq1⟩ | ⟨hp1, hq2⟩
        · exact False.elim (hq0_even hq0)
        · exact False.elim (hp0_even hp0)
        · subst hp1 hq1
          have hle2 : Module.finrank K D ≤ 2 := (Submodule.finrank_mono (by
            rw [derivedSubmodule_le_iff]; intro x y
            rcases hrep x with ⟨zx, ax, bx, hzx, rfl⟩
            rcases hrep y with ⟨zy, ay, by_, hzy, rfl⟩
            rw [bracket_coset_decomp ℒ u v hzx hzy]
            simp only [Fin.sum_univ_one, bracket_self_eq_zero_of_mem_zero' ℒ (hu0 0),
              smul_zero, zero_add, bracket_skew_of_mem_zero_right ℒ (hu0 0) (v 0)]
            have heq : (ax 0 * by_ 0) • bracket ℒ (u 0) (v 0) +
                (bx 0 * ay 0) • (-bracket ℒ (u 0) (v 0)) +
                (bx 0 * by_ 0) • bracket ℒ (v 0) (v 0) =
                (ax 0 * by_ 0 - bx 0 * ay 0) • bracket ℒ (u 0) (v 0) +
                (bx 0 * by_ 0) • bracket ℒ (v 0) (v 0) := by module
            rw [heq]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) :
              D ≤ Submodule.span K ({bracket ℒ (u 0) (v 0), bracket ℒ (v 0) (v 0)} : Set L))).trans
            (finrank_span_pair_le (K := K) _ _)
          exact Or.inl (h11_of_le2 hle2)
        · exact False.elim (hq0_even hq0)
        · exact False.elim (hp0_even hp0)
        · subst hp2 hq1
          have hq21 : quotSuperdim ℒ Z = (2, 1) := hq_eq
          let v₁ := u 0; let v₂ := u 1; let v₃ := v 0
          have hv₁0 : v₁ ∈ ℒ 0 := hu0 0; have hv₂0 : v₂ ∈ ℒ 0 := hu0 1
          have hv₃1 : v₃ ∈ ℒ 1 := hv1 0
          let w₀₁ := bracket ℒ v₁ v₂; let w₀₂ := bracket ℒ v₃ v₃
          let w₁₁ := bracket ℒ v₁ v₃; let w₁₂ := bracket ℒ v₂ v₃
          have hw₀₁ : w₀₁ ∈ ℒ 0 := by simpa using bracket_mem_grading hv₁0 hv₂0
          have hw₀₂ : w₀₂ ∈ ℒ 0 := by
            simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using bracket_mem_grading hv₃1 hv₃1
          have hw₁₁ : w₁₁ ∈ ℒ 1 := by simpa using bracket_mem_grading hv₁0 hv₃1
          have hw₁₂ : w₁₂ ∈ ℒ 1 := by simpa using bracket_mem_grading hv₂0 hv₃1
          have hD_sup : D ≤ Submodule.span K ({w₀₁, w₀₂} : Set L) ⊔
              Submodule.span K ({w₁₁, w₁₂} : Set L) := by
            rw [derivedSubmodule_le_iff]; intro x y
            rcases hrep x with ⟨zx, ax, bx, hzx, rfl⟩
            rcases hrep y with ⟨zy, ay, by_, hzy, rfl⟩
            rw [bracket_coset_decomp ℒ u v hzx hzy]
            simp only [Fin.sum_univ_two, Fin.sum_univ_one,
              bracket_self_eq_zero_of_mem_zero' ℒ (hu0 0),
              bracket_self_eq_zero_of_mem_zero' ℒ (hu0 1),
              bracket_skew_of_mem_zero_right ℒ (hu0 0) (u 1),
              bracket_skew_of_mem_zero_right ℒ (hu0 0) (v 0),
              bracket_skew_of_mem_zero_right ℒ (hu0 1) (v 0),
              smul_zero, zero_add, add_zero]
            have heq : ((ax 0 * ay 1) • w₀₁ + (ax 1 * ay 0) • (-w₀₁)) +
                ((ax 0 * by_ 0) • w₁₁ + (ax 1 * by_ 0) • w₁₂) +
                ((bx 0 * ay 0) • (-w₁₁) + (bx 0 * ay 1) • (-w₁₂)) +
                (bx 0 * by_ 0) • w₀₂ =
                ((ax 0 * ay 1 - ax 1 * ay 0) • w₀₁ + (bx 0 * by_ 0) • w₀₂) +
                ((ax 0 * by_ 0 - bx 0 * ay 0) • w₁₁ + (ax 1 * by_ 0 - bx 0 * ay 1) • w₁₂) := by
              module
            change ((ax 0 * ay 1) • w₀₁ + (ax 1 * ay 0) • (-w₀₁)) +
                ((ax 0 * by_ 0) • w₁₁ + (ax 1 * by_ 0) • w₁₂) +
                ((bx 0 * ay 0) • (-w₁₁) + (bx 0 * ay 1) • (-w₁₂)) +
                (bx 0 * by_ 0) • w₀₂ ∈ _
            rw [heq]
            exact Submodule.add_mem_sup
              (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          rcases graded_inf_le_of_le_sup ℒ
              (Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> assumption))
              (Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> assumption)) hD_sup with
            ⟨hD0_le, hD1_le⟩
          have hsd2_le2 : (superdim ℒ D).2 ≤ 2 :=
            (Submodule.finrank_mono hD1_le).trans (finrank_span_pair_le (K := K) _ _)
          by_cases hw02 : w₀₂ = 0
          · have hself : ∀ w : L, bracket ℒ w w = 0 := fun w ↦ by
              rcases hrep w with ⟨zw, aw, bw, hzw, rfl⟩
              rw [bracket_coset_decomp ℒ u v hzw hzw]
              simp only [Fin.sum_univ_two, Fin.sum_univ_one,
                bracket_self_eq_zero_of_mem_zero' ℒ (hu0 0),
                bracket_self_eq_zero_of_mem_zero' ℒ (hu0 1),
                bracket_skew_of_mem_zero_right ℒ (hu0 0) (u 1),
                bracket_skew_of_mem_zero_right ℒ (hu0 0) (v 0),
                bracket_skew_of_mem_zero_right ℒ (hu0 1) (v 0),
                smul_zero, zero_add, add_zero]
              change ((aw 0 * aw 1) • w₀₁ + (aw 1 * aw 0) • (-w₀₁)) +
                ((aw 0 * bw 0) • w₁₁ + (aw 1 * bw 0) • w₁₂) +
                ((bw 0 * aw 0) • (-w₁₁) + (bw 0 * aw 1) • (-w₁₂)) +
                (bw 0 * bw 0) • w₀₂ = 0
              rw [hw02]; module
            have hsd1_eq1 : (superdim ℒ D).1 = 1 := by
              have hle1 : (superdim ℒ D).1 ≤ 1 := (Submodule.finrank_mono (hD0_le.trans (by
                rw [hw02, Set.pair_comm, Submodule.span_insert_zero]))).trans
                (finrank_span_singleton_le' _)
              omega
            rcases (by omega : (superdim ℒ D).2 = 1 ∨ (superdim ℒ D).2 = 2) with h2_1 | h2_2
            · exact Or.inl (Prod.ext hsd1_eq1 h2_1)
            · exact Or.inr ⟨Prod.ext hsd1_eq1 h2_2, hq21, hself⟩
          · have hw11_12_ne : w₁₁ ≠ 0 ∨ w₁₂ ≠ 0 := by
              by_contra hall; push Not at hall
              exact hD1_ne (eq_bot_iff.mpr (hD1_le.trans (by simp [hall.1, hall.2])))
            have h_sp12_le1 : Module.finrank K ↥(Submodule.span K ({w₁₁, w₁₂} : Set L)) ≤ 1 := by
              have hdisj_sp : Submodule.span K ({w₁₁, w₁₂} : Set L) ⊓ (K ∙ w₀₂) = ⊥ := by
                rw [eq_bot_iff]; intro x ⟨hx1, hx0⟩
                have hx1' : x ∈ ℒ 1 := (Submodule.span_le.mpr (by
                  rintro z (rfl | rfl) <;> assumption)) hx1
                have hx0' : x ∈ ℒ 0 := (Submodule.span_singleton_le_iff_mem _ _).mpr hw₀₂ hx0
                exact (Submodule.mem_bot K).mpr (eq_zero_of_mem_of_mem_add_one ℒ hx0' hx1')
              have hsup_le : Submodule.span K ({w₁₁, w₁₂} : Set L) ⊔ (K ∙ w₀₂) ≤
                  LinearMap.range (ad ℒ v₃) :=
                sup_le (Submodule.span_le.mpr (by
                  rintro x (rfl | rfl)
                  · exact ⟨-v₁, by
                      rw [ad_apply, map_neg, bracket_skew_of_mem_zero_right ℒ hv₁0 v₃, neg_neg]⟩
                  · exact ⟨-v₂, by
                      rw [ad_apply, map_neg, bracket_skew_of_mem_zero_right ℒ hv₂0 v₃, neg_neg]⟩))
                  ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨v₃, rfl⟩)
              have hfr_sup := Submodule.finrank_sup_add_finrank_inf_eq
                (Submodule.span K ({w₁₁, w₁₂} : Set L)) (K ∙ w₀₂)
              rw [hdisj_sp, finrank_bot, add_zero, finrank_span_singleton hw02] at hfr_sup
              have hle2 : elemBreadth ℒ v₃ ≤ 2 := htot2 ▸ elemBreadth_le_totalBreadth ℒ v₃
              rw [elemBreadth_def] at hle2
              have hm := Submodule.finrank_mono hsup_le; omega
            have h_sp01_le1 : Module.finrank K ↥(Submodule.span K ({w₀₁, w₀₂} : Set L)) ≤ 1 := by
              by_contra hgt1
              have hli0 : LinIndep2 (K := K) w₀₁ w₀₂ := by
                refine linIndep2_of_ne_zero_not_mem_span ?_ (fun hm ↦ hgt1 ?_)
                · intro h0; apply hgt1
                  rw [h0, Submodule.span_insert_zero]
                  exact finrank_span_singleton_le' _
                · have hsp_eq : Submodule.span K ({w₀₁, w₀₂} : Set L) = K ∙ w₀₁ := by
                    rw [Submodule.span_insert, sup_eq_left]
                    exact (Submodule.span_singleton_le_iff_mem _ _).mpr hm
                  rw [hsp_eq]; exact finrank_span_singleton_le' _
              have h_contra_idx (va vb : L) (hva0 : va ∈ ℒ 0) (hvb0 : vb ∈ ℒ 0)
                  (wa wb : L) (hwa1 : wa ∈ ℒ 1) (hwb1 : wb ∈ ℒ 1) (hwa_ne : wa ≠ 0)
                  (hva_v3 : bracket ℒ va v₃ = wa) (hvb_v3 : bracket ℒ vb v₃ = wb)
                  (hvab : bracket ℒ va vb ∈ (K ∙ w₀₁)) (hvab_ne : bracket ℒ va vb ≠ 0) : False := by
                have hm1 : wa ∈ LinearMap.range (ad ℒ (va + v₃)) := ⟨-va, by
                  simp only [ad_apply, map_add, LinearMap.add_apply, map_neg]
                  rw [bracket_self_eq_zero_of_mem_zero' ℒ hva0,
                    bracket_skew_of_mem_zero_right ℒ hva0 v₃, hva_v3]; module⟩
                have hm2 : wa + w₀₂ ∈ LinearMap.range (ad ℒ (va + v₃)) := ⟨v₃, by
                  rw [ad_apply, map_add, LinearMap.add_apply, hva_v3]⟩
                have hm3 : bracket ℒ va vb - wb ∈ LinearMap.range (ad ℒ (va + v₃)) := ⟨vb, by
                  rw [ad_apply, map_add, LinearMap.add_apply,
                    bracket_skew_of_mem_zero_right ℒ hvb0 v₃, hvb_v3, sub_eq_add_neg]⟩
                have hli3 : LinIndep3 (K := K) wa (wa + w₀₂) (bracket ℒ va vb - wb) :=
                  LinIndep3.mk fun a b c habc ↦ by
                    have hp0 := congrArg (proj ℒ 0) habc
                    have hbr_0 : bracket ℒ va vb ∈ ℒ 0 :=
                      (Submodule.span_singleton_le_iff_mem _ _).mpr hw₀₁ hvab
                    simp only [sub_eq_add_neg, map_add, map_neg, map_smul, map_zero,
                      proj_of_mem_ne ℒ hwa1 (by decide : (1 : ZMod 2) ≠ 0),
                      proj_of_mem_same ℒ hw₀₂, proj_of_mem_same ℒ hbr_0,
                      proj_of_mem_ne ℒ hwb1 (by decide : (1 : ZMod 2) ≠ 0),
                      smul_zero, neg_zero, zero_add, add_zero] at hp0
                    rcases Submodule.mem_span_singleton.mp hvab with ⟨r, hr⟩
                    rw [← hr, smul_smul] at hp0
                    rcases hli0.elim (a := c * r) (b := b) (by simpa [add_comm] using hp0) with
                      ⟨hcr, hb0⟩
                    have hc0 : c = 0 := by
                      rcases mul_eq_zero.mp hcr with hc0 | hr0
                      · exact hc0
                      · exfalso; apply hvab_ne; rw [← hr, hr0, zero_smul]
                    simp only [hb0, hc0, zero_smul, add_zero] at habc
                    exact ⟨(smul_eq_zero.mp habc).resolve_right hwa_ne, hb0, hc0⟩
                exact three_le_totalBreadth_of_mem_range ℒ htot2 hm1 hm2 hm3 hli3
              rcases hw11_12_ne with hw11_ne | hw12_ne
              · exact h_contra_idx v₁ v₂ hv₁0 hv₂0 w₁₁ w₁₂ hw₁₁ hw₁₂ hw11_ne rfl rfl
                  (Submodule.mem_span_singleton_self w₀₁)
                  (fun h0 ↦ by
                    rcases hli0.elim (a := 1) (b := 0) (by simpa [w₀₁] using h0) with ⟨h1, _⟩
                    exact one_ne_zero h1)
              · exact h_contra_idx v₂ v₁ hv₂0 hv₁0 w₁₂ w₁₁ hw₁₂ hw₁₁ hw12_ne rfl rfl
                  (Submodule.mem_span_singleton.mpr
                    ⟨-1, by simp [w₀₁, bracket_skew_of_mem_zero_right ℒ hv₁0 v₂]⟩)
                  (fun h0 ↦ by
                    rw [bracket_skew_of_mem_zero_right ℒ hv₁0 v₂, neg_eq_zero] at h0
                    rcases hli0.elim (a := 1) (b := 0) (by simpa [w₀₁] using h0) with ⟨h1, _⟩
                    exact one_ne_zero h1)
            have h1 := (Submodule.finrank_mono hD0_le).trans h_sp01_le1
            have h2 := (Submodule.finrank_mono hD1_le).trans h_sp12_le1
            rw [← superdim_fst] at h1; rw [← superdim_snd] at h2
            exact Or.inl (h11_of_le2 (by omega))
        · subst hp1 hq2
          let v₁ := u 0; let v₂ := v 0; let v₃ := v 1
          have hv₁0 : v₁ ∈ ℒ 0 := hu0 0
          have hv₂1 : v₂ ∈ ℒ 1 := hv1 0; have hv₃1 : v₃ ∈ ℒ 1 := hv1 1
          let s₁ := bracket ℒ v₂ v₂; let s₂ := bracket ℒ v₃ v₃; let s₃ := bracket ℒ v₂ v₃
          let w₁ := bracket ℒ v₁ v₂; let w₂ := bracket ℒ v₁ v₃
          have hs₁ : s₁ ∈ ℒ 0 := by
            simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using bracket_mem_grading hv₂1 hv₂1
          have hs₂ : s₂ ∈ ℒ 0 := by
            simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using bracket_mem_grading hv₃1 hv₃1
          have hs₃ : s₃ ∈ ℒ 0 := by
            simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using bracket_mem_grading hv₂1 hv₃1
          have hw₁ : w₁ ∈ ℒ 1 := by simpa using bracket_mem_grading hv₁0 hv₂1
          have hw₂ : w₂ ∈ ℒ 1 := by simpa using bracket_mem_grading hv₁0 hv₃1
          have hD_sup : D ≤ Submodule.span K ({s₁, s₂, s₃} : Set L) ⊔
              Submodule.span K ({w₁, w₂} : Set L) := by
            rw [derivedSubmodule_le_iff]; intro x y
            rcases hrep x with ⟨zx, ax, bx, hzx, rfl⟩
            rcases hrep y with ⟨zy, ay, by_, hzy, rfl⟩
            rw [bracket_coset_decomp ℒ u v hzx hzy]
            simp only [Fin.sum_univ_one, Fin.sum_univ_two,
              bracket_self_eq_zero_of_mem_zero' ℒ (hu0 0),
              bracket_skew_of_mem_zero_right ℒ (hu0 0) (v 0),
              bracket_skew_of_mem_zero_right ℒ (hu0 0) (v 1),
              bracket_odd_comm ℒ (hv1 0) (hv1 1),
              smul_zero, zero_add]
            have heq : ((ax 0 * by_ 0) • w₁ + (ax 0 * by_ 1) • w₂) +
                ((bx 0 * ay 0) • (-w₁) + (bx 1 * ay 0) • (-w₂)) +
                (((bx 0 * by_ 0) • s₁ + (bx 0 * by_ 1) • s₃) +
                 ((bx 1 * by_ 0) • s₃ + (bx 1 * by_ 1) • s₂)) =
                ((bx 0 * by_ 0) • s₁ + (bx 1 * by_ 1) • s₂ +
                 (bx 0 * by_ 1 + bx 1 * by_ 0) • s₃) +
                ((ax 0 * by_ 0 - bx 0 * ay 0) • w₁ + (ax 0 * by_ 1 - bx 1 * ay 0) • w₂) := by
              module
            change ((ax 0 * by_ 0) • w₁ + (ax 0 * by_ 1) • w₂) +
                ((bx 0 * ay 0) • (-w₁) + (bx 1 * ay 0) • (-w₂)) +
                (((bx 0 * by_ 0) • s₁ + (bx 0 * by_ 1) • s₃) +
                 ((bx 1 * by_ 0) • s₃ + (bx 1 * by_ 1) • s₂)) ∈ _
            rw [heq]
            exact Submodule.add_mem_sup
              (Submodule.add_mem _ (Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          rcases graded_inf_le_of_le_sup ℒ
              (Submodule.span_le.mpr (by rintro z (rfl | rfl | rfl) <;> assumption))
              (Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> assumption)) hD_sup with
            ⟨hD0_le, hD1_le⟩
          have h_ad_bound (x a b c : L) (ha0 : a ∈ ℒ 0) (hb0 : b ∈ ℒ 0) (hc1 : c ∈ ℒ 1)
              (hma : a ∈ LinearMap.range (ad ℒ x)) (hmb : b ∈ LinearMap.range (ad ℒ x))
              (hmc : c ∈ LinearMap.range (ad ℒ x)) :
              Module.finrank K ↥(Submodule.span K ({a, b} : Set L)) +
                Module.finrank K ↥(K ∙ c) ≤ 2 := by
            have hdisj_sp : Submodule.span K ({a, b} : Set L) ⊓ (K ∙ c) = ⊥ := by
              rw [eq_bot_iff]; intro z ⟨hz0, hz1⟩
              have hz0' : z ∈ ℒ 0 := (Submodule.span_le.mpr (by
                rintro y (rfl | rfl) <;> assumption)) hz0
              have hz1' : z ∈ ℒ 1 := (Submodule.span_singleton_le_iff_mem _ _).mpr hc1 hz1
              exact (Submodule.mem_bot K).mpr (eq_zero_of_mem_of_mem_add_one ℒ hz0' hz1')
            have hsup_le : Submodule.span K ({a, b} : Set L) ⊔ (K ∙ c) ≤
                LinearMap.range (ad ℒ x) :=
              sup_le (Submodule.span_le.mpr (by rintro y (rfl | rfl) <;> assumption))
                ((Submodule.span_singleton_le_iff_mem _ _).mpr hmc)
            have hfr := Submodule.finrank_sup_add_finrank_inf_eq
              (Submodule.span K ({a, b} : Set L)) (K ∙ c)
            rw [hdisj_sp, finrank_bot, add_zero] at hfr
            have hle2 : elemBreadth ℒ x ≤ 2 := htot2 ▸ elemBreadth_le_totalBreadth ℒ x
            rw [elemBreadth_def] at hle2
            have hm := Submodule.finrank_mono hsup_le; omega
          have hb_v2 := h_ad_bound v₂ s₁ s₃ w₁ hs₁ hs₃ hw₁ ⟨v₂, rfl⟩ ⟨v₃, rfl⟩
            ⟨-v₁, by
              rw [ad_apply, map_neg, bracket_skew_of_mem_zero_right ℒ hv₁0 v₂, neg_neg]⟩
          have hb_v3 := h_ad_bound v₃ s₂ s₃ w₂ hs₂ hs₃ hw₂ ⟨v₃, rfl⟩
            ⟨v₂, by rw [ad_apply, bracket_odd_comm ℒ hv₂1 hv₃1]⟩
            ⟨-v₁, by
              rw [ad_apply, map_neg, bracket_skew_of_mem_zero_right ℒ hv₁0 v₃, neg_neg]⟩
          have hb_v23 := h_ad_bound (v₂ + v₃) (s₁ + s₃) (s₂ + s₃) (w₁ + w₂)
            ((ℒ 0).add_mem hs₁ hs₃) ((ℒ 0).add_mem hs₂ hs₃) ((ℒ 1).add_mem hw₁ hw₂)
            ⟨v₂, by simp only [ad_apply, map_add, LinearMap.add_apply,
              bracket_odd_comm ℒ hv₂1 hv₃1]; rfl⟩
            ⟨v₃, by simp only [ad_apply, map_add, LinearMap.add_apply, add_comm]; rfl⟩
            ⟨-v₁, by
              simp only [ad_apply, map_add, LinearMap.add_apply, map_neg,
                bracket_skew_of_mem_zero_right ℒ hv₁0 v₂,
                bracket_skew_of_mem_zero_right ℒ hv₁0 v₃]
              dsimp [w₁, w₂]; module⟩
          by_cases hsp_s_le1 : Module.finrank K ↥(Submodule.span K ({s₁, s₂, s₃} : Set L)) ≤ 1
          · have hsp_w_le1 : Module.finrank K ↥(Submodule.span K ({w₁, w₂} : Set L)) ≤ 1 := by
              by_contra hgt1
              have hli_w : LinIndep2 (K := K) w₁ w₂ := by
                refine linIndep2_of_ne_zero_not_mem_span ?_ (fun hm ↦ hgt1 ?_)
                · intro h0; apply hgt1
                  rw [h0, Submodule.span_insert_zero]
                  exact finrank_span_singleton_le' _
                · have hsp_eq : Submodule.span K ({w₁, w₂} : Set L) = K ∙ w₁ := by
                    rw [Submodule.span_insert, sup_eq_left]
                    exact (Submodule.span_singleton_le_iff_mem _ _).mpr hm
                  rw [hsp_eq]; exact finrank_span_singleton_le' _
              have h_sa_zero (va vb : L) (sa wa wb : L) (hsa0 : sa ∈ ℒ 0)
                  (hwa1 : wa ∈ ℒ 1) (hwb1 : wb ∈ ℒ 1) (hli_ab : LinIndep2 (K := K) wa wb)
                  (hv1a : bracket ℒ v₁ va = wa) (hv1b : bracket ℒ v₁ vb = wb)
                  (hvaa : bracket ℒ va va = sa) (hvab : bracket ℒ va vb = s₃) : sa = 0 := by
                by_contra hsa_ne
                have hm1 : wa ∈ LinearMap.range (ad ℒ (v₁ + va)) := ⟨-v₁, by
                  simp only [ad_apply, map_add, LinearMap.add_apply, map_neg]
                  rw [bracket_self_eq_zero_of_mem_zero' ℒ hv₁0,
                    bracket_skew_of_mem_zero_right ℒ hv₁0 va, hv1a]; module⟩
                have hm2 : sa ∈ LinearMap.range (ad ℒ (v₁ + va)) := by
                  have hm' : wa + sa ∈ LinearMap.range (ad ℒ (v₁ + va)) := ⟨va, by
                    rw [ad_apply, map_add, LinearMap.add_apply, hv1a, hvaa]⟩
                  simpa [add_sub_cancel_left] using
                    (LinearMap.range (ad ℒ (v₁ + va))).sub_mem hm' hm1
                have hm3 : wb + s₃ ∈ LinearMap.range (ad ℒ (v₁ + va)) := ⟨vb, by
                  rw [ad_apply, map_add, LinearMap.add_apply, hv1b, hvab]⟩
                exact three_le_totalBreadth_of_mem_range ℒ htot2 hm1 hm2 hm3
                  (linIndep3_mixed ℒ hwa1 hsa0 hwb1 hs₃ hli_ab hsa_ne)
              have hs1_zero : s₁ = 0 :=
                h_sa_zero v₂ v₃ s₁ w₁ w₂ hs₁ hw₁ hw₂ hli_w rfl rfl rfl rfl
              have hs2_zero : s₂ = 0 := h_sa_zero v₃ v₂ s₂ w₂ w₁ hs₂ hw₂ hw₁
                (LinIndep2.mk fun a b h ↦ by
                  rcases hli_w.elim (a := b) (b := a) (by rwa [add_comm]) with ⟨hb, ha⟩
                  exact ⟨ha, hb⟩)
                rfl rfl rfl (bracket_odd_comm ℒ hv₂1 hv₃1)
              have hs3_ne : s₃ ≠ 0 := by
                intro hs3_zero; apply hD0_ne; rw [eq_bot_iff]; intro x hx
                have hm := hD0_le hx
                rwa [hs1_zero, hs2_zero, hs3_zero, Submodule.span_insert_zero,
                  Submodule.span_insert_zero, Submodule.span_zero_singleton] at hm
              have hm1 : w₁ + w₂ ∈ LinearMap.range (ad ℒ (v₁ + v₂ + v₃)) := ⟨-v₁, by
                simp only [ad_apply, map_add, LinearMap.add_apply, map_neg,
                  bracket_self_eq_zero_of_mem_zero' ℒ hv₁0,
                  bracket_skew_of_mem_zero_right ℒ hv₁0 v₂,
                  bracket_skew_of_mem_zero_right ℒ hv₁0 v₃]
                dsimp [w₁, w₂]; module⟩
              have hm2 : w₁ + s₃ ∈ LinearMap.range (ad ℒ (v₁ + v₂ + v₃)) := ⟨v₂, by
                simp only [ad_apply, map_add, LinearMap.add_apply,
                  bracket_odd_comm ℒ hv₂1 hv₃1]
                rw [show bracket ℒ v₂ v₂ = s₁ from rfl, hs1_zero]; dsimp [w₁, s₃]; module⟩
              have hm3 : w₂ + s₃ ∈ LinearMap.range (ad ℒ (v₁ + v₂ + v₃)) := ⟨v₃, by
                simp only [ad_apply, map_add, LinearMap.add_apply]
                rw [show bracket ℒ v₃ v₃ = s₂ from rfl, hs2_zero]; dsimp [w₂, s₃]; module⟩
              have hli3 : LinIndep3 (K := K) (w₁ + w₂) (w₁ + s₃) (w₂ + s₃) :=
                LinIndep3.mk fun a b c habc ↦ by
                  have hp1 := congrArg (proj ℒ 1) habc
                  simp only [map_add, map_smul, map_zero, proj_of_mem_same ℒ hw₁,
                    proj_of_mem_same ℒ hw₂,
                    proj_of_mem_ne ℒ hs₃ (by decide : (0 : ZMod 2) ≠ 1),
                    add_zero] at hp1
                  have hp1' : (a + b) • w₁ + (a + c) • w₂ = 0 := by
                    have heq : a • (w₁ + w₂) + b • w₁ + c • w₂ =
                        (a + b) • w₁ + (a + c) • w₂ := by module
                    rwa [heq] at hp1
                  rcases hli_w.elim (a := a + b) (b := a + c) hp1' with ⟨hab, hac⟩
                  have hp0 := congrArg (proj ℒ 0) habc
                  simp only [map_add, map_smul, map_zero,
                    proj_of_mem_ne ℒ hw₁ (by decide : (1 : ZMod 2) ≠ 0),
                    proj_of_mem_ne ℒ hw₂ (by decide : (1 : ZMod 2) ≠ 0),
                    proj_of_mem_same ℒ hs₃, smul_zero, zero_add] at hp0
                  have hbc : b + c = 0 :=
                    (smul_eq_zero.mp (by simpa [add_smul] using hp0)).resolve_right hs3_ne
                  have ha0 : a = 0 := (mul_eq_zero.mp
                    (by linear_combination hab + hac - hbc : (2 : K) * a = 0)).resolve_left
                    (NeZero.ne (2 : K))
                  exact ⟨ha0, by linear_combination hab - ha0, by linear_combination hac - ha0⟩
              exact three_le_totalBreadth_of_mem_range ℒ htot2 hm1 hm2 hm3 hli3
            have h1 := (Submodule.finrank_mono hD0_le).trans hsp_s_le1
            have h2 := (Submodule.finrank_mono hD1_le).trans hsp_w_le1
            rw [← superdim_fst] at h1; rw [← superdim_snd] at h2
            exact Or.inl (h11_of_le2 (by omega))
          · exfalso
            have h_side (va vb : L) (hva1 : va ∈ ℒ 1) (hvb1 : vb ∈ ℒ 1)
                (sa sb sc wa wb : L) (hsa0 : sa ∈ ℒ 0) (hsb0 : sb ∈ ℒ 0) (hsc0 : sc ∈ ℒ 0)
                (hwa1 : wa ∈ ℒ 1) (hwa_ne : wa ≠ 0)
                (hsp3 : 2 ≤ Module.finrank K ↥(Submodule.span K ({sa, sb, sc} : Set L)))
                (hba : Module.finrank K ↥(Submodule.span K ({sa, sc} : Set L)) +
                  Module.finrank K ↥(K ∙ wa) ≤ 2)
                (hbb : Module.finrank K ↥(Submodule.span K ({sb, sc} : Set L)) +
                  Module.finrank K ↥(K ∙ wb) ≤ 2)
                (hbab : Module.finrank K ↥(Submodule.span K ({sa + sc, sb + sc} : Set L)) +
                  Module.finrank K ↥(K ∙ (wa + wb)) ≤ 2)
                (hv1a : bracket ℒ v₁ va = wa) (hv1b : bracket ℒ v₁ vb = wb)
                (hvaa : bracket ℒ va va = sa) (hvab : bracket ℒ va vb = sc)
                (hvbb : bracket ℒ vb vb = sb) : False := by
              rw [finrank_span_singleton hwa_ne] at hba
              have hsc_le1 : Module.finrank K ↥(Submodule.span K ({sa, sc} : Set L)) ≤ 1 := by omega
              have hsb_not : sb ∉ Submodule.span K ({sa, sc} : Set L) := by
                intro hm
                have hsp_eq : Submodule.span K ({sa, sb, sc} : Set L) =
                    Submodule.span K ({sa, sc} : Set L) := by
                  rw [Set.insert_comm sa sb, Submodule.span_insert, sup_eq_right]
                  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hm
                rw [hsp_eq] at hsp3; omega
              have hsb_ne : sb ≠ 0 := fun h0 ↦ hsb_not (h0 ▸ Submodule.zero_mem _)
              have hwb_zero : wb = 0 := by
                by_contra hwb_ne
                rw [finrank_span_singleton hwb_ne] at hbb
                have hbc_le1 : Module.finrank K ↥(Submodule.span K ({sb, sc} : Set L)) ≤ 1 := by
                  omega
                by_cases hsc0 : sc = 0
                · have hsa_ne : sa ≠ 0 := by
                    intro hsa0
                    have hsp_eq : Submodule.span K ({sa, sb, sc} : Set L) = K ∙ sb := by
                      rw [hsa0, hsc0, Submodule.span_insert_zero, Set.pair_comm,
                        Submodule.span_insert_zero]
                    have hle1 := finrank_span_singleton_le' (K := K) sb
                    rw [← hsp_eq] at hle1; omega
                  have hsb_not_sa : sb ∉ (K ∙ sa) := by
                    simpa [hsc0, Set.pair_comm, Submodule.span_insert_zero] using hsb_not
                  have hli_sab : LinIndep2 (K := K) sa sb :=
                    linIndep2_of_ne_zero_not_mem_span hsa_ne hsb_not_sa
                  have hge2_ab := two_le_finrank_of_linIndep2
                    (Submodule.subset_span (by simp) :
                      sa ∈ Submodule.span K ({sa, sb} : Set L))
                    (Submodule.subset_span (by simp) :
                      sb ∈ Submodule.span K ({sa, sb} : Set L)) hli_sab
                  rw [hsc0, add_zero, add_zero] at hbab
                  have hwab0 : Module.finrank K ↥(K ∙ (wa + wb)) = 0 := by omega
                  have hwa_wb : wa + wb = 0 := by
                    by_contra hne; rw [finrank_span_singleton hne] at hwab0; omega
                  have hwb_eq : wb = -wa := eq_neg_of_add_eq_zero_right hwa_wb
                  have hm1' : wa ∈ LinearMap.range (ad ℒ (va - vb)) := ⟨-((2 : K)⁻¹ • v₁), by
                    rw [ad_apply, map_neg, map_smul, sub_eq_add_neg, map_add, map_neg,
                      LinearMap.add_apply, LinearMap.neg_apply,
                      bracket_skew_of_mem_zero_right ℒ hv₁0 va,
                      bracket_skew_of_mem_zero_right ℒ hv₁0 vb, hv1a, hv1b]
                    have h_in : -wa + - -wb = -((2 : K) • wa) := by
                      rw [hwb_eq, two_smul]; module
                    rw [h_in, smul_neg, neg_neg, smul_smul,
                      inv_mul_cancel₀ (NeZero.ne (2 : K)), one_smul]⟩
                  have hm2' : sa ∈ LinearMap.range (ad ℒ (va - vb)) := ⟨va, by
                    rw [ad_apply, sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply,
                      LinearMap.neg_apply, hvaa, bracket_odd_comm ℒ hva1 hvb1, hvab, hsc0,
                      neg_zero, add_zero]⟩
                  have hm3' : sb ∈ LinearMap.range (ad ℒ (va - vb)) := ⟨-vb, by
                    rw [ad_apply, map_neg, sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply,
                      LinearMap.neg_apply, hvab, hsc0, hvbb]
                    module⟩
                  have hli3' : LinIndep3 (K := K) wa sa sb := LinIndep3.mk fun a b c habc ↦ by
                    have hp1 := congrArg (proj ℒ 1) habc
                    simp only [map_add, map_smul, map_zero, proj_of_mem_same ℒ hwa1,
                      proj_of_mem_ne ℒ hsa0 (by decide : (0 : ZMod 2) ≠ 1),
                      proj_of_mem_ne ℒ hsb0 (by decide : (0 : ZMod 2) ≠ 1),
                      smul_zero, add_zero] at hp1
                    have ha0 : a = 0 := (smul_eq_zero.mp hp1).resolve_right hwa_ne
                    rw [ha0, zero_smul, zero_add] at habc
                    rcases hli_sab.elim habc with ⟨hb0, hc0⟩
                    exact ⟨ha0, hb0, hc0⟩
                  exact three_le_totalBreadth_of_mem_range ℒ htot2 hm1' hm2' hm3' hli3'
                · have hsb_mem_sc : sb ∈ (K ∙ sc) := by
                    by_contra hnot
                    have hge2 := two_le_finrank_of_linIndep2
                      (Submodule.subset_span (by simp) :
                        sc ∈ Submodule.span K ({sb, sc} : Set L))
                      (Submodule.subset_span (by simp) :
                        sb ∈ Submodule.span K ({sb, sc} : Set L))
                      (linIndep2_of_ne_zero_not_mem_span hsc0 hnot)
                    omega
                  exact hsb_not ((Submodule.span_singleton_le_iff_mem _ _).mpr
                    (Submodule.subset_span (by simp)) hsb_mem_sc)
              rw [hwb_zero, add_zero, finrank_span_singleton hwa_ne] at hbab
              have hsum_le1 :
                  Module.finrank K ↥(Submodule.span K ({sa + sc, sb + sc} : Set L)) ≤ 1 := by omega
              have hsbc_not : sb + sc ∉ Submodule.span K ({sa, sc} : Set L) := by
                intro hm; apply hsb_not
                simpa [add_sub_cancel_right] using (Submodule.span K ({sa, sc} : Set L)).sub_mem hm
                  (Submodule.subset_span (by simp : sc ∈ ({sa, sc} : Set L)))
              have hsbc_ne : sb + sc ≠ 0 := fun h0 ↦ hsbc_not (h0 ▸ Submodule.zero_mem _)
              have hsac_mem : sa + sc ∈ (K ∙ (sb + sc)) := by
                by_contra hnot
                have hge2 := two_le_finrank_of_linIndep2
                  (Submodule.subset_span (by simp) :
                    sb + sc ∈ Submodule.span K ({sa + sc, sb + sc} : Set L))
                  (Submodule.subset_span (by simp) :
                    sa + sc ∈ Submodule.span K ({sa + sc, sb + sc} : Set L))
                  (linIndep2_of_ne_zero_not_mem_span hsbc_ne hnot)
                omega
              rcases Submodule.mem_span_singleton.mp hsac_mem with ⟨c, hc⟩
              have hc_zero : c = 0 := by
                by_contra hc_ne; apply hsb_not
                have hsb_eq : sb = c⁻¹ • (sa + (1 - c) • sc) := by
                  have h1 : c • sb = sa + (1 - c) • sc := by
                    have h2 : c • sb + c • sc = sa + sc := by simpa [smul_add] using hc
                    have h3 : c • sb = (c • sb + c • sc) - c • sc := by module
                    rw [h3, h2]; module
                  rw [← h1, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
                rw [hsb_eq]
                exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span (by simp))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
              have hsa_eq : sa = -sc := by
                rw [hc_zero, zero_smul] at hc; exact eq_neg_of_add_eq_zero_left hc.symm
              have hsc_ne : sc ≠ 0 := by
                intro hsc0
                have hsp_eq : Submodule.span K ({sa, sb, sc} : Set L) = K ∙ sb := by
                  rw [hsa_eq, hsc0, neg_zero, Submodule.span_insert_zero,
                    Set.pair_comm, Submodule.span_insert_zero]
                have hle1 := finrank_span_singleton_le' (K := K) sb
                rw [← hsp_eq] at hle1; omega
              have hsb_not_sc : sb ∉ (K ∙ sc) := by
                intro hm; apply hsb_not
                have hsp_eq : Submodule.span K ({sa, sc} : Set L) = K ∙ sc := by
                  rw [hsa_eq, Submodule.span_insert, sup_eq_right]
                  exact (Submodule.span_singleton_le_iff_mem _ _).mpr
                    ((K ∙ sc).neg_mem (Submodule.mem_span_singleton_self sc))
                rwa [hsp_eq]
              have hm1 : wa ∈ LinearMap.range (ad ℒ (v₁ + va - vb)) := ⟨-v₁, by
                simp only [ad_apply, sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply,
                  LinearMap.neg_apply, bracket_self_eq_zero_of_mem_zero' ℒ hv₁0,
                  bracket_skew_of_mem_zero_right ℒ hv₁0 va,
                  bracket_skew_of_mem_zero_right ℒ hv₁0 vb, hv1a, hv1b, hwb_zero]
                module⟩
              have hm2 : (2 : K) • sc ∈ LinearMap.range (ad ℒ (v₁ + va - vb)) := by
                have hm' : wa - (2 : K) • sc ∈ LinearMap.range (ad ℒ (v₁ + va - vb)) := ⟨va, by
                  simp only [ad_apply, sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply,
                    LinearMap.neg_apply, hv1a, hvaa, bracket_odd_comm ℒ hva1 hvb1, hvab, hsa_eq]
                  module⟩
                have heq : (2 : K) • sc = wa - (wa - (2 : K) • sc) := by module
                rw [heq]; exact (LinearMap.range (ad ℒ (v₁ + va - vb))).sub_mem hm1 hm'
              have hm3 : sb - sc ∈ LinearMap.range (ad ℒ (v₁ + va - vb)) := by
                have hm' : -(sb - sc) ∈ LinearMap.range (ad ℒ (v₁ + va - vb)) := ⟨vb, by
                  simp only [ad_apply, sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply,
                    LinearMap.neg_apply, hv1b, hwb_zero, hvab, hvbb]
                  module⟩
                simpa using (LinearMap.range (ad ℒ (v₁ + va - vb))).neg_mem hm'
              have hli3 : LinIndep3 (K := K) wa ((2 : K) • sc) (sb - sc) :=
                LinIndep3.mk fun a b c habc ↦ by
                  have hp1 := congrArg (proj ℒ 1) habc
                  simp only [map_add, map_sub, map_smul, map_zero, proj_of_mem_same ℒ hwa1,
                    proj_of_mem_ne ℒ hsc0 (by decide : (0 : ZMod 2) ≠ 1),
                    proj_of_mem_ne ℒ hsb0 (by decide : (0 : ZMod 2) ≠ 1),
                    smul_zero, sub_zero, add_zero] at hp1
                  have ha0 : a = 0 := (smul_eq_zero.mp hp1).resolve_right hwa_ne
                  rw [ha0, zero_smul, zero_add] at habc
                  have hc0 : c = 0 := by
                    by_contra hc_ne; apply hsb_not_sc
                    have hsb_eq : sb = (c⁻¹ * (c - b * 2)) • sc := by
                      have h1 : c • sb = (c - b * 2) • sc := by
                        have h2 : b • ((2 : K) • sc) + c • (sb - sc) =
                            (b * 2 - c) • sc + c • sb := by module
                        rw [h2] at habc
                        have h3 : c • sb = ((b * 2 - c) • sc + c • sb) - (b * 2 - c) • sc := by
                          module
                        rw [h3, habc]; module
                      rw [← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
                    rw [hsb_eq]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
                  rw [hc0, zero_smul, add_zero, smul_smul] at habc
                  have hb0 : b = 0 := (mul_eq_zero.mp
                    ((smul_eq_zero.mp habc).resolve_right hsc_ne)).resolve_right (NeZero.ne (2 : K))
                  exact ⟨ha0, hb0, hc0⟩
              exact three_le_totalBreadth_of_mem_range ℒ htot2 hm1 hm2 hm3 hli3
            have hw12_ne : w₁ ≠ 0 ∨ w₂ ≠ 0 := by
              by_contra hall; push Not at hall
              exact hD1_ne (eq_bot_iff.mpr (hD1_le.trans (by simp [hall.1, hall.2])))
            rcases hw12_ne with hw1_ne | hw2_ne
            · exact h_side v₂ v₃ hv₂1 hv₃1 s₁ s₂ s₃ w₁ w₂ hs₁ hs₂ hs₃ hw₁ hw1_ne
                (by omega) hb_v2 hb_v3 hb_v23 rfl rfl rfl rfl rfl
            · have hsp_swap : Submodule.span K ({s₂, s₁, s₃} : Set L) =
                  Submodule.span K ({s₁, s₂, s₃} : Set L) := by rw [Set.insert_comm s₂ s₁]
              exact h_side v₃ v₂ hv₃1 hv₂1 s₂ s₁ s₃ w₂ w₁ hs₂ hs₁ hs₃ hw₂ hw2_ne
                (by rw [hsp_swap]; omega) hb_v3 hb_v2
                (by rw [Set.pair_comm (s₂ + s₃), add_comm w₂ w₁]; exact hb_v23)
                rfl rfl rfl (bracket_odd_comm ℒ hv₂1 hv₃1) rfl
      · exact Or.inl hD11
    · have hdim2 := finrank_derivedSubmodule_eq_two_of_subTotalBreadth_eq_two ℒ hA htot2 hbA2
      exact Or.inl (h11_of_le2 hdim2.le)
  · have hcommon (hD0 : 1 ≤ (superdim ℒ (derivedSubmodule ℒ)).1)
        (hD1 : 1 ≤ (superdim ℒ (derivedSubmodule ℒ)).2)
        (htot_le2 : totalBreadth ℒ ≤ 2) : HasSuperbreadth ℒ 1 1 := by
      have hsum := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
      have htot2 : totalBreadth ℒ = 2 :=
        le_antisymm htot_le2 (two_le_totalBreadth_of_two_le_finrank_derived ℒ (by omega))
      refine ⟨htot2, ⟨fun h ↦ by omega, fun h0 ↦ by
        have := (derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero ℒ).mp h0; omega⟩,
        ⟨fun h ↦ by omega, fun h1 ↦ by
          have := (derived_inf_one_eq_bot_iff_superdim_snd_eq_zero ℒ).mp h1; omega⟩⟩
    rcases hdisj with h11 | ⟨h12, hq21, hself⟩
    · have hsum := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
      rw [h11] at hsum; simp only at hsum
      exact hcommon (by rw [h11]) (by rw [h11])
        ((totalBreadth_le_finrank_derivedSubmodule ℒ).trans (by omega))
    · have hsum := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
      rw [h12] at hsum; simp only at hsum
      have hq_sum := quotSuperdim_add_eq_finrank_quotient ℒ (isGradedSubmodule_centerSubmodule ℒ)
      rw [hq21] at hq_sum; simp only at hq_sum
      have htot_le3 : totalBreadth ℒ ≤ 3 :=
        (totalBreadth_le_finrank_derivedSubmodule ℒ).trans (by omega)
      have htot_ne3 : totalBreadth ℒ ≠ 3 := fun h3 ↦ by
        have hsb21 : HasSuperbreadth ℒ 2 1 := ⟨h3, ⟨fun h ↦ by omega, fun h0 ↦ by
          have := (derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero ℒ).mp h0
          rw [h12] at this; simp only at this; omega⟩,
          ⟨fun h ↦ by omega, fun h1 ↦ by
            have := (derived_inf_one_eq_bot_iff_superdim_snd_eq_zero ℒ).mp h1
            rw [h12] at this; simp only at this; omega⟩⟩
        rcases exists_elemBreadth_eq_finrank_quot_center_ge ℒ hsb21 (by omega) with ⟨x, _, _, heq⟩
        have := heq (hself x); omega
      exact hcommon (by rw [h12]) (by rw [h12]; decide) (by omega)

end Theorem4_3

end Papers.arxiv_2209_02507
