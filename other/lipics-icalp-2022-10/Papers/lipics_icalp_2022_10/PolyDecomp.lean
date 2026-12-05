/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Eshan Chattopadhyay, Jesse
   Goodman, Xin Li, and João Ribeiro, "Low-Degree Polynomials Extract From Local Sources",
   lipics-icalp-2022-10, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.10. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2022_10.Defs
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension

/-!
# Polynomial Decomposition (Section 2.1.2)

Formalizes:
* `higherDegree`: the subspace of Boolean functions over `ZMod 2` containing no monomials of
  degree `≤ r`.
* `polynomialDecomposition_section_2_1_2`: splitting `f(a + b) = f(a) + h` where `h ∈ higherDegree`.
-/

public section

namespace Papers.lipics_icalp_2022_10

open Cslib Cslib.BitString
open Finset Module

/-- Space of Boolean functions over `ZMod 2` with no monomials of degree `≤ r`. -/
@[expose] noncomputable def higherDegree (ι : Type*) (r : ℕ) :
    Submodule (ZMod 2) ((ι → Bool) → ZMod 2) :=
  Submodule.span (ZMod 2) (monomial (ZMod 2) '' {S : Finset ι | r < #S})

private theorem monomial_eq_one_iff {ι : Type*} (S : Finset ι) (y : ι → Bool) :
    monomial (ZMod 2) S y = 1 ↔ ∀ i ∈ S, y i = true := by
  simp only [monomial]
  constructor
  · intro h i hi
    by_contra hy
    have hyf : y i = false := Bool.eq_false_iff.mpr hy
    have hz : (∏ j ∈ S, bitVal (ZMod 2) (y j)) = 0 :=
      Finset.prod_eq_zero hi (by simp [hyf, bitVal])
    rw [hz] at h
    exact zero_ne_one h
  · intro h
    exact Finset.prod_eq_one fun i hi => by simp [h i hi, bitVal]

private theorem monomial_eq_zero_or_one {ι : Type*} (S : Finset ι) (y : ι → Bool) :
    monomial (ZMod 2) S y = 0 ∨ monomial (ZMod 2) S y = 1 := by
  by_cases h : ∀ i ∈ S, y i = true
  · exact Or.inr ((monomial_eq_one_iff S y).mpr h)
  · left
    push Not at h
    obtain ⟨i, hiS, hiy⟩ := h
    have hyf : y i = false := Bool.eq_false_iff.mpr hiy
    exact Finset.prod_eq_zero hiS (by simp [hyf, bitVal])

private theorem monomial_mul_monomial_union {ι : Type*} [DecidableEq ι] (S₁ S₂ : Finset ι)
    (y : ι → Bool) :
    monomial (ZMod 2) S₁ y * monomial (ZMod 2) S₂ y = monomial (ZMod 2) (S₁ ∪ S₂) y := by
  rcases monomial_eq_zero_or_one S₁ y with h1 | h1 <;>
    rcases monomial_eq_zero_or_one S₂ y with h2 | h2
  · rw [h1, h2, zero_mul]
    have h1' : ¬ ∀ i ∈ S₁, y i = true := fun h =>
      zero_ne_one (h1.symm.trans ((monomial_eq_one_iff S₁ y).mpr h))
    rcases monomial_eq_zero_or_one (S₁ ∪ S₂) y with hu | hu
    · exact hu.symm
    · exact False.elim (h1' fun i hi =>
        (monomial_eq_one_iff _ _).mp hu i (Finset.mem_union_left _ hi))
  · rw [h1, h2, zero_mul]
    have h1' : ¬ ∀ i ∈ S₁, y i = true := fun h =>
      zero_ne_one (h1.symm.trans ((monomial_eq_one_iff S₁ y).mpr h))
    rcases monomial_eq_zero_or_one (S₁ ∪ S₂) y with hu | hu
    · exact hu.symm
    · exact False.elim (h1' fun i hi =>
        (monomial_eq_one_iff _ _).mp hu i (Finset.mem_union_left _ hi))
  · rw [h1, h2, mul_zero]
    have h2' : ¬ ∀ i ∈ S₂, y i = true := fun h =>
      zero_ne_one (h2.symm.trans ((monomial_eq_one_iff S₂ y).mpr h))
    rcases monomial_eq_zero_or_one (S₁ ∪ S₂) y with hu | hu
    · exact hu.symm
    · exact False.elim (h2' fun i hi =>
        (monomial_eq_one_iff _ _).mp hu i (Finset.mem_union_right _ hi))
  · rw [h1, h2, one_mul]
    exact ((monomial_eq_one_iff (S₁ ∪ S₂) y).mpr fun i hi =>
      (Finset.mem_union.mp hi).elim ((monomial_eq_one_iff S₁ y).mp h1 i)
        ((monomial_eq_one_iff S₂ y).mp h2 i)).symm

private theorem mul_mem_higherDegree {ι : Type*} [Finite ι] {r : ℕ}
    {h g : (ι → Bool) → ZMod 2} (hh : h ∈ higherDegree ι r) :
    (fun y => h y * g y) ∈ higherDegree ι r := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hg_span : g ∈ Submodule.span (ZMod 2) (Set.range (monomial (ZMod 2) (ι := ι))) :=
    (Submodule.span_mono (Set.image_subset_range _ _)) (mem_lowDegree_self g)
  induction hh using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨S₁, hS₁, rfl⟩ := hu
    induction hg_span using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨S₂, rfl⟩ := hv
      have hprod : (fun y => monomial (ZMod 2) S₁ y * monomial (ZMod 2) S₂ y) =
          monomial (ZMod 2) (S₁ ∪ S₂) := funext (monomial_mul_monomial_union S₁ S₂)
      rw [hprod]
      exact Submodule.subset_span
        ⟨S₁ ∪ S₂, lt_of_lt_of_le hS₁ (Finset.card_le_card Finset.subset_union_left), rfl⟩
    | zero =>
      convert (higherDegree ι r).zero_mem using 1
      funext y; simp
    | add v₁ v₂ _ _ hv1 hv2 =>
      convert (higherDegree ι r).add_mem hv1 hv2 using 1
      funext y; simp [mul_add]
    | smul c v _ hv =>
      convert (higherDegree ι r).smul_mem c hv using 1
      funext y; simp [smul_eq_mul, mul_left_comm]
  | zero =>
    convert (higherDegree ι r).zero_mem using 1
    funext y; simp
  | add u₁ u₂ _ _ hu1 hu2 =>
    convert (higherDegree ι r).add_mem hu1 hu2 using 1
    funext y; simp [add_mul]
  | smul c u _ hu =>
    convert (higherDegree ι r).smul_mem c hu using 1
    funext y; simp [smul_eq_mul, mul_assoc]

/-- **Polynomial decomposition (Section 2.1.2)**: for any polynomial
`f : MvPolynomial (Fin n) (ZMod 2)` and any `a, b : BitString k → BitString n` where every `b_i`
(as a function into `ZMod 2`) has no monomials of degree `≤ r`, `f(a + b) = f(a) + h` where `h` has
no monomials of degree `≤ r`. -/
theorem polynomialDecomposition_section_2_1_2 {n k r : ℕ}
    (f : MvPolynomial (Fin n) (ZMod 2)) (a b : BitString k → BitString n)
    (hb : ∀ i : Fin n, (fun y => bitVal (ZMod 2) (b y i)) ∈ higherDegree (Fin k) r) :
    ∃ h ∈ higherDegree (Fin k) r,
      ∀ y : BitString k, evalZMod f (a y + b y) = evalZMod f (a y) + h y := by
  classical
  have hfun : (fun y : BitString k => evalZMod f (a y + b y) - evalZMod f (a y)) ∈
      higherDegree (Fin k) r := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      convert (higherDegree (Fin k) r).zero_mem using 1
      funext y; simp only [evalZMod_C, sub_self, Pi.zero_apply]
    | add p q hp hq =>
      convert (higherDegree (Fin k) r).add_mem hp hq using 1
      funext y
      simp only [evalZMod_add, Pi.add_apply]
      ring
    | mul_X p i hp =>
      have hterm : (fun y : BitString k =>
            evalZMod (p * MvPolynomial.X i) (a y + b y) - evalZMod (p * MvPolynomial.X i) (a y)) =
          (fun y => (evalZMod p (a y + b y) - evalZMod p (a y)) *
              bitVal (ZMod 2) ((a y + b y) i)) +
            (fun y => bitVal (ZMod 2) (b y i) * evalZMod p (a y)) := by
        funext y
        simp only [evalZMod_mul, evalZMod_X, Pi.add_apply, Bool.add_eq_xor]
        have hxor : bitVal (ZMod 2) (a y i ^^ b y i) =
            bitVal (ZMod 2) (a y i) + bitVal (ZMod 2) (b y i) := by
          cases a y i <;> cases b y i <;> decide
        rw [hxor]
        ring
      rw [hterm]
      exact (higherDegree (Fin k) r).add_mem (mul_mem_higherDegree hp) (mul_mem_higherDegree (hb i))
  refine ⟨fun y => evalZMod f (a y + b y) - evalZMod f (a y), hfun, fun y => by simp⟩

end Papers.lipics_icalp_2022_10
