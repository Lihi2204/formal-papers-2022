module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "The Meta-C-finite
   Ansatz", arXiv:2206.14852 (v1), https://arxiv.org/abs/2206.14852. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Minimal
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.Algebra.LinearRecurrence.Lucas
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.Linarith

/-!
# Preliminaries on the C-Finite Ansatz and Algebraic Closure Descent

This module formalizes Section 1 (`\label{sec:definitions}`) of Robert Dougherty-Bliss,
*"The Meta-C-Finite Ansatz"* (`arXiv:2206.14852v1`), together with the exponential-sum order
bounds, field-extension descent of C-finiteness and minimal recurrences, and Galois fixed-field
polynomial descent over `AlgebraicClosure K` used in Sections 2 and 4. Everything is proved under
standard Lean axioms.

## Main declarations

* `X_sub_two_mem_annihilatorIdeal_two_pow`, `X_sq_sub_X_sub_one_mem_annihilatorIdeal_fib`,
  `exists_binet_closed_form_of_isCFinite`,
  `exists_binet_closed_form_of_isCFinite_of_coeff_zero_ne_zero`: introductory annihilator examples
  (`X - 2` on `2 ^ n` and `X ^ 2 - X - 1` on `F_n`) and Binet-type exponential-polynomial closed
  forms over algebraically closed characteristic-zero fields.
* `isSolution_ofMonic_eval_mul_pow`, `isSolution_ofMonic_dvd_eval_mul_pow`,
  `isSolution_ofMonic_pow_mul_pow`, `isSolution_ofMonic_dvd_pow_mul_pow`: converse Binet
  annihilation of exponential-polynomial and monomial-exponential terms `n ↦ (n : R) ^ d * r ^ n`
  by `(X - C r) ^ (d + 1)` and its monic multiples.
* `eq_double_root_of_recurrence`, `isSolution_sectionOne_example`, `isCFinite_sectionOne_example`:
  the two concrete rational recurrence examples from Section 1 (`a(n + 2) = 4 a(n + 1) - 4 a(n)`
  and `n 3^n - n^2 / 2 + 5^n`).
* `isSolution_ofMonic_prod_sum_pow`, `isCFinite_sum_pow`, `minRecurrence_order_sum_pow_le`:
  annihilation and minimal-order bound `≤ Fintype.card ι` for finite sums of pure exponentials
  `m ↦ ∑ i : ι, a i * w i ^ m`.
* `exists_isSolution_order_le_of_comp_injective`, `isCFinite_of_comp_injective`,
  `minRecurrence_order_comp_injective`, `minCharPoly_comp_injective`, `isCFinite_of_algClosure`,
  `minRecurrence_order_algClosure`, `minRecurrence_order_le_of_algClosure`,
  `isCFinite_of_algClosure_eq_sum_pow`, `minRecurrence_order_le_of_algClosure_eq_sum_pow`:
  descent of linear recurrences, C-finiteness, minimal characteristic polynomials, and minimal
  orders along field embeddings and `algebraMap K (AlgebraicClosure K)`.
* `mem_range_algebraMap_of_algEquiv_eq`, `exists_poly_map_eq_of_algEquiv_invariant`: Galois
  fixed-field descent on `AlgebraicClosure K` for elements and univariate polynomials over
  characteristic-zero fields.

## Source correspondence

* Section 1 (`\label{sec:definitions}`):
  * Introductory annihilator examples (`X^2 - X - 1` on `F_n`, `X - 2` on `2^n`) and Binet-type
    closed form: `X_sq_sub_X_sub_one_mem_annihilatorIdeal_fib`,
    `X_sub_two_mem_annihilatorIdeal_two_pow`, `exists_binet_closed_form_of_isCFinite`,
    `exists_binet_closed_form_of_isCFinite_of_coeff_zero_ne_zero`
  * Repeated-root Binet example (`a(n + 2) = 4 a(n + 1) - 4 a(n)`):
    `eq_double_root_of_recurrence`
  * Converse Binet annihilation (`(X - r)^{d + 1}` annihilates `n^d r^n`):
    `isSolution_ofMonic_pow_mul_pow`, `isSolution_ofMonic_dvd_pow_mul_pow`,
    `isSolution_ofMonic_eval_mul_pow`, `isSolution_ofMonic_dvd_eval_mul_pow`
  * Closed-form annihilator example (`n 3^n - n^2 / 2 + 5^n`):
    `isSolution_sectionOne_example`, `isCFinite_sectionOne_example`
* Exponential-sum order bound and algebraic-closure descent for Sections 2 and 4
  (`\label{sec:uniform_recurrences}`, `\label{sec:uniform_products}`):
  `isSolution_ofMonic_prod_sum_pow`, `minRecurrence_order_sum_pow_le`,
  `exists_isSolution_order_le_of_comp_injective`, `isCFinite_of_algClosure`,
  `minRecurrence_order_le_of_algClosure`, `exists_poly_map_eq_of_algEquiv_invariant`
-/

public section

namespace Papers.arxiv_2206_14852

open Finset Polynomial LinearRecurrence

/-! ### Converse of Binet closed form and Section 1 examples -/

section ConverseBinet

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, if `p : R[X]` satisfies `p.degree < k`, then the
exponential-polynomial sequence `n ↦ p.eval (n : R) * r ^ n` solves
`ofMonic ((X - C r) ^ k)`. -/
theorem isSolution_ofMonic_eval_mul_pow {p : R[X]} (r : R) {k : ℕ} (hp : p.degree < k) :
    (ofMonic ((Polynomial.X - Polynomial.C r) ^ k)).IsSolution
      (fun n ↦ p.eval (n : R) * r ^ n) := by
  have hmon : ((Polynomial.X - Polynomial.C r) ^ k).Monic := (monic_X_sub_C r).pow k
  have hker := LinearMap.mem_ker.mp
    (Module.End.mem_genEigenspace_nat.mp (Polynomial.eval_mul_pow_mem_genEigenspace r hp))
  rw [isSolution_ofMonic_iff hmon, map_pow, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, hker]

/-- Over any commutative ring `R`, if `P : R[X]` is monic, `(X - C r) ^ k` divides `P`, and
`p.degree < k`, then `n ↦ p.eval (n : R) * r ^ n` solves `ofMonic P`. -/
theorem isSolution_ofMonic_dvd_eval_mul_pow {P p : R[X]} (hP : P.Monic) {r : R} {k : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C r) ^ k ∣ P) (hp : p.degree < k) :
    (ofMonic P).IsSolution (fun n ↦ p.eval (n : R) * r ^ n) := by
  refine (isSolution_ofMonic_eval_mul_pow r hp).of_charPoly_dvd ?_
  rwa [charPoly_ofMonic ((monic_X_sub_C r).pow k), charPoly_ofMonic hP]

/-- Over any commutative ring `R`, for every `r : R` and `d : ℕ`, the monomial-exponential sequence
`n ↦ (n : R) ^ d * r ^ n` solves `ofMonic ((X - C r) ^ (d + 1))`. -/
theorem isSolution_ofMonic_pow_mul_pow (r : R) (d : ℕ) :
    (ofMonic ((Polynomial.X - Polynomial.C r) ^ (d + 1))).IsSolution
      (fun n ↦ (n : R) ^ d * r ^ n) := by
  have hdeg : (Polynomial.X ^ d : R[X]).degree < ((d + 1 : ℕ) : WithBot ℕ) :=
    (degree_X_pow_le d).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
  simpa only [eval_pow, eval_X] using isSolution_ofMonic_eval_mul_pow r hdeg

/-- Over any commutative ring `R`, if `P : R[X]` is monic and `(X - C r) ^ (d + 1)` divides `P`,
then `n ↦ (n : R) ^ d * r ^ n` solves `ofMonic P`. -/
theorem isSolution_ofMonic_dvd_pow_mul_pow {P : R[X]} (hP : P.Monic) {r : R} {d : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C r) ^ (d + 1) ∣ P) :
    (ofMonic P).IsSolution (fun n ↦ (n : R) ^ d * r ^ n) := by
  refine (isSolution_ofMonic_pow_mul_pow r d).of_charPoly_dvd ?_
  rwa [charPoly_ofMonic ((monic_X_sub_C r).pow (d + 1)), charPoly_ofMonic hP]

end ConverseBinet

section SectionOneExamples

/-- Every rational sequence `a : ℕ → ℚ` satisfying `a (n + 2) = 4 * a (n + 1) - 4 * a n` admits
the repeated-root Binet closed form
`a n = (a 0 + (n : ℚ) * ((a 1 - 2 * a 0) / 2)) * 2 ^ n`. -/
theorem eq_double_root_of_recurrence {a : ℕ → ℚ}
    (ha : ∀ n, a (n + 2) = 4 * a (n + 1) - 4 * a n) (n : ℕ) :
    a n = (a 0 + (n : ℚ) * ((a 1 - 2 * a 0) / 2)) * 2 ^ n := by
  have hsol : (orderTwo (2 * (2 : ℚ)) ((2 : ℚ) ^ 2)).IsSolution a := by
    rw [isSolution_orderTwo_iff]
    intro k
    norm_num
    exact ha k
  have hmul := mul_eq_of_isSolution_orderTwo_sq hsol n
  rw [pow_succ'] at hmul
  linarith

/-- The sequence `n ↦ (n : ℚ) * 3 ^ n - (n : ℚ) ^ 2 / 2 + 5 ^ n` solves the monic linear
recurrence with characteristic polynomial `(X - 3) ^ 2 * (X - 1) ^ 3 * (X - 5)`. -/
theorem isSolution_sectionOne_example :
    (ofMonic ((Polynomial.X - 3) ^ 2 * (Polynomial.X - 1) ^ 3 *
      (Polynomial.X - 5) : ℚ[X])).IsSolution
      (fun n : ℕ ↦ (n : ℚ) * 3 ^ n - (n : ℚ) ^ 2 / 2 + 5 ^ n) := by
  set P : ℚ[X] := (Polynomial.X - 3) ^ 2 * (Polynomial.X - 1) ^ 3 * (Polynomial.X - 5)
  have h3 : (Polynomial.X - 3 : ℚ[X]).Monic := by
    rw [← map_ofNat Polynomial.C 3]
    exact monic_X_sub_C (3 : ℚ)
  have h1 : (Polynomial.X - 1 : ℚ[X]).Monic := by simpa using monic_X_sub_C (1 : ℚ)
  have h5 : (Polynomial.X - 5 : ℚ[X]).Monic := by
    rw [← map_ofNat Polynomial.C 5]
    exact monic_X_sub_C (5 : ℚ)
  have hP : P.Monic := ((h3.pow 2).mul (h1.pow 3)).mul h5
  have hu₁ : (ofMonic P).IsSolution (fun n : ℕ ↦ (n : ℚ) ^ 1 * (3 : ℚ) ^ n) := by
    refine isSolution_ofMonic_dvd_pow_mul_pow hP ⟨(Polynomial.X - 1) ^ 3 * (Polynomial.X - 5), ?_⟩
    simp only [P, map_ofNat]
    ring
  have hu₂ : (ofMonic P).IsSolution (fun n : ℕ ↦ (n : ℚ) ^ 2 * (1 : ℚ) ^ n) := by
    refine isSolution_ofMonic_dvd_pow_mul_pow hP ⟨(Polynomial.X - 3) ^ 2 * (Polynomial.X - 5), ?_⟩
    simp only [P, map_one]
    ring
  have hu₃ : (ofMonic P).IsSolution (fun n : ℕ ↦ (n : ℚ) ^ 0 * (5 : ℚ) ^ n) := by
    refine isSolution_ofMonic_dvd_pow_mul_pow hP
      ⟨(Polynomial.X - 3) ^ 2 * (Polynomial.X - 1) ^ 3, ?_⟩
    simp only [P, map_ofNat]
    ring
  let E := ofMonic P
  have hm₁ : (fun n : ℕ ↦ (n : ℚ) ^ 1 * (3 : ℚ) ^ n) ∈ E.solSpace :=
    (E.is_sol_iff_mem_solSpace _).mp hu₁
  have hm₂ : (fun n : ℕ ↦ (n : ℚ) ^ 2 * (1 : ℚ) ^ n) ∈ E.solSpace :=
    (E.is_sol_iff_mem_solSpace _).mp hu₂
  have hm₃ : (fun n : ℕ ↦ (n : ℚ) ^ 0 * (5 : ℚ) ^ n) ∈ E.solSpace :=
    (E.is_sol_iff_mem_solSpace _).mp hu₃
  have hmem := E.solSpace.add_mem (E.solSpace.sub_mem hm₁ (E.solSpace.smul_mem (1 / 2 : ℚ) hm₂)) hm₃
  have heq :
      (fun n : ℕ ↦ (n : ℚ) ^ 1 * (3 : ℚ) ^ n) -
          (1 / 2 : ℚ) • (fun n : ℕ ↦ (n : ℚ) ^ 2 * (1 : ℚ) ^ n) +
          (fun n : ℕ ↦ (n : ℚ) ^ 0 * (5 : ℚ) ^ n) =
        fun n : ℕ ↦ (n : ℚ) * 3 ^ n - (n : ℚ) ^ 2 / 2 + 5 ^ n := by
    ext n
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_one, one_pow,
      mul_one, pow_zero, one_mul]
    ring
  exact (E.is_sol_iff_mem_solSpace _).mpr (heq ▸ hmem)

/-- The sequence `n ↦ (n : ℚ) * 3 ^ n - (n : ℚ) ^ 2 / 2 + 5 ^ n` is C-finite over `ℚ`. -/
theorem isCFinite_sectionOne_example :
    IsCFinite (fun n : ℕ ↦ (n : ℚ) * 3 ^ n - (n : ℚ) ^ 2 / 2 + 5 ^ n) :=
  isSolution_sectionOne_example.isCFinite

end SectionOneExamples

/-! ### Exponential-sum annihilation and minimal-order bound -/

section ExpSumCommRing

variable {L ι : Type*} [CommRing L] [Fintype ι]

/-- Over any commutative ring `L` and finite index type `ι`, the exponential sum
`m ↦ ∑ i : ι, a i * w i ^ m` solves `ofMonic (∏ i : ι, (X - C (w i)))`. -/
theorem isSolution_ofMonic_prod_sum_pow (a w : ι → L) :
    (ofMonic (∏ i : ι, (Polynomial.X - Polynomial.C (w i)))).IsSolution
      (fun m ↦ ∑ i : ι, a i * w i ^ m) := by
  let P : L[X] := ∏ i : ι, (Polynomial.X - Polynomial.C (w i))
  have hP : P.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (w i)
  let E := ofMonic P
  have hterm (i : ι) : (fun m : ℕ ↦ a i * w i ^ m) ∈ E.solSpace := by
    have hdvd : (Polynomial.X - Polynomial.C (w i)) ^ (0 + 1) ∣ P := by
      rw [zero_add, pow_one]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hsol : E.IsSolution (fun m : ℕ ↦ w i ^ m) := by
      simpa only [pow_zero, one_mul] using isSolution_ofMonic_dvd_pow_mul_pow hP hdvd
    simpa only [Pi.smul_def, smul_eq_mul] using
      E.solSpace.smul_mem (a i) ((E.is_sol_iff_mem_solSpace _).mp hsol)
  have hsum : (∑ i : ι, fun m : ℕ ↦ a i * w i ^ m) = fun m : ℕ ↦ ∑ i : ι, a i * w i ^ m := by
    ext m
    simp [Finset.sum_apply]
  exact (E.is_sol_iff_mem_solSpace _).mpr (hsum ▸ Submodule.sum_mem _ fun i _ ↦ hterm i)

/-- Over any commutative ring `L` and finite index type `ι`, the exponential sum
`m ↦ ∑ i : ι, a i * w i ^ m` is C-finite. -/
theorem isCFinite_sum_pow (a w : ι → L) :
    IsCFinite (fun m ↦ ∑ i : ι, a i * w i ^ m) :=
  (isSolution_ofMonic_prod_sum_pow a w).isCFinite

end ExpSumCommRing

section ExpSumField

variable {L ι : Type*} [Field L] [Fintype ι]

/-- Over a field `L`, the minimal recurrence order of an exponential sum
`m ↦ ∑ i : ι, a i * w i ^ m` is at most `Fintype.card ι`. -/
theorem minRecurrence_order_sum_pow_le (a w : ι → L) :
    (minRecurrence (fun m ↦ ∑ i : ι, a i * w i ^ m)).order ≤ Fintype.card ι := by
  calc
    (minRecurrence (fun m ↦ ∑ i : ι, a i * w i ^ m)).order
      ≤ (ofMonic (∏ i : ι, (Polynomial.X - Polynomial.C (w i)))).order :=
        minRecurrence_order_le (isSolution_ofMonic_prod_sum_pow a w)
    _ = (∏ i : ι, (Polynomial.X - Polynomial.C (w i))).natDegree := ofMonic_order _
    _ = ∑ i : ι, (Polynomial.X - Polynomial.C (w i)).natDegree :=
        natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (w i)
    _ = Fintype.card ι := by simp

end ExpSumField

/-! ### Field-extension descent for C-finiteness and minimal recurrences -/

section FieldDescent

variable {K L : Type*} [Field K] [Field L]

private lemma linearIndependent_comp_of_linearIndependent (ι : K →+* L) :
    ∀ {m : ℕ} {α : Type*} {v : Fin m → α → K},
      LinearIndependent K v → LinearIndependent L (fun i a ↦ ι (v i a))
  | 0, _, _, _ => linearIndependent_empty_type
  | m + 1, α, v, hv => by
    have hv0 : v 0 ≠ 0 := hv.ne_zero 0
    have hex : ∃ a₀ : α, v 0 a₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    obtain ⟨a₀, ha₀⟩ := hex
    let c₀ : Fin m → K := fun j ↦ v j.succ a₀ / v 0 a₀
    let v' : Fin m → α → K := fun j ↦ v j.succ - c₀ j • v 0
    have hv'_indep : LinearIndependent K v' := by
      rw [Fintype.linearIndependent_iff] at hv ⊢
      intro r hr
      have hcomb :
          (-∑ j : Fin m, r j * c₀ j) • v 0 + ∑ j : Fin m, r j • v j.succ = 0 := by
        ext a
        have ha := congrFun hr a
        simp only [v', Pi.zero_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
          Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at ha ⊢
        rw [neg_mul, Finset.sum_mul]
        simp_rw [mul_assoc]
        rw [sub_eq_zero.mp ha, neg_add_cancel]
      let g : Fin (m + 1) → K := Fin.cons (-∑ j : Fin m, r j * c₀ j) r
      have hg : ∑ i : Fin (m + 1), g i • v i = 0 := by
        simpa only [Fin.sum_univ_succ, g, Fin.cons_zero, Fin.cons_succ] using hcomb
      exact fun j ↦ by simpa only [g, Fin.cons_succ] using hv g hg j.succ
    have hu'_indep : LinearIndependent L (fun j a ↦ ι (v' j a)) :=
      linearIndependent_comp_of_linearIndependent ι hv'_indep
    have hv'a₀ (j : Fin m) : v' j a₀ = 0 := by
      simp [v', c₀, div_mul_cancel₀ _ ha₀]
    rw [Fintype.linearIndependent_iff] at hu'_indep ⊢
    intro s hs
    have hs_a₀ : (s 0 + ∑ j : Fin m, s j.succ * ι (c₀ j)) * ι (v 0 a₀) = 0 := by
      have ha := congrFun hs a₀
      rw [Fin.sum_univ_succ] at ha
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at ha
      have hsub (j : Fin m) : ι (v j.succ a₀) = ι (c₀ j) * ι (v 0 a₀) := by
        have hv0_eq : v j.succ a₀ = c₀ j * v 0 a₀ := by
          simpa only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] using hv'a₀ j
        rw [hv0_eq, map_mul]
      simp only [hsub, ← mul_assoc] at ha
      rw [add_mul, Finset.sum_mul]
      exact ha
    have hιa₀ : ι (v 0 a₀) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr ha₀
    have hsc0 : s 0 + ∑ j : Fin m, s j.succ * ι (c₀ j) = 0 :=
      (mul_eq_zero.mp hs_a₀).resolve_right hιa₀
    have hs_u' : ∑ j : Fin m, s j.succ • (fun a : α ↦ ι (v' j a)) = 0 := by
      ext a
      have ha := congrFun hs a
      rw [Fin.sum_univ_succ] at ha
      simp only [v', Pi.zero_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.sub_apply, map_sub, map_mul, mul_sub, Finset.sum_sub_distrib] at ha ⊢
      have hmul : (s 0 + ∑ j : Fin m, s j.succ * ι (c₀ j)) * ι (v 0 a) = 0 := by
        rw [hsc0, zero_mul]
      rw [add_mul, Finset.sum_mul] at hmul
      simp_rw [mul_assoc] at hmul
      calc
        ∑ j : Fin m, s j.succ * ι (v j.succ a) -
            ∑ j : Fin m, s j.succ * (ι (c₀ j) * ι (v 0 a)) =
          (s 0 * ι (v 0 a) + ∑ j : Fin m, s j.succ * ι (v j.succ a)) -
            (s 0 * ι (v 0 a) + ∑ j : Fin m, s j.succ * (ι (c₀ j) * ι (v 0 a))) := by ring
        _ = 0 := by rw [ha, hmul, sub_self]
    have hs_succ (j : Fin m) : s j.succ = 0 := hu'_indep (fun j ↦ s j.succ) hs_u' j
    intro i
    refine Fin.cases ?_ hs_succ i
    simp only [hs_succ, zero_mul, Finset.sum_const_zero, add_zero] at hsc0
    exact hsc0

/-- **Field-extension descent for linear recurrences.** Given a ring homomorphism `ι : K →+* L`
between fields and a sequence `u : ℕ → K`, if `ι ∘ u` solves a linear recurrence `F` over `L`,
then `u` solves some linear recurrence `E` over `K` with `E.order ≤ F.order`. -/
theorem exists_isSolution_order_le_of_comp_injective {ι : K →+* L} {F : LinearRecurrence L}
    {u : ℕ → K} (hF : F.IsSolution (ι ∘ u)) :
    ∃ E : LinearRecurrence K, E.order ≤ F.order ∧ E.IsSolution u := by
  set d := F.order
  let v : Fin (d + 1) → ℕ → K := fun i n ↦ u (n + i)
  have hnot : ¬ LinearIndependent K v := by
    intro hv
    have hw : LinearIndependent L (fun (i : Fin (d + 1)) n ↦ ι (u (n + i))) :=
      linearIndependent_comp_of_linearIndependent ι hv
    let w' : Fin (d + 1) → F.solSpace := fun i ↦
      ⟨fun n ↦ (ι ∘ u) (n + i), (F.is_sol_iff_mem_solSpace _).mp (hF.shift i)⟩
    have hw' : LinearIndependent L w' := LinearIndependent.of_comp F.solSpace.subtype hw
    have : Module.Finite L F.solSpace := Module.Finite.of_basis F.basis
    have hcard := hw'.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_eq_card_basis F.basis, Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨c, hc_sum, i₀, hi₀⟩ := hnot
  let P : K[X] := ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (c i)
  have hP_coeff (i : Fin (d + 1)) : P.coeff i = c i := by
    rw [finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (fun hval ↦ hji (Fin.ext hval))]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hP0 : P ≠ 0 := by
    intro h0
    apply hi₀
    rw [← hP_coeff i₀, h0, coeff_zero]
  have hP_deg : P.natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := i.isLt
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]
  have hP_aeval : aeval (LinearMap.funLeft K K Nat.succ) P u = 0 := by
    dsimp only [P]
    rw [map_sum, LinearMap.sum_apply]
    have hterm (i : Fin (d + 1)) :
        aeval (LinearMap.funLeft K K Nat.succ) (Polynomial.monomial (i : ℕ) (c i)) u =
          c i • v i := by
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply, funLeft_succ_pow_apply]
    simp_rw [hterm]
    exact hc_sum
  let Q : K[X] := P * Polynomial.C P.leadingCoeff⁻¹
  have hQ_monic : Q.Monic := monic_mul_leadingCoeff_inv hP0
  have hQ_deg : Q.natDegree ≤ d := by
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_C, add_zero]
    exact hP_deg
  refine ⟨ofMonic Q, (ofMonic_order Q).trans_le hQ_deg, ?_⟩
  rw [isSolution_ofMonic_iff hQ_monic]
  dsimp only [Q]
  rw [mul_comm, map_mul, mul_apply_eq_comp, hP_aeval, map_zero]

/-- Given a ring homomorphism `ι : K →+* L` between fields, if `ι ∘ u` is C-finite over `L`,
then `u` is C-finite over `K`. -/
theorem isCFinite_of_comp_injective {ι : K →+* L} {u : ℕ → K} (hu : IsCFinite (ι ∘ u)) :
    IsCFinite u := by
  obtain ⟨F, hF⟩ := (isCFinite_iff _).mp hu
  obtain ⟨E, _, hE⟩ := exists_isSolution_order_le_of_comp_injective hF
  exact hE.isCFinite

/-- Given a ring homomorphism `ι : K →+* L` between fields, pushing a sequence `u : ℕ → K`
forward along `ι` preserves the order of its minimal linear recurrence. -/
theorem minRecurrence_order_comp_injective (ι : K →+* L) (u : ℕ → K) :
    (minRecurrence (ι ∘ u)).order = (minRecurrence u).order := by
  by_cases hu : IsCFinite u
  · have huL : IsCFinite (ι ∘ u) := hu.map ι
    apply le_antisymm
    · have hsolL : ((minRecurrence u).map ι).IsSolution (ι ∘ u) :=
        (isSolution_minRecurrence hu).map ι
      exact (minRecurrence_order_le hsolL).trans_eq (map_order ι (minRecurrence u))
    · obtain ⟨E, hord, hE⟩ :=
        exists_isSolution_order_le_of_comp_injective (isSolution_minRecurrence huL)
      exact (minRecurrence_order_le hE).trans hord
  · have huL : ¬ IsCFinite (ι ∘ u) := fun h ↦ hu (isCFinite_of_comp_injective h)
    rw [minRecurrence_order, minRecurrence_order, (minCharPoly_eq_zero_iff _).mpr huL,
      (minCharPoly_eq_zero_iff _).mpr hu, natDegree_zero, natDegree_zero]

/-- Given a ring homomorphism `ι : K →+* L` between fields, the minimal characteristic polynomial
of `ι ∘ u` over `L` equals `(minCharPoly u).map ι`. -/
theorem minCharPoly_comp_injective (ι : K →+* L) (u : ℕ → K) :
    minCharPoly (ι ∘ u) = (minCharPoly u).map ι := by
  by_cases hu : IsCFinite u
  · have huL : IsCFinite (ι ∘ u) := hu.map ι
    have hmonA : (minCharPoly (ι ∘ u)).Monic := monic_minCharPoly huL
    have hmonB : ((minCharPoly u).map ι).Monic := (monic_minCharPoly hu).map ι
    have hsolL : ((minRecurrence u).map ι).IsSolution (ι ∘ u) :=
      (isSolution_minRecurrence hu).map ι
    have hdvd : minCharPoly (ι ∘ u) ∣ (minCharPoly u).map ι := by
      have h := (minCharPoly_dvd_charPoly_iff ((minRecurrence u).map ι) (ι ∘ u)).mpr hsolL
      rwa [charPoly_map, charPoly_minRecurrence hu] at h
    obtain ⟨Q, hQ⟩ := hdvd
    have hQ_monic : Q.Monic := hmonA.of_mul_monic_left (hQ ▸ hmonB)
    have hdegB : ((minCharPoly u).map ι).natDegree = (minCharPoly u).natDegree :=
      (monic_minCharPoly hu).natDegree_map ι
    have hdegA : (minCharPoly (ι ∘ u)).natDegree = (minCharPoly u).natDegree := by
      simpa only [minRecurrence_order] using minRecurrence_order_comp_injective ι u
    have hdeg_mul :
        ((minCharPoly u).map ι).natDegree = (minCharPoly (ι ∘ u)).natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hmonA.ne_zero hQ_monic.ne_zero]
    have hQ_deg : Q.natDegree = 0 := by omega
    have hQ_one : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
    rw [hQ, hQ_one, mul_one]
  · have huL : ¬ IsCFinite (ι ∘ u) := fun h ↦ hu (isCFinite_of_comp_injective h)
    rw [(minCharPoly_eq_zero_iff _).mpr huL, (minCharPoly_eq_zero_iff _).mpr hu,
      Polynomial.map_zero]

end FieldDescent

section AlgClosureDescent

variable {K : Type*} [Field K]

/-- Over a field `K`, if the image of `u : ℕ → K` in `AlgebraicClosure K` is C-finite, then `u`
is C-finite over `K`. -/
theorem isCFinite_of_algClosure {u : ℕ → K}
    (hu : IsCFinite (algebraMap K (AlgebraicClosure K) ∘ u)) :
    IsCFinite u :=
  isCFinite_of_comp_injective hu

/-- Over a field `K`, mapping a sequence `u : ℕ → K` into `AlgebraicClosure K` preserves the
minimal recurrence order. -/
theorem minRecurrence_order_algClosure (u : ℕ → K) :
    (minRecurrence (algebraMap K (AlgebraicClosure K) ∘ u)).order =
      (minRecurrence u).order :=
  minRecurrence_order_comp_injective (algebraMap K (AlgebraicClosure K)) u

/-- Over a field `K`, if the image of `u : ℕ → K` in `AlgebraicClosure K` solves a linear
recurrence `F` over `AlgebraicClosure K`, then `(minRecurrence u).order ≤ F.order`. -/
theorem minRecurrence_order_le_of_algClosure {F : LinearRecurrence (AlgebraicClosure K)}
    {u : ℕ → K} (hF : F.IsSolution (algebraMap K (AlgebraicClosure K) ∘ u)) :
    (minRecurrence u).order ≤ F.order := by
  rw [← minRecurrence_order_algClosure u]
  exact minRecurrence_order_le hF

/-- Over a field `K` and finite index type `ι`, if `u : ℕ → K` expands in `AlgebraicClosure K` as
`∀ m, algebraMap K (AlgebraicClosure K) (u m) = ∑ i : ι, a i * w i ^ m`, then `u` is C-finite over
`K`. -/
theorem isCFinite_of_algClosure_eq_sum_pow {ι : Type*} [Fintype ι] {u : ℕ → K}
    (a w : ι → AlgebraicClosure K)
    (hu : ∀ m, algebraMap K (AlgebraicClosure K) (u m) = ∑ i : ι, a i * w i ^ m) :
    IsCFinite u := by
  have hfun : algebraMap K (AlgebraicClosure K) ∘ u = fun m ↦ ∑ i : ι, a i * w i ^ m :=
    funext hu
  exact isCFinite_of_algClosure (hfun.symm ▸ isCFinite_sum_pow a w)

/-- Over a field `K` and finite index type `ι`, if `u : ℕ → K` expands in `AlgebraicClosure K` as
`∀ m, algebraMap K (AlgebraicClosure K) (u m) = ∑ i : ι, a i * w i ^ m`, then
`(minRecurrence u).order ≤ Fintype.card ι`. -/
theorem minRecurrence_order_le_of_algClosure_eq_sum_pow {ι : Type*} [Fintype ι] {u : ℕ → K}
    (a w : ι → AlgebraicClosure K)
    (hu : ∀ m, algebraMap K (AlgebraicClosure K) (u m) = ∑ i : ι, a i * w i ^ m) :
    (minRecurrence u).order ≤ Fintype.card ι := by
  rw [← minRecurrence_order_algClosure u, show algebraMap K (AlgebraicClosure K) ∘ u =
    fun m ↦ ∑ i : ι, a i * w i ^ m from funext hu]
  exact minRecurrence_order_sum_pow_le a w

end AlgClosureDescent

/-! ### Galois fixed-field descent on `AlgebraicClosure K` -/

section GaloisDescent

variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, every element `x : AlgebraicClosure K` fixed by all
`K`-algebra automorphisms of `AlgebraicClosure K` belongs to
`Set.range (algebraMap K (AlgebraicClosure K))`. -/
theorem mem_range_algebraMap_of_algEquiv_eq {x : AlgebraicClosure K}
    (hx : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ x = x) :
    x ∈ Set.range (algebraMap K (AlgebraicClosure K)) :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx

/-- **Galois descent for polynomials over `AlgebraicClosure K`.** Over a characteristic-zero
field `K`, if `P : (AlgebraicClosure K)[X]` is invariant under `Polynomial.map σ.toRingHom` for
every `σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`, then there exists `Q : K[X]` mapping to
`P` with the same `natDegree` and preserving monicity. -/
theorem exists_poly_map_eq_of_algEquiv_invariant {P : (AlgebraicClosure K)[X]}
    (hP : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, P.map σ.toRingHom = P) :
    ∃ Q : K[X], Q.map (algebraMap K (AlgebraicClosure K)) = P ∧
      (P.Monic → Q.Monic) ∧ Q.natDegree = P.natDegree := by
  let ι := algebraMap K (AlgebraicClosure K)
  have hcoeff (k : ℕ) : ∃ c : K, ι c = P.coeff k := by
    refine mem_range_algebraMap_of_algEquiv_eq fun σ ↦ ?_
    have hσ := congrArg (fun R : (AlgebraicClosure K)[X] ↦ R.coeff k) (hP σ)
    rw [coeff_map] at hσ
    exact hσ
  choose c hc using hcoeff
  let Q : K[X] := ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (c k)
  have hQ_map : Q.map ι = P := by
    dsimp only [Q]
    rw [Polynomial.map_sum]
    simp_rw [Polynomial.map_monomial, hc]
    exact P.as_sum_range.symm
  refine ⟨Q, hQ_map, ?_, ?_⟩
  · intro hm
    exact Polynomial.monic_of_injective ι.injective (hQ_map.symm ▸ hm)
  · rw [← hQ_map, Polynomial.natDegree_map_eq_of_injective ι.injective]

end GaloisDescent

/-! ### Introductory annihilator examples and Binet closed form -/

section IntroAndBinet

/-- Over any commutative ring `R`, the polynomial `X - 2` annihilates the geometric sequence
`n ↦ (2 : R) ^ n`. -/
theorem X_sub_two_mem_annihilatorIdeal_two_pow {R : Type*} [CommRing R] :
    (Polynomial.X - 2 : R[X]) ∈ annihilatorIdeal (fun n : ℕ ↦ (2 : R) ^ n) := by
  have hsol : (ofMonic (Polynomial.X - Polynomial.C (2 : R))).IsSolution
      (fun n : ℕ ↦ (2 : R) ^ n) := by
    simpa only [zero_add, pow_zero, pow_one, one_mul] using isSolution_ofMonic_pow_mul_pow (2 : R) 0
  have hmon : (Polynomial.X - Polynomial.C (2 : R)).Monic := monic_X_sub_C (2 : R)
  rw [isSolution_ofMonic_iff hmon, ← mem_annihilatorIdeal_iff, map_ofNat] at hsol
  exact hsol

/-- Over any commutative ring `R`, the polynomial `X ^ 2 - X - 1` annihilates the Fibonacci
sequence `n ↦ (Nat.fib n : R)`. -/
theorem X_sq_sub_X_sub_one_mem_annihilatorIdeal_fib {R : Type*} [CommRing R] :
    (Polynomial.X ^ 2 - Polynomial.X - 1 : R[X]) ∈
      annihilatorIdeal (fun n : ℕ ↦ (Nat.fib n : R)) := by
  rw [mem_annihilatorIdeal_iff]
  ext n
  simp only [map_sub, map_pow, map_one, aeval_X, LinearMap.sub_apply, one_apply_eq_self,
    funLeft_succ_pow_apply, LinearMap.funLeft_apply, Pi.sub_apply, Pi.zero_apply]
  rw [show Nat.succ n = n + 1 from rfl, Nat.fib_add_two]
  push_cast
  ring

/-- **Binet-type closed form for C-finite sequences.** Over an algebraically closed
characteristic-zero field `K`, every C-finite sequence `a : ℕ → K` admits polynomials `f r : K[X]`
for the nonzero roots `r` of `minCharPoly a` with
`(f r).degree < (minCharPoly a).rootMultiplicity r` such that
`a n = ∑ r ∈ (minCharPoly a).roots.toFinset.erase 0, (f r).eval (n : K) * r ^ n` for all
`n ≥ (minCharPoly a).rootMultiplicity 0`. -/
theorem exists_binet_closed_form_of_isCFinite {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] {a : ℕ → K} (ha : IsCFinite a) :
    ∃ f : K → K[X],
      (∀ r ∈ (minCharPoly a).roots, r ≠ 0 →
        (f r).degree < (minCharPoly a).rootMultiplicity r) ∧
      ∀ n : ℕ, (minCharPoly a).rootMultiplicity 0 ≤ n →
        a n = ∑ r ∈ (minCharPoly a).roots.toFinset.erase 0, (f r).eval (n : K) * r ^ n := by
  have hsol := isSolution_minRecurrence ha
  have hchar := charPoly_minRecurrence ha
  have hsplit : (minRecurrence a).charPoly.Splits := IsAlgClosed.splits _
  obtain ⟨f, hfdeg, hfeq⟩ :=
    ((minRecurrence a).isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero
      hsplit).mp hsol
  rw [hchar] at hfdeg hfeq
  exact ⟨f, hfdeg, hfeq⟩

/-- When `(minCharPoly a).coeff 0 ≠ 0` (so `0` is not a characteristic root), the Binet-type closed
form `a n = ∑ r ∈ (minCharPoly a).roots.toFinset, (f r).eval (n : K) * r ^ n` holds for every
`n : ℕ`. -/
theorem exists_binet_closed_form_of_isCFinite_of_coeff_zero_ne_zero {K : Type*} [Field K]
    [CharZero K] [IsAlgClosed K] [DecidableEq K] {a : ℕ → K} (ha : IsCFinite a)
    (h0 : (minCharPoly a).coeff 0 ≠ 0) :
    ∃ f : K → K[X],
      (∀ r ∈ (minCharPoly a).roots, (f r).degree < (minCharPoly a).rootMultiplicity r) ∧
      ∀ n : ℕ, a n = ∑ r ∈ (minCharPoly a).roots.toFinset, (f r).eval (n : K) * r ^ n := by
  have hsol := isSolution_minRecurrence ha
  have hchar := charPoly_minRecurrence ha
  have hsplit : (minRecurrence a).charPoly.Splits := IsAlgClosed.splits _
  have hc0 : (minRecurrence a).charPoly.coeff 0 ≠ 0 := by rwa [hchar]
  obtain ⟨f, hfdeg, hfeq⟩ := (minRecurrence a).exists_eq_sum_eval_mul_pow hsplit hc0 hsol
  rw [hchar] at hfdeg hfeq
  exact ⟨f, hfdeg, hfeq⟩

end IntroAndBinet

end Papers.arxiv_2206_14852
