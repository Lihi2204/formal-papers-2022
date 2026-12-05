module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joey Forsman, "Root closure of ideals",
   arXiv:2210.11979, https://arxiv.org/abs/2210.11979. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2210_11979.ClosureProperties
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Basic Examples and Graded Decomposition Lemma

Formalization of Example `\ref{exa}`, Lemma `\ref{lem-ex}`, Example `\ref{exb}`, and the
non-idempotence part of Proposition  from Joey Forsman,
*Root closure of ideals* (`arXiv:2210.11979`), together with shared graded-algebra and finite-field
helpers used in Section 4.

## Main declarations

* `Papers.arxiv_2210_11979.exaIdeal`, `Papers.arxiv_2210_11979.exa_witness`,
  `Papers.arxiv_2210_11979.exa_strict`: Example `\ref{exa}` (`I < I^#` in `ℂ[x, y]`).
* `Papers.arxiv_2210_11979.lem_ex`,
  `Papers.arxiv_2210_11979.lem_ex_standardGraded_quotient`: Lemma `\ref{lem-ex}` for connected
  `ℕ`-graded `k`-algebras and quotients of standard-graded `k`-algebras.
* `Papers.arxiv_2210_11979.ExbRing`, `Papers.arxiv_2210_11979.exbIdeal`,
  `Papers.arxiv_2210_11979.exb_t_mem_sharp_sharp`,
  `Papers.arxiv_2210_11979.exb_t_notMem_sharp`,
  `Papers.arxiv_2210_11979.exb_sharp_ne_sharp_sharp`,
  `Papers.arxiv_2210_11979.exb_strict`,
  `Papers.arxiv_2210_11979.prop_sharp_closure_not_idempotent`: Example `\ref{exb}` and
  Proposition `\ref{prop-sharp-closure}` part 3.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.11979`):
* : `exaIdeal`, `exa_witness`, `exa_strict`.
* : `lem_ex`, `lem_ex_standardGraded_quotient`.
*  and  (part 3): `ExbPoly`, `ExbRelIdeal`, `ExbRing`,
  `exbA`, `exbB`, `exbT`, `exbIdeal`, `exb_t_mem_sharp_sharp`, `exb_t_notMem_sharp`,
  `exb_sharp_ne_sharp_sharp`, `exb_strict`, `prop_sharp_closure_not_idempotent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_11979

section SharedHelpers

/-- Every power `I ^ n` of a homogeneous ideal `I` in an `ℕ`-graded `k`-algebra is homogeneous. -/
lemma isHomogeneous_ideal_pow {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    (ℛ : ℕ → Submodule k R) [GradedAlgebra ℛ] {I : Ideal R} (hI : I.IsHomogeneous ℛ) (n : ℕ) :
    (I ^ n).IsHomogeneous ℛ := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Ideal.IsHomogeneous.top ℛ
  | succ n ih =>
    rw [pow_succ]
    exact Ideal.IsHomogeneous.mul ih hI

/-- Vanishing below degree `a + b` and leading-component product formula in `ℕ`-graded algebras. -/
lemma coe_decompose_mul_eq_zero_of_lt {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] (ℛ : ℕ → Submodule k R) [GradedAlgebra ℛ] {u v : R} {a b : ℕ}
    (hu : ∀ d < a, (DirectSum.decompose ℛ u d : R) = 0)
    (hv : ∀ d < b, (DirectSum.decompose ℛ v d : R) = 0) :
    (∀ d < a + b, (DirectSum.decompose ℛ (u * v) d : R) = 0) ∧
      (DirectSum.decompose ℛ (u * v) (a + b) : R) =
        (DirectSum.decompose ℛ u a : R) * (DirectSum.decompose ℛ v b : R) := by
  classical
  refine ⟨fun d hd ↦ ?_, ?_⟩
  · rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hij' := Finset.mem_antidiagonal.mp hij
    by_cases ha : ij.1 < a
    · rw [hu ij.1 ha, zero_mul]
    · have hb : ij.2 < b := by omega
      rw [hv ij.2 hb, mul_zero]
  · rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
    refine Finset.sum_eq_single (a, b) (fun ij hij hne ↦ ?_) (fun hnot ↦ ?_)
    · have hij' := Finset.mem_antidiagonal.mp hij
      by_cases ha : ij.1 < a
      · rw [hu ij.1 ha, zero_mul]
      · have hb : ij.2 < b := by
          by_contra hnb
          exact hne (Prod.ext (by omega) (by omega))
        rw [hv ij.2 hb, mul_zero]
    · exact absurd (Finset.mem_antidiagonal.mpr rfl : (a, b) ∈ Finset.antidiagonal (a + b)) hnot

/-- Minimum-degree component formula for powers `y ^ n` in an `ℕ`-graded `k`-algebra. -/
lemma coe_decompose_pow_min {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    (ℛ : ℕ → Submodule k R) [GradedAlgebra ℛ] {y : R} {d₀ : ℕ}
    (hy : ∀ d < d₀, (DirectSum.decompose ℛ y d : R) = 0) (n : ℕ) :
    (∀ d < n * d₀, (DirectSum.decompose ℛ (y ^ n) d : R) = 0) ∧
      (DirectSum.decompose ℛ (y ^ n) (n * d₀) : R) =
        (DirectSum.decompose ℛ y d₀ : R) ^ n := by
  induction n with
  | zero =>
    refine ⟨fun d hd ↦ by rw [zero_mul] at hd; exact (Nat.not_lt_zero d hd).elim, ?_⟩
    rw [zero_mul, pow_zero, pow_zero,
      DirectSum.decompose_of_mem_same ℛ SetLike.GradedOne.one_mem]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, pow_succ]
    exact (coe_decompose_mul_eq_zero_of_lt ℛ ih.1 hy).imp id fun h ↦ by rw [h, ih.2]

/-- Every nonzero element of an `ℕ`-graded algebra has a smallest-degree nonzero component. -/
lemma exists_minDegree_component {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    (ℛ : ℕ → Submodule k R) [GradedAlgebra ℛ] {y : R} (hy : y ≠ 0) :
    ∃ d₀ : ℕ, (DirectSum.decompose ℛ y d₀ : R) ≠ 0 ∧
      ∀ d < d₀, (DirectSum.decompose ℛ y d : R) = 0 := by
  classical
  have hsupp_ne : (DirectSum.decompose ℛ y).support.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty, DFinsupp.support_eq_empty] at hEmp
    exact hy (by simpa using congr_arg (DirectSum.decompose ℛ).symm hEmp)
  let d₀ : ℕ := (DirectSum.decompose ℛ y).support.min' hsupp_ne
  refine ⟨d₀, ?_, fun d hd ↦ ?_⟩
  · have hmem : d₀ ∈ (DirectSum.decompose ℛ y).support := Finset.min'_mem _ hsupp_ne
    exact fun h0 ↦ (DFinsupp.mem_support_iff.mp hmem) (Subtype.ext h0)
  · by_cases hmem : d ∈ (DirectSum.decompose ℛ y).support
    · exact absurd (Finset.min'_le _ d hmem) (Nat.not_le_of_lt hd)
    · simp [DFinsupp.notMem_support_iff.mp hmem]

/-- Filtering zeros from a list preserves its sum. -/
private lemma list_sum_filter_ne_zero {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (t : List R) : (t.filter (· ≠ 0)).sum = t.sum := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.filter_cons]
    by_cases ha : a = 0
    · subst ha
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.sum_cons, zero_add]
      exact ih
    · simp only [ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte, List.sum_cons]
      rw [ih]

/-- If every element of a list lies in an ideal `J`, then its sum lies in `J`. -/
lemma list_sum_mem_of_mem {R : Type*} [CommRing R] (J : Ideal R) {s : List R}
    (hs : ∀ b ∈ s, b ∈ J) : s.sum ∈ J := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons]
    exact J.add_mem (hs a List.mem_cons_self) (ih fun b hb ↦ hs b (List.mem_cons_of_mem a hb))

/-- Every `x ∈ idealSharp I` is a finite sum of nonzero elements sharing a common exponent
`n ≥ 1` with `b ^ n ∈ I ^ n`. -/
lemma idealSharp_exists_common_pow {R : Type*} [CommRing R] {I : Ideal R} {x : R}
    (hx : x ∈ idealSharp I) :
    ∃ (t : List R) (n : ℕ), 1 ≤ n ∧ (∀ b ∈ t, b ≠ 0 ∧ b ^ n ∈ I ^ n) ∧ x = t.sum := by
  classical
  obtain ⟨t₀, ht₀, hxt⟩ := mem_idealSharp_iff_exists_list_sum.mp hx
  let t := t₀.filter (· ≠ 0)
  have ht_ne : ∀ b ∈ t, b ≠ 0 := fun b hb ↦ by simpa [t] using (List.mem_filter.mp hb).2
  have ht_mem : ∀ b ∈ t, b ∈ idealSharpSet I := fun b hb ↦ ht₀ b (List.mem_filter.mp hb).1
  have hxt' : x = t.sum := hxt.trans (list_sum_filter_ne_zero t₀).symm
  choose exps hexps_pos hexps_mem using fun b (hb : b ∈ t) ↦
    mem_idealSharpSet_iff.mp (ht_mem b hb)
  let n : ℕ := (t.attach.map fun b ↦ exps b.1 b.2).prod
  have hn_pos : 1 ≤ n := by
    have hprod : ∀ l : List ℕ, (∀ m ∈ l, 1 ≤ m) → 1 ≤ l.prod := fun l hl ↦ by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.prod_cons]
        exact Nat.mul_pos (hl a List.mem_cons_self)
          (ih fun m hm ↦ hl m (List.mem_cons_of_mem a hm))
    refine hprod _ fun m hm ↦ ?_
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
    exact hexps_pos b.1 b.2
  refine ⟨t, n, hn_pos, fun b hb ↦ ⟨ht_ne b hb, ?_⟩, hxt'⟩
  have hdvd : exps b hb ∣ n := List.dvd_prod
    (List.mem_map.mpr ⟨⟨b, hb⟩, List.mem_attach t ⟨b, hb⟩, rfl⟩)
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, pow_mul, pow_mul]
  exact Ideal.pow_mem_pow (hexps_mem b hb) q

/-- Lower bound on weighted degrees of monomials in an ideal generated by weighted-homogeneous
elements of weight at least `D`. -/
lemma support_weight_ge_of_mem_span {σ k : Type*} [CommSemiring k] (w : σ → ℕ)
    {S : Set (MvPolynomial σ k)} {D : ℕ}
    (hS : ∀ g ∈ S, ∃ d ≥ D, g.IsWeightedHomogeneous w d)
    {f : MvPolynomial σ k} (hf : f ∈ Ideal.span S) :
    ∀ e ∈ f.support, D ≤ Finsupp.weight w e := by
  classical
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨d, hd, hhom⟩ := hS g hg
    intro e he
    by_contra hlt
    have hcoeff : g.coeff e = 0 := hhom.coeff_eq_zero e (by omega)
    exact (MvPolynomial.mem_support_iff.mp he) hcoeff
  | zero =>
    intro e he
    simp at he
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    intro e he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h₁ | h₂
    · exact ih₁ e h₁
    · exact ih₂ e h₂
  | smul q f _ ih =>
    intro e he
    rw [smul_eq_mul] at he
    obtain ⟨e₁, _, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul q f he)
    rw [map_add]
    exact le_trans (ih e₂ he₂) (Nat.le_add_left _ _)

/-- `MvPolynomial σ k` with standard total-degree grading is standard graded over any field `k`. -/
lemma mvPolynomial_isStandardGraded (σ k : Type*) [Field k] :
    let := MvPolynomial.gradedAlgebra (σ := σ) (R := k)
    GradedAlgebra.IsStandardGraded k (MvPolynomial.homogeneousSubmodule σ k) := by
  let := MvPolynomial.gradedAlgebra (σ := σ) (R := k)
  refine ⟨fun p hp ↦ ?_, _root_.eq_top_iff.mpr fun p _ ↦ ?_⟩
  · rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    refine Algebra.mem_bot.mpr ⟨p.coeff 0, ?_⟩
    rw [MvPolynomial.algebraMap_eq, ← MvPolynomial.homogeneousComponent_zero,
      MvPolynomial.homogeneousComponent_eq_self hp]
  · induction p using MvPolynomial.induction_on with
    | C a => rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | mul_X p i hp =>
      exact mul_mem (hp trivial) (Algebra.subset_adjoin
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X _ i)))

/-- Lift of a polynomial evaluation `MvPolynomial.eval₂Hom f xs` modulo an ideal generated by
relations killed by `eval₂Hom f xs`. -/
noncomputable def liftQuotientEval {σ S : Type*} [CommRing S]
    (gens : Set (MvPolynomial σ (ZMod 2))) (f : ZMod 2 →+* S) (xs : σ → S)
    (hgens : ∀ g ∈ gens, MvPolynomial.eval₂Hom f xs g = 0) :
    (MvPolynomial σ (ZMod 2) ⧸ Ideal.span gens) →+* S :=
  Ideal.Quotient.lift (Ideal.span gens) (MvPolynomial.eval₂Hom f xs) fun p hp ↦ by
    induction hp using Submodule.span_induction with
    | mem g hg => exact hgens g hg
    | zero => simp
    | add _ _ _ _ ha hb => simp [map_add, ha, hb]
    | smul q _ _ hb => rw [smul_eq_mul, map_mul, hb, mul_zero]

/-- Definitional unfolding of `liftQuotientEval`. -/
lemma liftQuotientEval_def {σ S : Type*} [CommRing S]
    (gens : Set (MvPolynomial σ (ZMod 2))) (f : ZMod 2 →+* S) (xs : σ → S)
    (hgens : ∀ g ∈ gens, MvPolynomial.eval₂Hom f xs g = 0) :
    liftQuotientEval gens f xs hgens =
      Ideal.Quotient.lift (Ideal.span gens) (MvPolynomial.eval₂Hom f xs)
        (fun p hp ↦ Submodule.span_induction (fun g hg ↦ hgens g hg) (by simp)
          (fun _ _ _ _ ha hb ↦ by simp [map_add, ha, hb])
          (fun q _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp) := by
  rfl

/-- Evaluation of `liftQuotientEval` on a variable residue class. -/
@[simp]
lemma liftQuotientEval_mk_X {σ S : Type*} [CommRing S]
    (gens : Set (MvPolynomial σ (ZMod 2))) (f : ZMod 2 →+* S) (xs : σ → S)
    (hgens : ∀ g ∈ gens, MvPolynomial.eval₂Hom f xs g = 0) (i : σ) :
    liftQuotientEval gens f xs hgens (Ideal.Quotient.mk (Ideal.span gens) (MvPolynomial.X i)) =
      xs i := by
  simp [liftQuotientEval_def]

/-- Evaluation of `liftQuotientEval` on scalar multiplication by `ZMod 2`. -/
lemma liftQuotientEval_smul {σ S : Type*} [CommRing S]
    (gens : Set (MvPolynomial σ (ZMod 2))) (f : ZMod 2 →+* S) (xs : σ → S)
    (hgens : ∀ g ∈ gens, MvPolynomial.eval₂Hom f xs g = 0)
    (r : ZMod 2) (z : MvPolynomial σ (ZMod 2) ⧸ Ideal.span gens) :
    liftQuotientEval gens f xs hgens (r • z) = f r * liftQuotientEval gens f xs hgens z := by
  rw [Algebra.smul_def, map_mul]
  congr 1
  rw [show (algebraMap (ZMod 2) (MvPolynomial σ (ZMod 2) ⧸ Ideal.span gens)) r =
      Ideal.Quotient.mk (Ideal.span gens) (MvPolynomial.C r) from rfl,
    liftQuotientEval_def, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C]

private lemma irreducible_f4Poly :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  have hdeg1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree < 2 := by
    have hle := Polynomial.natDegree_add_le (Polynomial.X : Polynomial (ZMod 2)) 1
    simp only [Polynomial.natDegree_X, Polynomial.natDegree_one] at hle
    omega
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
    rw [show (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) =
        Polynomial.X ^ 2 + (Polynomial.X + 1) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rw [Polynomial.natDegree_X_pow]
      exact hdeg1
  have hlead : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).leadingCoeff = 1 := by
    rw [show (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) =
        (Polynomial.X + 1) + Polynomial.X ^ 2 by ring,
      Polynomial.leadingCoeff_add_of_degree_lt]
    · rw [Polynomial.leadingCoeff_X_pow]
    · calc (Polynomial.X + 1 : Polynomial (ZMod 2)).degree
          ≤ max (Polynomial.X : Polynomial (ZMod 2)).degree (1 : Polynomial (ZMod 2)).degree :=
            Polynomial.degree_add_le _ _
        _ = (1 : WithBot ℕ) := by simp
        _ < (2 : WithBot ℕ) := by decide
        _ = (Polynomial.X ^ 2 : Polynomial (ZMod 2)).degree := by
            rw [Polynomial.degree_X_pow]; rfl
  have hf_ne : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := fun h ↦ by
    simp [h] at hdeg
  have hnu : ¬ IsUnit (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hf_ne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hf_ne (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha] at ha0 ⊢
    have hc : a.coeff 0 ≠ 0 := fun h ↦ ha0 (by simp [h])
    exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C (a.coeff 0)⁻¹, by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1]⟩
  · by_cases hb : b.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb] at hb0 ⊢
      have hc : b.coeff 0 ≠ 0 := fun h ↦ hb0 (by simp [h])
      exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C (b.coeff 0)⁻¹, by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1]⟩
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have hlead_mul : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, hlead]
      have ha_lc : a.leadingCoeff = 1 := by
        have hlc0 : a.leadingCoeff ≠ 0 := fun h ↦ by simp [h] at hlead_mul
        have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        exact this _ hlc0
      have ha_eq : a = Polynomial.X + Polynomial.C (a.coeff 0) := by
        ext n
        by_cases hn0 : n = 0
        · subst hn0; simp
        · by_cases hn1 : n = 1
          · subst hn1
            rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_of_ne_zero hn0,
              add_zero, ← ha1, ← Polynomial.leadingCoeff, ha_lc]
          · have hlt : a.natDegree < n := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_add,
              Polynomial.coeff_X_of_ne_one hn1, Polynomial.coeff_C_of_ne_zero hn0, add_zero]
      have hroot : a.eval (a.coeff 0) = 0 := by
        have he := congr_arg (Polynomial.eval (a.coeff 0)) ha_eq
        rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at he
        rw [he]
        have : ∀ z : ZMod 2, z + z = 0 := by decide
        exact this (a.coeff 0)
      have hfx : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).eval (a.coeff 0) =
          0 := by
        rw [hab, Polynomial.eval_mul, hroot, zero_mul]
      have hne : ∀ z : ZMod 2, z ^ 2 + z + 1 ≠ 0 := by decide
      exact hne (a.coeff 0) (by simpa using hfx)

/-- Minimal polynomial `X^2 + X + 1 ∈ 𝔽₂[X]` of the cubic root of unity `ω ∈ 𝔽₄`. -/
noncomputable abbrev f4Poly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 2 + Polynomial.X + 1

/-- Finite field `𝔽₄ = 𝔽₂[X] / ⟨X^2 + X + 1⟩`. -/
noncomputable abbrev F4 : Type := AdjoinRoot f4Poly

/-- Primitive cube root of unity `ω` in `𝔽₄`. -/
noncomputable def f4Omega : F4 := AdjoinRoot.root f4Poly

/-- Definitional unfolding of `f4Omega`. -/
lemma f4Omega_def : f4Omega = AdjoinRoot.root f4Poly := by rfl

/-- `Fact (Irreducible f4Poly)` supplying `Field F4`. -/
lemma f4_field_fact : Fact (Irreducible f4Poly) := ⟨irreducible_f4Poly⟩

/-- Defining relation `ω^2 + ω + 1 = 0` in `𝔽₄`. -/
lemma f4Omega_rel : f4Omega ^ 2 + f4Omega + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root f4Poly
  simpa [f4Poly, f4Omega_def] using h

/-- `ω^3 = 1` in `𝔽₄`. -/
lemma f4Omega_cube : f4Omega ^ 3 = 1 := by
  have h1 : f4Omega ^ 3 - 1 = (f4Omega - 1) * (f4Omega ^ 2 + f4Omega + 1) := by ring
  rw [f4Omega_rel, mul_zero] at h1
  exact sub_eq_zero.mp h1

/-- Characteristic-2 identity `x + x = 0` in `𝔽₄`. -/
lemma f4_two_eq_zero (x : F4) : x + x = 0 := by
  have h2 : (2 : F4) = 0 := by
    rw [show (2 : F4) = (1 : F4) + 1 from one_add_one_eq_two.symm,
      ← map_one (AdjoinRoot.of f4Poly), ← map_add,
      show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]
  rw [← two_mul, h2, zero_mul]

/-- Relation `1 - ω - ω^2 = 0` in `𝔽₄`. -/
lemma f4Omega_one_add : 1 - f4Omega - f4Omega ^ 2 = 0 := by
  have h := f4Omega_rel
  have h2 := f4_two_eq_zero (f4Omega + f4Omega ^ 2)
  calc 1 - f4Omega - f4Omega ^ 2
      = (f4Omega ^ 2 + f4Omega + 1) - (f4Omega + f4Omega ^ 2) - (f4Omega + f4Omega ^ 2) := by ring
    _ = 0 - ((f4Omega + f4Omega ^ 2) + (f4Omega + f4Omega ^ 2)) := by rw [h]; ring
    _ = 0 := by rw [h2, sub_zero]

/-- `ω ≠ 0` in `𝔽₄`. -/
lemma f4Omega_ne_zero : f4Omega ≠ 0 := fun h0 ↦ by
  have h := f4Omega_rel
  rw [h0, zero_pow (by decide), zero_add, zero_add] at h
  have := f4_field_fact
  exact one_ne_zero h

end SharedHelpers

section Exa

open MvPolynomial

/-- The ideal `⟨x^2, y^2⟩ ⊆ ℂ[x, y]`. -/
noncomputable def exaIdeal : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span {X 0 ^ 2, X 1 ^ 2}

/-- Definitional unfolding of `exaIdeal`. -/
lemma exaIdeal_def :
    exaIdeal = Ideal.span {X (0 : Fin 2) ^ 2, X 1 ^ 2} := by rfl

/-- Witness `xy ∈ \overline{I}`, `xy ∈ I^#`, and `xy ∉ I` for `I = ⟨x^2, y^2⟩ ⊆ ℂ[x, y]`. -/
theorem exa_witness :
    X (0 : Fin 2) * X 1 ∈ exaIdeal.integralClosureIdeal ∧
      X (0 : Fin 2) * X 1 ∈ idealSharp exaIdeal ∧
      X (0 : Fin 2) * X 1 ∉ exaIdeal := by
  have hpow : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℂ) ^ 2 ∈ exaIdeal ^ 2 := by
    rw [mul_pow, sq, exaIdeal_def]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  have hsharp : X (0 : Fin 2) * X 1 ∈ idealSharp exaIdeal :=
    mem_idealSharp_of_pow_mem (n := 2) (by decide) hpow
  have hint : X (0 : Fin 2) * X 1 ∈ exaIdeal.integralClosureIdeal := by
    rw [Ideal.mem_integralClosureIdeal_iff_isIntegralOverIdeal, Ideal.isIntegralOverIdeal_iff]
    refine ⟨1, fun k ↦ if k = 1 then -(X (0 : Fin 2) ^ 2 * X 1 ^ 2) else 0, fun k _ ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hk
      · subst hk
        rw [pow_succ, pow_one, ← pow_two, sq, exaIdeal_def]
        refine Submodule.neg_mem _ ?_
        exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      · exact Ideal.zero_mem _
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h01 : (0 : ℕ) ≠ 1 := by decide
      simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, h01, ↓reduceIte,
        zero_mul, mul_one, zero_add]
      ring
  have hnot : X (0 : Fin 2) * X 1 ∉ exaIdeal := by
    intro hmem
    rw [exaIdeal_def, Ideal.mem_span_pair] at hmem
    obtain ⟨g₁, g₂, hEq⟩ := hmem
    let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hcoeff := congr_arg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff d₀) hEq
    have hmul0 : (g₁ * X (0 : Fin 2) ^ 2).coeff d₀ = 0 := by
      rw [X_pow_eq_monomial, coeff_mul_monomial']
      split_ifs with hle
      · have h0 := Finsupp.le_def.mp hle 0
        simp [d₀] at h0
      · rfl
    have hmul1 : (g₂ * X (1 : Fin 2) ^ 2).coeff d₀ = 0 := by
      rw [X_pow_eq_monomial, coeff_mul_monomial']
      split_ifs with hle
      · have h1 := Finsupp.le_def.mp hle 1
        simp [d₀] at h1
      · rfl
    have hlhs : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℂ).coeff d₀ = 1 := by
      rw [X, X, monomial_mul_monomial, one_mul, coeff_monomial,
        ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hmul0, hmul1, add_zero, hlhs] at hcoeff
    exact one_ne_zero hcoeff.symm
  exact ⟨hint, hsharp, hnot⟩

/-- In `ℂ[x, y]`, `exaIdeal < idealSharp exaIdeal`. -/
theorem exa_strict : exaIdeal < idealSharp exaIdeal :=
  lt_of_le_of_ne (le_idealSharp exaIdeal) fun hEq ↦ exa_witness.2.2 (hEq ▸ exa_witness.2.1)

end Exa

section LemmaEx

/-- For a connected `ℕ`-graded `k`-algebra (`ℛ 0 ≤ ⊥`), every nonzero degree-1 element
`x ∈ I^#` for a homogeneous proper ideal `I` is a nonempty finite sum of degree-1 elements `b`
satisfying `b ^ n ∈ I ^ n` for a common `n ≥ 1`. -/
theorem lem_ex {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (ℛ : ℕ → Submodule k R) [GradedAlgebra ℛ]
    (hconn : ∀ r ∈ ℛ 0, r ∈ (⊥ : Subalgebra k R))
    {I : Ideal R} (hI_hom : I.IsHomogeneous ℛ) (hI_ne : I ≠ ⊤)
    {x : R} (hx_mem : x ∈ idealSharp I) (hx_ne : x ≠ 0) (hx_deg : x ∈ ℛ 1) :
    ∃ (s : List R) (n : ℕ), s ≠ [] ∧ 1 ≤ n ∧ (∀ b ∈ s, b ∈ ℛ 1 ∧ b ^ n ∈ I ^ n) ∧ x = s.sum := by
  classical
  obtain ⟨t', n, hn_pos, ht', hxt'⟩ := idealSharp_exists_common_pow hx_mem
  have hIn_hom : (I ^ n).IsHomogeneous ℛ := isHomogeneous_ideal_pow ℛ hI_hom n
  let s : List R := (t'.map (GradedRing.proj ℛ 1)).filter (· ≠ 0)
  have hprojx : GradedRing.proj ℛ 1 x = x := by
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same ℛ hx_deg]
  have hx_sum : x = s.sum := by
    dsimp only [s]
    rw [list_sum_filter_ne_zero, ← map_list_sum, ← hxt', hprojx]
  have hs_ne : s ≠ [] := fun hs_nil ↦ hx_ne (by rw [hx_sum, hs_nil, List.sum_nil])
  refine ⟨s, n, hs_ne, hn_pos, fun y hy ↦ ?_, hx_sum⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    obtain ⟨hb_ne, hb_pow⟩ := ht' b hb
    obtain ⟨d₀, hd₀_ne, hd₀_lt⟩ := exists_minDegree_component ℛ hb_ne
    have hbstar_pow : (DirectSum.decompose ℛ b d₀ : R) ^ n ∈ I ^ n := by
      rw [← (coe_decompose_pow_min ℛ hd₀_lt n).2]
      exact hIn_hom.mem_iff.mp hb_pow (n * d₀)
    have hd₀_pos : 1 ≤ d₀ := by
      by_contra hlt
      have hd0 : d₀ = 0 := by omega
      subst hd0
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hconn _ (DirectSum.decompose ℛ b 0).2)
      have hc_ne : c ≠ 0 := fun hc0 ↦ hd₀_ne (by rw [← hc, hc0, map_zero])
      have hunit : IsUnit ((DirectSum.decompose ℛ b 0 : R) ^ n) := by
        rw [← hc, ← map_pow]
        exact (IsUnit.mk0 c hc_ne).pow n |>.map (algebraMap k R)
      exact hI_ne (Ideal.eq_top_of_isUnit_mem I
        (Ideal.pow_le_self (by omega : n ≠ 0) hbstar_pow) hunit)
    rw [GradedRing.proj_apply]
    refine ⟨(DirectSum.decompose ℛ b 1).2, ?_⟩
    by_cases h1 : d₀ = 1
    · subst h1
      exact hbstar_pow
    · rw [hd₀_lt 1 (Nat.lt_of_le_of_ne hd₀_pos (Ne.symm h1)), zero_pow (by omega : n ≠ 0)]
      exact (I ^ n).zero_mem

/-- Corollary of `lem_ex` for quotients `A ⧸ J` of standard-graded `k`-algebras `A` by
homogeneous ideals `J`. -/
theorem lem_ex_standardGraded_quotient {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (hstd : GradedAlgebra.IsStandardGraded k 𝒜)
    {J : Ideal A} (hJ : J.IsHomogeneous 𝒜)
    {I : Ideal (A ⧸ J)}
    (hI_hom :
      let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 J hJ
      I.IsHomogeneous (TauCeti.GradedAlgebra.quotientPiece 𝒜 J))
    (hI_ne : I ≠ ⊤)
    {x : A ⧸ J} (hx_mem : x ∈ idealSharp I) (hx_ne : x ≠ 0)
    (hx_deg : x ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 J 1) :
    ∃ (s : List (A ⧸ J)) (n : ℕ), s ≠ [] ∧ 1 ≤ n ∧
      (∀ b ∈ s, b ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 J 1 ∧ b ^ n ∈ I ^ n) ∧
      x = s.sum := by
  let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 J hJ
  have hstdQ : GradedAlgebra.IsStandardGraded k (TauCeti.GradedAlgebra.quotientPiece 𝒜 J) :=
    hstd.quotient hJ
  exact lem_ex (TauCeti.GradedAlgebra.quotientPiece 𝒜 J) hstdQ.1 hI_hom hI_ne hx_mem hx_ne hx_deg

end LemmaEx

section Exb

open MvPolynomial

/-- Ambient polynomial ring `𝔽₂[A, B, T]` for the non-idempotence example. -/
abbrev ExbPoly : Type := MvPolynomial (Fin 3) (ZMod 2)

/-- Defining ideal `⟨A^3 - B^3, T^3 - A^2 B - A B^2⟩` for `ExbRing`. -/
noncomputable def ExbRelIdeal : Ideal ExbPoly :=
  Ideal.span {X 0 ^ 3 - X 1 ^ 3, X 2 ^ 3 - X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2}

/-- Definitional unfolding of `ExbRelIdeal`. -/
lemma ExbRelIdeal_def :
    ExbRelIdeal =
      Ideal.span {X (0 : Fin 3) ^ 3 - X 1 ^ 3, X 2 ^ 3 - X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2} := by
  rfl

/-- Ambient graded quotient ring `𝔽₂[A, B, T] / ⟨A^3 - B^3, T^3 - A^2 B - A B^2⟩`. -/
abbrev ExbRing : Type := ExbPoly ⧸ ExbRelIdeal

/-- Residue class `a` of `A` in `ExbRing`. -/
noncomputable def exbA : ExbRing := Ideal.Quotient.mk ExbRelIdeal (X 0)

/-- Definitional unfolding of `exbA`. -/
lemma exbA_def : exbA = Ideal.Quotient.mk ExbRelIdeal (X 0) := by rfl

/-- Residue class `b` of `B` in `ExbRing`. -/
noncomputable def exbB : ExbRing := Ideal.Quotient.mk ExbRelIdeal (X 1)

/-- Definitional unfolding of `exbB`. -/
lemma exbB_def : exbB = Ideal.Quotient.mk ExbRelIdeal (X 1) := by rfl

/-- Residue class `t` of `T` in `ExbRing`. -/
noncomputable def exbT : ExbRing := Ideal.Quotient.mk ExbRelIdeal (X 2)

/-- Definitional unfolding of `exbT`. -/
lemma exbT_def : exbT = Ideal.Quotient.mk ExbRelIdeal (X 2) := by rfl

/-- Ideal `I = ⟨a⟩ ⊆ ExbRing`. -/
noncomputable def exbIdeal : Ideal ExbRing := Ideal.span {exbA}

/-- Definitional unfolding of `exbIdeal`. -/
lemma exbIdeal_def : exbIdeal = Ideal.span {exbA} := by rfl

section ExbLocalGraded

private noncomputable local instance instExbPolyGraded :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 3) (ZMod 2)) :=
  MvPolynomial.gradedAlgebra

private lemma exbRelIdeal_isHomogeneous :
    ExbRelIdeal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) (ZMod 2)) := by
  rw [ExbRelIdeal_def]
  refine Ideal.homogeneous_span _ _ fun g hg ↦ ?_
  rcases hg with rfl | rfl
  · refine ⟨3, (MvPolynomial.mem_homogeneousSubmodule 3 _).mpr ?_⟩
    exact ((isHomogeneous_X (ZMod 2) 0).pow 3).sub ((isHomogeneous_X (ZMod 2) 1).pow 3)
  · refine ⟨3, (MvPolynomial.mem_homogeneousSubmodule 3 _).mpr ?_⟩
    exact (((isHomogeneous_X (ZMod 2) 2).pow 3).sub
      (((isHomogeneous_X (ZMod 2) 0).pow 2).mul (isHomogeneous_X (ZMod 2) 1))).sub
      ((isHomogeneous_X (ZMod 2) 0).mul ((isHomogeneous_X (ZMod 2) 1).pow 2))

private noncomputable local instance instExbRingGraded :
    GradedAlgebra
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin 3) (ZMod 2)) ExbRelIdeal) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ exbRelIdeal_isHomogeneous

private lemma exbRelIdeal_support_ge_three {f : ExbPoly} (hf : f ∈ ExbRelIdeal)
    {e : Fin 3 →₀ ℕ} (he : e ∈ f.support) : 3 ≤ e.degree := by
  rw [ExbRelIdeal_def] at hf
  have hwt := support_weight_ge_of_mem_span (fun _ : Fin 3 ↦ (1 : ℕ)) (D := 3) (fun g hg ↦ ?_)
    hf e he
  · rw [Finsupp.weight_apply] at hwt
    rw [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype e (fun _ c ↦ c) (fun _ ↦ rfl)]
    simpa [smul_eq_mul, mul_one] using hwt
  · have hx (i : Fin 3) :
        (X i : ExbPoly).IsWeightedHomogeneous (fun _ : Fin 3 ↦ (1 : ℕ)) 1 :=
      isWeightedHomogeneous_X (ZMod 2) (fun _ ↦ 1) i
    rcases hg with rfl | rfl
    · have h0 : (X (0 : Fin 3) ^ 3 : ExbPoly).IsWeightedHomogeneous (fun _ ↦ 1) 3 := by
        simpa using (hx 0).pow 3
      have h1 : (X (1 : Fin 3) ^ 3 : ExbPoly).IsWeightedHomogeneous (fun _ ↦ 1) 3 := by
        simpa using (hx 1).pow 3
      exact ⟨3, le_rfl, h0.sub h1⟩
    · have h2 : (X (2 : Fin 3) ^ 3 : ExbPoly).IsWeightedHomogeneous (fun _ ↦ 1) 3 := by
        simpa using (hx 2).pow 3
      have h01 : (X (0 : Fin 3) ^ 2 * X 1 : ExbPoly).IsWeightedHomogeneous (fun _ ↦ 1) 3 := by
        simpa using ((hx 0).pow 2).mul (hx 1)
      have h02 : (X (0 : Fin 3) * X 1 ^ 2 : ExbPoly).IsWeightedHomogeneous (fun _ ↦ 1) 3 := by
        simpa using (hx 0).mul ((hx 1).pow 2)
      exact ⟨3, le_rfl, (h2.sub h01).sub h02⟩

private lemma exbT_notMem_span_ab : exbT ∉ Ideal.span {exbA, exbB} := by
  intro hmem
  rw [Ideal.mem_span_pair] at hmem
  obtain ⟨u, v, huv⟩ := hmem
  obtain ⟨U, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨V, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [exbT_def, exbA_def, exbB_def, ← map_mul, ← map_mul, ← map_add,
    Ideal.Quotient.eq] at huv
  have huv' : X (2 : Fin 3) - (U * X 0 + V * X 1) ∈ ExbRelIdeal := by
    simpa using ExbRelIdeal.neg_mem huv
  let d₀ : Fin 3 →₀ ℕ := Finsupp.single 2 1
  have hU0 : (U * X (0 : Fin 3)).coeff d₀ = 0 := by
    rw [X, coeff_mul_monomial']
    split_ifs with hle
    · have h0 := Finsupp.le_def.mp hle 0
      simp [d₀] at h0
    · rfl
  have hV1 : (V * X (1 : Fin 3)).coeff d₀ = 0 := by
    rw [X, coeff_mul_monomial']
    split_ifs with hle
    · have h1 := Finsupp.le_def.mp hle 1
      simp [d₀] at h1
    · rfl
  have hcoeff : (X (2 : Fin 3) - (U * X 0 + V * X 1)).coeff d₀ = 1 := by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hU0, hV1, add_zero, sub_zero,
      X, coeff_monomial, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  have hsupp : d₀ ∈ (X (2 : Fin 3) - (U * X 0 + V * X 1)).support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
  have hge := exbRelIdeal_support_ge_three huv' hsupp
  simp [d₀] at hge

private lemma exbRing_deg_one_form {y : ExbRing}
    (hy : y ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin 3) (ZMod 2)) ExbRelIdeal 1) :
    ∃ l₁ l₂ l₃ : ZMod 2, y = l₁ • exbA + l₂ • exbB + l₃ • exbT := by
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hp
  have hlin : ∀ q ∈ Submodule.span (ZMod 2) (Set.range (X : Fin 3 → ExbPoly)),
      ∃ l₁ l₂ l₃ : ZMod 2, q = l₁ • X 0 + l₂ • X 1 + l₃ • X 2 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add p q _ _ ihp ihq =>
      obtain ⟨a₁, b₁, c₁, hp'⟩ := ihp
      obtain ⟨a₂, b₂, c₂, hq'⟩ := ihq
      refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
      rw [hp', hq']
      simp only [add_smul]
      abel
    | smul r p _ ihp =>
      obtain ⟨a, b, c, hp'⟩ := ihp
      refine ⟨r * a, r * b, r * c, ?_⟩
      rw [hp']
      simp only [smul_add, smul_smul]
  obtain ⟨l₁, l₂, l₃, rfl⟩ := hlin p hp
  refine ⟨l₁, l₂, l₃, ?_⟩
  simp only [← Ideal.Quotient.mkₐ_eq_mk (ZMod 2) ExbRelIdeal, map_add, map_smul]
  simp only [Ideal.Quotient.mkₐ_eq_mk, exbA_def, exbB_def, exbT_def]

private noncomputable def exbEvalZero : ExbRing →+* ZMod 2 :=
  liftQuotientEval {X 0 ^ 3 - X 1 ^ 3, X 2 ^ 3 - X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2}
    (RingHom.id (ZMod 2)) ![0, 0, 0] fun g hg ↦ by rcases hg with rfl | rfl <;> simp

private noncomputable def exbHom1 : ExbRing →+* ZMod 2 :=
  liftQuotientEval {X 0 ^ 3 - X 1 ^ 3, X 2 ^ 3 - X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2}
    (RingHom.id (ZMod 2)) ![1, 1, 0] fun g hg ↦ by rcases hg with rfl | rfl <;> simp

private noncomputable def exbHom2 : ExbRing →+* Polynomial F4 :=
  liftQuotientEval {X 0 ^ 3 - X 1 ^ 3, X 2 ^ 3 - X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2}
    (Polynomial.C.comp (AdjoinRoot.of f4Poly))
    ![Polynomial.X ^ 3, Polynomial.C f4Omega * Polynomial.X ^ 3, Polynomial.X ^ 3] fun g hg ↦ by
      rcases hg with rfl | rfl
      · simp only [map_sub, map_pow, eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_pow, ← Polynomial.C_pow, f4Omega_cube, map_one, one_mul, sub_self]
      · simp only [map_sub, map_mul, map_pow, eval₂Hom_X', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        rw [mul_pow, ← Polynomial.C_pow,
          show (Polynomial.X ^ 3 : Polynomial F4) ^ 3 = Polynomial.X ^ 9 by ring,
          show (Polynomial.X ^ 3 : Polynomial F4) ^ 2 = Polynomial.X ^ 6 by ring]
        calc Polynomial.X ^ 9 - Polynomial.X ^ 6 * (Polynomial.C f4Omega * Polynomial.X ^ 3) -
            Polynomial.X ^ 3 * (Polynomial.C (f4Omega ^ 2) * Polynomial.X ^ 6)
            = Polynomial.C (1 - f4Omega - f4Omega ^ 2) * Polynomial.X ^ 9 := by
                simp only [map_sub, map_one]
                ring
          _ = 0 := by rw [f4Omega_one_add, map_zero, zero_mul]

private noncomputable def exbHom3 : ExbRing →+* F4 :=
  liftQuotientEval {X 0 ^ 3 - X 1 ^ 3, X 2 ^ 3 - X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2}
    (AdjoinRoot.of f4Poly) ![1, f4Omega, f4Omega] fun g hg ↦ by
      rcases hg with rfl | rfl
      · simp [f4Omega_cube]
      · simp only [map_sub, map_mul, map_pow, eval₂Hom_X', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul, f4Omega_cube]
        exact f4Omega_one_add

private noncomputable def exbHom4 : ExbRing →+* F4 :=
  liftQuotientEval {X 0 ^ 3 - X 1 ^ 3, X 2 ^ 3 - X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2}
    (AdjoinRoot.of f4Poly) ![1, f4Omega, 1] fun g hg ↦ by
      rcases hg with rfl | rfl
      · simp [f4Omega_cube]
      · simp only [map_sub, map_mul, map_pow, eval₂Hom_X', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul]
        exact f4Omega_one_add

private lemma exb_deg_eq_impossible {n : ℕ} (hn : 1 ≤ n) (c l₁ l₂ : ZMod 2) :
    (exbT + l₁ • exbA + l₂ • exbB) ^ n ≠ c • exbA ^ n := by
  intro hEq
  have h1 := congr_arg exbHom1 hEq
  have h2 := congr_arg exbHom2 hEq
  have h3 := congr_arg exbHom3 hEq
  have h4 := congr_arg exbHom4 hEq
  have ha1 : exbHom1 exbA = 1 := liftQuotientEval_mk_X _ _ _ _ 0
  have hb1 : exbHom1 exbB = 1 := liftQuotientEval_mk_X _ _ _ _ 1
  have ht1 : exbHom1 exbT = 0 := liftQuotientEval_mk_X _ _ _ _ 2
  have ha2 : exbHom2 exbA = Polynomial.X ^ 3 := liftQuotientEval_mk_X _ _ _ _ 0
  have hb2 : exbHom2 exbB = Polynomial.C f4Omega * Polynomial.X ^ 3 :=
    liftQuotientEval_mk_X _ _ _ _ 1
  have ht2 : exbHom2 exbT = Polynomial.X ^ 3 := liftQuotientEval_mk_X _ _ _ _ 2
  have ha3 : exbHom3 exbA = 1 := liftQuotientEval_mk_X _ _ _ _ 0
  have hb3 : exbHom3 exbB = f4Omega := liftQuotientEval_mk_X _ _ _ _ 1
  have ht3 : exbHom3 exbT = f4Omega := liftQuotientEval_mk_X _ _ _ _ 2
  have ha4 : exbHom4 exbA = 1 := liftQuotientEval_mk_X _ _ _ _ 0
  have hb4 : exbHom4 exbB = f4Omega := liftQuotientEval_mk_X _ _ _ _ 1
  have ht4 : exbHom4 exbT = 1 := liftQuotientEval_mk_X _ _ _ _ 2
  have hn0 : n ≠ 0 := by omega
  have hfield := f4_field_fact
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 c with rfl | rfl <;> rcases hz2 l₁ with rfl | rfl <;> rcases hz2 l₂ with rfl | rfl
  · simp only [zero_smul, add_zero, map_pow, map_zero, ht2] at h2
    exact pow_ne_zero n (pow_ne_zero 3 (Polynomial.X_ne_zero (R := F4))) h2
  · simp only [zero_smul, one_smul, add_zero, zero_add, map_pow, map_add, map_zero,
      ht1, hb1, one_pow] at h1
    exact one_ne_zero h1
  · simp only [zero_smul, one_smul, add_zero, zero_add, map_pow, map_add, map_zero,
      ht1, ha1, one_pow] at h1
    exact one_ne_zero h1
  · simp only [zero_smul, one_smul, map_pow, map_add, map_zero, ht2, ha2, hb2] at h2
    have hX2 : (Polynomial.X ^ 3 : Polynomial F4) + Polynomial.X ^ 3 = 0 := by
      have h2f : (2 : Polynomial F4) = 0 := by
        rw [show (2 : Polynomial F4) = (1 : Polynomial F4) + 1 from one_add_one_eq_two.symm,
          ← map_one Polynomial.C, ← map_add, f4_two_eq_zero 1, map_zero]
      rw [← two_mul, h2f, zero_mul]
    rw [hX2, zero_add] at h2
    exact pow_ne_zero n (mul_ne_zero (Polynomial.C_ne_zero.mpr f4Omega_ne_zero)
      (pow_ne_zero 3 Polynomial.X_ne_zero)) h2
  · simp only [zero_smul, one_smul, add_zero, map_pow, ht1, ha1, one_pow, zero_pow hn0] at h1
    exact zero_ne_one h1
  · simp only [zero_smul, one_smul, add_zero, map_pow, map_add, ht3, hb3, ha3, one_pow] at h3
    rw [f4_two_eq_zero f4Omega, zero_pow hn0] at h3
    exact zero_ne_one h3
  · simp only [zero_smul, one_smul, add_zero, map_pow, map_add, ht4, ha4, one_pow] at h4
    rw [show (1 : F4) + 1 = 0 from f4_two_eq_zero 1, zero_pow hn0] at h4
    exact zero_ne_one h4
  · simp only [one_smul, map_pow, map_add, ht1, ha1, hb1, one_pow] at h1
    rw [show (0 + 1 + 1 : ZMod 2) = 0 from rfl, zero_pow hn0] at h1
    exact zero_ne_one h1

/-- In `ExbRing`, `t ∉ I^#`. -/
theorem exb_t_notMem_sharp : exbT ∉ idealSharp exbIdeal := by
  intro ht_mem
  have hhom_A : exbA ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin 3) (ZMod 2)) ExbRelIdeal 1 :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (MvPolynomial.isHomogeneous_X _ 0)
  have hhom_T : exbT ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin 3) (ZMod 2)) ExbRelIdeal 1 :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (MvPolynomial.isHomogeneous_X _ 2)
  have hI_hom : exbIdeal.IsHomogeneous
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin 3) (ZMod 2)) ExbRelIdeal) :=
    Ideal.isHomogeneous_span_singleton _ ⟨1, hhom_A⟩
  have hI_ne : exbIdeal ≠ ⊤ := by
    intro htop
    have h1 : (1 : ExbRing) ∈ exbIdeal := htop ▸ Submodule.mem_top
    rw [exbIdeal_def, Ideal.mem_span_singleton] at h1
    obtain ⟨q, hq⟩ := h1
    have h0 := congr_arg exbEvalZero hq
    have ha0 : exbEvalZero exbA = 0 := liftQuotientEval_mk_X _ _ _ _ 0
    rw [map_one, map_mul, ha0, zero_mul] at h0
    exact one_ne_zero h0
  have ht_ne : exbT ≠ 0 := fun ht0 ↦
    exbT_notMem_span_ab (ht0 ▸ (Ideal.span {exbA, exbB}).zero_mem)
  obtain ⟨s, n, _, hn, hs, hsum⟩ := lem_ex_standardGraded_quotient
    (MvPolynomial.homogeneousSubmodule (Fin 3) (ZMod 2))
    (mvPolynomial_isStandardGraded (Fin 3) (ZMod 2))
    exbRelIdeal_isHomogeneous hI_hom hI_ne ht_mem ht_ne hhom_T
  have hexists : ∃ y ∈ s, y ∉ Ideal.span {exbA, exbB} := by
    by_contra hall
    push Not at hall
    exact exbT_notMem_span_ab (hsum ▸ list_sum_mem_of_mem _ hall)
  obtain ⟨y, hy_s, hy_not⟩ := hexists
  obtain ⟨hy_deg, hy_pow⟩ := hs y hy_s
  obtain ⟨l₁, l₂, l₃, hy_eq⟩ := exbRing_deg_one_form hy_deg
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hl3 : l₃ = 1 := by
    rcases hz2 l₃ with rfl | rfl
    · exfalso
      apply hy_not
      rw [hy_eq, zero_smul, add_zero, Algebra.smul_def, Algebra.smul_def]
      exact (Ideal.span {exbA, exbB}).add_mem
        ((Ideal.span {exbA, exbB}).mul_mem_left _ (Ideal.subset_span (by simp)))
        ((Ideal.span {exbA, exbB}).mul_mem_left _ (Ideal.subset_span (by simp)))
    · rfl
  subst hl3
  rw [one_smul] at hy_eq
  have hy_eq' : y = exbT + l₁ • exbA + l₂ • exbB := by rw [hy_eq]; abel
  rw [hy_eq', exbIdeal_def, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy_pow
  obtain ⟨q, hq⟩ := hy_pow
  let ℛ := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Fin 3) (ZMod 2)) ExbRelIdeal
  have hlhs_deg : (exbT + l₁ • exbA + l₂ • exbB) ^ n ∈ ℛ n := by
    have hmem1 : exbT + l₁ • exbA + l₂ • exbB ∈ ℛ 1 := by rw [← hy_eq']; exact hy_deg
    have hpow := SetLike.pow_mem_graded n hmem1
    rwa [smul_eq_mul, mul_one] at hpow
  have hAn_deg : exbA ^ n ∈ ℛ n := by
    have hpow := SetLike.pow_mem_graded n hhom_A
    rwa [smul_eq_mul, mul_one] at hpow
  have hq' : (exbT + l₁ • exbA + l₂ • exbB) ^ n = q * exbA ^ n := hq.trans (mul_comm _ _)
  have hproj := congr_arg (fun z : ExbRing ↦ (DirectSum.decompose ℛ z n : ExbRing)) hq'
  have hq_mul : (DirectSum.decompose ℛ (q * exbA ^ n) (0 + n) : ExbRing) =
      (DirectSum.decompose ℛ q 0 : ExbRing) * exbA ^ n :=
    DirectSum.coe_decompose_mul_add_of_right_mem ℛ hAn_deg
  rw [zero_add] at hq_mul
  rw [DirectSum.decompose_of_mem_same ℛ hlhs_deg, hq_mul] at hproj
  have hq0_bot : (DirectSum.decompose ℛ q 0 : ExbRing) ∈ (⊥ : Subalgebra (ZMod 2) ExbRing) :=
    ((mvPolynomial_isStandardGraded (Fin 3) (ZMod 2)).quotient exbRelIdeal_isHomogeneous).1 _
      (DirectSum.decompose ℛ q 0).2
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hq0_bot
  rw [← hc, ← Algebra.smul_def] at hproj
  exact exb_deg_eq_impossible hn c l₁ l₂ hproj

end ExbLocalGraded

/-- In `ExbRing`, `b ∈ I^#` and `t ∈ (I^#)^#`. -/
theorem exb_t_mem_sharp_sharp :
    exbB ∈ idealSharp exbIdeal ∧ exbT ∈ idealSharp (idealSharp exbIdeal) := by
  have hb3 : exbB ^ 3 = exbA ^ 3 := by
    have hrel : exbA ^ 3 - exbB ^ 3 = 0 := by
      rw [exbA_def, exbB_def, ← map_pow, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
        ExbRelIdeal_def]
      exact Ideal.subset_span (by simp)
    exact (sub_eq_zero.mp hrel).symm
  have hb_sharp : exbB ∈ idealSharp exbIdeal := by
    refine mem_idealSharp_of_pow_mem (n := 3) (by decide) ?_
    rw [hb3, exbIdeal_def]
    exact Ideal.pow_mem_pow (Ideal.subset_span rfl) 3
  have ha_sharp : exbA ∈ idealSharp exbIdeal :=
    le_idealSharp exbIdeal (by rw [exbIdeal_def]; exact Ideal.subset_span rfl)
  have ht3 : exbT ^ 3 = exbA ^ 2 * exbB + exbA * exbB ^ 2 := by
    have hrel : exbT ^ 3 - exbA ^ 2 * exbB - exbA * exbB ^ 2 = 0 := by
      rw [exbT_def, exbA_def, exbB_def, ← map_pow, ← map_pow, ← map_pow, ← map_mul,
        ← map_mul, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ExbRelIdeal_def]
      exact Ideal.subset_span (by simp)
    rw [sub_sub] at hrel
    exact sub_eq_zero.mp hrel
  have ht_sharp2 : exbT ∈ idealSharp (idealSharp exbIdeal) := by
    refine mem_idealSharp_of_pow_mem (n := 3) (by decide) ?_
    rw [ht3]
    refine (idealSharp exbIdeal ^ 3).add_mem ?_ ?_
    · rw [show idealSharp exbIdeal ^ 3 =
        idealSharp exbIdeal * idealSharp exbIdeal * idealSharp exbIdeal by ring,
        show exbA ^ 2 * exbB = exbA * exbA * exbB by ring]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul ha_sharp ha_sharp) hb_sharp
    · rw [show idealSharp exbIdeal ^ 3 =
        idealSharp exbIdeal * idealSharp exbIdeal * idealSharp exbIdeal by ring,
        show exbA * exbB ^ 2 = exbA * exbB * exbB by ring]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul ha_sharp hb_sharp) hb_sharp
  exact ⟨hb_sharp, ht_sharp2⟩

/-- In `ExbRing`, `I^# ≠ (I^#)^#`. -/
theorem exb_sharp_ne_sharp_sharp :
    idealSharp exbIdeal ≠ idealSharp (idealSharp exbIdeal) := fun hEq ↦
  exb_t_notMem_sharp (hEq ▸ exb_t_mem_sharp_sharp.2)

/-- In `ExbRing`, `I^# < (I^#)^#` and `I^# < I^{⊞}`. -/
theorem exb_strict :
    idealSharp exbIdeal < idealSharp (idealSharp exbIdeal) ∧
      idealSharp exbIdeal < idealBoxedSharp exbIdeal := by
  have h1 : idealSharp exbIdeal < idealSharp (idealSharp exbIdeal) :=
    lt_of_le_of_ne (le_idealSharp _) exb_sharp_ne_sharp_sharp
  have h2 : idealSharp exbIdeal < idealBoxedSharp exbIdeal :=
    lt_of_lt_of_le h1 (by
      rw [← idealSharpIter_one exbIdeal, ← idealSharpIter_succ exbIdeal 1]
      exact idealSharpIter_le_idealBoxedSharp exbIdeal 2)
  exact ⟨h1, h2⟩

/-- `idealSharp` fails to be idempotent on ideals of a commutative ring in general, hence is not a
closure operation. -/
theorem prop_sharp_closure_not_idempotent :
    ∃ (A : Type) (_ : CommRing A), ¬ IsClosureOperation (idealSharp : Ideal A → Ideal A) :=
  ⟨ExbRing, inferInstance, fun h ↦ exb_sharp_ne_sharp_sharp (h.idem exbIdeal)⟩

/-- `idealSharp` satisfies extensionality and monotonicity for ideals in any commutative ring,
but fails idempotence in general. -/
theorem prop_sharp_closure.{u} :
    (∀ {A : Type u} [CommRing A] (I : Ideal A), I ≤ idealSharp I) ∧
      (∀ {A : Type u} [CommRing A] {I J : Ideal A}, I ≤ J → idealSharp I ≤ idealSharp J) ∧
      ∃ (A : Type) (_ : CommRing A), ¬ IsClosureOperation (idealSharp : Ideal A → Ideal A) :=
  ⟨fun I ↦ prop_sharp_closure_extensional I, fun h ↦ prop_sharp_closure_monotone h,
    prop_sharp_closure_not_idempotent⟩

end Exb

end Papers.arxiv_2210_11979
