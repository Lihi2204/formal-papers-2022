module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04932.Decoupling
public import Papers.arxiv_2209_04932.SubsetReduction

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic

/-!
# Polynomial Partition Restriction and Decoupling Inequalities

Partition restriction $P_{\{X_1, \dots, X_d\}}$ of multivariate polynomials and the general
polynomial decoupling inequalities (for both product distributions $D^n$ and uniform subsets $S^n$,
with $\deg P \le d$ via $D - D$ as well as arbitrary degree) for Gowers and Karam,
*Equidistribution of high-rank polynomials with variables restricted to subsets of $\mathbb{F}_p$*
(`arXiv:2209.04932`).

## Main declarations

- Partition restriction: `polyRestrictPartition`, `polyRestrictPartition_def`,
  `coeff_polyRestrictPartition`, `polyRestrictPartition_add`, `polyRestrictPartition_sum`,
  `polyRestrictPartition_smul`, `polyRestrictPartition_monomial`,
  `totalDegree_polyRestrictPartition_le`, `polyRestrictPartition_eq_zero_of_hasAtMostVars_lt`.
- Polynomial decoupling identities and inequalities: `exists_mem_parts_of_card_support_le`,
  `sum_signCount_eval_eq_polyRestrictPartition`, `sum_signCount_eval_monomial_eq_prod_sub`,
  `sum_signCount_eval_eq_eval_sub`, `norm_biasPMF_eval_pow_le_decouple`,
  `norm_biasSet_eval_pow_le_decouple`, `norm_biasPMF_eval_pow_le_pmfSub`.

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`):
- Proposition 3.7 (decoupling inequality for polynomials) and equation (20)
  (decoupling inequality in the arbitrary case, line 910): `polyRestrictPartition`,
  `norm_biasPMF_eval_pow_le_pmfSub`, `norm_biasPMF_eval_pow_le_decouple`,
  `norm_biasSet_eval_pow_le_decouple`.

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2209_04932

/-! ### Partition restriction and polynomial decoupling inequalities -/

section PolynomialDecoupling

private lemma card_support_le_sum' {n : ℕ} (s : Fin n →₀ ℕ) :
    s.support.card ≤ s.sum fun _ e ↦ e := by
  rw [Finsupp.sum]
  calc
    s.support.card = ∑ _u ∈ s.support, 1 := by simp
    _ ≤ ∑ u ∈ s.support, s u :=
        Finset.sum_le_sum fun u hu ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)

/-- The polynomial $P_{\{X_1, \dots, X_d\}}$ obtained from `P` by retaining only monomials that
involve at least one variable from `X i` for every `i : Fin d`. -/
noncomputable def polyRestrictPartition {F : Type*} [CommSemiring F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ s ∈ P.support.filter (fun s ↦ ∀ i : Fin d, ∃ u ∈ X i, 1 ≤ s u),
    MvPolynomial.monomial s (P.coeff s)

lemma polyRestrictPartition_def {F : Type*} [CommSemiring F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    polyRestrictPartition X P =
      ∑ s ∈ P.support.filter (fun s ↦ ∀ i : Fin d, ∃ u ∈ X i, 1 ≤ s u),
        MvPolynomial.monomial s (P.coeff s) := by rfl

@[simp] lemma coeff_polyRestrictPartition {F : Type*} [CommSemiring F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) (P : MvPolynomial (Fin n) F) (s : Fin n →₀ ℕ) :
    (polyRestrictPartition X P).coeff s =
      if (∀ i : Fin d, ∃ u ∈ X i, 1 ≤ s u) then P.coeff s else 0 := by
  rw [polyRestrictPartition, MvPolynomial.coeff_sum]
  by_cases hs : ∀ i : Fin d, ∃ u ∈ X i, 1 ≤ s u
  · rw [ite_eq_left hs]
    by_cases hmem : s ∈ P.support
    · rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [MvPolynomial.coeff_monomial, hts]
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨hmem, hs⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hts : t ≠ s := fun heq ↦ hmem (heq ▸ (Finset.mem_filter.mp ht).1)
      simp [MvPolynomial.coeff_monomial, hts]
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hts : t ≠ s := fun heq ↦ hs (heq ▸ (Finset.mem_filter.mp ht).2)
    simp [MvPolynomial.coeff_monomial, hts]

@[simp] lemma polyRestrictPartition_zero {F : Type*} [CommSemiring F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) :
    polyRestrictPartition X (0 : MvPolynomial (Fin n) F) = 0 := by ext s; simp

/-- `polyRestrictPartition` is additive in the polynomial argument. -/
theorem polyRestrictPartition_add {F : Type*} [CommSemiring F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) (P Q : MvPolynomial (Fin n) F) :
    polyRestrictPartition X (P + Q) = polyRestrictPartition X P + polyRestrictPartition X Q := by
  ext s
  by_cases h : ∀ i : Fin d, ∃ u ∈ X i, 1 ≤ s u <;>
    simp [coeff_polyRestrictPartition, h]

/-- `polyRestrictPartition` commutes with finite sums. -/
theorem polyRestrictPartition_sum {F : Type*} [CommSemiring F] {n d : ℕ} {ι : Type*}
    (X : Fin d → Finset (Fin n)) (A : Finset ι) (P : ι → MvPolynomial (Fin n) F) :
    polyRestrictPartition X (∑ k ∈ A, P k) = ∑ k ∈ A, polyRestrictPartition X (P k) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert k A hk ih =>
    rw [Finset.sum_insert hk, polyRestrictPartition_add, ih, Finset.sum_insert hk]

/-- `polyRestrictPartition` commutes with scalar multiplication. -/
theorem polyRestrictPartition_smul {F : Type*} [CommSemiring F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) (c : F) (P : MvPolynomial (Fin n) F) :
    polyRestrictPartition X (c • P) = c • polyRestrictPartition X P := by
  ext s
  simp only [coeff_polyRestrictPartition, MvPolynomial.coeff_smul, smul_eq_mul]
  split_ifs <;> simp

lemma polyRestrictPartition_neg {F : Type*} [CommRing F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    polyRestrictPartition X (-P) = -polyRestrictPartition X P := by
  rw [← neg_one_smul F P, polyRestrictPartition_smul, neg_one_smul]

lemma polyRestrictPartition_sub {F : Type*} [CommRing F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) (P Q : MvPolynomial (Fin n) F) :
    polyRestrictPartition X (P - Q) = polyRestrictPartition X P - polyRestrictPartition X Q := by
  rw [sub_eq_add_neg, polyRestrictPartition_add, polyRestrictPartition_neg, ← sub_eq_add_neg]

/-- Action of `polyRestrictPartition` on a single monomial. -/
theorem polyRestrictPartition_monomial {F : Type*} [CommSemiring F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) (s : Fin n →₀ ℕ) (a : F) :
    polyRestrictPartition X (MvPolynomial.monomial s a) =
      if (∀ i : Fin d, ∃ u ∈ X i, 1 ≤ s u) then MvPolynomial.monomial s a else 0 := by
  classical
  ext t
  by_cases hs : ∀ i : Fin d, ∃ u ∈ X i, 1 ≤ s u
  · rw [coeff_polyRestrictPartition, ite_eq_left hs]
    by_cases hts : s = t
    · subst hts; rw [ite_eq_left hs]
    · simp [MvPolynomial.coeff_monomial, hts]
  · rw [ite_eq_right hs, coeff_polyRestrictPartition]
    by_cases hts : s = t
    · subst hts; rw [ite_eq_right hs]; simp
    · simp [MvPolynomial.coeff_monomial, hts]

lemma mem_support_polyRestrictPartition_iff {F : Type*} [CommSemiring F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) (P : MvPolynomial (Fin n) F) (s : Fin n →₀ ℕ) :
    s ∈ (polyRestrictPartition X P).support ↔
      s ∈ P.support ∧ ∀ i : Fin d, ∃ u ∈ X i, 1 ≤ s u := by
  rw [MvPolynomial.mem_support_iff, coeff_polyRestrictPartition, MvPolynomial.mem_support_iff]
  split_ifs with h
  · exact ⟨fun hne ↦ ⟨hne, h⟩, fun hne ↦ hne.1⟩
  · exact ⟨fun h0 ↦ False.elim (h0 rfl), fun hne ↦ False.elim (h hne.2)⟩

lemma support_polyRestrictPartition_subset {F : Type*} [CommSemiring F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    (polyRestrictPartition X P).support ⊆ P.support :=
  fun s hs ↦ ((mem_support_polyRestrictPartition_iff X P s).mp hs).1

/-- Restricting a polynomial to monomials meeting `X` does not increase `totalDegree`. -/
theorem totalDegree_polyRestrictPartition_le {F : Type*} [CommSemiring F] {n d : ℕ}
    (X : Fin d → Finset (Fin n)) (P : MvPolynomial (Fin n) F) :
    (polyRestrictPartition X P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_polyRestrictPartition_subset X P)

lemma hasAtMostVars_polyRestrictPartition {F : Type*} [CommSemiring F] {n d D : ℕ}
    (X : Fin d → Finset (Fin n)) {P : MvPolynomial (Fin n) F} (hP : HasAtMostVars D P) :
    HasAtMostVars D (polyRestrictPartition X P) :=
  hasAtMostVars_iff.mpr fun s hs ↦
    hasAtMostVars_iff.mp hP s (support_polyRestrictPartition_subset X P hs)

/-- If `X : Fin D → Finset (Fin n)` are pairwise disjoint and every monomial of `P` involves fewer
than `D` distinct variables, then `polyRestrictPartition X P = 0`. -/
theorem polyRestrictPartition_eq_zero_of_hasAtMostVars_lt {F : Type*} [CommSemiring F]
    {n D D' : ℕ} {X : Fin D → Finset (Fin n)} (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hD : D' < D) {P : MvPolynomial (Fin n) F} (hP : HasAtMostVars D' P) :
    polyRestrictPartition X P = 0 := by
  ext s
  rw [coeff_polyRestrictPartition]
  change (if ∀ i : Fin D, ∃ u ∈ X i, 1 ≤ s u then P.coeff s else 0) = 0
  split_ifs with hs
  · by_contra hne
    have hmem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
    choose u huX hu1 using hs
    have hinj : Function.Injective u := fun i j hij ↦ by
      by_contra hne'; exact Finset.disjoint_left.mp (hX i j hne') (huX i) (hij ▸ huX j)
    have hsub : Finset.univ.image u ⊆ s.support := fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact Finsupp.mem_support_iff.mpr (Nat.one_le_iff_ne_zero.mp (hu1 i))
    have hcard : D ≤ s.support.card := by
      simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub
    have := hasAtMostVars_iff.mp hP s hmem; omega
  · rfl

private lemma finsupp_sum_apply {ι α : Type*} (A : Finset ι) (g : ι → α →₀ ℕ) (v : α) :
    (∑ i ∈ A, g i) v = ∑ i ∈ A, g i v := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

/-- Every multi-index involving at most `D` distinct variables and meeting each of `D` pairwise
disjoint sets `X i` chooses a unique variable `u i ∈ X i` per part. -/
theorem exists_mem_parts_of_card_support_le {n D : ℕ} {X : Fin D → Finset (Fin n)}
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) {s : Fin n →₀ ℕ} (hcard : s.support.card ≤ D)
    (hs : ∀ i : Fin D, ∃ u ∈ X i, 1 ≤ s u) :
    ∃ u : Fin D → Fin n, (∀ i, u i ∈ X i) ∧ (∀ i, 1 ≤ s (u i)) ∧
      s = ∑ i : Fin D, Finsupp.single (u i) (s (u i)) := by
  choose u huX hu1 using hs
  have hinj : Function.Injective u := fun i j hij ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hX i j hne) (huX i) (hij ▸ huX j)
  have hsub : Finset.univ.image u ⊆ s.support := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact Finsupp.mem_support_iff.mpr (Nat.one_le_iff_ne_zero.mp (hu1 i))
  have hsup_eq : Finset.univ.image u = s.support :=
    Finset.eq_of_subset_of_card_le hsub
      (by simpa [Finset.card_image_of_injective _ hinj] using hcard)
  refine ⟨u, huX, hu1, ?_⟩
  ext v; rw [finsupp_sum_apply]
  by_cases hv : v ∈ s.support
  · rw [← hsup_eq, Finset.mem_image] at hv
    rcases hv with ⟨i, _, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; exact Finsupp.single_eq_of_ne (fun h ↦ hji (hinj h.symm))
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · rw [Finsupp.notMem_support_iff.mp hv]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hne : v ≠ u i := fun heq ↦ hv (heq ▸ hsub (Finset.mem_image_of_mem u (Finset.mem_univ i)))
    exact Finsupp.single_eq_of_ne hne

private lemma sum_signCount_eq_zero_of_indep {R : Type*} [CommRing R] {D : ℕ} (i₀ : Fin D)
    {g : (Fin D → Bool) → R}
    (hg : ∀ ν : Fin D → Bool, g (Function.update ν i₀ true) = g (Function.update ν i₀ false)) :
    ∑ ν : Fin D → Bool, (-1 : R) ^ signCount ν * g ν = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ν : Fin D → Bool ↦ ν i₀ = true)]
  have hbij : (∑ ν ∈ Finset.univ.filter (fun ν : Fin D → Bool ↦ ν i₀ = true),
      (-1 : R) ^ signCount ν * g ν) =
      - ∑ ν ∈ Finset.univ.filter (fun ν : Fin D → Bool ↦ ¬ ν i₀ = true),
          (-1 : R) ^ signCount ν * g ν := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun ν _ ↦ Function.update ν i₀ true) ?_ ?_ ?_ ?_).symm
    · intro ν _; simp
    · intro ν₁ h₁ ν₂ h₂ heq
      have hf₁ : ν₁ i₀ = false := Bool.not_eq_true _ ▸ (Finset.mem_filter.mp h₁).2
      have hf₂ : ν₂ i₀ = false := Bool.not_eq_true _ ▸ (Finset.mem_filter.mp h₂).2
      ext j; by_cases hj : j = i₀
      · subst hj; exact hf₁.trans hf₂.symm
      · simpa [Function.update_of_ne hj] using congrFun heq j
    · intro ν hν
      have ht : ν i₀ = true := (Finset.mem_filter.mp hν).2
      refine ⟨Function.update ν i₀ false, by simp, ?_⟩
      ext j; by_cases hj : j = i₀
      · subst hj; simp [ht]
      · simp [Function.update_of_ne hj]
    · intro ν hν
      have hf : ν i₀ = false := Bool.not_eq_true _ ▸ (Finset.mem_filter.mp hν).2
      have hupd_f : Function.update ν i₀ false = ν := by
        ext j; by_cases hj : j = i₀
        · subst hj; simp [hf]
        · simp [Function.update_of_ne hj]
      have hsc : signCount (Function.update ν i₀ true) = signCount ν + 1 := by
        have hset : Finset.univ.filter (fun j : Fin D ↦ Function.update ν i₀ true j = true) =
            insert i₀ (Finset.univ.filter (fun j : Fin D ↦ ν j = true)) := by
          ext j; by_cases hj : j = i₀
          · subst hj; simp [hf]
          · simp [hj]
        have hnot : i₀ ∉ Finset.univ.filter (fun j : Fin D ↦ ν j = true) := by simp [hf]
        rw [signCount_def, signCount_def, hset, Finset.card_insert_of_notMem hnot]
      rw [hsc, hg ν, hupd_f, pow_succ]; ring
  rw [hbij, neg_add_cancel]

/-- Monomials not meeting every part `X i` cancel out of the alternating decoupling sum, so
replacing `P` by `polyRestrictPartition X P` leaves the alternating sum unchanged. -/
theorem sum_signCount_eval_eq_polyRestrictPartition {F : Type*} [CommRing F] {n D : ℕ}
    (X : Fin D → Finset (Fin n)) (P : MvPolynomial (Fin n) F) (y₀ y₁ : Fin n → F) :
    (∑ ν : Fin D → Bool, (-1 : F) ^ signCount ν *
        MvPolynomial.eval
          (fun u ↦ if h : ∃ i, u ∈ X i then (if ν h.choose then y₁ u else y₀ u) else y₀ u) P) =
      ∑ ν : Fin D → Bool, (-1 : F) ^ signCount ν *
        MvPolynomial.eval
          (fun u ↦ if h : ∃ i, u ∈ X i then (if ν h.choose then y₁ u else y₀ u) else y₀ u)
          (polyRestrictPartition X P) := by
  let Q := P - polyRestrictPartition X P
  suffices h0 : (∑ ν : Fin D → Bool, (-1 : F) ^ signCount ν *
      MvPolynomial.eval
        (fun u ↦ if h : ∃ i, u ∈ X i then (if ν h.choose then y₁ u else y₀ u) else y₀ u) Q) = 0 by
    have hsub : (∑ ν : Fin D → Bool, (-1 : F) ^ signCount ν *
        MvPolynomial.eval
          (fun u ↦ if h : ∃ i, u ∈ X i then (if ν h.choose then y₁ u else y₀ u) else y₀ u) P) -
      (∑ ν : Fin D → Bool, (-1 : F) ^ signCount ν *
        MvPolynomial.eval
          (fun u ↦ if h : ∃ i, u ∈ X i then (if ν h.choose then y₁ u else y₀ u) else y₀ u)
          (polyRestrictPartition X P)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun ν _ ↦ ?_).trans h0
      rw [← mul_sub, ← map_sub]
    exact sub_eq_zero.mp hsub
  conv_lhs => arg 2; ext ν; rw [Q.as_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hnot_all : ¬ ∀ i : Fin D, ∃ u ∈ X i, 1 ≤ s u := fun hall ↦
    MvPolynomial.mem_support_iff.mp hs
      (by simp [Q, coeff_polyRestrictPartition, hall])
  push Not at hnot_all
  obtain ⟨i₀, hi₀⟩ := hnot_all
  refine sum_signCount_eq_zero_of_indep i₀ fun ν ↦ ?_
  simp only [MvPolynomial.eval_monomial]; congr 1
  refine Finsupp.prod_congr fun u hu ↦ ?_
  have hspos : 1 ≤ s u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
  have hu_not : u ∉ X i₀ := fun hmem ↦ Nat.not_le_of_gt (hi₀ u hmem) hspos
  by_cases hex : ∃ i, u ∈ X i
  · rw [dite_eq_left hex, dite_eq_left hex]
    have hne : hex.choose ≠ i₀ := fun heq ↦ hu_not (heq ▸ hex.choose_spec)
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
  · rw [dite_eq_right hex, dite_eq_right hex]

private lemma monomial_sum_single_eq {F : Type*} [CommSemiring F] {n D : ℕ}
    (u : Fin D → Fin n) (e : Fin D → ℕ) (a : F) :
    MvPolynomial.monomial (∑ j : Fin D, Finsupp.single (u j) (e j)) a =
      MvPolynomial.C a * ∏ j : Fin D, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F) ^ (e j) := by
  have hprod : ∀ A : Finset (Fin D),
      MvPolynomial.monomial (∑ j ∈ A, Finsupp.single (u j) (e j)) (1 : F) =
        ∏ j ∈ A, (MvPolynomial.X (u j) : MvPolynomial (Fin n) F) ^ (e j) := by
    intro A; induction A using Finset.induction_on with
    | empty => simp
    | insert j A hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, ← ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [← hprod Finset.univ, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add,
    mul_one]

/-- Alternating decoupling sum for a monomial $\prod_{j=1}^D x_{u_j}^{e_j}$ with $u_j \in X_j$ for
pairwise disjoint $X_1, \dots, X_D$. -/
theorem sum_signCount_eval_monomial_eq_prod_sub {F : Type*} [CommRing F] {n D : ℕ}
    {X : Fin D → Finset (Fin n)} (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    {u : Fin D → Fin n} (hu : ∀ j, u j ∈ X j) (e : Fin D → ℕ) (a : F) (y₀ y₁ : Fin n → F) :
    (∑ ν : Fin D → Bool, (-1 : F) ^ signCount ν *
        MvPolynomial.eval
          (fun v ↦ if h : ∃ i, v ∈ X i then (if ν h.choose then y₁ v else y₀ v) else y₀ v)
          (MvPolynomial.monomial (∑ j : Fin D, Finsupp.single (u j) (e j)) a)) =
      a * ∏ j : Fin D, ((y₀ (u j)) ^ (e j) - (y₁ (u j)) ^ (e j)) := by
  have hsel : ∀ (ν : Fin D → Bool) (j : Fin D),
      (if h : ∃ i, u j ∈ X i then (if ν h.choose then y₁ (u j) else y₀ (u j)) else y₀ (u j)) =
        if ν j then y₁ (u j) else y₀ (u j) := by
    intro ν j
    have hex : ∃ i, u j ∈ X i := ⟨j, hu j⟩
    rw [dite_eq_left hex]
    have hcj : hex.choose = j := by
      by_contra hne; exact Finset.disjoint_left.mp (hX _ _ hne) hex.choose_spec (hu j)
    rw [hcj]
  simp_rw [monomial_sum_single_eq, map_mul, MvPolynomial.eval_C, map_prod, map_pow,
    MvPolynomial.eval_X, hsel]
  calc
    (∑ ν : Fin D → Bool, (-1 : F) ^ signCount ν *
        (a * ∏ j : Fin D, (if ν j then y₁ (u j) else y₀ (u j)) ^ (e j)))
      = a * ∑ ν : Fin D → Bool,
          ∏ j : Fin D, (if ν j then -((y₁ (u j)) ^ (e j)) else (y₀ (u j)) ^ (e j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [neg_one_pow_signCount_eq_prod, mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; cases ν j <;> simp
    _ = a * ∏ j : Fin D, ((y₀ (u j)) ^ (e j) - (y₁ (u j)) ^ (e j)) := by
        congr 1
        rw [(Fintype.prod_sum fun (j : Fin D) (b : Bool) ↦
          if b then -((y₁ (u j)) ^ (e j)) else (y₀ (u j)) ^ (e j)).symm]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Fintype.sum_bool]; simp [sub_eq_add_neg, add_comm]

/-- Polynomial decoupling identity: when `P.totalDegree ≤ d` and `X : Fin d → Finset (Fin n)` are
pairwise disjoint, the alternating decoupling sum of `P` equals the evaluation of
`polyRestrictPartition X P` at `y₀ - y₁`. -/
theorem sum_signCount_eval_eq_eval_sub {F : Type*} [CommRing F] {n d : ℕ}
    {X : Fin d → Finset (Fin n)} (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) (y₀ y₁ : Fin n → F) :
    (∑ ν : Fin d → Bool, (-1 : F) ^ signCount ν *
        MvPolynomial.eval
          (fun u ↦ if h : ∃ i, u ∈ X i then (if ν h.choose then y₁ u else y₀ u) else y₀ u) P) =
      MvPolynomial.eval (y₀ - y₁) (polyRestrictPartition X P) := by
  rw [sum_signCount_eval_eq_polyRestrictPartition]
  conv_lhs => arg 2; ext ν; rw [(polyRestrictPartition X P).as_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [(polyRestrictPartition X P).as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hsP, hsX⟩ := (mem_support_polyRestrictPartition_iff X P s).mp hs
  have hdeg : (s.sum fun _ e ↦ e) ≤ d := (MvPolynomial.le_totalDegree hsP).trans hP
  have hcard : s.support.card ≤ d := (card_support_le_sum' s).trans hdeg
  obtain ⟨u, huX, hu1, hs_eq⟩ := exists_mem_parts_of_card_support_le hX hcard hsX
  have hinj : Function.Injective u := fun i j hij ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (hX i j hne) (huX i) (hij ▸ huX j)
  have hsum_u : ∑ i : Fin d, s (u i) = s.sum fun _ e ↦ e := by
    have hsup : s.support = Finset.univ.image u :=
      (Finset.eq_of_subset_of_card_le
        (fun v hv ↦ by
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
          exact Finsupp.mem_support_iff.mpr (Nat.one_le_iff_ne_zero.mp (hu1 i)))
        (by simpa [Finset.card_image_of_injective _ hinj] using hcard)).symm
    rw [Finsupp.sum, hsup, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  have heq1 : ∀ i : Fin d, s (u i) = 1 := by
    intro i; by_contra hne1
    have hgt : d < ∑ j : Fin d, s (u j) := by
      calc
        d = 1 + (Finset.univ.erase i).card := by
            have hcard_erase : (Finset.univ.erase i).card + 1 = d := by
              simpa [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ i)
            omega
        _ < s (u i) + ∑ _j ∈ Finset.univ.erase i, 1 := by
            have := hu1 i; rw [Finset.sum_const, smul_eq_mul, mul_one]; omega
        _ ≤ s (u i) + ∑ j ∈ Finset.univ.erase i, s (u j) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ hu1 j) _
        _ = ∑ j : Fin d, s (u j) :=
            Finset.add_sum_erase Finset.univ (fun j ↦ s (u j)) (Finset.mem_univ i)
    omega
  have hs_one : s = ∑ i : Fin d, Finsupp.single (u i) 1 := by
    conv_lhs => rw [hs_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [heq1 i]
  rw [hs_one, sum_signCount_eval_monomial_eq_prod_sub hX huX (fun _ ↦ 1) _ y₀ y₁,
    monomial_sum_single_eq, map_mul, MvPolynomial.eval_C, map_prod]
  simp [Pi.sub_apply]

/-- General polynomial decoupling inequality under a product distribution $D^n$ for pairwise
disjoint subsets $X_1, \dots, X_D \subseteq [n]$ ($D \ge 1$). -/
theorem norm_biasPMF_eval_pow_le_decouple {p n D : ℕ} [NeZero p] (hD : 1 ≤ D)
    (D_dist : PMF (ZMod p)) {X : Fin D → Finset (Fin n)}
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (P : MvPolynomial (Fin n) (ZMod p)) (t : ZMod p) :
    ‖biasPMF t D_dist (fun x ↦ MvPolynomial.eval x P)‖ ^ (2 ^ D) ≤
      (∑ y₀ : Fin n → ZMod p, ∑ y₁ : Fin n → ZMod p,
        (∏ u : Fin n, ((D_dist (y₀ u)).toReal : ℂ) * ((D_dist (y₁ u)).toReal : ℂ)) *
          charOf p t (∑ ν : Fin D → Bool, (-1 : ZMod p) ^ signCount ν *
            MvPolynomial.eval
              (fun u ↦ if h : ∃ i, u ∈ X i then (if ν h.choose then y₁ u else y₀ u) else y₀ u)
              (polyRestrictPartition X P))).re := by
  let R := {u : Fin n // ¬ ∃ i : Fin D, u ∈ X i}
  let W : Fin D → Type := fun i ↦ X i → ZMod p
  let glue : (R → ZMod p) → (∀ i : Fin D, W i) → (Fin n → ZMod p) :=
    fun z w u ↦ if h : ∃ i, u ∈ X i then w h.choose ⟨u, h.choose_spec⟩ else z ⟨u, h⟩
  let eSplit : ((R → ZMod p) × (∀ i : Fin D, W i)) ≃ (Fin n → ZMod p) :=
    { toFun := fun q ↦ glue q.1 q.2
      invFun := fun x ↦ (fun r ↦ x r.1, fun i u ↦ x u.1)
      left_inv := fun ⟨z, w⟩ ↦ by
        refine Prod.ext (funext fun r ↦ dite_eq_right r.2) (funext fun i ↦ funext fun u ↦ ?_)
        have hex : ∃ j, u.1 ∈ X j := ⟨i, u.2⟩
        have hci : hex.choose = i := by
          by_contra hne; exact Finset.disjoint_left.mp (hX _ _ hne) hex.choose_spec u.2
        have hcast : ∀ (j : Fin D) (hj : u.1 ∈ X j), j = i → w j ⟨u.1, hj⟩ = w i u := by
          rintro j hj rfl; rfl
        exact (dite_eq_left hex).trans (hcast hex.choose hex.choose_spec hci)
      right_inv := fun x ↦ by ext u; dsimp only [glue]; split_ifs <;> rfl }
  let wR : (R → ZMod p) → ℝ := fun z ↦ ∏ r : R, (D_dist (z r)).toReal
  let DW : ∀ i : Fin D, PMF (W i) := fun i ↦ pmfPi (fun _ : X i ↦ D_dist)
  have hprod_eSplit : ∀ (z : R → ZMod p) (w : ∀ i, W i),
      (∏ u : Fin n, ((D_dist (eSplit (z, w) u)).toReal : ℂ)) =
        (wR z : ℂ) * ∏ i : Fin D, ((DW i (w i)).toReal : ℂ) := by
    intro z w
    have hsplit : (∏ u : Fin n, (D_dist (eSplit (z, w) u)).toReal) =
        (wR z) * ∏ i : Fin D, (DW i (w i)).toReal := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun u : Fin n ↦ ∃ i : Fin D, u ∈ X i), mul_comm]
      congr 1
      · let S := Finset.univ.filter (fun u : Fin n ↦ ¬ ∃ i : Fin D, u ∈ X i)
        let eR : R ≃ ↥S :=
          { toFun := fun r ↦ ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
            invFun := fun r ↦ ⟨r.1, (Finset.mem_filter.mp r.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Finset.prod_coe_sort S fun u ↦ (D_dist (eSplit (z, w) u)).toReal,
          ← eR.prod_comp]
        exact Finset.prod_congr rfl fun r _ ↦ by
          dsimp only [eSplit, glue, Equiv.coe_fn_mk, eR]; rw [dite_eq_right r.2]
      · have hbi : Finset.univ.filter (fun u : Fin n ↦ ∃ i : Fin D, u ∈ X i) =
            Finset.univ.biUnion X := by ext u; simp
        rw [hbi, Finset.prod_biUnion (fun i _ j _ hij ↦ hX i j hij)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Finset.prod_coe_sort (X i) fun u ↦ (D_dist (eSplit (z, w) u)).toReal]
        dsimp only [DW]; rw [pmfPi_toReal]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        exact congrArg (fun a ↦ (D_dist a).toReal)
          (congrFun (congrFun (congrArg Prod.snd (eSplit.left_inv (z, w))) i) u)
    rw [← Complex.ofReal_prod, hsplit, Complex.ofReal_mul]
    simp_rw [Complex.ofReal_prod]
  have hwR_nonneg : ∀ z : R → ZMod p, 0 ≤ wR z :=
    fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hwR_sum : ∑ z : R → ZMod p, wR z = 1 := by
    simpa only [wR, pmfPi_toReal] using sum_pmf_toReal_eq_one (pmfPi fun _ : R ↦ D_dist)
  have hbias : biasPMF t D_dist (fun x ↦ MvPolynomial.eval x P) =
      ∑ z : R → ZMod p, (wR z : ℂ) *
        (∑ w : ∀ i, W i, (∏ i, ((DW i (w i)).toReal : ℂ)) *
          charOf p t (MvPolynomial.eval (glue z w) P)) := by
    rw [biasPMF_def, ← eSplit.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change (∏ u : Fin n, ((D_dist (eSplit (z, w) u)).toReal : ℂ)) *
        charOf p t (MvPolynomial.eval (glue z w) P) = _
    rw [hprod_eSplit z w, mul_assoc]
  have htri : ‖biasPMF t D_dist (fun x ↦ MvPolynomial.eval x P)‖ ≤
      ∑ z : R → ZMod p, wR z *
        ‖∑ w : ∀ i, W i, (∏ i, ((DW i (w i)).toReal : ℂ)) *
          charOf p t (MvPolynomial.eval (glue z w) P)‖ := by
    rw [hbias]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ ↦ ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwR_nonneg z)]
  have hjen : ‖biasPMF t D_dist (fun x ↦ MvPolynomial.eval x P)‖ ^ (2 ^ D) ≤
      ∑ z : R → ZMod p, wR z *
        ‖∑ w : ∀ i, W i, (∏ i, ((DW i (w i)).toReal : ℂ)) *
          charOf p t (MvPolynomial.eval (glue z w) P)‖ ^ (2 ^ D) :=
    (pow_le_pow_left₀ (norm_nonneg _) htri (2 ^ D)).trans
      (pow_two_pow_sum_mul_le hwR_nonneg hwR_sum (fun _ ↦ norm_nonneg _) D)
  have hdec : ∑ z : R → ZMod p, wR z *
        ‖∑ w : ∀ i, W i, (∏ i, ((DW i (w i)).toReal : ℂ)) *
          charOf p t (MvPolynomial.eval (glue z w) P)‖ ^ (2 ^ D) ≤
      ∑ z : R → ZMod p, wR z *
        (∑ w₀ : ∀ i, W i, ∑ w₁ : ∀ i, W i,
          (∏ i, ((DW i (w₀ i)).toReal : ℂ) * ((DW i (w₁ i)).toReal : ℂ)) *
            charOf p t (∑ ν : Fin D → Bool, (-1 : ZMod p) ^ signCount ν *
              MvPolynomial.eval (glue z (fun i ↦ if ν i then w₁ i else w₀ i)) P)).re :=
    Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
      (norm_expect_charOf_pow_le_decouple hD DW (fun w ↦ MvPolynomial.eval (glue z w) P) t)
      (hwR_nonneg z)
  refine hjen.trans (hdec.trans_eq ?_)
  have hZ : (∑ y₀ : Fin n → ZMod p, ∑ y₁ : Fin n → ZMod p,
      (∏ u : Fin n, ((D_dist (y₀ u)).toReal : ℂ) * ((D_dist (y₁ u)).toReal : ℂ)) *
        charOf p t (∑ ν : Fin D → Bool, (-1 : ZMod p) ^ signCount ν *
          MvPolynomial.eval
            (fun u ↦ if h : ∃ i, u ∈ X i then (if ν h.choose then y₁ u else y₀ u) else y₀ u)
            (polyRestrictPartition X P))) =
      ∑ z : R → ZMod p, (wR z : ℂ) *
        (∑ w₀ : ∀ i, W i, ∑ w₁ : ∀ i, W i,
          (∏ i, ((DW i (w₀ i)).toReal : ℂ) * ((DW i (w₁ i)).toReal : ℂ)) *
            charOf p t (∑ ν : Fin D → Bool, (-1 : ZMod p) ^ signCount ν *
              MvPolynomial.eval (glue z (fun i ↦ if ν i then w₁ i else w₀ i)) P)) := by
    simp_rw [← sum_signCount_eval_eq_polyRestrictPartition]
    rw [← eSplit.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
    rw [← eSplit.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    have hglue_eq : ∀ (z₁ : R → ZMod p) (w₁ : ∀ i, W i) (ν : Fin D → Bool),
        (fun u ↦ if h : ∃ i, u ∈ X i then
            (if ν h.choose then eSplit (z₁, w₁) u else eSplit (z, w₀) u)
          else eSplit (z, w₀) u) =
        glue z (fun i ↦ if ν i then w₁ i else w₀ i) := by
      intro z₁ w₁ ν; ext u; dsimp only [eSplit, glue, Equiv.coe_fn_mk]; split_ifs <;> rfl
    simp_rw [hglue_eq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    have hfactor : ∀ z₁ : R → ZMod p,
        (∏ u : Fin n, ((D_dist (eSplit (z, w₀) u)).toReal : ℂ) *
          ((D_dist (eSplit (z₁, w₁) u)).toReal : ℂ)) =
        (wR z₁ : ℂ) * ((wR z : ℂ) *
          ∏ i : Fin D, ((DW i (w₀ i)).toReal : ℂ) * ((DW i (w₁ i)).toReal : ℂ)) := fun z₁ ↦ by
      rw [Finset.prod_mul_distrib, hprod_eSplit z w₀, hprod_eSplit z₁ w₁, Finset.prod_mul_distrib]
      ring
    simp_rw [hfactor, mul_assoc, ← Finset.sum_mul, ← Complex.ofReal_sum, hwR_sum,
      Complex.ofReal_one, one_mul]
  simpa [Complex.re_sum] using (congrArg Complex.re hZ).symm

/-- Subset-bias form of the general polynomial decoupling inequality for a nonempty subset
$S \subseteq \mathbb{Z}/p\mathbb{Z}$ and pairwise disjoint $X_1, \dots, X_D \subseteq [n]$. -/
theorem norm_biasSet_eval_pow_le_decouple {p n D : ℕ} [NeZero p] (hD : 1 ≤ D)
    {S : Finset (ZMod p)} (hS : S.Nonempty) {X : Fin D → Finset (Fin n)}
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (P : MvPolynomial (Fin n) (ZMod p)) (t : ZMod p) :
    ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ^ (2 ^ D) ≤
      (((S.card : ℝ) ^ (2 * n))⁻¹ *
        (∑ y₀ ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
          ∑ y₁ ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
            charOf p t (∑ ν : Fin D → Bool, (-1 : ZMod p) ^ signCount ν *
              MvPolynomial.eval
                (fun u ↦ if h : ∃ i, u ∈ X i then (if ν h.choose then y₁ u else y₀ u) else y₀ u)
                (polyRestrictPartition X P))).re) := by
  rw [biasSet_eq_biasPMF_uniform t hS]
  refine (norm_biasPMF_eval_pow_le_decouple hD (pmfUniformFinset S hS) hX P t).trans_eq ?_
  let A := Fintype.piFinset (fun _ : Fin n ↦ S)
  let c : (Fin n → ZMod p) → (Fin n → ZMod p) → ℂ := fun y₀ y₁ ↦
    charOf p t (∑ ν : Fin D → Bool, (-1 : ZMod p) ^ signCount ν *
      MvPolynomial.eval
        (fun u ↦ if h : ∃ i, u ∈ X i then (if ν h.choose then y₁ u else y₀ u) else y₀ u)
        (polyRestrictPartition X P))
  have hZ : (∑ y₀ : Fin n → ZMod p, ∑ y₁ : Fin n → ZMod p,
      (∏ u : Fin n, ((pmfUniformFinset S hS (y₀ u)).toReal : ℂ) *
        ((pmfUniformFinset S hS (y₁ u)).toReal : ℂ)) * c y₀ y₁) =
      ((((S.card : ℝ) ^ (2 * n))⁻¹ : ℝ) : ℂ) * ∑ y₀ ∈ A, ∑ y₁ ∈ A, c y₀ y₁ := by
    have hsub0 : (∑ y₀ : Fin n → ZMod p, ∑ y₁ : Fin n → ZMod p,
        (∏ u : Fin n, ((pmfUniformFinset S hS (y₀ u)).toReal : ℂ) *
          ((pmfUniformFinset S hS (y₁ u)).toReal : ℂ)) * c y₀ y₁) =
        ∑ y₀ ∈ A, ∑ y₁ ∈ A,
          (∏ u : Fin n, ((pmfUniformFinset S hS (y₀ u)).toReal : ℂ) *
            ((pmfUniformFinset S hS (y₁ u)).toReal : ℂ)) * c y₀ y₁ := by
      refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm.trans
        (Finset.sum_congr rfl fun y₀ _ ↦ (Finset.sum_subset (Finset.subset_univ A) ?_).symm)
      · intro y₀ _ hy₀
        rw [Fintype.mem_piFinset] at hy₀; push Not at hy₀; obtain ⟨u, hu⟩ := hy₀
        refine Finset.sum_eq_zero fun _ _ ↦ ?_
        rw [Finset.prod_eq_zero (Finset.mem_univ u)
          (by rw [pmfUniformFinset_toReal_of_notMem hS hu, Complex.ofReal_zero, zero_mul]),
          zero_mul]
      · intro y₁ _ hy₁
        rw [Fintype.mem_piFinset] at hy₁; push Not at hy₁; obtain ⟨u, hu⟩ := hy₁
        rw [Finset.prod_eq_zero (Finset.mem_univ u)
          (by rw [pmfUniformFinset_toReal_of_notMem hS hu, Complex.ofReal_zero, mul_zero]),
          zero_mul]
    rw [hsub0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₀ hy₀ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ hy₁ ↦ ?_
    congr 1
    have h0 : ∀ u : Fin n, ((pmfUniformFinset S hS (y₀ u)).toReal : ℂ) = (S.card : ℂ)⁻¹ :=
      fun u ↦ by rw [pmfUniformFinset_toReal_of_mem hS (Fintype.mem_piFinset.mp hy₀ u),
        Complex.ofReal_inv, Complex.ofReal_natCast]
    have h1 : ∀ u : Fin n, ((pmfUniformFinset S hS (y₁ u)).toReal : ℂ) = (S.card : ℂ)⁻¹ :=
      fun u ↦ by rw [pmfUniformFinset_toReal_of_mem hS (Fintype.mem_piFinset.mp hy₁ u),
        Complex.ofReal_inv, Complex.ofReal_natCast]
    simp_rw [h0, h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rw [← pow_add, two_mul, inv_pow]
  have hre := congrArg Complex.re hZ
  rw [Complex.re_ofReal_mul] at hre
  exact hre

/-- Decoupling inequality for polynomials of degree at most $d$: for pairwise disjoint subsets
$X_1, \dots, X_d \subseteq [n]$ ($d \ge 1$) and $P$ of total degree at most $d$, the quantity
$|\mathrm{bias}_{t, D}(P)|^{2^d}$ is at most
$\mathrm{Re}\,\mathrm{bias}_{t, D - D}(P_{\{X_1, \dots, X_d\}})$. -/
theorem norm_biasPMF_eval_pow_le_pmfSub {p n d : ℕ} [NeZero p] (hd : 1 ≤ d) (D : PMF (ZMod p))
    {X : Fin d → Finset (Fin n)} (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d) (t : ZMod p) :
    ‖biasPMF t D (fun x ↦ MvPolynomial.eval x P)‖ ^ (2 ^ d) ≤
      (biasPMF t (pmfSub D D)
        (fun x ↦ MvPolynomial.eval x (polyRestrictPartition X P))).re := by
  refine (norm_biasPMF_eval_pow_le_decouple hd D hX P t).trans_eq ?_
  congr 1
  simp_rw [← sum_signCount_eval_eq_polyRestrictPartition X P,
    sum_signCount_eval_eq_eval_sub hX hP]
  rw [biasPMF_def]
  have hbij : ∀ y₀ : Fin n → ZMod p,
      (∑ y₁ : Fin n → ZMod p,
        (∏ u : Fin n, ((D (y₀ u)).toReal : ℂ) * ((D (y₁ u)).toReal : ℂ)) *
          charOf p t (MvPolynomial.eval (y₀ - y₁) (polyRestrictPartition X P))) =
      ∑ x : Fin n → ZMod p,
        (∏ u : Fin n, ((D (y₀ u)).toReal : ℂ) * ((D (y₀ u - x u)).toReal : ℂ)) *
          charOf p t (MvPolynomial.eval x (polyRestrictPartition X P)) := fun y₀ ↦ by
    rw [← (Equiv.subLeft y₀).sum_comp]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.sub_apply]
  simp_rw [hbij]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  rw [(Fintype.prod_sum fun (u : Fin n) (v : ZMod p) ↦
    ((D v).toReal : ℂ) * ((D (v - x u)).toReal : ℂ)).symm]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [pmfSub_toReal, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl

end PolynomialDecoupling

end Papers.arxiv_2209_04932
