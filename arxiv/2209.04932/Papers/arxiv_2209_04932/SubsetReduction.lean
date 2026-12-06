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

public import Papers.arxiv_2209_04932.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Restricted-Alphabet Exponent and Degree Reduction

Exponent reduction on finite subsets $S \subseteq F$ (replacing powers $x_i^e$ by combinations of
$x_i^j$ with $j < |S|$ while preserving agreement on $S^n$, without increasing total degree or
distinct-variable counts), together with the $|S| = 2$ degree-drop lemma for Gowers and Karam,
*Equidistribution of high-rank polynomials with variables restricted to subsets of $\mathbb{F}_p$*
(`arXiv:2209.04932`).

## Main declarations

- Distinct-variable predicate: `numDistinctVars`, `HasAtMostVars`, `hasAtMostVars_def`,
  `hasAtMostVars_iff`, `hasAtMostVars_zero`, `hasAtMostVars_C`, `hasAtMostVars_mono`,
  `hasAtMostVars_add`, `hasAtMostVars_sum`, `hasAtMostVars_of_totalDegree_le`.
- Alphabet exponent and degree reduction: `exists_agreesOn_monomial_le`,
  `exists_agreesOn_degree_and_vars_le`, `exists_agreesOn_totalDegree_le_pred_of_card_two`,
  `polyRankDegOn_le_one_of_card_two`.

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`):
- Lemma `\label{Remainder with rank at most 1 for sets of size 2}`:
  `exists_agreesOn_totalDegree_le_pred_of_card_two`, `polyRankDegOn_le_one_of_card_two`.
- Lemma
  `\label{Replacing by a polynomial with monomials involving few pairwise distinct variables}`:
  `exists_agreesOn_monomial_le`, `exists_agreesOn_degree_and_vars_le`.

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_04932

/-! ### Distinct-variable bounds for multivariate polynomials -/

section DistinctVars

/-- Number of distinct variables occurring with positive exponent in a multi-index $s$. -/
def numDistinctVars {n : ℕ} (s : Fin n →₀ ℕ) : ℕ := s.support.card

lemma numDistinctVars_def {n : ℕ} (s : Fin n →₀ ℕ) : numDistinctVars s = s.support.card := by rfl

@[simp] lemma numDistinctVars_zero (n : ℕ) : numDistinctVars (0 : Fin n →₀ ℕ) = 0 := by
  simp [numDistinctVars]

/-- Predicate asserting that every nonzero monomial of `P` involves at most `D` distinct variables.
-/
def HasAtMostVars {F : Type*} [CommSemiring F] {n : ℕ} (D : ℕ) (P : MvPolynomial (Fin n) F) :
    Prop :=
  ∀ s ∈ P.support, s.support.card ≤ D

lemma hasAtMostVars_def {F : Type*} [CommSemiring F] {n : ℕ} (D : ℕ)
    (P : MvPolynomial (Fin n) F) :
    HasAtMostVars D P = (∀ s ∈ P.support, s.support.card ≤ D) := by rfl

@[simp] lemma hasAtMostVars_iff {F : Type*} [CommSemiring F] {n : ℕ} {D : ℕ}
    {P : MvPolynomial (Fin n) F} :
    HasAtMostVars D P ↔ ∀ s ∈ P.support, s.support.card ≤ D := by rfl

lemma hasAtMostVars_zero {F : Type*} [CommSemiring F] {n : ℕ} (D : ℕ) :
    HasAtMostVars D (0 : MvPolynomial (Fin n) F) := by simp [HasAtMostVars]

lemma hasAtMostVars_C {F : Type*} [CommSemiring F] {n : ℕ} (D : ℕ) (a : F) :
    HasAtMostVars D (MvPolynomial.C a : MvPolynomial (Fin n) F) := by
  intro s hs
  have hs0 : s = 0 := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hs)
      (by rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)])
  subst hs0; simp

lemma hasAtMostVars_mono {F : Type*} [CommSemiring F] {n D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    {P : MvPolynomial (Fin n) F} (hP : HasAtMostVars D₁ P) : HasAtMostVars D₂ P :=
  fun s hs ↦ (hP s hs).trans hD

lemma hasAtMostVars_add {F : Type*} [CommSemiring F] {n D : ℕ} {P Q : MvPolynomial (Fin n) F}
    (hP : HasAtMostVars D P) (hQ : HasAtMostVars D Q) : HasAtMostVars D (P + Q) := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hsP | hsQ
  · exact hP s hsP
  · exact hQ s hsQ

lemma hasAtMostVars_sum {F : Type*} [CommSemiring F] {n D : ℕ} {ι : Type*} (A : Finset ι)
    (P : ι → MvPolynomial (Fin n) F) (hP : ∀ i ∈ A, HasAtMostVars D (P i)) :
    HasAtMostVars D (∑ i ∈ A, P i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact hasAtMostVars_add (hP i (Finset.mem_insert_self i A))
      (ih fun j hj ↦ hP j (Finset.mem_insert_of_mem hj))

private lemma card_support_le_sum {n : ℕ} (s : Fin n →₀ ℕ) :
    s.support.card ≤ s.sum fun _ e ↦ e := by
  rw [Finsupp.sum]
  calc
    s.support.card = ∑ _u ∈ s.support, 1 := by simp
    _ ≤ ∑ u ∈ s.support, s u :=
        Finset.sum_le_sum fun u hu ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)

/-- Every polynomial of total degree at most `D` involves at most `D` distinct variables per
monomial. -/
theorem hasAtMostVars_of_totalDegree_le {F : Type*} [CommSemiring F] {n D : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ D) : HasAtMostVars D P :=
  fun s hs ↦ (card_support_le_sum s).trans ((MvPolynomial.le_totalDegree hs).trans hP)

end DistinctVars

/-! ### Subset exponent and degree reduction lemmas -/

section SubsetDegreeReduction

private lemma exists_pow_eq_sum_range_card {F : Type*} [CommRing F] (S : Finset F) :
    ∃ a : ℕ → F, ∀ x ∈ S, x ^ S.card = ∑ j ∈ Finset.range S.card, a j * x ^ j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  | insert c T hc ih =>
    rcases ih with ⟨a, ha⟩
    rw [Finset.card_insert_of_notMem hc]
    refine ⟨fun j ↦ (if j = T.card then c else 0) + (if j = 0 then 0 else a (j - 1)) -
        (if j < T.card then c * a j else 0), fun x hx ↦ ?_⟩
    have hzero : (x - c) * (x ^ T.card - ∑ j ∈ Finset.range T.card, a j * x ^ j) = 0 := by
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · simp
      · rw [ha x hxT, sub_self, mul_zero]
    have hexp : x ^ (T.card + 1) =
        c * x ^ T.card + (∑ j ∈ Finset.range T.card, a j * x ^ (j + 1)) -
          ∑ j ∈ Finset.range T.card, c * a j * x ^ j := by
      have hmul : (x - c) * (x ^ T.card - ∑ j ∈ Finset.range T.card, a j * x ^ j) =
          x ^ (T.card + 1) - (c * x ^ T.card + x * (∑ j ∈ Finset.range T.card, a j * x ^ j) -
            c * (∑ j ∈ Finset.range T.card, a j * x ^ j)) := by ring
      have h1 : x * (∑ j ∈ Finset.range T.card, a j * x ^ j) =
          ∑ j ∈ Finset.range T.card, a j * x ^ (j + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : c * (∑ j ∈ Finset.range T.card, a j * x ^ j) =
          ∑ j ∈ Finset.range T.card, c * a j * x ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2] at hmul
      exact sub_eq_zero.mp (hmul.symm.trans hzero)
    rw [hexp]; simp_rw [sub_mul, add_mul]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_eq_single T.card]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self _)))
      · rw [Finset.sum_range_succ']; simp
    · rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.mp hj)]

private lemma exists_pow_eq_sum_le {F : Type*} [CommRing F] {S : Finset F} (hS : S.Nonempty) :
    ∀ e : ℕ, ∃ b : ℕ → F, (∀ j, e < j → b j = 0) ∧
      ∀ x ∈ S, x ^ e = ∑ j ∈ Finset.range S.card, b j * x ^ j := by
  obtain ⟨a, ha⟩ := exists_pow_eq_sum_range_card S
  have hpos : 0 < S.card := hS.card_pos
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases hlt : e < S.card
    · refine ⟨fun j ↦ if j = e then 1 else 0, fun j hj ↦ ite_eq_right (by omega), fun x _ ↦ ?_⟩
      rw [Finset.sum_eq_single e]
      · simp
      · intro j _ hje; simp [hje]
      · intro he; exact False.elim (he (Finset.mem_range.mpr hlt))
    · have hle : S.card ≤ e := Nat.le_of_not_lt hlt
      have hsub : ∀ l : ℕ, l < S.card → ∃ b : ℕ → F, (∀ j, (e - S.card) + l < j → b j = 0) ∧
          ∀ x ∈ S, x ^ ((e - S.card) + l) = ∑ j ∈ Finset.range S.card, b j * x ^ j :=
        fun l hl ↦ ih ((e - S.card) + l) (by omega)
      let bl : ℕ → ℕ → F := fun l ↦
        if hl : l < S.card then (hsub l hl).choose else fun _ ↦ 0
      refine ⟨fun j ↦ ∑ l ∈ Finset.range S.card, a l * bl l j, fun j hj ↦ ?_, fun x hx ↦ ?_⟩
      · refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hlt_l : l < S.card := Finset.mem_range.mp hl
        have hb0 : bl l j = 0 := by
          dsimp only [bl]; rw [dite_eq_left hlt_l]
          exact (hsub l hlt_l).choose_spec.1 j (by omega)
        rw [hb0, mul_zero]
      · have heq_e : e = (e - S.card) + S.card := by omega
        calc
          x ^ e = x ^ (e - S.card) * x ^ S.card := by rw [← pow_add, ← heq_e]
          _ = x ^ (e - S.card) * ∑ l ∈ Finset.range S.card, a l * x ^ l := by rw [ha x hx]
          _ = ∑ l ∈ Finset.range S.card, a l * x ^ ((e - S.card) + l) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
          _ = ∑ l ∈ Finset.range S.card, a l * ∑ j ∈ Finset.range S.card, bl l j * x ^ j := by
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              have hlt_l : l < S.card := Finset.mem_range.mp hl
              dsimp only [bl]; rw [dite_eq_left hlt_l, (hsub l hlt_l).choose_spec.2 x hx]
          _ = ∑ j ∈ Finset.range S.card, (∑ l ∈ Finset.range S.card, a l * bl l j) * x ^ j := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- Monomial-dominating alphabet exponent reduction: on any nonempty finite subset $S \subseteq F$,
every polynomial $P$ agrees on $S^n$ with a polynomial $Q$ whose individual variable exponents are
at most $|S| - 1$ and each of whose nonzero monomials is dominated in total degree and variable
support by some nonzero monomial of $P$. -/
theorem exists_agreesOn_monomial_le {F : Type*} [CommRing F] {n : ℕ} {S : Finset F}
    (hS : S.Nonempty) (P : MvPolynomial (Fin n) F) :
    ∃ Q : MvPolynomial (Fin n) F, AgreesOn S P Q ∧
      (∀ s ∈ Q.support, ∀ i, s i ≤ S.card - 1) ∧
      (∀ s ∈ Q.support, ∃ m ∈ P.support,
        (s.sum fun _ e ↦ e) ≤ (m.sum fun _ e ↦ e) ∧ s.support ⊆ m.support) := by
  classical
  choose b hb_zero hb_eval using exists_pow_eq_sum_le hS
  let uni : Fin n → ℕ → MvPolynomial (Fin n) F := fun u e ↦
    ∑ j ∈ Finset.range S.card, MvPolynomial.monomial (Finsupp.single u j) (b e j)
  have huni_eval : ∀ (u : Fin n) (e : ℕ) (x : Fin n → F), x u ∈ S →
      MvPolynomial.eval x (uni u e) = (x u) ^ e := by
    intro u e x hx
    simp only [uni, map_sum, MvPolynomial.eval_monomial]; rw [hb_eval e (x u) hx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; exact Finsupp.prod_single_index (pow_zero _)
  have huni_supp : ∀ (u : Fin n) (e : ℕ) (s : Fin n →₀ ℕ), s ∈ (uni u e).support →
      (∀ v, v ≠ u → s v = 0) ∧ s u ≤ e ∧ s u ≤ S.card - 1 := by
    intro u e s hs
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hs) with ⟨j, hj, hsj⟩
    have hj_lt : j < S.card := Finset.mem_range.mp hj
    have hs_eq : s = Finsupp.single u j :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsj)
    have hbj_ne : b e j ≠ 0 := fun h0 ↦ by simp [h0] at hsj
    have hje : j ≤ e := Nat.le_of_not_lt fun hgt ↦ hbj_ne (hb_zero e j hgt)
    subst hs_eq
    exact ⟨fun v hvu ↦ Finsupp.single_eq_of_ne hvu, by simp [hje], by simp; omega⟩
  have hprod_supp : ∀ (m : Fin n →₀ ℕ) (T : Finset (Fin n)),
      ∀ s ∈ (∏ u ∈ T, uni u (m u)).support,
        (∀ v, v ∉ T → s v = 0) ∧ ∀ v ∈ T, s v ≤ m v ∧ s v ≤ S.card - 1 := by
    intro m T; induction T using Finset.induction_on with
    | empty =>
      intro s hs
      have hs0 : s = 0 := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp hs) (by simp [MvPolynomial.coeff_one, Ne.symm hne])
      subst hs0; simp
    | insert u T hu ih =>
      intro s hs; rw [Finset.prod_insert hu] at hs
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
      obtain ⟨h₁_out, h₁_le, h₁_card⟩ := huni_supp u (m u) s₁ hs₁
      obtain ⟨h₂_out, h₂_in⟩ := ih s₂ hs₂
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · simp only [Finset.mem_insert, not_or] at hv; simp [h₁_out v hv.1, h₂_out v hv.2]
      · rcases Finset.mem_insert.mp hv with rfl | hvT
        · simp [h₂_out v hu, h₁_le, h₁_card]
        · have hvu : v ≠ u := fun heq ↦ hu (heq ▸ hvT)
          simp [h₁_out v hvu, (h₂_in v hvT).1, (h₂_in v hvT).2]
  let redMon : (Fin n →₀ ℕ) → MvPolynomial (Fin n) F := fun m ↦
    MvPolynomial.C (P.coeff m) * ∏ u ∈ m.support, uni u (m u)
  have hred_supp : ∀ (m : Fin n →₀ ℕ) (s : Fin n →₀ ℕ), s ∈ (redMon m).support →
      (∀ i, s i ≤ S.card - 1) ∧ (s.sum fun _ e ↦ e) ≤ (m.sum fun _ e ↦ e) ∧
        s.support ⊆ m.support := by
    intro m s hsm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hsm) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    have hs₁0 : s₁ = 0 := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hs₁)
        (by rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)])
    subst hs₁0; rw [zero_add]
    obtain ⟨hout, hin⟩ := hprod_supp m m.support s₂ hs₂
    have hsub : s₂.support ⊆ m.support := fun v hv ↦ by
      by_contra hnot; exact Finsupp.mem_support_iff.mp hv (hout v hnot)
    refine ⟨fun i ↦ ?_, ?_, hsub⟩
    · by_cases hi : i ∈ m.support
      · exact (hin i hi).2
      · rw [hout i hi]; exact Nat.zero_le _
    · rw [Finsupp.sum, Finsupp.sum]
      exact (Finset.sum_le_sum fun v hv ↦ (hin v (hsub hv)).1).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _)
  refine ⟨∑ m ∈ P.support, redMon m, ?_, ?_, ?_⟩
  · rw [agreesOn_iff]; intro x hx
    conv_lhs => rw [P.as_sum]
    simp only [redMon, map_sum, map_mul, MvPolynomial.eval_C, map_prod]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.eval_monomial]; congr 1; rw [Finsupp.prod]
    exact Finset.prod_congr rfl fun u _ ↦ (huni_eval u (m u) x (hx u)).symm
  · intro s hs i
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hs) with ⟨m, _, hsm⟩
    exact (hred_supp m s hsm).1 i
  · intro s hs
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hs) with ⟨m, hm, hsm⟩
    exact ⟨m, hm, (hred_supp m s hsm).2.1, (hred_supp m s hsm).2.2⟩

/-- Alphabet exponent reduction preserving total degree and maximum number of distinct variables per
monomial: on any nonempty finite subset $S \subseteq F$, $P$ agrees on $S^n$ with a polynomial $Q$
having $\deg Q \le \deg P$, individual exponents at most $|S| - 1$, and `HasAtMostVars D Q` whenever
`HasAtMostVars D P`. -/
theorem exists_agreesOn_degree_and_vars_le {F : Type*} [CommRing F] {n : ℕ} {S : Finset F}
    (hS : S.Nonempty) (P : MvPolynomial (Fin n) F) :
    ∃ Q : MvPolynomial (Fin n) F, AgreesOn S P Q ∧ Q.totalDegree ≤ P.totalDegree ∧
      (∀ s ∈ Q.support, ∀ i, s i ≤ S.card - 1) ∧
      (∀ D, HasAtMostVars D P → HasAtMostVars D Q) := by
  obtain ⟨Q, hPQ, hexp, hdom⟩ := exists_agreesOn_monomial_le hS P
  refine ⟨Q, hPQ, ?_, hexp, ?_⟩
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs ↦ ?_
    obtain ⟨m, hm, hle, _⟩ := hdom s hs
    exact hle.trans (MvPolynomial.le_totalDegree hm)
  · intro D hD s hs
    obtain ⟨m, hm, _, hsub⟩ := hdom s hs
    exact (Finset.card_le_card hsub).trans (hD m hm)

/-- For $|S| = 2$ and $d \ge 1$, any polynomial $R$ of degree at most $d$ whose monomials either
have degree strictly less than $d$ or contain a repeated variable agrees on $S^n$ with a polynomial
of degree at most $d - 1$. -/
theorem exists_agreesOn_totalDegree_le_pred_of_card_two {F : Type*} [CommRing F] {n d : ℕ}
    {S : Finset F} (hS : S.card = 2) (hd : 1 ≤ d) {R : MvPolynomial (Fin n) F}
    (hR : R.totalDegree ≤ d)
    (hsupp : ∀ s ∈ R.support, (s.sum fun _ k ↦ k) < d ∨ ∃ i, 2 ≤ s i) :
    ∃ R' : MvPolynomial (Fin n) F, AgreesOn S R R' ∧ R'.totalDegree ≤ d - 1 := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨R', hRR', hexp, hdom⟩ := exists_agreesOn_monomial_le hne R
  refine ⟨R', hRR', ?_⟩
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  obtain ⟨m, hm, _, hsub⟩ := hdom s hs
  have hs1 : ∀ i, s i ≤ 1 := fun i ↦ by have := hexp s hs i; omega
  have hs_eq_card : (s.sum fun _ k ↦ k) = s.support.card := by
    rw [Finsupp.sum]
    calc
      ∑ i ∈ s.support, s i = ∑ _i ∈ s.support, 1 := Finset.sum_congr rfl fun i hi ↦
        le_antisymm (hs1 i) (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
      _ = s.support.card := by simp
  rcases hsupp m hm with hlt | ⟨i, hi2⟩
  · have := card_support_le_sum s; omega
  · have hi_mem : i ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
    have hm_deg : (m.sum fun _ k ↦ k) ≤ d := (MvPolynomial.le_totalDegree hm).trans hR
    have hcard_lt : m.support.card < m.sum fun _ k ↦ k := by
      rw [Finsupp.sum]
      calc
        m.support.card = 1 + (m.support.erase i).card := by
            have := Finset.card_erase_add_one hi_mem; omega
        _ < m i + ∑ _j ∈ m.support.erase i, 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]; omega
        _ ≤ m i + ∑ j ∈ m.support.erase i, m j :=
            Nat.add_le_add_left (Finset.sum_le_sum fun j hj ↦
              Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hj)))
              _
        _ = ∑ j ∈ m.support, m j := Finset.add_sum_erase m.support (fun j ↦ m j) hi_mem
    have hle_card : s.support.card ≤ m.support.card := Finset.card_le_card hsub
    omega

/-- For $|S| = 2$ and $d \ge 2$, a polynomial $R$ of degree at most $d$ whose monomials either have
degree strictly less than $d$ or contain a repeated variable satisfies
$\mathrm{rk}_{d, S}(R) \le 1$. -/
theorem polyRankDegOn_le_one_of_card_two {F : Type*} [CommRing F] {n d : ℕ} {S : Finset F}
    (hS : S.card = 2) (hd : 2 ≤ d) {R : MvPolynomial (Fin n) F} (hR : R.totalDegree ≤ d)
    (hsupp : ∀ s ∈ R.support, (s.sum fun _ k ↦ k) < d ∨ ∃ i, 2 ≤ s i) :
    polyRankDegOn d S R ≤ 1 := by
  obtain ⟨R', hRR', hR'deg⟩ :=
    exists_agreesOn_totalDegree_le_pred_of_card_two hS (by omega) hR hsupp
  have hlt : R'.totalDegree < d := by omega
  exact (polyRankDegOn_le_of_agreesOn hlt.le hRR').trans (polyRankDeg_of_totalDegree_lt hd hlt)

end SubsetDegreeReduction

end Papers.arxiv_2209_04932
